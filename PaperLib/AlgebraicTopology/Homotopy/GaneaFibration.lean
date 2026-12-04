module

public import PaperLib.AlgebraicTopology.Homotopy.CofiberSequence.Defs
public import PaperLib.AlgebraicTopology.Homotopy.FiberSequence
public import TauCeti.Topology.Homotopy.LusternikSchnirelmann.Category

import PaperLib.AlgebraicTopology.Homotopy.Basic
import TauCeti.Topology.Circle.Degree
import TauCeti.Topology.Homotopy.LusternikSchnirelmann.Sphere
import TauCeti.Topology.MappingSpace.FreeLoop

/-!
# Ganea Fibration Tower and Lusternik--Schnirelmann Category

For a pointed topological space `(X, x₀)` in `Type u`, this module constructs the concrete inductive
Ganea fibration tower `(E_n X, bp_n)` inside `Type u` together with its projections
`p_n : E_n X → X`, homotopy fibers `F_n X = Fib_*(p_n) → E_n X`, iterated cofiber inclusions
`j_m^n : E_m X → E_n X`, pointed homotopy sections, and Ganea Lusternik--Schnirelmann category
`lsCatENat X x₀ : ℕ∞` and `lsCat X x₀ : ℕ`:

* Stage `0`: `E_0 X = MappingPathFiber (ContinuousMap.id X) x₀`, which is contractible, with
  basepoint `(x₀, const x₀)` and source projection `p_0 : E_0 X → X`.
* Fiber at stage `n`: `F_n X = MappingPathFiber p_n x₀` with fiber inclusion `i_n = proj p_n x₀`.
* Stage `n + 1`: `E_{n+1} X = ReducedMappingCone i_n`, with cofiber inclusion
  `j_{n+1} = mkBase i_n : E_n X → E_{n+1} X` and projection `p_{n+1} : E_{n+1} X → X` extending
  `p_n` across the mapping cone via `(t, q) ↦ q.val.2 (σ t)` so that `p_{n+1} ∘ j_{n+1} = p_n`
  strictly.

Functoriality along based continuous maps and pointed homotopies yields pointed homotopy-equivalence
invariance of every tower stage and of `lsCatENat` and `lsCat`. We establish the identification
`F_0 X ≃_* Ω X x₀`, path-connectedness of every total space `E_n X`, the level-0 contractibility
characterization and bridge to `TauCeti.normalizedLSCategory`, and separating witnesses on
`PUnit`, `ℝ`, `Bool`, and `Circle` (`lsCatENat Bool false = ⊤`, `lsCatENat Circle 1 = 1`).

## Main declarations

* `TauCeti.ganeaFibTotal`, `TauCeti.ganeaFibBasepoint`, `TauCeti.ganeaFibProj`,
  `TauCeti.ganeaFiber`, `TauCeti.ganeaFiberBasepoint`, `TauCeti.ganeaFibIncl`,
  `TauCeti.ganeaFibCyl`, `TauCeti.ganeaFibCofiberIncl`, `TauCeti.ganeaFibProj_comp_cofiberIncl`:
  inductive Ganea fibration tower, homotopy fibers, cylinder/cofiber inclusions, and strict
  projection compatibility.
* `TauCeti.ganeaFibIterIncl`, `TauCeti.ganeaFibIterIncl_refl`, `TauCeti.ganeaFibIterIncl_trans`,
  `TauCeti.ganeaFibProj_comp_iterIncl`: iterated cofiber inclusions `j_m^n`.
* `TauCeti.IsGaneaSection`, `TauCeti.HasGaneaSection`, `TauCeti.HasGaneaSection.mono`,
  `TauCeti.lsCatENat`, `TauCeti.HasFiniteLSCat`, `TauCeti.lsCat`: pointed homotopy sections and
  Ganea Lusternik--Schnirelmann category API in `ℕ∞` and `ℕ`.
* `TauCeti.ganeaFiberZeroEquivLoop`, `TauCeti.ganeaFibMap`, `TauCeti.ganeaFibMapHomotopy`,
  `TauCeti.PointedHomotopyEquiv.ganeaFibStageEquiv`, `TauCeti.PointedHomotopyEquiv.lsCatENat_eq`,
  `TauCeti.PointedHomotopyEquiv.lsCat_eq`: loop-space fiber bridge, functoriality, and pointed
  homotopy invariance.
* `TauCeti.hasGaneaSection_zero_iff_id_homotopicRel_const`, `TauCeti.lsCatENat_eq_zero_iff`,
  `TauCeti.normalizedLSCategory_eq_zero_of_lsCatENat_eq_zero`,
  `TauCeti.pathConnectedSpace_ganeaFibTotal`: level-0 characterization, LS category bridge, and
  path-connectedness of all Ganea stages.
* `TauCeti.lsCatENat_punit`, `TauCeti.lsCatENat_real`, `TauCeti.not_hasGaneaSection_bool`,
  `TauCeti.lsCatENat_bool`, `TauCeti.not_hasGaneaSection_circle_zero`,
  `TauCeti.hasGaneaSection_circle_one`, `TauCeti.lsCatENat_circle`, `TauCeti.lsCat_circle`:
  concrete witnesses on `PUnit`, `ℝ`, `Bool`, and `Circle`.
-/

@[expose] public section

noncomputable section

open Function Set Topology Topology.Homotopy unitInterval

universe u v w

namespace TauCeti

/-! ### 1. Inductive Ganea fibration tower -/

section GaneaTower

/-- Inductive stage `(E_n X, bp_n)` together with its based Ganea fibration projection `p_n`
onto `(X, x₀)`, constructed recursively inside `Type u`. -/
def ganeaFibStage (X : Type u) [TopologicalSpace X] (x₀ : X) :
    ℕ → Σ (E : BasedTopologicalSpace.{u}), E ⟶ ⟨X, x₀⟩
  | 0 =>
    ⟨⟨MappingPathFiber (ContinuousMap.id X) x₀,
        MappingPathFiber.basepoint (ContinuousMap.id X) rfl⟩,
      ⟨MappingPathFiber.proj (ContinuousMap.id X) x₀,
        MappingPathFiber.proj_basepoint (ContinuousMap.id X) rfl⟩⟩
  | n + 1 =>
    let prev := ganeaFibStage X x₀ n
    let i := MappingPathFiber.proj prev.2.toContinuousMap x₀
    let hi : i (MappingPathFiber.basepoint prev.2.toContinuousMap prev.2.map_basepoint) =
        prev.1.basepoint :=
      MappingPathFiber.proj_basepoint prev.2.toContinuousMap prev.2.map_basepoint
    let H : C(I × MappingPathFiber prev.2.toContinuousMap x₀, X) :=
      ⟨fun tq ↦ tq.2.val.2 (σ tq.1),
        (continuous_subtype_val.snd.comp continuous_snd).eval
          (unitInterval.continuous_symm.comp continuous_fst)⟩
    let pNext : C(ReducedMappingCone i hi, X) :=
      ReducedMappingCone.lift (hf := hi) H prev.2.toContinuousMap
        (fun q ↦ by
          change q.val.2 (σ 0) = prev.2.toContinuousMap prev.1.basepoint
          rw [symm_zero, q.property.2, prev.2.map_basepoint])
        (fun q ↦ by
          change q.val.2 (σ 1) = prev.2.toContinuousMap (i q)
          rw [symm_one, q.property.1, MappingPathFiber.proj_apply])
        (fun t ↦ by
          change (MappingPathFiber.basepoint prev.2.toContinuousMap
              prev.2.map_basepoint).val.2 (σ t) = prev.2.toContinuousMap prev.1.basepoint
          rw [MappingPathFiber.basepoint_val, ContinuousMap.const_apply, prev.2.map_basepoint])
    ⟨⟨ReducedMappingCone i hi, ReducedMappingCone.basepoint i hi⟩,
      ⟨pNext, (ReducedMappingCone.lift_basepoint H prev.2.toContinuousMap _ _ _).trans
        prev.2.map_basepoint⟩⟩

variable (X : Type u) [TopologicalSpace X] (x₀ : X)

/-- Total space `E_n X` of the `n`-th Ganea fibration stage for `(X, x₀)`. -/
def ganeaFibTotal (n : ℕ) : Type u :=
  (ganeaFibStage X x₀ n).1.carrier

/-- Topological space instance on the `n`-th Ganea total space `ganeaFibTotal X x₀ n`. -/
instance instTopologicalSpaceGaneaFibTotal (n : ℕ) :
    TopologicalSpace (ganeaFibTotal X x₀ n) :=
  (ganeaFibStage X x₀ n).1.topologicalSpace

/-- Canonical basepoint `bp_n` of `ganeaFibTotal X x₀ n`. -/
def ganeaFibBasepoint (n : ℕ) : ganeaFibTotal X x₀ n :=
  (ganeaFibStage X x₀ n).1.basepoint

/-- `ganeaFibTotal X x₀ n` is inhabited by `ganeaFibBasepoint X x₀ n`. -/
instance instInhabitedGaneaFibTotal (n : ℕ) : Inhabited (ganeaFibTotal X x₀ n) :=
  ⟨ganeaFibBasepoint X x₀ n⟩

/-- The stage-`0` Ganea total space is contractible (`MappingPathFiber (ContinuousMap.id X) x₀`).
-/
instance instContractibleSpaceGaneaFibTotalZero :
    ContractibleSpace (ganeaFibTotal X x₀ 0) :=
  inferInstanceAs (ContractibleSpace (MappingPathFiber (ContinuousMap.id X) x₀))

/-- Continuous Ganea projection `p_n : E_n X → X` at stage `n`. -/
def ganeaFibProj (n : ℕ) : C(ganeaFibTotal X x₀ n, X) :=
  (ganeaFibStage X x₀ n).2.toContinuousMap

/-- The `n`-th Ganea projection preserves the canonical basepoint. -/
@[simp, grind =] theorem ganeaFibProj_basepoint (n : ℕ) :
    ganeaFibProj X x₀ n (ganeaFibBasepoint X x₀ n) = x₀ :=
  (ganeaFibStage X x₀ n).2.map_basepoint

/-- Definitional identification `E_0 X = MappingPathFiber (ContinuousMap.id X) x₀`. -/
theorem ganeaFibTotal_zero :
    ganeaFibTotal X x₀ 0 = MappingPathFiber (ContinuousMap.id X) x₀ :=
  rfl

/-- Definitional identification of the stage-`0` basepoint. -/
theorem ganeaFibBasepoint_zero :
    ganeaFibBasepoint X x₀ 0 = MappingPathFiber.basepoint (ContinuousMap.id X) rfl :=
  rfl

/-- Underlying `(X × C(I, X))` pair of `ganeaFibBasepoint X x₀ 0`. -/
theorem ganeaFibBasepoint_zero_val :
    (ganeaFibBasepoint X x₀ 0).val = (x₀, ContinuousMap.const I x₀) :=
  MappingPathFiber.basepoint_val (ContinuousMap.id X) rfl

/-- Definitional identification `p_0 = MappingPathFiber.proj (ContinuousMap.id X) x₀`. -/
theorem ganeaFibProj_zero :
    ganeaFibProj X x₀ 0 = MappingPathFiber.proj (ContinuousMap.id X) x₀ :=
  rfl

/-- Pointwise evaluation of the stage-`0` Ganea projection `ganeaFibProj X x₀ 0`. -/
@[simp, grind =] theorem ganeaFibProj_zero_apply (p : ganeaFibTotal X x₀ 0) :
    ganeaFibProj X x₀ 0 p = p.val.1 :=
  MappingPathFiber.proj_apply (ContinuousMap.id X) x₀ p

/-- The `n`-th Ganea homotopy fiber `F_n X = MappingPathFiber (ganeaFibProj X x₀ n) x₀`. -/
abbrev ganeaFiber (n : ℕ) : Type u :=
  MappingPathFiber (ganeaFibProj X x₀ n) x₀

/-- Canonical basepoint of the `n`-th Ganea homotopy fiber `ganeaFiber X x₀ n`. -/
def ganeaFiberBasepoint (n : ℕ) : ganeaFiber X x₀ n :=
  MappingPathFiber.basepoint (ganeaFibProj X x₀ n) (ganeaFibProj_basepoint X x₀ n)

/-- Underlying `(E_n X × C(I, X))` pair of `ganeaFiberBasepoint X x₀ n`. -/
@[simp, grind =] theorem ganeaFiberBasepoint_val (n : ℕ) :
    (ganeaFiberBasepoint X x₀ n).val = (ganeaFibBasepoint X x₀ n, ContinuousMap.const I x₀) :=
  MappingPathFiber.basepoint_val (ganeaFibProj X x₀ n) (ganeaFibProj_basepoint X x₀ n)

/-- Homotopy fiber inclusion `i_n : F_n X → E_n X` at stage `n`. -/
def ganeaFibIncl (n : ℕ) : C(ganeaFiber X x₀ n, ganeaFibTotal X x₀ n) :=
  MappingPathFiber.proj (ganeaFibProj X x₀ n) x₀

/-- Pointwise evaluation of the homotopy fiber inclusion `ganeaFibIncl X x₀ n`. -/
@[simp, grind =] theorem ganeaFibIncl_apply (n : ℕ) (q : ganeaFiber X x₀ n) :
    ganeaFibIncl X x₀ n q = q.val.1 :=
  MappingPathFiber.proj_apply (ganeaFibProj X x₀ n) x₀ q

/-- The homotopy fiber inclusion `ganeaFibIncl X x₀ n` preserves the canonical basepoint. -/
@[grind =] theorem ganeaFibIncl_basepoint (n : ℕ) :
    ganeaFibIncl X x₀ n (ganeaFiberBasepoint X x₀ n) = ganeaFibBasepoint X x₀ n :=
  MappingPathFiber.proj_basepoint (ganeaFibProj X x₀ n) (ganeaFibProj_basepoint X x₀ n)

/-- Definitional identification `E_{n+1} X = ReducedMappingCone (ganeaFibIncl X x₀ n) _`. -/
theorem ganeaFibTotal_succ (n : ℕ) :
    ganeaFibTotal X x₀ (n + 1) =
      ReducedMappingCone (ganeaFibIncl X x₀ n) (ganeaFibIncl_basepoint X x₀ n) :=
  rfl

/-- Definitional identification of the stage-`(n + 1)` basepoint. -/
theorem ganeaFibBasepoint_succ (n : ℕ) :
    ganeaFibBasepoint X x₀ (n + 1) =
      ReducedMappingCone.basepoint (ganeaFibIncl X x₀ n) (ganeaFibIncl_basepoint X x₀ n) :=
  rfl

/-- Canonical mapping-cone cylinder map `I × F_n X → E_{n+1} X` at stage `n + 1`. -/
def ganeaFibCyl (n : ℕ) :
    C(I × ganeaFiber X x₀ n, ganeaFibTotal X x₀ (n + 1)) :=
  ReducedMappingCone.mkCyl (ganeaFibIncl X x₀ n) (ganeaFibIncl_basepoint X x₀ n)

/-- Canonical cofiber inclusion `j_{n+1} : E_n X → E_{n+1} X` into the reduced mapping cone of
`ganeaFibIncl X x₀ n`. -/
def ganeaFibCofiberIncl (n : ℕ) :
    C(ganeaFibTotal X x₀ n, ganeaFibTotal X x₀ (n + 1)) :=
  ReducedMappingCone.mkBase (ganeaFibIncl X x₀ n) (ganeaFibIncl_basepoint X x₀ n)

/-- The bottom of the Ganea cylinder `(0, q)` collapses to `ganeaFibBasepoint X x₀ (n + 1)`. -/
@[simp, grind =] theorem ganeaFibCyl_zero (n : ℕ) (q : ganeaFiber X x₀ n) :
    ganeaFibCyl X x₀ n (0, q) = ganeaFibBasepoint X x₀ (n + 1) :=
  ReducedMappingCone.mkCyl_zero _ _ q

/-- The basepoint fiber `(t, ganeaFiberBasepoint X x₀ n)` collapses to `ganeaFibBasepoint`. -/
@[simp, grind =] theorem ganeaFibCyl_basepoint (n : ℕ) (t : I) :
    ganeaFibCyl X x₀ n (t, ganeaFiberBasepoint X x₀ n) = ganeaFibBasepoint X x₀ (n + 1) :=
  ReducedMappingCone.mkCyl_basepoint _ _ t

/-- The top of the Ganea cylinder `(1, q)` glues to `ganeaFibCofiberIncl X x₀ n (i_n q)`. -/
@[simp, grind =] theorem ganeaFibCyl_one (n : ℕ) (q : ganeaFiber X x₀ n) :
    ganeaFibCyl X x₀ n (1, q) = ganeaFibCofiberIncl X x₀ n (ganeaFibIncl X x₀ n q) :=
  ReducedMappingCone.mkCyl_one _ _ q

/-- `ganeaFibCofiberIncl X x₀ n` preserves canonical basepoints. -/
@[simp, grind =] theorem ganeaFibCofiberIncl_basepoint (n : ℕ) :
    ganeaFibCofiberIncl X x₀ n (ganeaFibBasepoint X x₀ n) = ganeaFibBasepoint X x₀ (n + 1) :=
  ReducedMappingCone.mkBase_basepoint _ _

/-- The cofiber inclusion `ganeaFibCofiberIncl X x₀ n` is injective. -/
theorem ganeaFibCofiberIncl_injective (n : ℕ) :
    Injective (ganeaFibCofiberIncl X x₀ n) :=
  ReducedMappingCone.mkBase_injective _ _

variable {X x₀} in
/-- Induction principle for points of `ganeaFibTotal X x₀ (n + 1)` in terms of cylinder points
`ganeaFibCyl` and cofiber inclusions `ganeaFibCofiberIncl`. -/
theorem ganeaFibTotal_succ_ind {n : ℕ} {motive : ganeaFibTotal X x₀ (n + 1) → Prop}
    (cyl : ∀ (t : I) (q : ganeaFiber X x₀ n), motive (ganeaFibCyl X x₀ n (t, q)))
    (base : ∀ e : ganeaFibTotal X x₀ n, motive (ganeaFibCofiberIncl X x₀ n e))
    (c : ganeaFibTotal X x₀ (n + 1)) : motive c :=
  ReducedMappingCone.ind (f := ganeaFibIncl X x₀ n) (hf := ganeaFibIncl_basepoint X x₀ n)
    (fun ⟨t, q⟩ ↦ cyl t q) base c

variable {X x₀} in
/-- Extensionality for continuous maps out of `ganeaFibTotal X x₀ (n + 1)`. -/
theorem ganeaFibTotal_succ_hom_ext {Z : Type*} [TopologicalSpace Z] {n : ℕ}
    {F G : C(ganeaFibTotal X x₀ (n + 1), Z)}
    (cyl : ∀ (t : I) (q : ganeaFiber X x₀ n),
      F (ganeaFibCyl X x₀ n (t, q)) = G (ganeaFibCyl X x₀ n (t, q)))
    (base : ∀ e : ganeaFibTotal X x₀ n,
      F (ganeaFibCofiberIncl X x₀ n e) = G (ganeaFibCofiberIncl X x₀ n e)) : F = G :=
  ReducedMappingCone.hom_ext (f := ganeaFibIncl X x₀ n) (hf := ganeaFibIncl_basepoint X x₀ n)
    (fun ⟨t, q⟩ ↦ cyl t q) base

variable {X x₀} in
/-- Product universal property out of `W × ganeaFibTotal X x₀ (n + 1)` for locally compact `W`.
-/
def ganeaFibLiftProd {W Z : Type*} [TopologicalSpace W] [TopologicalSpace Z]
    [LocallyCompactSpace W] {n : ℕ}
    (H : C(W × (I × ganeaFiber X x₀ n), Z)) (g : C(W × ganeaFibTotal X x₀ n, Z))
    (h0 : ∀ w q, H (w, (0, q)) = g (w, ganeaFibBasepoint X x₀ n))
    (h1 : ∀ w q, H (w, (1, q)) = g (w, ganeaFibIncl X x₀ n q))
    (hx : ∀ w t, H (w, (t, ganeaFiberBasepoint X x₀ n)) = g (w, ganeaFibBasepoint X x₀ n)) :
    C(W × ganeaFibTotal X x₀ (n + 1), Z) :=
  ReducedMappingCone.liftProd (hf := ganeaFibIncl_basepoint X x₀ n) H g h0 h1 hx

variable {X x₀} in
/-- Evaluation of `ganeaFibLiftProd` on `(w, ganeaFibCyl X x₀ n (t, q))`. -/
@[simp, grind =] theorem ganeaFibLiftProd_mkCyl {W Z : Type*} [TopologicalSpace W]
    [TopologicalSpace Z] [LocallyCompactSpace W] {n : ℕ}
    (H : C(W × (I × ganeaFiber X x₀ n), Z)) (g : C(W × ganeaFibTotal X x₀ n, Z))
    (h0 : ∀ w q, H (w, (0, q)) = g (w, ganeaFibBasepoint X x₀ n))
    (h1 : ∀ w q, H (w, (1, q)) = g (w, ganeaFibIncl X x₀ n q))
    (hx : ∀ w t, H (w, (t, ganeaFiberBasepoint X x₀ n)) = g (w, ganeaFibBasepoint X x₀ n))
    (w : W) (t : I) (q : ganeaFiber X x₀ n) :
    ganeaFibLiftProd H g h0 h1 hx (w, ganeaFibCyl X x₀ n (t, q)) = H (w, (t, q)) :=
  ReducedMappingCone.liftProd_mkCyl H g h0 h1 hx w (t, q)

variable {X x₀} in
/-- Evaluation of `ganeaFibLiftProd` on `(w, ganeaFibCofiberIncl X x₀ n e)`. -/
@[simp, grind =] theorem ganeaFibLiftProd_mkBase {W Z : Type*} [TopologicalSpace W]
    [TopologicalSpace Z] [LocallyCompactSpace W] {n : ℕ}
    (H : C(W × (I × ganeaFiber X x₀ n), Z)) (g : C(W × ganeaFibTotal X x₀ n, Z))
    (h0 : ∀ w q, H (w, (0, q)) = g (w, ganeaFibBasepoint X x₀ n))
    (h1 : ∀ w q, H (w, (1, q)) = g (w, ganeaFibIncl X x₀ n q))
    (hx : ∀ w t, H (w, (t, ganeaFiberBasepoint X x₀ n)) = g (w, ganeaFibBasepoint X x₀ n))
    (w : W) (e : ganeaFibTotal X x₀ n) :
    ganeaFibLiftProd H g h0 h1 hx (w, ganeaFibCofiberIncl X x₀ n e) = g (w, e) :=
  ReducedMappingCone.liftProd_mkBase H g h0 h1 hx w e

variable {X x₀} in
/-- Evaluation of `ganeaFibLiftProd` at `(w, ganeaFibBasepoint X x₀ (n + 1))`. -/
@[simp, grind =] theorem ganeaFibLiftProd_basepoint {W Z : Type*} [TopologicalSpace W]
    [TopologicalSpace Z] [LocallyCompactSpace W] {n : ℕ}
    (H : C(W × (I × ganeaFiber X x₀ n), Z)) (g : C(W × ganeaFibTotal X x₀ n, Z))
    (h0 : ∀ w q, H (w, (0, q)) = g (w, ganeaFibBasepoint X x₀ n))
    (h1 : ∀ w q, H (w, (1, q)) = g (w, ganeaFibIncl X x₀ n q))
    (hx : ∀ w t, H (w, (t, ganeaFiberBasepoint X x₀ n)) = g (w, ganeaFibBasepoint X x₀ n))
    (w : W) :
    ganeaFibLiftProd H g h0 h1 hx (w, ganeaFibBasepoint X x₀ (n + 1)) =
      g (w, ganeaFibBasepoint X x₀ n) :=
  ReducedMappingCone.liftProd_basepoint H g h0 h1 hx w

/-- Evaluation of `ganeaFibProj X x₀ (n + 1)` on mapping-cone cylinder points `ganeaFibCyl`. -/
@[simp, grind =] theorem ganeaFibProj_mkCyl (n : ℕ) (t : I) (q : ganeaFiber X x₀ n) :
    ganeaFibProj X x₀ (n + 1) (ganeaFibCyl X x₀ n (t, q)) = q.val.2 (σ t) := by
  dsimp only [ganeaFibProj, ganeaFibStage, ganeaFibCyl]
  exact ReducedMappingCone.lift_mkCyl _ _ _ _ _ (t, q)

/-- Pointwise projection compatibility `p_{n+1} (j_{n+1} e) = p_n e`. -/
@[simp, grind =] theorem ganeaFibProj_cofiberIncl (n : ℕ) (e : ganeaFibTotal X x₀ n) :
    ganeaFibProj X x₀ (n + 1) (ganeaFibCofiberIncl X x₀ n e) = ganeaFibProj X x₀ n e := by
  dsimp only [ganeaFibProj, ganeaFibStage, ganeaFibCofiberIncl]
  exact ReducedMappingCone.lift_mkBase _ _ _ _ _ e

/-- Strict projection compatibility `p_{n+1} ∘ j_{n+1} = p_n`. -/
@[simp, grind =] theorem ganeaFibProj_comp_cofiberIncl (n : ℕ) :
    (ganeaFibProj X x₀ (n + 1)).comp (ganeaFibCofiberIncl X x₀ n) = ganeaFibProj X x₀ n :=
  ContinuousMap.ext (ganeaFibProj_cofiberIncl X x₀ n)

end GaneaTower

/-! ### 2. Iterated cofiber inclusions, sections, and Lusternik--Schnirelmann category -/

section IteratedInclusionAndLSCat

variable (X : Type u) [TopologicalSpace X] (x₀ : X)

/-- Iterated cofiber inclusion `j_m^n : E_m X → E_n X` for `m ≤ n`. -/
def ganeaFibIterIncl :
    ∀ (m n : ℕ), m ≤ n → C(ganeaFibTotal X x₀ m, ganeaFibTotal X x₀ n)
  | m, 0, h => by
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
    exact ContinuousMap.id (ganeaFibTotal X x₀ 0)
  | m, n + 1, h =>
    if hm : m = n + 1 then
      hm ▸ ContinuousMap.id (ganeaFibTotal X x₀ (n + 1))
    else
      (ganeaFibCofiberIncl X x₀ n).comp
        (ganeaFibIterIncl m n (Nat.lt_succ_iff.mp (lt_of_le_of_ne h hm)))

variable {X x₀}

/-- At equal stages `n ≤ n`, `ganeaFibIterIncl X x₀ n n h` is `ContinuousMap.id`. -/
@[simp, grind =] theorem ganeaFibIterIncl_refl (n : ℕ) (h : n ≤ n) :
    ganeaFibIterIncl X x₀ n n h = ContinuousMap.id (ganeaFibTotal X x₀ n) := by
  cases n <;> simp [ganeaFibIterIncl]

/-- Step relation `j_m^{n+1} = j_{n+1} ∘ j_m^n` for `m ≤ n`. -/
theorem ganeaFibIterIncl_succ_right {m n : ℕ} (h : m ≤ n) :
    ganeaFibIterIncl X x₀ m (n + 1) (Nat.le_succ_of_le h) =
      (ganeaFibCofiberIncl X x₀ n).comp (ganeaFibIterIncl X x₀ m n h) := by
  have hm : m ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le h)
  rw [ganeaFibIterIncl]
  split_ifs with heq
  · exact absurd heq hm
  · rfl

/-- At adjacent stages `n ≤ n + 1`, `ganeaFibIterIncl` equals `ganeaFibCofiberIncl`. -/
@[simp, grind =] theorem ganeaFibIterIncl_succ_self (n : ℕ) :
    ganeaFibIterIncl X x₀ n (n + 1) n.le_succ = ganeaFibCofiberIncl X x₀ n := by
  rw [ganeaFibIterIncl_succ_right (le_refl n), ganeaFibIterIncl_refl, ContinuousMap.comp_id]

/-- `ganeaFibIterIncl` preserves canonical basepoints. -/
@[simp, grind =] theorem ganeaFibIterIncl_basepoint {m n : ℕ} (h : m ≤ n) :
    ganeaFibIterIncl X x₀ m n h (ganeaFibBasepoint X x₀ m) = ganeaFibBasepoint X x₀ n := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
    rw [ganeaFibIterIncl_refl, ContinuousMap.id_apply]
  | succ n ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [ganeaFibIterIncl_refl, ContinuousMap.id_apply]
    · have hmn : m ≤ n := Nat.lt_succ_iff.mp hlt
      rw [ganeaFibIterIncl_succ_right hmn, ContinuousMap.comp_apply, ih hmn,
        ganeaFibCofiberIncl_basepoint]

/-- Transitivity of iterated cofiber inclusions: `j_k^n ∘ j_m^k = j_m^n`. -/
theorem ganeaFibIterIncl_trans {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) :
    (ganeaFibIterIncl X x₀ k n hkn).comp (ganeaFibIterIncl X x₀ m k hmk) =
      ganeaFibIterIncl X x₀ m n (hmk.trans hkn) := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn
    rw [ganeaFibIterIncl_refl, ContinuousMap.id_comp]
  | succ n ih =>
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · rw [ganeaFibIterIncl_refl, ContinuousMap.id_comp]
    · have hk : k ≤ n := Nat.lt_succ_iff.mp hlt
      rw [ganeaFibIterIncl_succ_right hk, ganeaFibIterIncl_succ_right (hmk.trans hk),
        ContinuousMap.comp_assoc, ih hk]

/-- Pointwise projection compatibility `p_n (j_m^n e) = p_m e`. -/
@[simp, grind =] theorem ganeaFibProj_iterIncl {m n : ℕ} (h : m ≤ n)
    (e : ganeaFibTotal X x₀ m) :
    ganeaFibProj X x₀ n (ganeaFibIterIncl X x₀ m n h e) = ganeaFibProj X x₀ m e := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
    rw [ganeaFibIterIncl_refl, ContinuousMap.id_apply]
  | succ n ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [ganeaFibIterIncl_refl, ContinuousMap.id_apply]
    · have hmn : m ≤ n := Nat.lt_succ_iff.mp hlt
      rw [ganeaFibIterIncl_succ_right hmn, ContinuousMap.comp_apply, ganeaFibProj_cofiberIncl,
        ih hmn]

/-- Strict projection compatibility `p_n ∘ j_m^n = p_m`. -/
@[simp, grind =] theorem ganeaFibProj_comp_iterIncl {m n : ℕ} (h : m ≤ n) :
    (ganeaFibProj X x₀ n).comp (ganeaFibIterIncl X x₀ m n h) = ganeaFibProj X x₀ m :=
  ContinuousMap.ext (ganeaFibProj_iterIncl h)

variable (X x₀)

/-- Predicate stating that `s : BasedMap X (E_n X) x₀ bp_n` is a pointed homotopy section of the
`n`-th Ganea fibration projection `p_n : E_n X → X`. -/
def IsGaneaSection (n : ℕ)
    (s : BasedMap X (ganeaFibTotal X x₀ n) x₀ (ganeaFibBasepoint X x₀ n)) : Prop :=
  ((ganeaFibProj X x₀ n).comp s.1).HomotopicRel (ContinuousMap.id X) {x₀}

/-- Unfolding characterization of `IsGaneaSection`. -/
@[simp, grind =] theorem isGaneaSection_iff (n : ℕ)
    (s : BasedMap X (ganeaFibTotal X x₀ n) x₀ (ganeaFibBasepoint X x₀ n)) :
    IsGaneaSection X x₀ n s ↔
      ((ganeaFibProj X x₀ n).comp s.1).HomotopicRel (ContinuousMap.id X) {x₀} :=
  Iff.rfl

variable {X x₀} in
/-- Every strict based section `p_n ∘ s = id_X` is a pointed homotopy section. -/
theorem IsGaneaSection.of_comp_eq {n : ℕ}
    (s : BasedMap X (ganeaFibTotal X x₀ n) x₀ (ganeaFibBasepoint X x₀ n))
    (hs : (ganeaFibProj X x₀ n).comp s.1 = ContinuousMap.id X) :
    IsGaneaSection X x₀ n s := by
  rw [isGaneaSection_iff, hs]
  exact ContinuousMap.HomotopicRel.refl _

variable {X x₀} in
/-- Pushing a pointed homotopy section forward along `j_m^n : E_m X → E_n X` preserves the
section property. -/
theorem IsGaneaSection.mono {m n : ℕ} (hmn : m ≤ n)
    {s : BasedMap X (ganeaFibTotal X x₀ m) x₀ (ganeaFibBasepoint X x₀ m)}
    (hs : IsGaneaSection X x₀ m s) :
    IsGaneaSection X x₀ n
      (BasedMap.map (ganeaFibIterIncl X x₀ m n hmn) (ganeaFibIterIncl_basepoint hmn) s) := by
  rw [isGaneaSection_iff] at hs ⊢
  have hcomp :
      (ganeaFibProj X x₀ n).comp
          (BasedMap.map (ganeaFibIterIncl X x₀ m n hmn) (ganeaFibIterIncl_basepoint hmn) s).1 =
        (ganeaFibProj X x₀ m).comp s.1 := by
    ext x
    simp [BasedMap.map_apply]
  rwa [hcomp]

/-- Existence of a pointed homotopy section of the `n`-th Ganea fibration for `(X, x₀)`. -/
def HasGaneaSection (n : ℕ) : Prop :=
  ∃ s : BasedMap X (ganeaFibTotal X x₀ n) x₀ (ganeaFibBasepoint X x₀ n),
    IsGaneaSection X x₀ n s

/-- Unfolding characterization of `HasGaneaSection`. -/
theorem hasGaneaSection_iff (n : ℕ) :
    HasGaneaSection X x₀ n ↔
      ∃ s : BasedMap X (ganeaFibTotal X x₀ n) x₀ (ganeaFibBasepoint X x₀ n),
        IsGaneaSection X x₀ n s :=
  Iff.rfl

variable {X x₀} in
/-- Monotonicity of `HasGaneaSection` along `m ≤ n`. -/
theorem HasGaneaSection.mono {m n : ℕ} (hmn : m ≤ n)
    (h : HasGaneaSection X x₀ m) : HasGaneaSection X x₀ n :=
  let ⟨_, hs⟩ := h
  ⟨_, hs.mono hmn⟩

/-- Ganea Lusternik--Schnirelmann category `lsCatENat X x₀ ∈ ℕ∞`: the least stage `n : ℕ` admitting
a pointed homotopy section of `ganeaFibProj X x₀ n`, or `⊤` if no finite stage does. -/
def lsCatENat : ℕ∞ :=
  ⨅ (n : ℕ) (_ : HasGaneaSection X x₀ n), (n : ℕ∞)

/-- Predicate stating that `(X, x₀)` has finite Ganea Lusternik--Schnirelmann category. -/
def HasFiniteLSCat : Prop :=
  ∃ n : ℕ, HasGaneaSection X x₀ n

/-- Natural-number-valued Ganea Lusternik--Schnirelmann category `(lsCatENat X x₀).toNat`
(totalized to `0` when `lsCatENat X x₀ = ⊤`; use `HasFiniteLSCat` guards to recover `lsCatENat`).
-/
def lsCat : ℕ :=
  (lsCatENat X x₀).toNat

variable {X x₀}

/-- Definitional formula for `lsCatENat X x₀`. -/
theorem lsCatENat_def :
    lsCatENat X x₀ = ⨅ (n : ℕ) (_ : HasGaneaSection X x₀ n), (n : ℕ∞) :=
  rfl

/-- Any pointed homotopy section at stage `n` bounds `lsCatENat X x₀` above by `n`. -/
theorem HasGaneaSection.lsCatENat_le {n : ℕ} (h : HasGaneaSection X x₀ n) :
    lsCatENat X x₀ ≤ n :=
  iInf₂_le n h

/-- Every finite value `lsCatENat X x₀ = n` is realized by a pointed homotopy section at stage `n`.
-/
theorem hasGaneaSection_of_lsCatENat_eq {n : ℕ} (h : lsCatENat X x₀ = n) :
    HasGaneaSection X x₀ n := by
  rw [lsCatENat_def, iInf_subtype'] at h
  cases isEmpty_or_nonempty {k : ℕ // HasGaneaSection X x₀ k} with
  | inl _ => simp at h
  | inr _ =>
    obtain ⟨⟨k, hk⟩, hk'⟩ :=
      ENat.exists_eq_iInf fun k : {k : ℕ // HasGaneaSection X x₀ k} ↦ (k.1 : ℕ∞)
    rwa [← Nat.cast_inj.mp (hk'.trans h)]

/-- Inequality characterization: `lsCatENat X x₀ ≤ n ↔ HasGaneaSection X x₀ n`. -/
theorem lsCatENat_le_coe_iff {n : ℕ} :
    lsCatENat X x₀ ≤ n ↔ HasGaneaSection X x₀ n := by
  refine ⟨fun h ↦ ?_, HasGaneaSection.lsCatENat_le⟩
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (h.trans_lt (ENat.natCast_lt_top n)).ne
  exact (hasGaneaSection_of_lsCatENat_eq hm.symm).mono (by exact_mod_cast hm ▸ h)

/-- Exact characterization of `lsCatENat X x₀ = n` as least stage admitting a section. -/
theorem lsCatENat_eq_coe_iff {n : ℕ} :
    lsCatENat X x₀ = n ↔ HasGaneaSection X x₀ n ∧ ∀ m < n, ¬ HasGaneaSection X x₀ m := by
  refine ⟨fun h ↦ ⟨hasGaneaSection_of_lsCatENat_eq h, fun m hm hs ↦ ?_⟩, fun ⟨hn, hlt⟩ ↦ ?_⟩
  · have hle := hs.lsCatENat_le
    rw [h] at hle
    exact absurd (Nat.cast_le.mp hle) (not_le.mpr hm)
  · refine le_antisymm hn.lsCatENat_le (le_iInf₂ fun m hm ↦ ?_)
    exact Nat.cast_le.mpr (not_lt.mp fun hltm ↦ hlt m hltm hm)

/-- Characterization of `lsCatENat X x₀ = ⊤` as absence of a section at every finite stage. -/
theorem lsCatENat_eq_top_iff :
    lsCatENat X x₀ = ⊤ ↔ ∀ n : ℕ, ¬ HasGaneaSection X x₀ n := by
  refine ⟨fun h n hn ↦ ?_, fun h ↦ ?_⟩
  · have hle := hn.lsCatENat_le
    rw [h] at hle
    exact absurd (top_le_iff.mp hle) (ENat.natCast_ne_top n)
  · rw [lsCatENat_def]
    simp [h]

/-- Unfolding characterization of `HasFiniteLSCat X x₀`. -/
theorem hasFiniteLSCat_iff :
    HasFiniteLSCat X x₀ ↔ ∃ n : ℕ, HasGaneaSection X x₀ n :=
  Iff.rfl

/-- `HasFiniteLSCat X x₀` holds iff `lsCatENat X x₀ ≠ ⊤`. -/
theorem hasFiniteLSCat_iff_lsCatENat_ne_top :
    HasFiniteLSCat X x₀ ↔ lsCatENat X x₀ ≠ ⊤ := by
  rw [ne_eq, lsCatENat_eq_top_iff, not_forall, hasFiniteLSCat_iff]
  simp only [not_not]

/-- `HasFiniteLSCat X x₀` holds iff `lsCatENat X x₀ < ⊤`. -/
theorem hasFiniteLSCat_iff_lsCatENat_lt_top :
    HasFiniteLSCat X x₀ ↔ lsCatENat X x₀ < ⊤ :=
  hasFiniteLSCat_iff_lsCatENat_ne_top.trans lt_top_iff_ne_top.symm

/-- Definitional formula for `lsCat X x₀`. -/
theorem lsCat_def : lsCat X x₀ = (lsCatENat X x₀).toNat :=
  rfl

/-- Under `HasFiniteLSCat X x₀`, `(lsCat X x₀ : ℕ∞) = lsCatENat X x₀`. -/
theorem coe_lsCat_eq_of_hasFiniteLSCat (hfin : HasFiniteLSCat X x₀) :
    (lsCat X x₀ : ℕ∞) = lsCatENat X x₀ :=
  ENat.natCast_toNat (hasFiniteLSCat_iff_lsCatENat_ne_top.mp hfin)

/-- Under `HasFiniteLSCat X x₀`, `lsCat X x₀ ≤ n ↔ HasGaneaSection X x₀ n`. -/
theorem lsCat_le_iff (hfin : HasFiniteLSCat X x₀) {n : ℕ} :
    lsCat X x₀ ≤ n ↔ HasGaneaSection X x₀ n := by
  rw [← Nat.cast_le (α := ℕ∞), coe_lsCat_eq_of_hasFiniteLSCat hfin, lsCatENat_le_coe_iff]

/-- Under `HasFiniteLSCat X x₀`, stage `lsCat X x₀` admits a pointed homotopy section. -/
theorem hasGaneaSection_lsCat (hfin : HasFiniteLSCat X x₀) :
    HasGaneaSection X x₀ (lsCat X x₀) :=
  (lsCat_le_iff hfin).mp le_rfl

/-- Any stage `n` admitting a pointed homotopy section bounds `lsCat X x₀ ≤ n`. -/
theorem lsCat_le_of_hasGaneaSection {n : ℕ} (h : HasGaneaSection X x₀ n) :
    lsCat X x₀ ≤ n :=
  (lsCat_le_iff ⟨n, h⟩).mpr h

/-- Under `HasFiniteLSCat X x₀`, `lsCat X x₀ = n` iff `n` is the least stage admitting a section.
-/
theorem lsCat_eq_iff (hfin : HasFiniteLSCat X x₀) {n : ℕ} :
    lsCat X x₀ = n ↔ HasGaneaSection X x₀ n ∧ ∀ m < n, ¬ HasGaneaSection X x₀ m := by
  rw [← Nat.cast_inj (R := ℕ∞), coe_lsCat_eq_of_hasFiniteLSCat hfin, lsCatENat_eq_coe_iff]

end IteratedInclusionAndLSCat

/-! ### 3. Loop-fiber bridge, functoriality, homotopy invariance, and connectivity -/

section BridgesAndInvariance

/-- Explicit pointed homotopy equivalence `F_0 X ≃_* Ω X x₀` between the stage-`0` Ganea fiber
and the based loop space. -/
def ganeaFiberZeroEquivLoop (X : Type u) [TopologicalSpace X] (x₀ : X) :
    PointedHomotopyEquiv (ganeaFiber X x₀ 0) (ganeaFiberBasepoint X x₀ 0)
      (Ω X x₀) (Path.refl x₀) :=
  (MappingPathFiber.iteratedFiberEquiv (ContinuousMap.id X) rfl).symm

/-- The homotopy inverse of `ganeaFiberZeroEquivLoop` lifts `MappingPathFiber.loopIncl`
strictly over `ganeaFibIncl X x₀ 0`. -/
theorem ganeaFibIncl_comp_ganeaFiberZeroEquivLoop_invFun (X : Type u) [TopologicalSpace X]
    (x₀ : X) :
    (ganeaFibIncl X x₀ 0).comp (ganeaFiberZeroEquivLoop X x₀).invFun =
      MappingPathFiber.loopIncl (ContinuousMap.id X) rfl := by
  ext ℓ : 1
  let Φ : PointedHomotopyEquiv (Ω X x₀) (Path.refl x₀)
      (MappingPathFiber (MappingPathFiber.proj (ContinuousMap.id X) x₀) x₀)
      (MappingPathFiber.basepoint (MappingPathFiber.proj (ContinuousMap.id X) x₀)
        (MappingPathFiber.proj_basepoint (ContinuousMap.id X) rfl)) :=
    MappingPathFiber.iteratedFiberEquiv (ContinuousMap.id X) rfl
  have hinv : (ganeaFiberZeroEquivLoop X x₀).invFun = Φ.toFun := by
    have hs : Φ.symm.invFun = Φ.symm.symm.toFun := (PointedHomotopyEquiv.symm_def Φ.symm).symm
    rw [PointedHomotopyEquiv.symm_symm] at hs
    exact hs
  change (MappingPathFiber.proj (ganeaFibProj X x₀ 0) x₀)
      ((ganeaFiberZeroEquivLoop X x₀).invFun ℓ) =
    MappingPathFiber.loopIncl (ContinuousMap.id X) rfl ℓ
  rw [hinv, MappingPathFiber.proj_apply]
  change ((MappingPathFiber.iteratedFiberEquiv (ContinuousMap.id X) rfl ℓ).val).1 =
    MappingPathFiber.loopIncl (ContinuousMap.id X) rfl ℓ
  exact congrArg Prod.fst (MappingPathFiber.iteratedFiberEquiv_apply_val
    (ContinuousMap.id X) rfl ℓ)

section Functoriality

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x₀ : X} {y₀ : Y} {z₀ : Z}

/-- Inductive based map on Ganea stage `n` induced by `f : C(X, Y)` (`hf : f x₀ = y₀`), bundled
with strict projection compatibility `p_n^Y ∘ φ = f ∘ p_n^X`. -/
def ganeaFibMapStage (f : C(X, Y)) (hf : f x₀ = y₀) :
    ∀ n : ℕ,
      {φ : BasedMap (ganeaFibTotal X x₀ n) (ganeaFibTotal Y y₀ n)
        (ganeaFibBasepoint X x₀ n) (ganeaFibBasepoint Y y₀ n) //
        (ganeaFibProj Y y₀ n).comp φ.1 = f.comp (ganeaFibProj X x₀ n)}
  | 0 =>
    ⟨⟨MappingPathFiber.map f f rfl hf,
        MappingPathFiber.map_basepoint f f rfl hf hf rfl rfl⟩,
      MappingPathFiber.proj_comp_map f f rfl hf⟩
  | n + 1 =>
    let prev := ganeaFibMapStage f hf n
    let fibMap : C(ganeaFiber X x₀ n, ganeaFiber Y y₀ n) :=
      MappingPathFiber.map prev.1.1 f prev.2.symm hf
    have hfibBase : fibMap (ganeaFiberBasepoint X x₀ n) = ganeaFiberBasepoint Y y₀ n :=
      MappingPathFiber.map_basepoint prev.1.1 f prev.2.symm prev.1.2 hf
        (ganeaFibProj_basepoint X x₀ n) (ganeaFibProj_basepoint Y y₀ n)
    let Hcyl : C(I × ganeaFiber X x₀ n, ganeaFibTotal Y y₀ (n + 1)) :=
      (ganeaFibCyl Y y₀ n).comp (ContinuousMap.fst.prodMk (fibMap.comp ContinuousMap.snd))
    let gbase : C(ganeaFibTotal X x₀ n, ganeaFibTotal Y y₀ (n + 1)) :=
      (ganeaFibCofiberIncl Y y₀ n).comp prev.1.1
    let φMap : C(ganeaFibTotal X x₀ (n + 1), ganeaFibTotal Y y₀ (n + 1)) :=
      ReducedMappingCone.lift (hf := ganeaFibIncl_basepoint X x₀ n) Hcyl gbase
        (fun q ↦ by
          change ganeaFibCyl Y y₀ n (0, fibMap q) =
            ganeaFibCofiberIncl Y y₀ n (prev.1.1 (ganeaFibBasepoint X x₀ n))
          rw [ganeaFibCyl_zero, prev.1.2, ganeaFibCofiberIncl_basepoint])
        (fun q ↦ by
          change ganeaFibCyl Y y₀ n (1, fibMap q) =
            ganeaFibCofiberIncl Y y₀ n (prev.1.1 (ganeaFibIncl X x₀ n q))
          rw [ganeaFibCyl_one]
          have hinc : ganeaFibIncl Y y₀ n (fibMap q) = prev.1.1 (ganeaFibIncl X x₀ n q) :=
            ContinuousMap.congr_fun
              (MappingPathFiber.proj_comp_map prev.1.1 f prev.2.symm hf) q
          exact congrArg (ganeaFibCofiberIncl Y y₀ n) hinc)
        (fun t ↦ by
          change ganeaFibCyl Y y₀ n (t, fibMap (ganeaFiberBasepoint X x₀ n)) =
            ganeaFibCofiberIncl Y y₀ n (prev.1.1 (ganeaFibBasepoint X x₀ n))
          rw [hfibBase, ganeaFibCyl_basepoint, prev.1.2, ganeaFibCofiberIncl_basepoint])
    have hbase : φMap (ganeaFibBasepoint X x₀ (n + 1)) = ganeaFibBasepoint Y y₀ (n + 1) :=
      (ReducedMappingCone.lift_basepoint Hcyl gbase _ _ _).trans <| by
        change ganeaFibCofiberIncl Y y₀ n (prev.1.1 (ganeaFibBasepoint X x₀ n)) = _
        rw [prev.1.2, ganeaFibCofiberIncl_basepoint]
    have hproj : (ganeaFibProj Y y₀ (n + 1)).comp φMap = f.comp (ganeaFibProj X x₀ (n + 1)) := by
      apply ganeaFibTotal_succ_hom_ext
      · intro t q
        change ganeaFibProj Y y₀ (n + 1) (φMap (ganeaFibCyl X x₀ n (t, q))) =
          f (ganeaFibProj X x₀ (n + 1) (ganeaFibCyl X x₀ n (t, q)))
        have hcyl : φMap (ganeaFibCyl X x₀ n (t, q)) = ganeaFibCyl Y y₀ n (t, fibMap q) :=
          ReducedMappingCone.lift_mkCyl Hcyl gbase _ _ _ (t, q)
        rw [hcyl, ganeaFibProj_mkCyl, ganeaFibProj_mkCyl,
          congrArg (fun p : ganeaFibTotal Y y₀ n × C(I, Y) ↦ p.2 (σ t))
            (MappingPathFiber.map_val prev.1.1 f prev.2.symm hf q),
          ContinuousMap.comp_apply]
      · intro e
        change ganeaFibProj Y y₀ (n + 1) (φMap (ganeaFibCofiberIncl X x₀ n e)) =
          f (ganeaFibProj X x₀ (n + 1) (ganeaFibCofiberIncl X x₀ n e))
        have hmk : φMap (ganeaFibCofiberIncl X x₀ n e) =
            ganeaFibCofiberIncl Y y₀ n (prev.1.1 e) :=
          ReducedMappingCone.lift_mkBase Hcyl gbase _ _ _ e
        rw [hmk, ganeaFibProj_cofiberIncl, ganeaFibProj_cofiberIncl]
        exact ContinuousMap.congr_fun prev.2 e
    ⟨⟨φMap, hbase⟩, hproj⟩

/-- Continuous map `E_n X → E_n Y` induced on stage `n` by a based map `f : C(X, Y)`
(`hf : f x₀ = y₀`). -/
def ganeaFibMap (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ) :
    C(ganeaFibTotal X x₀ n, ganeaFibTotal Y y₀ n) :=
  (ganeaFibMapStage f hf n).1.1

/-- `ganeaFibMap f hf n` preserves canonical basepoints. -/
@[simp, grind =] theorem ganeaFibMap_basepoint (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ) :
    ganeaFibMap f hf n (ganeaFibBasepoint X x₀ n) = ganeaFibBasepoint Y y₀ n :=
  (ganeaFibMapStage f hf n).1.2

/-- Strict naturality of the Ganea projection: `p_n^Y ∘ ganeaFibMap f hf n = f ∘ p_n^X`. -/
@[simp, grind =] theorem ganeaFibProj_comp_map (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ) :
    (ganeaFibProj Y y₀ n).comp (ganeaFibMap f hf n) = f.comp (ganeaFibProj X x₀ n) :=
  (ganeaFibMapStage f hf n).2

/-- At stage `0`, `ganeaFibMap f hf 0` equals `MappingPathFiber.map f f rfl hf`. -/
theorem ganeaFibMap_zero (f : C(X, Y)) (hf : f x₀ = y₀) :
    ganeaFibMap f hf 0 = MappingPathFiber.map f f rfl hf :=
  rfl

/-- Evaluation of `ganeaFibMap f hf (n + 1)` on mapping-cone cylinder points `ganeaFibCyl`. -/
@[simp, grind =] theorem ganeaFibMap_succ_mkCyl (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ)
    (t : I) (q : ganeaFiber X x₀ n) :
    ganeaFibMap f hf (n + 1) (ganeaFibCyl X x₀ n (t, q)) =
      ganeaFibCyl Y y₀ n
        (t, MappingPathFiber.map (ganeaFibMap f hf n) f
          (ganeaFibProj_comp_map f hf n).symm hf q) := by
  dsimp only [ganeaFibMap, ganeaFibMapStage, ganeaFibCyl]
  exact ReducedMappingCone.lift_mkCyl _ _ _ _ _ (t, q)

/-- Evaluation of `ganeaFibMap f hf (n + 1)` on cofiber-inclusion points `j_{n+1} e`. -/
@[simp, grind =] theorem ganeaFibMap_succ_cofiberIncl (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ)
    (e : ganeaFibTotal X x₀ n) :
    ganeaFibMap f hf (n + 1) (ganeaFibCofiberIncl X x₀ n e) =
      ganeaFibCofiberIncl Y y₀ n (ganeaFibMap f hf n e) := by
  dsimp only [ganeaFibMap, ganeaFibMapStage]
  exact ReducedMappingCone.lift_mkBase _ _ _ _ _ e

/-- Functoriality on identity: `ganeaFibMap (ContinuousMap.id X) rfl n = ContinuousMap.id _`. -/
@[simp, grind =] theorem ganeaFibMap_id (n : ℕ) :
    ganeaFibMap (y₀ := x₀) (ContinuousMap.id X) rfl n =
      ContinuousMap.id (ganeaFibTotal X x₀ n) := by
  induction n with
  | zero => exact MappingPathFiber.map_id
  | succ n ih =>
    apply ganeaFibTotal_succ_hom_ext
    · intro t q
      have hf : ContinuousMap.id X x₀ = x₀ := rfl
      rw [ganeaFibMap_succ_mkCyl (y₀ := x₀) (ContinuousMap.id X) hf n, ContinuousMap.id_apply]
      refine congrArg (fun x ↦ ganeaFibCyl X x₀ n (t, x)) ?_
      apply Subtype.ext
      rw [MappingPathFiber.map_val, ih, ContinuousMap.id_apply, ContinuousMap.id_comp]
    · intro e
      have hf : ContinuousMap.id X x₀ = x₀ := rfl
      rw [ganeaFibMap_succ_cofiberIncl (y₀ := x₀) (ContinuousMap.id X) hf n, ih,
        ContinuousMap.id_apply, ContinuousMap.id_apply]

/-- Functoriality on composition: `ganeaFibMap g hg n ∘ ganeaFibMap f hf n = ganeaFibMap (g ∘ f)`.
-/
theorem ganeaFibMap_comp (g : C(Y, Z)) (hg : g y₀ = z₀) (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ) :
    (ganeaFibMap g hg n).comp (ganeaFibMap f hf n) =
      ganeaFibMap (Y := Z) (y₀ := z₀) (g.comp f)
        ((ContinuousMap.comp_apply g f x₀).trans ((congrArg g hf).trans hg)) n := by
  induction n with
  | zero => exact MappingPathFiber.map_comp f f rfl hf g g rfl hg
  | succ n ih =>
    let hgf : (g.comp f) x₀ = z₀ :=
      (ContinuousMap.comp_apply g f x₀).trans ((congrArg g hf).trans hg)
    change (ganeaFibMap g hg (n + 1)).comp (ganeaFibMap f hf (n + 1)) =
      ganeaFibMap (g.comp f) hgf (n + 1)
    apply ganeaFibTotal_succ_hom_ext
    · intro t q
      rw [ContinuousMap.comp_apply (ganeaFibMap g hg (n + 1)), ganeaFibMap_succ_mkCyl,
        ganeaFibMap_succ_mkCyl, ganeaFibMap_succ_mkCyl]
      refine congrArg (fun x ↦ ganeaFibCyl Z z₀ n (t, x)) ?_
      have hcomp := ContinuousMap.congr_fun
        (MappingPathFiber.map_comp (ganeaFibMap f hf n) f (ganeaFibProj_comp_map f hf n).symm hf
          (ganeaFibMap g hg n) g (ganeaFibProj_comp_map g hg n).symm hg) q
      rw [ContinuousMap.comp_apply] at hcomp
      refine hcomp.trans ?_
      apply Subtype.ext
      rw [MappingPathFiber.map_val, MappingPathFiber.map_val, ih]
    · intro e
      rw [ContinuousMap.comp_apply (ganeaFibMap g hg (n + 1)), ganeaFibMap_succ_cofiberIncl,
        ganeaFibMap_succ_cofiberIncl, ganeaFibMap_succ_cofiberIncl,
        ← ContinuousMap.comp_apply (ganeaFibMap g hg n), ih]

private theorem ganeaFibMapHomotopyStage_zero_spec {f₀ f₁ : C(X, Y)}
    (H : ContinuousMap.HomotopyRel f₀ f₁ {x₀}) (hf₀ : f₀ x₀ = y₀) (hf₁ : f₁ x₀ = y₀)
    (hs₀ : ∀ (t : I) (x : X),
      H.toHomotopy (t, ContinuousMap.id X x) = ContinuousMap.id Y (H.toHomotopy (t, x)))
    (hk₀ : ∀ t : I, H.toHomotopy (t, x₀) = y₀) :
    let F := MappingPathFiber.mapHomotopy (f := ContinuousMap.id X) (f' := ContinuousMap.id Y)
      (k := x₀) (k' := y₀) H.toHomotopy H.toHomotopy hs₀ hk₀
    (∀ p : ganeaFibTotal X x₀ 0, F (0, p) = ganeaFibMap f₀ hf₀ 0 p) ∧
    (∀ p : ganeaFibTotal X x₀ 0, F (1, p) = ganeaFibMap f₁ hf₁ 0 p) ∧
    (∀ s (p : ganeaFibTotal X x₀ 0), p ∈ ({ganeaFibBasepoint X x₀ 0} : Set _) →
      F (s, p) = ganeaFibMap f₀ hf₀ 0 p) := by
  intro F
  refine ⟨fun p ↦ ?_, fun p ↦ ?_, fun s p hp ↦ ?_⟩
  · let q : MappingPathFiber (ContinuousMap.id X) x₀ := p
    refine Subtype.ext ?_
    refine (MappingPathFiber.mapHomotopy_val H.toHomotopy H.toHomotopy hs₀ hk₀ 0 q).trans ?_
    refine Eq.trans ?_ (MappingPathFiber.map_val (f := ContinuousMap.id X)
      (f' := ContinuousMap.id Y) (k := x₀) (k' := y₀) f₀ f₀ rfl hf₀ q).symm
    exact Prod.ext (H.apply_zero q.val.1) (ContinuousMap.ext fun t ↦ H.apply_zero (q.val.2 t))
  · let q : MappingPathFiber (ContinuousMap.id X) x₀ := p
    refine Subtype.ext ?_
    refine (MappingPathFiber.mapHomotopy_val H.toHomotopy H.toHomotopy hs₀ hk₀ 1 q).trans ?_
    refine Eq.trans ?_ (MappingPathFiber.map_val (f := ContinuousMap.id X)
      (f' := ContinuousMap.id Y) (k := x₀) (k' := y₀) f₁ f₁ rfl hf₁ q).symm
    exact Prod.ext (H.apply_one q.val.1) (ContinuousMap.ext fun t ↦ H.apply_one (q.val.2 t))
  · rw [mem_singleton_iff.mp hp]
    let q : MappingPathFiber (ContinuousMap.id X) x₀ := ganeaFibBasepoint X x₀ 0
    refine Subtype.ext ?_
    refine (MappingPathFiber.mapHomotopy_val H.toHomotopy H.toHomotopy hs₀ hk₀ s q).trans ?_
    have hq1 : q.val.1 = x₀ := congrArg Prod.fst (ganeaFibBasepoint_zero_val X x₀)
    have hq2 : q.val.2 = ContinuousMap.const I x₀ :=
      congrArg Prod.snd (ganeaFibBasepoint_zero_val X x₀)
    have hr1 : (ganeaFibMap f₀ hf₀ 0 (ganeaFibBasepoint X x₀ 0)).val.1 = y₀ := by
      rw [ganeaFibMap_basepoint]; exact congrArg Prod.fst (ganeaFibBasepoint_zero_val Y y₀)
    have hr2 : (ganeaFibMap f₀ hf₀ 0 (ganeaFibBasepoint X x₀ 0)).val.2 =
        ContinuousMap.const I y₀ := by
      rw [ganeaFibMap_basepoint]; exact congrArg Prod.snd (ganeaFibBasepoint_zero_val Y y₀)
    refine Prod.ext (by rw [hq1, hr1]; exact hk₀ s) (ContinuousMap.ext fun t ↦ ?_)
    change H.toHomotopy (s, q.val.2 t) = _
    rw [hq2, hr2, ContinuousMap.const_apply, ContinuousMap.const_apply]; exact hk₀ s

private theorem ganeaFibMapHomotopyStage_fib_spec {f₀ f₁ : C(X, Y)}
    (H : ContinuousMap.HomotopyRel f₀ f₁ {x₀}) (hf₀ : f₀ x₀ = y₀) (hf₁ : f₁ x₀ = y₀) (n : ℕ)
    (K : ContinuousMap.HomotopyRel (ganeaFibMap f₀ hf₀ n) (ganeaFibMap f₁ hf₁ n)
      {ganeaFibBasepoint X x₀ n})
    (hsₙ : ∀ (s : I) (e : ganeaFibTotal X x₀ n),
      H.toHomotopy (s, ganeaFibProj X x₀ n e) = ganeaFibProj Y y₀ n (K.toHomotopy (s, e)))
    (hkₙ : ∀ s : I, H.toHomotopy (s, x₀) = y₀) :
    let Ffib := MappingPathFiber.mapHomotopy (f := ganeaFibProj X x₀ n)
      (f' := ganeaFibProj Y y₀ n) (k := x₀) (k' := y₀) K.toHomotopy H.toHomotopy hsₙ hkₙ
    (∀ q : ganeaFiber X x₀ n, Ffib (0, q) = MappingPathFiber.map (ganeaFibMap f₀ hf₀ n) f₀
      (ganeaFibProj_comp_map f₀ hf₀ n).symm hf₀ q) ∧
    (∀ q : ganeaFiber X x₀ n, Ffib (1, q) = MappingPathFiber.map (ganeaFibMap f₁ hf₁ n) f₁
      (ganeaFibProj_comp_map f₁ hf₁ n).symm hf₁ q) ∧
    (∀ s : I, Ffib (s, ganeaFiberBasepoint X x₀ n) = ganeaFiberBasepoint Y y₀ n) := by
  intro Ffib
  refine ⟨fun q ↦ Subtype.ext ?_, fun q ↦ Subtype.ext ?_, fun s ↦ Subtype.ext ?_⟩
  · rw [MappingPathFiber.mapHomotopy_val, MappingPathFiber.map_val]
    exact Prod.ext (K.apply_zero q.val.1) (ContinuousMap.ext fun t ↦ H.apply_zero (q.val.2 t))
  · rw [MappingPathFiber.mapHomotopy_val, MappingPathFiber.map_val]
    exact Prod.ext (K.apply_one q.val.1) (ContinuousMap.ext fun t ↦ H.apply_one (q.val.2 t))
  · have hbpX1 : (ganeaFiberBasepoint X x₀ n).val.1 = ganeaFibBasepoint X x₀ n :=
      congrArg Prod.fst (MappingPathFiber.basepoint_val _ _)
    have hbpX2 : (ganeaFiberBasepoint X x₀ n).val.2 = ContinuousMap.const I x₀ :=
      congrArg Prod.snd (MappingPathFiber.basepoint_val _ _)
    have hbpY1 : (ganeaFiberBasepoint Y y₀ n).val.1 = ganeaFibBasepoint Y y₀ n :=
      congrArg Prod.fst (MappingPathFiber.basepoint_val _ _)
    have hbpY2 : (ganeaFiberBasepoint Y y₀ n).val.2 = ContinuousMap.const I y₀ :=
      congrArg Prod.snd (MappingPathFiber.basepoint_val _ _)
    refine (MappingPathFiber.mapHomotopy_val K.toHomotopy H.toHomotopy hsₙ hkₙ s _).trans ?_
    refine Prod.ext ?_ (ContinuousMap.ext fun t ↦ ?_)
    · rw [hbpX1, hbpY1]
      exact (K.eq_fst s (mem_singleton _)).trans (ganeaFibMap_basepoint f₀ hf₀ n)
    · change H.toHomotopy (s, (ganeaFiberBasepoint X x₀ n).val.2 t) = _
      rw [hbpX2, hbpY2, ContinuousMap.const_apply, ContinuousMap.const_apply]; exact hkₙ s

private theorem ganeaFibMapHomotopyStage_succ_spec {f₀ f₁ : C(X, Y)}
    (H : ContinuousMap.HomotopyRel f₀ f₁ {x₀}) (hf₀ : f₀ x₀ = y₀) (hf₁ : f₁ x₀ = y₀) (n : ℕ)
    (K : ContinuousMap.HomotopyRel (ganeaFibMap f₀ hf₀ n) (ganeaFibMap f₁ hf₁ n)
      {ganeaFibBasepoint X x₀ n})
    (hKproj : ∀ s e, ganeaFibProj Y y₀ n (K (s, e)) = H (s, ganeaFibProj X x₀ n e))
    (hsₙ : ∀ (s : I) (e : ganeaFibTotal X x₀ n),
      H.toHomotopy (s, ganeaFibProj X x₀ n e) = ganeaFibProj Y y₀ n (K.toHomotopy (s, e)))
    (hkₙ : ∀ s : I, H.toHomotopy (s, x₀) = y₀)
    (Hcone : C(I × ganeaFibTotal X x₀ (n + 1), ganeaFibTotal Y y₀ (n + 1)))
    (hCyl : ∀ s t q, Hcone (s, ganeaFibCyl X x₀ n (t, q)) =
      ganeaFibCyl Y y₀ n (t, MappingPathFiber.mapHomotopy (f := ganeaFibProj X x₀ n)
        (f' := ganeaFibProj Y y₀ n) (k := x₀) (k' := y₀) K.toHomotopy H.toHomotopy hsₙ hkₙ (s, q)))
    (hBase : ∀ s e, Hcone (s, ganeaFibCofiberIncl X x₀ n e) =
      ganeaFibCofiberIncl Y y₀ n (K (s, e)))
    (hBp : ∀ s, Hcone (s, ganeaFibBasepoint X x₀ (n + 1)) =
      ganeaFibCofiberIncl Y y₀ n (K (s, ganeaFibBasepoint X x₀ n))) :
    (∀ c, Hcone (0, c) = ganeaFibMap f₀ hf₀ (n + 1) c) ∧
    (∀ c, Hcone (1, c) = ganeaFibMap f₁ hf₁ (n + 1) c) ∧
    (∀ s c, c ∈ ({ganeaFibBasepoint X x₀ (n + 1)} : Set _) →
      Hcone (s, c) = ganeaFibMap f₀ hf₀ (n + 1) c) ∧
    (∀ s c, ganeaFibProj Y y₀ (n + 1) (Hcone (s, c)) = H (s, ganeaFibProj X x₀ (n + 1) c)) := by
  have ⟨hF0, hF1, _⟩ := ganeaFibMapHomotopyStage_fib_spec H hf₀ hf₁ n K hsₙ hkₙ
  refine ⟨fun c ↦ ?_, fun c ↦ ?_, fun s c hc ↦ ?_, fun s c ↦ ?_⟩
  · induction c using ganeaFibTotal_succ_ind with
    | cyl t q => rw [hCyl, ganeaFibMap_succ_mkCyl, hF0 q]
    | base e =>
      rw [hBase, ganeaFibMap_succ_cofiberIncl]
      exact congrArg (ganeaFibCofiberIncl Y y₀ n) (K.apply_zero e)
  · induction c using ganeaFibTotal_succ_ind with
    | cyl t q => rw [hCyl, ganeaFibMap_succ_mkCyl, hF1 q]
    | base e =>
      rw [hBase, ganeaFibMap_succ_cofiberIncl]
      exact congrArg (ganeaFibCofiberIncl Y y₀ n) (K.apply_one e)
  · rw [mem_singleton_iff.mp hc, hBp, ganeaFibMap_basepoint, K.eq_fst s (mem_singleton _),
      ganeaFibMap_basepoint, ganeaFibCofiberIncl_basepoint]
  · induction c using ganeaFibTotal_succ_ind with
    | cyl t q =>
      rw [hCyl, ganeaFibProj_mkCyl, ganeaFibProj_mkCyl]
      exact congrArg (fun p : ganeaFibTotal Y y₀ n × C(I, Y) ↦ p.2 (σ t))
        (MappingPathFiber.mapHomotopy_val K.toHomotopy H.toHomotopy hsₙ hkₙ s q)
    | base e =>
      rw [hBase, ganeaFibProj_cofiberIncl, ganeaFibProj_cofiberIncl]
      exact hKproj s e

/-- Inductive pointed homotopy on Ganea stage `n` induced by `H : HomotopyRel f₀ f₁ {x₀}`,
bundled with strict projection compatibility `p_n^Y (K (s, e)) = H (s, p_n^X e)`. -/
@[no_expose] def ganeaFibMapHomotopyStage {f₀ f₁ : C(X, Y)}
    (H : ContinuousMap.HomotopyRel f₀ f₁ {x₀}) (hf₀ : f₀ x₀ = y₀) (hf₁ : f₁ x₀ = y₀) :
    ∀ n : ℕ,
      {K : ContinuousMap.HomotopyRel (ganeaFibMap f₀ hf₀ n) (ganeaFibMap f₁ hf₁ n)
        {ganeaFibBasepoint X x₀ n} //
        ∀ s e, ganeaFibProj Y y₀ n (K (s, e)) = H (s, ganeaFibProj X x₀ n e)}
  | 0 =>
    let hs₀ : ∀ (t : I) (x : X),
        H.toHomotopy (t, ContinuousMap.id X x) = ContinuousMap.id Y (H.toHomotopy (t, x)) :=
      fun _ _ ↦ rfl
    let hk₀ : ∀ t : I, H.toHomotopy (t, x₀) = y₀ :=
      fun s ↦ (H.eq_fst s (mem_singleton x₀)).trans hf₀
    let F := MappingPathFiber.mapHomotopy (f := ContinuousMap.id X) (f' := ContinuousMap.id Y)
      (k := x₀) (k' := y₀) H.toHomotopy H.toHomotopy hs₀ hk₀
    let hspec := ganeaFibMapHomotopyStage_zero_spec H hf₀ hf₁ hs₀ hk₀
    ⟨{ toContinuousMap := F.toContinuousMap
       map_zero_left := hspec.1
       map_one_left := hspec.2.1
       prop' := hspec.2.2 },
      fun s p ↦ MappingPathFiber.proj_mapHomotopy H.toHomotopy H.toHomotopy hs₀ hk₀ s p⟩
  | n + 1 =>
    let prev := ganeaFibMapHomotopyStage H hf₀ hf₁ n
    let K := prev.1
    let hsₙ : ∀ (s : I) (e : ganeaFibTotal X x₀ n),
        H.toHomotopy (s, ganeaFibProj X x₀ n e) = ganeaFibProj Y y₀ n (K.toHomotopy (s, e)) :=
      fun s e ↦ (prev.2 s e).symm
    let hkₙ : ∀ s : I, H.toHomotopy (s, x₀) = y₀ :=
      fun s ↦ (H.eq_fst s (mem_singleton x₀)).trans hf₀
    let Ffib := MappingPathFiber.mapHomotopy (f := ganeaFibProj X x₀ n)
      (f' := ganeaFibProj Y y₀ n) (k := x₀) (k' := y₀) K.toHomotopy H.toHomotopy hsₙ hkₙ
    have hFbp := (ganeaFibMapHomotopyStage_fib_spec H hf₀ hf₁ n K hsₙ hkₙ).2.2
    let Hcyl : C(I × (I × ganeaFiber X x₀ n), ganeaFibTotal Y y₀ (n + 1)) :=
      (ganeaFibCyl Y y₀ n).comp ((ContinuousMap.fst.comp ContinuousMap.snd).prodMk
        (Ffib.toContinuousMap.comp
          (ContinuousMap.fst.prodMk (ContinuousMap.snd.comp ContinuousMap.snd))))
    let Gbase : C(I × ganeaFibTotal X x₀ n, ganeaFibTotal Y y₀ (n + 1)) :=
      (ganeaFibCofiberIncl Y y₀ n).comp K.toContinuousMap
    let Hcone : C(I × ganeaFibTotal X x₀ (n + 1), ganeaFibTotal Y y₀ (n + 1)) :=
      ganeaFibLiftProd Hcyl Gbase
        (fun s q ↦ by
          change ganeaFibCyl Y y₀ n (0, Ffib (s, q)) =
            ganeaFibCofiberIncl Y y₀ n (K (s, ganeaFibBasepoint X x₀ n))
          rw [ganeaFibCyl_zero, K.eq_fst s (mem_singleton _),
            ganeaFibMap_basepoint, ganeaFibCofiberIncl_basepoint])
        (fun s q ↦ by
          change ganeaFibCyl Y y₀ n (1, Ffib (s, q)) =
            ganeaFibCofiberIncl Y y₀ n (K (s, ganeaFibIncl X x₀ n q))
          rw [ganeaFibCyl_one]
          exact congrArg (ganeaFibCofiberIncl Y y₀ n)
            (MappingPathFiber.proj_mapHomotopy K.toHomotopy H.toHomotopy _ _ s q))
        (fun s t ↦ by
          change ganeaFibCyl Y y₀ n (t, Ffib (s, ganeaFiberBasepoint X x₀ n)) =
            ganeaFibCofiberIncl Y y₀ n (K (s, ganeaFibBasepoint X x₀ n))
          rw [hFbp, ganeaFibCyl_basepoint, K.eq_fst s (mem_singleton _),
            ganeaFibMap_basepoint, ganeaFibCofiberIncl_basepoint])
    let hspec := ganeaFibMapHomotopyStage_succ_spec H hf₀ hf₁ n K prev.2 hsₙ hkₙ Hcone
      (fun s t q ↦ ganeaFibLiftProd_mkCyl _ _ _ _ _ s t q)
      (fun s e ↦ ganeaFibLiftProd_mkBase _ _ _ _ _ s e)
      (fun s ↦ ganeaFibLiftProd_basepoint _ _ _ _ _ s)
    ⟨{ toContinuousMap := Hcone
       map_zero_left := hspec.1
       map_one_left := hspec.2.1
       prop' := hspec.2.2.1 }, hspec.2.2.2⟩

/-- Pointed homotopy `ganeaFibMap f₀ hf₀ n ≃_* ganeaFibMap f₁ hf₁ n` induced by a pointed
homotopy `H : HomotopyRel f₀ f₁ {x₀}`. -/
def ganeaFibMapHomotopy {f₀ f₁ : C(X, Y)} (H : ContinuousMap.HomotopyRel f₀ f₁ {x₀})
    (hf₀ : f₀ x₀ = y₀) (hf₁ : f₁ x₀ = y₀) (n : ℕ) :
    ContinuousMap.HomotopyRel (ganeaFibMap f₀ hf₀ n) (ganeaFibMap f₁ hf₁ n)
      {ganeaFibBasepoint X x₀ n} :=
  (ganeaFibMapHomotopyStage H hf₀ hf₁ n).1

/-- Pointwise projection compatibility for `ganeaFibMapHomotopy`:
`p_n^Y (K (s, e)) = H (s, p_n^X e)`. -/
@[simp, grind =] theorem ganeaFibProj_mapHomotopy {f₀ f₁ : C(X, Y)}
    (H : ContinuousMap.HomotopyRel f₀ f₁ {x₀}) (hf₀ : f₀ x₀ = y₀) (hf₁ : f₁ x₀ = y₀)
    (n : ℕ) (s : I) (e : ganeaFibTotal X x₀ n) :
    ganeaFibProj Y y₀ n (ganeaFibMapHomotopy H hf₀ hf₁ n (s, e)) =
      H (s, ganeaFibProj X x₀ n e) :=
  (ganeaFibMapHomotopyStage H hf₀ hf₁ n).2 s e

/-- Pointed homotopy relation `ganeaFibMap f₀ hf₀ n ≃_* ganeaFibMap f₁ hf₁ n` from
`f₀.HomotopicRel f₁ {x₀}`. -/
theorem ganeaFibMap_homotopicRel {f₀ f₁ : C(X, Y)} (h : f₀.HomotopicRel f₁ {x₀})
    (hf₀ : f₀ x₀ = y₀) (hf₁ : f₁ x₀ = y₀) (n : ℕ) :
    (ganeaFibMap f₀ hf₀ n).HomotopicRel (ganeaFibMap f₁ hf₁ n) {ganeaFibBasepoint X x₀ n} :=
  let ⟨H⟩ := h
  ⟨ganeaFibMapHomotopy H hf₀ hf₁ n⟩

/-- Pointed homotopy equivalence between Ganea stages `E_n X ≃_* E_n Y` induced by
`e : PointedHomotopyEquiv X x₀ Y y₀`. -/
def PointedHomotopyEquiv.ganeaFibStageEquiv (e : PointedHomotopyEquiv X x₀ Y y₀) (n : ℕ) :
    PointedHomotopyEquiv (ganeaFibTotal X x₀ n) (ganeaFibBasepoint X x₀ n)
      (ganeaFibTotal Y y₀ n) (ganeaFibBasepoint Y y₀ n) where
  toFun := ganeaFibMap e.toFun e.map_basepoint_toFun n
  map_basepoint_toFun := ganeaFibMap_basepoint e.toFun e.map_basepoint_toFun n
  invFun := ganeaFibMap e.invFun e.map_basepoint_invFun n
  map_basepoint_invFun := ganeaFibMap_basepoint e.invFun e.map_basepoint_invFun n
  left_inv := by
    rw [ganeaFibMap_comp, ← ganeaFibMap_id (X := X) (x₀ := x₀) n]
    exact ganeaFibMap_homotopicRel e.left_inv (x₀ := x₀) (y₀ := x₀) _ rfl n
  right_inv := by
    rw [ganeaFibMap_comp, ← ganeaFibMap_id (X := Y) (x₀ := y₀) n]
    exact ganeaFibMap_homotopicRel e.right_inv (x₀ := y₀) (y₀ := y₀) _ rfl n

/-- Strict compatibility of `PointedHomotopyEquiv.ganeaFibStageEquiv` with the Ganea projections.
-/
@[simp, grind =] theorem PointedHomotopyEquiv.ganeaFibProj_comp_stageEquiv
    (e : PointedHomotopyEquiv X x₀ Y y₀) (n : ℕ) :
    (ganeaFibProj Y y₀ n).comp (e.ganeaFibStageEquiv n).toFun =
      e.toFun.comp (ganeaFibProj X x₀ n) :=
  ganeaFibProj_comp_map e.toFun e.map_basepoint_toFun n

private theorem hasGaneaSection_of_pointedHomotopyEquiv (e : PointedHomotopyEquiv X x₀ Y y₀)
    (n : ℕ) (h : HasGaneaSection X x₀ n) : HasGaneaSection Y y₀ n := by
  obtain ⟨s, hs⟩ := h
  rw [isGaneaSection_iff] at hs
  let s' : BasedMap Y (ganeaFibTotal Y y₀ n) y₀ (ganeaFibBasepoint Y y₀ n) :=
    ⟨(ganeaFibMap e.toFun e.map_basepoint_toFun n).comp (s.1.comp e.invFun), by
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, e.map_basepoint_invFun, s.2,
        ganeaFibMap_basepoint]⟩
  refine ⟨s', ?_⟩
  rw [isGaneaSection_iff]
  have hcomp : (ganeaFibProj Y y₀ n).comp s'.1 =
      e.toFun.comp (((ganeaFibProj X x₀ n).comp s.1).comp e.invFun) := by
    ext y
    change ganeaFibProj Y y₀ n (ganeaFibMap e.toFun e.map_basepoint_toFun n (s.1 (e.invFun y))) = _
    rw [← ContinuousMap.comp_apply (ganeaFibProj Y y₀ n),
      ganeaFibProj_comp_map e.toFun e.map_basepoint_toFun n]
    rfl
  rw [hcomp]
  have h1 : (e.toFun.comp (((ganeaFibProj X x₀ n).comp s.1).comp e.invFun)).HomotopicRel
      (e.toFun.comp e.invFun) {y₀} := by
    have hpre := ((hs.comp_continuousMap e.toFun).precomp e.invFun).mono (T := {y₀})
      fun y hy ↦ by rw [mem_singleton_iff.mp hy]; exact e.map_basepoint_invFun
    simpa only [ContinuousMap.comp_assoc, ContinuousMap.comp_id] using hpre
  exact h1.trans e.right_inv

/-- Pointed homotopy equivalences preserve `HasGaneaSection` at every stage `n`. -/
theorem PointedHomotopyEquiv.hasGaneaSection_iff (e : PointedHomotopyEquiv X x₀ Y y₀) (n : ℕ) :
    HasGaneaSection X x₀ n ↔ HasGaneaSection Y y₀ n :=
  ⟨hasGaneaSection_of_pointedHomotopyEquiv e n,
    hasGaneaSection_of_pointedHomotopyEquiv e.symm n⟩

/-- Pointed homotopy invariance of `lsCatENat`. -/
theorem PointedHomotopyEquiv.lsCatENat_eq (e : PointedHomotopyEquiv X x₀ Y y₀) :
    lsCatENat X x₀ = lsCatENat Y y₀ := by
  rw [lsCatENat_def, lsCatENat_def]
  exact iInf_congr fun n ↦ iInf_congr_Prop (e.hasGaneaSection_iff n) fun _ ↦ rfl

/-- Pointed homotopy invariance of `HasFiniteLSCat`. -/
theorem PointedHomotopyEquiv.hasFiniteLSCat_iff (e : PointedHomotopyEquiv X x₀ Y y₀) :
    HasFiniteLSCat X x₀ ↔ HasFiniteLSCat Y y₀ := by
  rw [TauCeti.hasFiniteLSCat_iff, TauCeti.hasFiniteLSCat_iff]
  exact exists_congr fun n ↦ e.hasGaneaSection_iff n

/-- Pointed homotopy invariance of `lsCat`. -/
theorem PointedHomotopyEquiv.lsCat_eq (e : PointedHomotopyEquiv X x₀ Y y₀) :
    lsCat X x₀ = lsCat Y y₀ := by
  rw [lsCat_def, lsCat_def, e.lsCatENat_eq]

end Functoriality

section LevelZeroAndConnectivity

/-- Level-`0` characterization: `(X, x₀)` admits a Ganea section at stage `0` if and only if
`id_X` is pointed-homotopic to `const X x₀` relative to `{x₀}`. -/
theorem hasGaneaSection_zero_iff_id_homotopicRel_const (X : Type u) [TopologicalSpace X]
    (x₀ : X) :
    HasGaneaSection X x₀ 0 ↔
      (ContinuousMap.id X).HomotopicRel (ContinuousMap.const X x₀) {x₀} := by
  constructor
  · rintro ⟨s, hs⟩
    rw [isGaneaSection_iff] at hs
    have hconst : ((ganeaFibProj X x₀ 0).comp s.1).HomotopicRel
        (ContinuousMap.const X x₀) {x₀} :=
      ⟨{ toFun tx := (s.1 tx.2).val.2 tx.1
         continuous_toFun :=
           (continuous_subtype_val.snd.comp (s.1.continuous.comp continuous_snd)).eval
             continuous_fst
         map_zero_left x := by
           rw [ContinuousMap.comp_apply, ganeaFibProj_zero_apply]
           exact (s.1 x).property.1
         map_one_left x := (s.1 x).property.2
         prop' t x hx := by
           rw [mem_singleton_iff.mp hx]
           have h1 : (s.1 x₀).val.2 t = x₀ := by
             rw [s.2, ganeaFibBasepoint_zero_val]; rfl
           have h2 : ganeaFibProj X x₀ 0 (s.1 x₀) = x₀ := by
             rw [s.2, ganeaFibProj_basepoint]
           exact h1.trans h2.symm }⟩
    exact hs.symm.trans hconst
  · rintro ⟨H⟩
    let γ : C(X, C(I, X)) := ContinuousMap.curry
      ⟨fun xt : X × I ↦ H (xt.2, xt.1),
        H.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
    let s : BasedMap X (ganeaFibTotal X x₀ 0) x₀ (ganeaFibBasepoint X x₀ 0) :=
      ⟨⟨fun x ↦ ⟨(x, γ x), H.apply_zero x, H.apply_one x⟩,
          (continuous_id.prodMk γ.continuous).subtype_mk _⟩,
        Subtype.ext <| by
          rw [ganeaFibBasepoint_zero_val]
          exact Prod.ext rfl (ContinuousMap.ext fun t ↦ H.eq_fst t (mem_singleton x₀))⟩
    refine ⟨s, IsGaneaSection.of_comp_eq s (ContinuousMap.ext fun x ↦ ?_)⟩
    rw [ContinuousMap.comp_apply, ganeaFibProj_zero_apply]; rfl

/-- `lsCatENat X x₀ = 0` holds iff `id_X` is pointed-homotopic to `const X x₀` relative to `{x₀}`.
-/
theorem lsCatENat_eq_zero_iff (X : Type u) [TopologicalSpace X] (x₀ : X) :
    lsCatENat X x₀ = 0 ↔
      (ContinuousMap.id X).HomotopicRel (ContinuousMap.const X x₀) {x₀} := by
  have h0 : (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) := rfl
  rw [← nonpos_iff_eq_zero, h0, lsCatENat_le_coe_iff,
    hasGaneaSection_zero_iff_id_homotopicRel_const]

/-- Bridge to `TauCeti.normalizedLSCategory`: if `lsCatENat X x₀ = 0`, then `X` is contractible
and `normalizedLSCategory X = 0`. -/
theorem normalizedLSCategory_eq_zero_of_lsCatENat_eq_zero {X : Type u} [TopologicalSpace X]
    {x₀ : X} (h : lsCatENat X x₀ = 0) :
    TauCeti.normalizedLSCategory X = 0 := by
  have hne : Nonempty X := ⟨x₀⟩
  have hsec : HasGaneaSection X x₀ 0 := lsCatENat_le_coe_iff.mp h.le
  obtain ⟨s, hs⟩ := hsec
  rw [isGaneaSection_iff] at hs
  obtain ⟨H⟩ := hs
  have hHom : ((ganeaFibProj X x₀ 0).comp s.1).Homotopic (ContinuousMap.id X) := ⟨H.toHomotopy⟩
  obtain ⟨e₀, he₀⟩ := (id_nullhomotopic (ganeaFibTotal X x₀ 0)).comp_left s.1
  rw [ContinuousMap.id_comp] at he₀
  have hnull : (ContinuousMap.id X).Nullhomotopic :=
    ⟨ganeaFibProj X x₀ 0 e₀, hHom.symm.trans ((ContinuousMap.Homotopic.refl _).comp he₀)⟩
  exact TauCeti.normalizedLSCategory_eq_zero_iff.mpr
    ((contractible_iff_id_nullhomotopic X).mpr hnull)

private theorem joined_ganeaFibBasepoint {X : Type u} [TopologicalSpace X] (x₀ : X) :
    ∀ (n : ℕ) (e : ganeaFibTotal X x₀ n), Joined (ganeaFibBasepoint X x₀ n) e
  | 0, e => PathConnectedSpace.joined (ganeaFibBasepoint X x₀ 0) e
  | n + 1, c => by
    induction c using ganeaFibTotal_succ_ind with
    | cyl t₀ q =>
      exact ⟨{
        toFun s := ganeaFibCyl X x₀ n
          (⟨(s : ℝ) * (t₀ : ℝ),
            mul_nonneg s.2.1 t₀.2.1, (mul_le_of_le_one_left t₀.2.1 s.2.2).trans t₀.2.2⟩, q)
        continuous_toFun :=
          (ganeaFibCyl X x₀ n).continuous.comp
            ((Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const)
        source' := by
          have hz : (⟨((0 : I) : ℝ) * (t₀ : ℝ),
              mul_nonneg (0 : I).2.1 t₀.2.1,
              (mul_le_of_le_one_left t₀.2.1 (0 : I).2.2).trans t₀.2.2⟩ : I) = 0 :=
            Subtype.ext (by simp)
          rw [hz, ganeaFibCyl_zero]
        target' := by
          have ho : (⟨((1 : I) : ℝ) * (t₀ : ℝ),
              mul_nonneg (1 : I).2.1 t₀.2.1,
              (mul_le_of_le_one_left t₀.2.1 (1 : I).2.2).trans t₀.2.2⟩ : I) = t₀ :=
            Subtype.ext (by simp)
          rw [ho] }⟩
    | base e =>
      simpa only [ganeaFibCofiberIncl_basepoint] using
        (joined_ganeaFibBasepoint x₀ n e).map (ganeaFibCofiberIncl X x₀ n).continuous

/-- Every Ganea stage total space `ganeaFibTotal X x₀ n` is path-connected. -/
instance pathConnectedSpace_ganeaFibTotal (X : Type u) [TopologicalSpace X] (x₀ : X) (n : ℕ) :
    PathConnectedSpace (ganeaFibTotal X x₀ n) :=
  ⟨⟨ganeaFibBasepoint X x₀ n⟩, fun x y ↦
    (joined_ganeaFibBasepoint x₀ n x).symm.trans (joined_ganeaFibBasepoint x₀ n y)⟩

end LevelZeroAndConnectivity

end BridgesAndInvariance

/-! ### 4. Concrete witnesses on `PUnit`, `ℝ`, `Bool`, and `Circle` -/

section Witnesses

/-- `PUnit.{u + 1}` admits a stage-`0` Ganea section. -/
theorem hasGaneaSection_punit_zero :
    HasGaneaSection PUnit.{u + 1} PUnit.unit 0 := by
  rw [hasGaneaSection_zero_iff_id_homotopicRel_const]
  exact ⟨{
    toContinuousMap := ContinuousMap.const (I × PUnit.{u + 1}) PUnit.unit
    map_zero_left _ := Subsingleton.elim _ _
    map_one_left _ := Subsingleton.elim _ _
    prop' _ _ _ := Subsingleton.elim _ _ }⟩

/-- On `PUnit.{u + 1}`, `lsCatENat PUnit.{u + 1} PUnit.unit = 0`. -/
@[simp] theorem lsCatENat_punit :
    lsCatENat PUnit.{u + 1} PUnit.unit = 0 :=
  le_zero_iff.mp hasGaneaSection_punit_zero.lsCatENat_le

/-- On `PUnit.{u + 1}`, `lsCat PUnit.{u + 1} PUnit.unit = 0`. -/
@[simp] theorem lsCat_punit :
    lsCat PUnit.{u + 1} PUnit.unit = 0 := by
  rw [lsCat_def, lsCatENat_punit]; rfl

/-- On `[Nontrivial]` `ℝ`, `(ℝ, 0)` admits a stage-`0` Ganea section via straight-line
contraction. -/
theorem hasGaneaSection_real_zero :
    HasGaneaSection ℝ (0 : ℝ) 0 := by
  rw [hasGaneaSection_zero_iff_id_homotopicRel_const]
  exact ⟨{
    toFun tx := (1 - (tx.1 : ℝ)) * tx.2
    continuous_toFun := by fun_prop
    map_zero_left x := by simp
    map_one_left x := by simp
    prop' t x hx := by simp [mem_singleton_iff.mp hx] }⟩

/-- On `ℝ`, `lsCatENat ℝ 0 = 0`. -/
@[simp] theorem lsCatENat_real : lsCatENat ℝ (0 : ℝ) = 0 :=
  le_zero_iff.mp hasGaneaSection_real_zero.lsCatENat_le

/-- On `ℝ`, `lsCat ℝ 0 = 0`. -/
@[simp] theorem lsCat_real : lsCat ℝ (0 : ℝ) = 0 := by
  rw [lsCat_def, lsCatENat_real]; rfl

/-- On discrete `[Nontrivial]` `Bool`, no finite Ganea stage `n` admits a pointed homotopy section
for `(Bool, false)`. -/
theorem not_hasGaneaSection_bool (n : ℕ) : ¬ HasGaneaSection Bool false n := by
  rintro ⟨s, hs⟩
  rw [isGaneaSection_iff] at hs
  obtain ⟨H⟩ := hs
  have hjoin : Joined ((ganeaFibProj Bool false n).comp s.1 false)
      ((ganeaFibProj Bool false n).comp s.1 true) :=
    (PathConnectedSpace.joined (s.1 false) (s.1 true)).map (ganeaFibProj Bool false n).continuous
  obtain ⟨γ⟩ := hjoin
  have hconst₁ : γ 0 = γ 1 :=
    γ.continuous.isConst_of_preconnectedSpace 0 1
  have hf_true : (ganeaFibProj Bool false n).comp s.1 true = false := by
    calc (ganeaFibProj Bool false n).comp s.1 true = γ 1 := γ.target.symm
      _ = γ 0 := hconst₁.symm
      _ = (ganeaFibProj Bool false n).comp s.1 false := γ.source
      _ = false := by
        rw [ContinuousMap.comp_apply, s.2, ganeaFibProj_basepoint]
  have hconst₂ : H (0, true) = H (1, true) :=
    (H.continuous.comp (continuous_id.prodMk continuous_const)).isConst_of_preconnectedSpace 0 1
  rw [H.apply_zero true, H.apply_one true, ContinuousMap.id_apply, hf_true] at hconst₂
  exact Bool.false_ne_true hconst₂

/-- On `Bool`, `lsCatENat Bool false = ⊤`. -/
@[simp] theorem lsCatENat_bool : lsCatENat Bool false = ⊤ :=
  lsCatENat_eq_top_iff.mpr not_hasGaneaSection_bool

/-- `(Bool, false)` does not have finite Ganea Lusternik--Schnirelmann category. -/
theorem not_hasFiniteLSCat_bool : ¬ HasFiniteLSCat Bool false := by
  rw [hasFiniteLSCat_iff_lsCatENat_ne_top, lsCatENat_bool]
  exact not_not.mpr rfl

/-- On `[Nontrivial]` `Circle`, stage `0` does not admit a pointed homotopy section for
`(Circle, 1)`. -/
theorem not_hasGaneaSection_circle_zero : ¬ HasGaneaSection Circle (1 : Circle) 0 := by
  intro h0
  have hls0 : lsCatENat Circle (1 : Circle) = 0 := le_zero_iff.mp h0.lsCatENat_le
  have hnorm : TauCeti.normalizedLSCategory Circle = 0 :=
    normalizedLSCategory_eq_zero_of_lsCatENat_eq_zero hls0
  have he : Circle ≃ₜ Metric.sphere (0 : ℂ) 1 :=
    { toFun z := ⟨(z : ℂ), mem_sphere_zero_iff_norm.mpr (Circle.norm_coe z)⟩
      invFun z := ⟨z.1, by rw [← SetLike.mem_coe, Submonoid.coe_unitSphere]; exact z.2⟩
      left_inv z := Circle.ext rfl
      right_inv z := Subtype.ext rfl
      continuous_toFun := continuous_induced_dom.subtype_mk
        fun z ↦ mem_sphere_zero_iff_norm.mpr (Circle.norm_coe z)
      continuous_invFun := continuous_subtype_val.subtype_mk
        fun z ↦ by rw [← SetLike.mem_coe, Submonoid.coe_unitSphere]; exact z.2 }
  have hsphere : TauCeti.normalizedLSCategory (Metric.sphere (0 : ℂ) 1) = 1 :=
    TauCeti.normalizedLSCategory_sphere (E := ℂ)
  rw [he.normalizedLSCategory_eq, hsphere] at hnorm
  exact one_ne_zero hnorm

private noncomputable def circleHalfPath (s : I) : ganeaFibTotal Circle (1 : Circle) 0 :=
  ⟨(Circle.expLoop s,
      ⟨fun u ↦ Circle.expLoop (Set.Icc.convexComb s 1 u),
        Circle.expLoop.continuous.comp (by fun_prop)⟩),
    by
      change Circle.expLoop (Set.Icc.convexComb s 1 0) =
        ContinuousMap.id Circle (Circle.expLoop s)
      rw [Set.Icc.convexComb_zero, ContinuousMap.id_apply],
    by
      change Circle.expLoop (Set.Icc.convexComb s 1 1) = (1 : Circle)
      rw [Set.Icc.convexComb_one, Circle.expLoop.target]⟩

/-- Explicit stage-`1` pointed homotopy section on `(Circle, 1)`. -/
theorem hasGaneaSection_circle_one : HasGaneaSection Circle (1 : Circle) 1 := by
  classical
  let q₀ : ganeaFiber Circle (1 : Circle) 0 :=
    MappingPathFiber.iteratedFiberToFun (ContinuousMap.id Circle) rfl Circle.expLoop
  let bp₁ := ganeaFibBasepoint Circle (1 : Circle) 1
  have hcontHalf : Continuous circleHalfPath := by
    refine (((Circle.expLoop.continuous.prodMk ?_)).subtype_mk _)
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact Circle.expLoop.continuous.comp
      (by fun_prop : Continuous fun p : I × I ↦ Set.Icc.convexComb p.1 1 p.2)
  have hq₀_val : (q₀.val.1).val = ((1 : Circle), Circle.expLoop.toContinuousMap) := by
    have h1 := MappingPathFiber.iteratedFiberToFun_val (ContinuousMap.id Circle) rfl Circle.expLoop
    have h2 := congrArg
      (fun p : MappingPathFiber (ContinuousMap.id Circle) 1 × C(I, Circle) ↦ p.1.val) h1
    exact h2.trans (MappingPathFiber.loopIncl_val (ContinuousMap.id Circle) rfl Circle.expLoop)
  have hmid :
      ganeaFibCyl Circle (1 : Circle) 0 (1, q₀) =
        ganeaFibCofiberIncl Circle (1 : Circle) 0 (circleHalfPath 0) := by
    rw [ganeaFibCyl_one]
    refine congrArg (ganeaFibCofiberIncl Circle (1 : Circle) 0) (Subtype.ext ?_)
    rw [ganeaFibIncl, MappingPathFiber.proj_apply, hq₀_val]
    refine Prod.ext Circle.expLoop.source.symm (ContinuousMap.ext fun u ↦ ?_)
    change Circle.expLoop u = Circle.expLoop (Set.Icc.convexComb 0 1 u)
    rw [Set.Icc.convexComb_zero_one]
  let secPathFun : I → ganeaFibTotal Circle (1 : Circle) 1 := fun θ ↦
    if (θ : ℝ) ≤ 1 / 2 then
      ganeaFibCyl Circle (1 : Circle) 0 (firstHalf θ, q₀)
    else
      ganeaFibCofiberIncl Circle (1 : Circle) 0 (circleHalfPath (secondHalf θ))
  have hsecCont : Continuous secPathFun :=
    Continuous.if_le
      ((ganeaFibCyl Circle (1 : Circle) 0).continuous.comp
        (continuous_firstHalf.prodMk continuous_const))
      ((ganeaFibCofiberIncl Circle (1 : Circle) 0).continuous.comp
        (hcontHalf.comp continuous_secondHalf))
      continuous_subtype_val continuous_const
      fun θ hθ ↦ by
        rw [firstHalf_of_ge_half hθ.symm.le, secondHalf_of_le_half hθ.le]
        exact hmid
  let secLoop : Path bp₁ bp₁ :=
    { toFun := secPathFun
      continuous_toFun := hsecCont
      source' := by
        dsimp only [secPathFun]
        split_ifs with h0
        · rw [firstHalf_zero, ganeaFibCyl_zero]
        · exact absurd (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2) h0
      target' := by
        dsimp only [secPathFun]
        split_ifs with h1
        · exact absurd h1 (by norm_num : ¬ ((1 : I) : ℝ) ≤ 1 / 2)
        · rw [secondHalf_one]
          have hbp₀ : circleHalfPath 1 = ganeaFibBasepoint Circle (1 : Circle) 0 := by
            apply Subtype.ext
            rw [ganeaFibBasepoint_zero_val]
            refine Prod.ext Circle.expLoop.target (ContinuousMap.ext fun u ↦ ?_)
            change Circle.expLoop (Set.Icc.convexComb 1 1 u) = 1
            rw [Set.Icc.convexComb_eq, Circle.expLoop.target]
          rw [hbp₀, ganeaFibCofiberIncl_basepoint] }
  let s : BasedMap Circle (ganeaFibTotal Circle (1 : Circle) 1) (1 : Circle) bp₁ :=
    (basedMapCircleOneHomeomorphPath bp₁).symm secLoop
  refine ⟨s, ?_⟩
  rw [isGaneaSection_iff]
  have hp_sec (θ : I) : ganeaFibProj Circle (1 : Circle) 1 (secLoop θ) =
      Circle.expLoop (secondHalf θ) := by
    change ganeaFibProj Circle (1 : Circle) 1 (secPathFun θ) = _
    dsimp only [secPathFun]
    split_ifs with hθ
    · rw [ganeaFibProj_mkCyl, secondHalf_of_le_half hθ, Circle.expLoop.source]
      have hq₀_path : q₀.val.2 = ContinuousMap.const I (1 : Circle) :=
        congrArg Prod.snd (MappingPathFiber.iteratedFiberToFun_val
          (ContinuousMap.id Circle) rfl Circle.expLoop)
      change q₀.val.2 (σ (firstHalf θ)) = 1
      rw [hq₀_path, ContinuousMap.const_apply]
    · rw [ganeaFibProj_cofiberIncl, ganeaFibProj_zero_apply]; rfl
  let ΓFun : I → Path (1 : Circle) (1 : Circle) := fun u ↦
    { toFun θ := Circle.exp (2 * Real.pi * Set.Icc.convexComb (secondHalf θ) θ u)
      continuous_toFun := by fun_prop
      source' := by simp [Set.Icc.convexComb_eq]
      target' := by simp [Set.Icc.convexComb_eq] }
  have hΓCont : Continuous ΓFun :=
    Path.continuous_uncurry_iff.1 (by
      change Continuous fun p : I × I ↦
        Circle.exp (2 * Real.pi * Set.Icc.convexComb (secondHalf p.2) p.2 p.1)
      fun_prop)
  let Γ : C(I, Path (1 : Circle) (1 : Circle)) := ⟨ΓFun, hΓCont⟩
  let γ : C(I, BasedMap Circle Circle (1 : Circle) (1 : Circle)) :=
    ⟨fun u ↦ (basedMapCircleOneHomeomorphPath (1 : Circle)).symm (Γ u),
      (basedMapCircleOneHomeomorphPath (1 : Circle)).symm.continuous.comp Γ.continuous⟩
  have hγ0 : γ 0 =
      ⟨(ganeaFibProj Circle (1 : Circle) 1).comp s.1, by
        rw [ContinuousMap.comp_apply, s.2, ganeaFibProj_basepoint]⟩ := by
    apply (basedMapCircleOneHomeomorphPath (1 : Circle)).injective
    apply Path.ext; funext θ
    change (basedMapCircleOneHomeomorphPath (1 : Circle))
        ((basedMapCircleOneHomeomorphPath (1 : Circle)).symm (Γ 0)) θ =
      (basedMapCircleOneHomeomorphPath (1 : Circle))
        ⟨(ganeaFibProj Circle (1 : Circle) 1).comp s.1, _⟩ θ
    rw [Homeomorph.apply_symm_apply, basedMapCircleOneHomeomorphPath_apply,
      ContinuousMap.comp_apply, basedMapCircleOneHomeomorphPath_symm_unitToCircle, hp_sec θ]
    change Circle.exp (2 * Real.pi * Set.Icc.convexComb (secondHalf θ) θ 0) =
      Circle.expLoop (secondHalf θ)
    rw [Set.Icc.convexComb_zero, Circle.expLoop_apply]
  have hγ1 : γ 1 = ⟨ContinuousMap.id Circle, rfl⟩ := by
    apply (basedMapCircleOneHomeomorphPath (1 : Circle)).injective
    apply Path.ext; funext θ
    change (basedMapCircleOneHomeomorphPath (1 : Circle))
        ((basedMapCircleOneHomeomorphPath (1 : Circle)).symm (Γ 1)) θ =
      (basedMapCircleOneHomeomorphPath (1 : Circle)) ⟨ContinuousMap.id Circle, rfl⟩ θ
    rw [Homeomorph.apply_symm_apply, basedMapCircleOneHomeomorphPath_apply,
      ContinuousMap.id_apply, unitToCircle_apply]
    change Circle.exp (2 * Real.pi * Set.Icc.convexComb (secondHalf θ) θ 1) = _
    rw [Set.Icc.convexComb_one]
  exact ⟨{
    toFun uz := (γ uz.1).1 uz.2
    continuous_toFun :=
      (continuous_subtype_val.comp (γ.continuous.comp continuous_fst)).eval continuous_snd
    map_zero_left z :=
      congrArg (fun b : BasedMap Circle Circle (1 : Circle) (1 : Circle) ↦ b.1 z) hγ0
    map_one_left z :=
      congrArg (fun b : BasedMap Circle Circle (1 : Circle) (1 : Circle) ↦ b.1 z) hγ1
    prop' u z hz := by
      rw [mem_singleton_iff.mp hz]
      change (γ u).1 (1 : Circle) = ganeaFibProj Circle (1 : Circle) 1 (s.1 (1 : Circle))
      rw [(γ u).2, s.2, ganeaFibProj_basepoint] }⟩

/-- On `(Circle, 1)`, `lsCatENat Circle 1 = 1`. -/
@[simp] theorem lsCatENat_circle : lsCatENat Circle (1 : Circle) = 1 := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, lsCatENat_eq_coe_iff]
  refine ⟨hasGaneaSection_circle_one, fun m hm ↦ ?_⟩
  obtain rfl : m = 0 := Nat.lt_one_iff.mp hm
  exact not_hasGaneaSection_circle_zero

/-- On `(Circle, 1)`, `lsCat Circle 1 = 1`. -/
@[simp] theorem lsCat_circle : lsCat Circle (1 : Circle) = 1 := by
  rw [lsCat_def, lsCatENat_circle]; rfl

end Witnesses

end TauCeti

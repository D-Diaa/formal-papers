/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Homotopy.Basic
public import PaperLib.AlgebraicTopology.Homotopy.CofiberSequence.Defs
public import PaperLib.AlgebraicTopology.Homotopy.FiberSequence
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Topology.Homotopy.HSpaces

import Mathlib.Topology.ContinuousMap.Compact

/-!
# Reduced Cones, the Ganea Cofibration Tower, and Inductive Cocategory

For a pointed topological space `(X, x₀)`, `PaperLib.ReducedCone X x₀` (`C_* X`) is the quotient
of `I × X` collapsing `({0} × X) ∪ (I × {x₀})` to `ReducedCone.basepoint x₀`, carrying the
canonical inclusion `ReducedCone.incl x₀ : C(X, ReducedCone X x₀)` (`x ↦ [1, x]`), universal
properties `ReducedCone.lift` and `ReducedCone.liftProd`, functoriality `ReducedCone.map`, and a
pointed contraction `ReducedCone.id_homotopicRel_const`.

Iterating reduced mapping cones and mapping-path fibers defines Ganea's inductive cofibration
tower `X →^{q_n} G_n X →^{j_n} C_n X` with `G_0 X = ReducedCone X x₀`
(`q_0 = ReducedCone.incl x₀`) and, inductively, `C_n X = ReducedMappingCone q_n`,
`G_{n+1} X = MappingPathFiber j_n`, fiber inclusion
`ι_{n+1} = MappingPathFiber.proj j_n : G_{n+1} X → G_n X`, and canonical lift
`q_{n+1} : X → G_{n+1} X` satisfying `ι_{n+1} ∘ q_{n+1} = q_n` strictly. Minimizing `n` over
stages where `q_n` admits a pointed homotopy retraction yields the extended and natural-number
inductive cocategories `indcocatENat X x₀ : ℕ∞` and `indcocat X x₀ : ℕ`, characterizing
pointed-contractible spaces at level `0` and forcing an `HSpace X` structure at level `≤ 1`, proved
under standard Lean axioms.

## Main definitions

* `PaperLib.ReducedCone`, `PaperLib.ReducedCone.basepoint`, `PaperLib.ReducedCone.mk`,
  `PaperLib.ReducedCone.incl`, `PaperLib.ReducedCone.lift`, `PaperLib.ReducedCone.liftProd`,
  `PaperLib.ReducedCone.map`, `PaperLib.ReducedCone.instContractibleSpace`,
  `PaperLib.ReducedCone.id_homotopicRel_const`: reduced cone, universal properties, functoriality,
  contractibility, and pointed contraction.
* `PaperLib.ganeaStage`, `PaperLib.ganeaSpace`, `PaperLib.ganeaBasepoint`, `PaperLib.ganeaMap`,
  `PaperLib.ganeaCofiber`, `PaperLib.ganeaCofiberIncl`, `PaperLib.ganeaFiberIncl`,
  `PaperLib.ganeaIterIncl`, `PaperLib.ganeaCofiberZeroEquivReducedSuspension`: Ganea cofibration
  tower, iterated fiber inclusions, and level-0 cofiber equivalence `C_0 X ≃_* Σ X`.
* `PaperLib.IsGaneaRetraction`, `PaperLib.HasGaneaRetraction`, `PaperLib.indcocatENat`,
  `PaperLib.HasFiniteIndcocat`, `PaperLib.indcocat`: Ganea homotopy retractions and inductive
  cocategory with complete `ℕ∞`/`ℕ` API.

## Main results

* `PaperLib.hasGaneaRetraction_zero_iff`, `PaperLib.indcocatENat_eq_zero_iff`,
  `PaperLib.nonempty_hSpace_of_hasGaneaRetraction_one`: level-0 contractibility characterization
  and H-space obstruction at level `1`.

## References

* T. Ganea, "Fibrations and cocategory", *Commentarii Mathematici Helvetici* 35 (1961), 15–24,
  DOI `10.1007/bf02567000`.
* M. J. Hopkins, "Formulations of cocategory and the iterated suspension", *Astérisque* 113–114
  (1984), 212–226.
* O. Cornea, G. Lupton, J. Oprea, and D. Tanré, *Lusternik–Schnirelmann Category*, Mathematical
  Surveys and Monographs 103, AMS (2003), DOI `10.1090/surv/103`.
-/

public section

noncomputable section

open Function Set Topology Topology.Homotopy unitInterval TauCeti

namespace PaperLib

/-! ### Private interval and pointed-homotopy helpers -/

private theorem clamp_eq (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    projIcc 0 1 zero_le_one r = ⟨r, h0, h1⟩ :=
  Subtype.ext (by rw [coe_projIcc, min_eq_right h1, max_eq_right h0])

private theorem clamp_zero (r : ℝ) (h : r ≤ 0) : projIcc 0 1 zero_le_one r = 0 :=
  Subtype.ext (by rw [coe_projIcc, min_eq_right (h.trans zero_le_one), max_eq_left h]; rfl)

private theorem clamp_one (r : ℝ) (h : 1 ≤ r) : projIcc 0 1 zero_le_one r = 1 :=
  Subtype.ext (by rw [coe_projIcc, min_eq_left h, max_eq_right zero_le_one]; rfl)

private theorem homotopicRel_postcomp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {f g : C(X, Y)} {S : Set X} (h : C(Y, Z))
    (H : f.HomotopicRel g S) : (h.comp f).HomotopicRel (h.comp g) S :=
  H.map fun K ↦
    { toContinuousMap := h.comp K.toContinuousMap
      map_zero_left x := congrArg h (K.map_zero_left x)
      map_one_left x := congrArg h (K.map_one_left x)
      prop' s x hx := congrArg h (K.prop' s x hx) }

private theorem homotopicRel_precomp_pt {W X Y : Type*} [TopologicalSpace W] [TopologicalSpace X]
    [TopologicalSpace Y] {w₀ : W} {x₀ : X} {f g : C(X, Y)} (e : C(W, X)) (he : e w₀ = x₀)
    (H : f.HomotopicRel g {x₀}) : (f.comp e).HomotopicRel (g.comp e) {w₀} :=
  (H.precomp e).mono (by intro w hw; rw [mem_singleton_iff.mp hw]; exact he)

/-! ### 1. Reduced cones -/

private def reducedConeRel {X : Type*} (x₀ : X) (p q : I × X) : Prop :=
  p = q ∨ ((p.1 = 0 ∨ p.2 = x₀) ∧ (q.1 = 0 ∨ q.2 = x₀))

private def reducedConeSetoid {X : Type*} (x₀ : X) : Setoid (I × X) where
  r := reducedConeRel x₀
  iseqv :=
    { refl _ := .inl rfl
      symm := by rintro _ _ (rfl | ⟨hp, hq⟩); exacts [.inl rfl, .inr ⟨hq, hp⟩]
      trans := by
        rintro _ _ _ (rfl | ⟨hp, hq⟩) h₂
        · exact h₂
        · rcases h₂ with rfl | ⟨_, hr⟩
          exacts [.inr ⟨hp, hq⟩, .inr ⟨hp, hr⟩] }

/-- The reduced cone `C_* X` of a pointed type `(X, x₀)`, formed as the quotient of `I × X`
collapsing `({0} × X) ∪ (I × {x₀})` to `ReducedCone.basepoint x₀`. -/
def ReducedCone (X : Type*) (x₀ : X) :=
  Quotient (reducedConeSetoid x₀)

namespace ReducedCone

/-- Canonical basepoint of `ReducedCone X x₀`. -/
def basepoint {X : Type*} (x₀ : X) : ReducedCone X x₀ :=
  Quotient.mk (reducedConeSetoid x₀) (0, x₀)

/-- `ReducedCone X x₀` is inhabited by `ReducedCone.basepoint x₀`. -/
instance instInhabited {X : Type*} (x₀ : X) : Inhabited (ReducedCone X x₀) :=
  ⟨basepoint x₀⟩

/-- Quotient topology on `ReducedCone X x₀`. -/
@[no_expose] instance instTopologicalSpace (X : Type*) [TopologicalSpace X] (x₀ : X) :
    TopologicalSpace (ReducedCone X x₀) :=
  inferInstanceAs (TopologicalSpace (Quotient (reducedConeSetoid x₀)))

section Basic
variable {W X Y Z : Type*} [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {x₀ : X} {y₀ : Y}

/-- Canonical quotient map `C(I × X, ReducedCone X x₀)`. -/
def mk (x₀ : X) : C(I × X, ReducedCone X x₀) :=
  ⟨Quotient.mk (reducedConeSetoid x₀), continuous_quot_mk⟩

/-- `ReducedCone.mk x₀` is a quotient map `I × X → ReducedCone X x₀`. -/
theorem isQuotientMap_mk (x₀ : X) : IsQuotientMap (mk x₀) := by
  rw [mk]; exact isQuotientMap_quot_mk

/-- Surjectivity of `ReducedCone.mk x₀`. -/
theorem mk_surjective (x₀ : X) : Surjective (mk x₀) :=
  Quotient.mk_surjective

private theorem mk_eq_mk_iff' {p q : I × X} :
    mk x₀ p = mk x₀ q ↔ p = q ∨ ((p.1 = 0 ∨ p.2 = x₀) ∧ (q.1 = 0 ∨ q.2 = x₀)) :=
  Quotient.eq (r := reducedConeSetoid x₀)

/-- The bottom face `(0, x)` collapses to `basepoint x₀` in `ReducedCone X x₀`. -/
@[simp, grind =] theorem mk_zero (x₀ x : X) : mk x₀ (0, x) = basepoint x₀ :=
  mk_eq_mk_iff'.2 (.inr ⟨.inl rfl, .inl rfl⟩)

/-- The basepoint fiber `(t, x₀)` collapses to `basepoint x₀` in `ReducedCone X x₀`. -/
@[simp, grind =] theorem mk_basepoint (x₀ : X) (t : I) : mk x₀ (t, x₀) = basepoint x₀ :=
  mk_eq_mk_iff'.2 (.inr ⟨.inr rfl, .inl rfl⟩)

/-- Characterization of when `mk x₀ (t, x)` equals `basepoint x₀`. -/
@[simp, grind =] theorem mk_eq_basepoint_iff {t : I} {x : X} :
    mk x₀ (t, x) = basepoint x₀ ↔ t = 0 ∨ x = x₀ :=
  mk_eq_mk_iff'.trans ⟨fun h ↦ h.elim (fun he ↦ .inl (congrArg Prod.fst he)) And.left,
    fun h ↦ .inr ⟨h, .inl rfl⟩⟩

/-- Characterization of equality `mk x₀ (s, x₁) = mk x₀ (t, x₂)` in `ReducedCone X x₀`. -/
theorem mk_eq_mk_iff {s t : I} {x₁ x₂ : X} :
    mk x₀ (s, x₁) = mk x₀ (t, x₂) ↔
      (s = t ∧ x₁ = x₂) ∨ ((s = 0 ∨ x₁ = x₀) ∧ (t = 0 ∨ x₂ = x₀)) := by
  rw [mk_eq_mk_iff', Prod.ext_iff]

/-- Induction principle for points of `ReducedCone X x₀`. -/
@[elab_as_elim, induction_eliminator]
theorem ind {motive : ReducedCone X x₀ → Prop}
    (hmk : ∀ p : I × X, motive (mk x₀ p)) (c : ReducedCone X x₀) : motive c :=
  Quotient.ind hmk c

/-- Canonical based inclusion `q₀ : C(X, ReducedCone X x₀)` sending `x` to `mk x₀ (1, x)`. -/
def incl (x₀ : X) : C(X, ReducedCone X x₀) :=
  ⟨fun x ↦ mk x₀ (1, x), (mk x₀).continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- Pointwise evaluation of `ReducedCone.incl x₀`. -/
theorem incl_apply (x₀ x : X) : incl x₀ x = mk x₀ (1, x) := by rw [incl]; rfl

/-- `ReducedCone.incl x₀` sends `x₀` to `ReducedCone.basepoint x₀`. -/
@[simp, grind =] theorem incl_basepoint (x₀ : X) : incl x₀ x₀ = basepoint x₀ := by
  rw [incl_apply, mk_basepoint]

/-- Universal property of `ReducedCone X x₀`: a continuous map `g : C(I × X, Z)` constant at
`z₀` along `({0} × X) ∪ (I × {x₀})` descends to `C(ReducedCone X x₀, Z)`. -/
def lift {x₀ : X} (g : C(I × X, Z)) (z₀ : Z)
    (h0 : ∀ x, g (0, x) = z₀) (hx : ∀ t, g (t, x₀) = z₀) : C(ReducedCone X x₀, Z) :=
  ⟨Quotient.lift g fun p q hpq ↦ by
      rcases hpq with rfl | ⟨hp, hq⟩
      · rfl
      · have eval_bp (r : I × X) (hr : r.1 = 0 ∨ r.2 = x₀) : g r = z₀ := by
          rcases r with ⟨t, x⟩; rcases hr with rfl | rfl; exacts [h0 x, hx t]
        exact (eval_bp p hp).trans (eval_bp q hq).symm,
    Continuous.quotient_lift g.continuous _⟩

/-- Evaluation of `ReducedCone.lift` on `mk x₀ p`. -/
@[simp, grind =] theorem lift_mk {x₀ : X} (g : C(I × X, Z)) (z₀ : Z)
    (h0 : ∀ x, g (0, x) = z₀) (hx : ∀ t, g (t, x₀) = z₀) (p : I × X) :
    lift (x₀ := x₀) g z₀ h0 hx (mk x₀ p) = g p := by
  rw [lift, mk]; rfl

/-- Evaluation of `ReducedCone.lift` at `basepoint x₀`. -/
@[simp, grind =] theorem lift_basepoint {x₀ : X} (g : C(I × X, Z)) (z₀ : Z)
    (h0 : ∀ x, g (0, x) = z₀) (hx : ∀ t, g (t, x₀) = z₀) :
    lift (x₀ := x₀) g z₀ h0 hx (basepoint x₀) = z₀ := by
  rw [← mk_zero x₀ x₀, lift_mk, h0]

/-- Extensionality for continuous maps out of `ReducedCone X x₀`. -/
@[ext] theorem hom_ext {F G : C(ReducedCone X x₀, Z)}
    (hmk : ∀ p : I × X, F (mk x₀ p) = G (mk x₀ p)) : F = G :=
  ContinuousMap.ext fun c ↦ by induction c with | hmk p => exact hmk p

/-- Universal property for maps out of `W × ReducedCone X x₀` when `W` is locally compact. -/
def liftProd [LocallyCompactSpace W] {x₀ : X} (H : C(W × (I × X), Z)) (g : C(W, Z))
    (h0 : ∀ w x, H (w, (0, x)) = g w) (hx : ∀ w t, H (w, (t, x₀)) = g w) :
    C(W × ReducedCone X x₀, Z) :=
  (ContinuousMap.uncurry (lift (x₀ := x₀) ((H.comp ContinuousMap.prodSwap).curry) g
    (fun x ↦ ContinuousMap.ext fun w ↦ h0 w x)
    (fun t ↦ ContinuousMap.ext fun w ↦ hx w t))).comp ContinuousMap.prodSwap

/-- Evaluation of `ReducedCone.liftProd` on `(w, mk x₀ p)`. -/
@[simp, grind =] theorem liftProd_mk [LocallyCompactSpace W] {x₀ : X}
    (H : C(W × (I × X), Z)) (g : C(W, Z)) (h0 : ∀ w x, H (w, (0, x)) = g w)
    (hx : ∀ w t, H (w, (t, x₀)) = g w) (w : W) (p : I × X) :
    liftProd (x₀ := x₀) H g h0 hx (w, mk x₀ p) = H (w, p) := by
  rw [liftProd, ContinuousMap.comp_apply, ContinuousMap.prodSwap_apply,
    ContinuousMap.uncurry_apply]; dsimp [Function.uncurry]; rw [lift_mk]; rfl

/-- Evaluation of `ReducedCone.liftProd` at `(w, basepoint x₀)`. -/
@[simp, grind =] theorem liftProd_basepoint [LocallyCompactSpace W] {x₀ : X}
    (H : C(W × (I × X), Z)) (g : C(W, Z)) (h0 : ∀ w x, H (w, (0, x)) = g w)
    (hx : ∀ w t, H (w, (t, x₀)) = g w) (w : W) :
    liftProd (x₀ := x₀) H g h0 hx (w, basepoint x₀) = g w := by
  rw [← mk_zero x₀ x₀, liftProd_mk, h0]

end Basic

/-- Pointed contraction `id ≃_* const (basepoint x₀)` relative to `{basepoint x₀}` on
`ReducedCone X x₀`. -/
theorem id_homotopicRel_const (X : Type*) [TopologicalSpace X] (x₀ : X) :
    (ContinuousMap.id (ReducedCone X x₀)).HomotopicRel
      (ContinuousMap.const (ReducedCone X x₀) (basepoint x₀)) {basepoint x₀} := by
  let K : C(I × (I × X), ReducedCone X x₀) :=
    ⟨fun sp ↦ mk x₀ (σ sp.1 * sp.2.1, sp.2.2),
      (mk x₀).continuous.comp
        (((unitInterval.continuous_symm.comp continuous_fst).mul
          (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))⟩
  have hK0 (s : I) (x : X) : K (s, (0, x)) = ContinuousMap.const I (basepoint x₀) s := by
    change mk x₀ (σ s * 0, x) = basepoint x₀; rw [mul_zero, mk_zero]
  have hKx (s t : I) : K (s, (t, x₀)) = ContinuousMap.const I (basepoint x₀) s :=
    mk_basepoint x₀ (σ s * t)
  refine ⟨{
    toContinuousMap := liftProd (x₀ := x₀) K (ContinuousMap.const I (basepoint x₀)) hK0 hKx
    map_zero_left c := by
      induction c with | hmk p =>
      change liftProd (x₀ := x₀) K (ContinuousMap.const I (basepoint x₀)) hK0 hKx
        (0, mk x₀ p) = ContinuousMap.id (ReducedCone X x₀) (mk x₀ p)
      rw [liftProd_mk]
      change mk x₀ (σ 0 * p.1, p.2) = mk x₀ p; rw [symm_zero, one_mul]
    map_one_left c := by
      induction c with | hmk p =>
      change liftProd (x₀ := x₀) K (ContinuousMap.const I (basepoint x₀)) hK0 hKx
        (1, mk x₀ p) = ContinuousMap.const (ReducedCone X x₀) (basepoint x₀) (mk x₀ p)
      rw [liftProd_mk]
      change mk x₀ (σ 1 * p.1, p.2) = basepoint x₀; rw [symm_one, zero_mul, mk_zero]
    prop' s c hc := by
      rw [mem_singleton_iff.mp hc]
      exact liftProd_basepoint (x₀ := x₀) K (ContinuousMap.const I (basepoint x₀))
        hK0 hKx s }⟩

/-- Every reduced cone `ReducedCone X x₀` is contractible. -/
instance instContractibleSpace (X : Type*) [TopologicalSpace X] (x₀ : X) :
    ContractibleSpace (ReducedCone X x₀) :=
  (contractible_iff_id_nullhomotopic (ReducedCone X x₀)).2
    ⟨basepoint x₀, (id_homotopicRel_const X x₀).homotopic⟩

section Map
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x₀ : X} {y₀ : Y} {z₀ : Z}

/-- Functoriality of `ReducedCone` on pointed continuous maps. -/
def map (f : C(X, Y)) (hf : f x₀ = y₀) : C(ReducedCone X x₀, ReducedCone Y y₀) :=
  lift (x₀ := x₀) ⟨fun p ↦ mk y₀ (p.1, f p.2),
      (mk y₀).continuous.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))⟩
    (basepoint y₀) (fun x ↦ mk_zero y₀ (f x))
    (fun t ↦ by change mk y₀ (t, f x₀) = _; rw [hf, mk_basepoint])

/-- Evaluation of `ReducedCone.map` on `mk x₀ (t, x)`. -/
@[simp, grind =] theorem map_mk (f : C(X, Y)) (hf : f x₀ = y₀) (t : I) (x : X) :
    map f hf (mk x₀ (t, x)) = mk y₀ (t, f x) := by
  rw [map, lift_mk]; rfl

/-- `ReducedCone.map` preserves the basepoint. -/
@[simp, grind =] theorem map_basepoint (f : C(X, Y)) (hf : f x₀ = y₀) :
    map f hf (basepoint x₀) = basepoint y₀ := by
  rw [map, lift_basepoint]

/-- Strict naturality `(map f hf) ∘ incl x₀ = incl y₀ ∘ f`. -/
@[simp, grind =] theorem map_comp_incl (f : C(X, Y)) (hf : f x₀ = y₀) :
    (map f hf).comp (incl x₀) = (incl y₀).comp f :=
  ContinuousMap.ext fun x ↦ by rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply,
    incl_apply, incl_apply, map_mk]

/-- Functorial identity law `ReducedCone.map id = id`. -/
@[simp, grind =] theorem map_id :
    map (ContinuousMap.id X) (rfl : ContinuousMap.id X x₀ = x₀) =
      ContinuousMap.id (ReducedCone X x₀) :=
  hom_ext fun p ↦ by rw [map_mk]; rfl

/-- Functorial composition law for `ReducedCone.map`. -/
@[simp, grind =] theorem map_comp (g : C(Y, Z)) (hg : g y₀ = z₀) (f : C(X, Y))
    (hf : f x₀ = y₀) :
    (map g hg).comp (map f hf) = map (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) :=
  hom_ext fun p ↦ by rw [ContinuousMap.comp_apply, map_mk, map_mk, map_mk]; rfl

end Map

end ReducedCone

/-! ### 2. Ganea cofibration tower and level-0 cofiber equivalence -/

section GaneaTower
universe u

/-- Bundled `n`-th Ganea space, topology, basepoint, and structure map `q_n : X → G_n X`. -/
@[expose] def ganeaStage (X : Type u) [TopologicalSpace X] (x₀ : X) :
    ℕ → Σ (G : Type u) (τ : TopologicalSpace G) (g₀ : G), @BasedMap X G _ τ x₀ g₀
  | 0 => ⟨ReducedCone X x₀, ReducedCone.instTopologicalSpace X x₀, ReducedCone.basepoint x₀,
      ⟨ReducedCone.incl x₀, ReducedCone.incl_basepoint x₀⟩⟩
  | n + 1 =>
    (fun {G : Type u} (τ : TopologicalSpace G) (g₀ : G) (q : @BasedMap X G _ τ x₀ g₀) ↦
      let _ : TopologicalSpace G := τ
      let j := ReducedMappingCone.mkBase q.1 q.2
      let bp := ReducedMappingCone.basepoint q.1 q.2
      let hj : j g₀ = bp := ReducedMappingCone.mkBase_basepoint q.1 q.2
      let pathOf : C(X, C(I, ReducedMappingCone q.1 q.2)) :=
        ContinuousMap.curry
          ⟨fun p : X × I ↦ ReducedMappingCone.mkCyl q.1 q.2 (σ p.2, p.1),
            (ReducedMappingCone.mkCyl q.1 q.2).continuous.comp
              ((unitInterval.continuous_symm.comp continuous_snd).prodMk continuous_fst)⟩
      let qNext : BasedMap X (MappingPathFiber j bp) x₀ (MappingPathFiber.basepoint j hj) :=
        ⟨⟨fun x ↦
            ⟨(q.1 x, pathOf x),
              by change ReducedMappingCone.mkCyl q.1 q.2 (σ 0, x) = _; rw [symm_zero]; simp [j],
              by change ReducedMappingCone.mkCyl q.1 q.2 (σ 1, x) = _; rw [symm_one]; simp [bp]⟩,
          (q.1.continuous.prodMk pathOf.continuous).subtype_mk _⟩,
          Subtype.ext <| (Prod.ext q.2 <| ContinuousMap.ext fun t ↦
            ReducedMappingCone.mkCyl_basepoint q.1 q.2 (σ t)).trans
            (MappingPathFiber.basepoint_val j hj).symm⟩
      ⟨MappingPathFiber j bp, inferInstance, MappingPathFiber.basepoint j hj, qNext⟩)
      (ganeaStage X x₀ n).2.1 (ganeaStage X x₀ n).2.2.1 (ganeaStage X x₀ n).2.2.2

/-- The `n`-th Ganea space `G_n X` (`G_0 X = ReducedCone X x₀`,
`G_{n+1} X = MappingPathFiber j_n bp`). -/
@[expose] def ganeaSpace (X : Type u) [TopologicalSpace X] (x₀ : X) (n : ℕ) : Type u :=
  (ganeaStage X x₀ n).1

/-- Quotient/subspace topology on the `n`-th Ganea space `ganeaSpace X x₀ n`. -/
instance instTopologicalSpaceGaneaSpace (X : Type u) [TopologicalSpace X] (x₀ : X)
    (n : ℕ) : TopologicalSpace (ganeaSpace X x₀ n) :=
  (ganeaStage X x₀ n).2.1

/-- Canonical basepoint of the `n`-th Ganea space `ganeaSpace X x₀ n`. -/
@[expose] def ganeaBasepoint (X : Type u) [TopologicalSpace X] (x₀ : X) (n : ℕ) :
    ganeaSpace X x₀ n :=
  (ganeaStage X x₀ n).2.2.1

/-- `ganeaSpace X x₀ n` is inhabited by `ganeaBasepoint X x₀ n`. -/
instance instInhabitedGaneaSpace (X : Type u) [TopologicalSpace X] (x₀ : X) (n : ℕ) :
    Inhabited (ganeaSpace X x₀ n) :=
  ⟨ganeaBasepoint X x₀ n⟩

/-- The `n`-th Ganea map `q_n : C(X, ganeaSpace X x₀ n)`. -/
@[expose] def ganeaMap (X : Type u) [TopologicalSpace X] (x₀ : X) (n : ℕ) :
    C(X, ganeaSpace X x₀ n) :=
  (ganeaStage X x₀ n).2.2.2.1

/-- `ganeaMap X x₀ n` preserves the basepoint `x₀`. -/
@[simp, grind =] theorem ganeaMap_basepoint (X : Type u) [TopologicalSpace X] (x₀ : X) (n : ℕ) :
    ganeaMap X x₀ n x₀ = ganeaBasepoint X x₀ n :=
  (ganeaStage X x₀ n).2.2.2.2

/-- The `n`-th Ganea cofiber `C_n X := ReducedMappingCone (ganeaMap X x₀ n)`. -/
abbrev ganeaCofiber (X : Type u) [TopologicalSpace X] (x₀ : X) (n : ℕ) :=
  ReducedMappingCone (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n)

/-- Canonical inclusion `j_n : C(G_n X, C_n X)` into the `n`-th Ganea cofiber. -/
@[expose] def ganeaCofiberIncl (X : Type u) [TopologicalSpace X] (x₀ : X) (n : ℕ) :
    C(ganeaSpace X x₀ n, ganeaCofiber X x₀ n) :=
  ReducedMappingCone.mkBase (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n)

/-- Pointwise evaluation of `ganeaCofiberIncl X x₀ n`. -/
@[simp, grind =] theorem ganeaCofiberIncl_apply (X : Type u) [TopologicalSpace X] (x₀ : X)
    (n : ℕ)
    (y : ganeaSpace X x₀ n) :
    ganeaCofiberIncl X x₀ n y =
      ReducedMappingCone.mkBase (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n) y := rfl

/-- `ganeaCofiberIncl X x₀ n` preserves the basepoint. -/
@[grind =] theorem ganeaCofiberIncl_basepoint (X : Type u) [TopologicalSpace X]
    (x₀ : X) (n : ℕ) :
    ganeaCofiberIncl X x₀ n (ganeaBasepoint X x₀ n) =
      ReducedMappingCone.basepoint (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n) :=
  ReducedMappingCone.mkBase_basepoint _ _

/-- Stage `0` equation for the Ganea space: `ganeaSpace X x₀ 0 = ReducedCone X x₀`. -/
@[simp] theorem ganeaSpace_zero (X : Type u) [TopologicalSpace X] (x₀ : X) :
    ganeaSpace X x₀ 0 = ReducedCone X x₀ := rfl

/-- Stage `0` equation for the Ganea basepoint. -/
@[simp] theorem ganeaBasepoint_zero (X : Type u) [TopologicalSpace X] (x₀ : X) :
    ganeaBasepoint X x₀ 0 = ReducedCone.basepoint x₀ := rfl

/-- Stage `0` equation for the Ganea map: `ganeaMap X x₀ 0 = ReducedCone.incl x₀`. -/
@[simp] theorem ganeaMap_zero (X : Type u) [TopologicalSpace X] (x₀ : X) :
    ganeaMap X x₀ 0 = ReducedCone.incl x₀ := rfl

/-- Stage `n + 1` equation for the Ganea space: `G_{n+1} X = MappingPathFiber j_n bp`. -/
theorem ganeaSpace_succ (X : Type u) [TopologicalSpace X] (x₀ : X) (n : ℕ) :
    ganeaSpace X x₀ (n + 1) =
      MappingPathFiber (ganeaCofiberIncl X x₀ n)
        (ReducedMappingCone.basepoint (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n)) := rfl

/-- Stage `n + 1` equation for the Ganea basepoint. -/
theorem ganeaBasepoint_succ (X : Type u) [TopologicalSpace X] (x₀ : X) (n : ℕ) :
    ganeaBasepoint X x₀ (n + 1) =
      MappingPathFiber.basepoint (ganeaCofiberIncl X x₀ n)
        (ganeaCofiberIncl_basepoint X x₀ n) := rfl

/-- Stage `n + 1` coordinates of `ganeaMap X x₀ (n + 1) x` inside `MappingPathFiber j_n bp`. -/
@[simp] theorem ganeaMap_succ_val (X : Type u) [TopologicalSpace X] (x₀ : X) (n : ℕ) (x : X) :
    (ganeaMap X x₀ (n + 1) x :
      MappingPathFiber (ganeaCofiberIncl X x₀ n)
        (ReducedMappingCone.basepoint (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n))).val =
      (ganeaMap X x₀ n x,
        ⟨fun t ↦ ReducedMappingCone.mkCyl (ganeaMap X x₀ n)
            (ganeaMap_basepoint X x₀ n) (σ t, x),
          (ReducedMappingCone.mkCyl _ _).continuous.comp
            (unitInterval.continuous_symm.prodMk continuous_const)⟩) := rfl

/-- Fiber projection `ι_{n+1} : C(G_{n+1} X, G_n X)`. -/
def ganeaFiberIncl (X : Type u) [TopologicalSpace X] (x₀ : X) (n : ℕ) :
    C(ganeaSpace X x₀ (n + 1), ganeaSpace X x₀ n) :=
  MappingPathFiber.proj (ganeaCofiberIncl X x₀ n)
    (ReducedMappingCone.basepoint (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n))

/-- Definitional formula for `ganeaFiberIncl X x₀ n`. -/
theorem ganeaFiberIncl_eq_proj (X : Type u) [TopologicalSpace X] (x₀ : X) (n : ℕ) :
    ganeaFiberIncl X x₀ n =
      MappingPathFiber.proj (ganeaCofiberIncl X x₀ n)
        (ReducedMappingCone.basepoint (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n)) := by
  rw [ganeaFiberIncl]

/-- `ganeaFiberIncl X x₀ n` preserves the basepoint. -/
@[simp, grind =] theorem ganeaFiberIncl_basepoint (X : Type u) [TopologicalSpace X]
    (x₀ : X) (n : ℕ) :
    ganeaFiberIncl X x₀ n (ganeaBasepoint X x₀ (n + 1)) = ganeaBasepoint X x₀ n :=
  MappingPathFiber.proj_basepoint (ganeaCofiberIncl X x₀ n) (ganeaCofiberIncl_basepoint X x₀ n)

/-- Strict factorization `ι_{n+1} ∘ q_{n+1} = q_n`. -/
@[simp, grind =] theorem ganeaFiberIncl_comp_ganeaMap (X : Type u) [TopologicalSpace X]
    (x₀ : X) (n : ℕ) :
    (ganeaFiberIncl X x₀ n).comp (ganeaMap X x₀ (n + 1)) = ganeaMap X x₀ n :=
  ContinuousMap.ext fun x ↦
    MappingPathFiber.proj_apply (ganeaCofiberIncl X x₀ n) _ (ganeaMap X x₀ (n + 1) x)

/-- Pointed-homotopy inverse `Σ(X, x₀) → C_0 X` to
`ReducedMappingCone.pinch (ganeaMap X x₀ 0)`. -/
def ganeaCofiberZeroInvFun (X : Type*) [TopologicalSpace X] (x₀ : X) :
    C(ReducedSuspension X x₀, ganeaCofiber X x₀ 0) :=
  let conePt (u : I) (x : X) : ganeaSpace X x₀ 0 := ReducedCone.mk x₀ (u, x)
  let invCyl : C(I × X, ganeaCofiber X x₀ 0) :=
    ⟨fun p ↦
      @ite _ ((p.1 : ℝ) ≤ 1 / 2) (Classical.propDecidable _)
        (ReducedMappingCone.mkCyl (ganeaMap X x₀ 0) (ganeaMap_basepoint X x₀ 0)
          (firstHalf p.1, p.2))
        (ReducedMappingCone.mkBase (ganeaMap X x₀ 0) (ganeaMap_basepoint X x₀ 0)
          (conePt (σ (secondHalf p.1)) p.2)),
      by
        classical
        exact Continuous.if_le
          ((ReducedMappingCone.mkCyl _ _).continuous.comp
            ((continuous_firstHalf.comp continuous_fst).prodMk continuous_snd))
          ((ReducedMappingCone.mkBase _ _).continuous.comp ((ReducedCone.mk x₀).continuous.comp
            ((unitInterval.continuous_symm.comp (continuous_secondHalf.comp continuous_fst)).prodMk
              continuous_snd)))
          (continuous_subtype_val.comp continuous_fst) continuous_const
          fun p hp ↦ by
            rw [firstHalf_of_ge_half hp.symm.le, secondHalf_of_le_half hp.le, symm_zero,
              ReducedMappingCone.mkCyl_one]; rfl⟩
  ReducedSuspension.lift (x₀ := x₀) invCyl
    (ReducedMappingCone.basepoint (ganeaMap X x₀ 0) (ganeaMap_basepoint X x₀ 0))
    (fun x ↦ by
      classical
      change (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2) h,
        firstHalf_zero, ReducedMappingCone.mkCyl_zero])
    (fun x ↦ by
      classical
      change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = _
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num : ¬ (((1 : I) : ℝ) ≤ 1 / 2)),
        secondHalf_one, symm_one]
      exact (congrArg (ReducedMappingCone.mkBase _ _) (ReducedCone.mk_zero x₀ x)).trans
        (ReducedMappingCone.mkBase_basepoint _ _))
    (fun t ↦ by
      classical
      change (if (t : ℝ) ≤ 1 / 2 then _ else _) = _
      split_ifs
      · exact ReducedMappingCone.mkCyl_basepoint (ganeaMap X x₀ 0)
          (ganeaMap_basepoint X x₀ 0) _
      · exact (congrArg (ReducedMappingCone.mkBase _ _) (ReducedCone.mk_basepoint x₀ _)).trans
          (ReducedMappingCone.mkBase_basepoint _ _))

/-- Evaluation of `ganeaCofiberZeroInvFun` at the basepoint. -/
@[simp, grind =] theorem ganeaCofiberZeroInvFun_basepoint (X : Type*) [TopologicalSpace X]
    (x₀ : X) :
    ganeaCofiberZeroInvFun X x₀ (ReducedSuspension.basepoint x₀) =
      ReducedMappingCone.basepoint (ganeaMap X x₀ 0) (ganeaMap_basepoint X x₀ 0) := by
  dsimp only [ganeaCofiberZeroInvFun]; exact ReducedSuspension.lift_basepoint _ _ _ _ _

/-- Evaluation of `ganeaCofiberZeroInvFun` on `ReducedSuspension.mk x₀ (t, x)`. -/
@[simp, grind =] theorem ganeaCofiberZeroInvFun_mk (X : Type*) [TopologicalSpace X] (x₀ : X)
    (t : I) (x : X) :
    ganeaCofiberZeroInvFun X x₀ (ReducedSuspension.mk x₀ (t, x)) =
      @ite _ ((t : ℝ) ≤ 1 / 2) (Classical.propDecidable _)
        (ReducedMappingCone.mkCyl (ganeaMap X x₀ 0) (ganeaMap_basepoint X x₀ 0)
          (firstHalf t, x))
        (ReducedMappingCone.mkBase (ganeaMap X x₀ 0) (ganeaMap_basepoint X x₀ 0)
          ((ReducedCone.mk x₀ (σ (secondHalf t), x) : ReducedCone X x₀) :
            ganeaSpace X x₀ 0)) := by
  dsimp only [ganeaCofiberZeroInvFun]; exact ReducedSuspension.lift_mk _ _ _ _ _ (t, x)

private def ganeaCofiberZeroDeformCyl (X : Type*) [TopologicalSpace X] (x₀ : X) :
    C(I × (I × X), ReducedMappingCone (ReducedCone.incl x₀) (ReducedCone.incl_basepoint x₀)) := by
  classical
  let q₀ := ReducedCone.incl x₀
  let hq₀ : q₀ x₀ = ReducedCone.basepoint x₀ := ReducedCone.incl_basepoint x₀
  exact ⟨fun sp ↦
    if (2 - (sp.1 : ℝ)) * (sp.2.1 : ℝ) ≤ 1 then
      ReducedMappingCone.mkCyl q₀ hq₀
        (projIcc 0 1 zero_le_one ((2 - (sp.1 : ℝ)) * (sp.2.1 : ℝ)), sp.2.2)
    else
      ReducedMappingCone.mkBase q₀ hq₀ (ReducedCone.mk x₀
        (projIcc 0 1 zero_le_one (2 * (1 - (sp.2.1 : ℝ)) + (sp.1 : ℝ)), sp.2.2)),
    Continuous.if_le
      ((ReducedMappingCone.mkCyl q₀ hq₀).continuous.comp
        ((by fun_prop : Continuous fun sp : I × (I × X) ↦
          projIcc 0 1 zero_le_one ((2 - (sp.1 : ℝ)) * (sp.2.1 : ℝ))).prodMk
          (continuous_snd.comp continuous_snd)))
      ((ReducedMappingCone.mkBase q₀ hq₀).continuous.comp
        ((ReducedCone.mk x₀).continuous.comp
          ((by fun_prop : Continuous fun sp : I × (I × X) ↦
            projIcc 0 1 zero_le_one (2 * (1 - (sp.2.1 : ℝ)) + (sp.1 : ℝ))).prodMk
            (continuous_snd.comp continuous_snd))))
      (by fun_prop) continuous_const
      fun sp hsp ↦ by
        rw [clamp_one _ (le_of_eq hsp.symm),
          clamp_one _ (by nlinarith [sp.1.2.1, sp.1.2.2, sp.2.1.2.1, sp.2.1.2.2, hsp]),
          ReducedMappingCone.mkCyl_one]; rfl⟩

private def ganeaCofiberZeroDeformBase (X : Type*) [TopologicalSpace X] (x₀ : X) :
    C(I × ReducedCone X x₀,
      ReducedMappingCone (ReducedCone.incl x₀) (ReducedCone.incl_basepoint x₀)) :=
  let q₀ := ReducedCone.incl x₀
  let hq₀ : q₀ x₀ = ReducedCone.basepoint x₀ := ReducedCone.incl_basepoint x₀
  let bp := ReducedMappingCone.basepoint q₀ hq₀
  ReducedCone.liftProd (x₀ := x₀)
    ⟨fun sp : I × (I × X) ↦ ReducedMappingCone.mkBase q₀ hq₀
        (ReducedCone.mk x₀ (projIcc 0 1 zero_le_one ((sp.1 : ℝ) * (sp.2.1 : ℝ)), sp.2.2)),
      (ReducedMappingCone.mkBase q₀ hq₀).continuous.comp
        ((ReducedCone.mk x₀).continuous.comp
          ((by fun_prop : Continuous fun sp : I × (I × X) ↦
            projIcc 0 1 zero_le_one ((sp.1 : ℝ) * (sp.2.1 : ℝ))).prodMk
            (continuous_snd.comp continuous_snd)))⟩
    (ContinuousMap.const I bp)
    (fun s x ↦ by
      change ReducedMappingCone.mkBase q₀ hq₀
        (ReducedCone.mk x₀ (projIcc _ _ _ ((s : ℝ) * 0), x)) = bp
      rw [mul_zero, clamp_zero _ le_rfl, ReducedCone.mk_zero,
        ReducedMappingCone.mkBase_basepoint])
    (fun s t ↦ by
      change ReducedMappingCone.mkBase q₀ hq₀ (ReducedCone.mk x₀ (_, x₀)) = bp
      rw [ReducedCone.mk_basepoint, ReducedMappingCone.mkBase_basepoint])

private theorem ganeaCofiberZeroLeftInv (X : Type*) [TopologicalSpace X] (x₀ : X) :
    let q₀ := ReducedCone.incl x₀
    let hq₀ : q₀ x₀ = ReducedCone.basepoint x₀ := ReducedCone.incl_basepoint x₀
    let invCone : C(ReducedSuspension X x₀, ReducedMappingCone q₀ hq₀) :=
      ganeaCofiberZeroInvFun X x₀
    (invCone.comp (ReducedMappingCone.pinch q₀ hq₀)).HomotopicRel
      (.id (ReducedMappingCone q₀ hq₀)) {ReducedMappingCone.basepoint q₀ hq₀} := by
  classical
  let q₀ := ReducedCone.incl x₀
  let hq₀ : q₀ x₀ = ReducedCone.basepoint x₀ := ReducedCone.incl_basepoint x₀
  let bp := ReducedMappingCone.basepoint q₀ hq₀
  let invCone : C(ReducedSuspension X x₀, ReducedMappingCone q₀ hq₀) :=
    ganeaCofiberZeroInvFun X x₀
  have hinvCone (t : I) (x : X) :
      invCone (ReducedSuspension.mk x₀ (t, x)) =
        @ite _ ((t : ℝ) ≤ 1 / 2) (Classical.propDecidable _)
          (ReducedMappingCone.mkCyl q₀ hq₀ (firstHalf t, x))
          (ReducedMappingCone.mkBase q₀ hq₀ (ReducedCone.mk x₀ (σ (secondHalf t), x))) :=
    ganeaCofiberZeroInvFun_mk X x₀ t x
  let deformCyl := ganeaCofiberZeroDeformCyl X x₀
  let deformBase := ganeaCofiberZeroDeformBase X x₀
  have h0 (s : I) (x : X) :
      deformCyl (s, (0, x)) = deformBase (s, ReducedCone.basepoint x₀) := by
    dsimp only [deformCyl, deformBase, ganeaCofiberZeroDeformCyl, ganeaCofiberZeroDeformBase]
    have h0le : (2 - (s : ℝ)) * ((0 : I) : ℝ) ≤ 1 := by simp
    change (if (2 - (s : ℝ)) * ((0 : I) : ℝ) ≤ 1 then _ else _) = _
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h0le h]
    change ReducedMappingCone.mkCyl q₀ hq₀ (projIcc _ _ _ ((2 - (s : ℝ)) * 0), x) = _
    rw [ReducedCone.liftProd_basepoint, ContinuousMap.const_apply,
      show (2 - (s : ℝ)) * 0 = 0 by ring, clamp_zero _ le_rfl, ReducedMappingCone.mkCyl_zero]
  have h1 (s : I) (x : X) : deformCyl (s, (1, x)) = deformBase (s, q₀ x) := by
    dsimp only [deformCyl, deformBase, ganeaCofiberZeroDeformCyl, ganeaCofiberZeroDeformBase]
    change (if (2 - (s : ℝ)) * ((1 : I) : ℝ) ≤ 1 then _ else _) = _
    rcases eq_or_lt_of_le s.2.2 with hs1 | hs1
    · obtain rfl : s = 1 := Subtype.ext hs1
      have h1le : (2 - ((1 : I) : ℝ)) * ((1 : I) : ℝ) ≤ 1 := by norm_num
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1le h, clamp_one _ (by norm_num),
        ReducedMappingCone.mkCyl_one, ReducedCone.incl_apply, ReducedCone.liftProd_mk]
      change ReducedMappingCone.mkBase q₀ hq₀ (ReducedCone.mk x₀ (1, x)) =
        ReducedMappingCone.mkBase q₀ hq₀ (ReducedCone.mk x₀ (projIcc _ _ _ ((1 : ℝ) * 1), x))
      rw [mul_one, clamp_one _ le_rfl]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by simp; linarith), ReducedCone.incl_apply,
        ReducedCone.liftProd_mk]
      have hs : projIcc 0 1 zero_le_one (2 * (1 - ((1 : I) : ℝ)) + (s : ℝ)) = s :=
        Subtype.ext (by rw [coe_projIcc, Set.Icc.coe_one]; simp [s.2.1, s.2.2])
      have hs' : projIcc 0 1 zero_le_one ((s : ℝ) * ((1 : I) : ℝ)) = s :=
        Subtype.ext (by rw [coe_projIcc, Set.Icc.coe_one]; simp [s.2.1, s.2.2])
      change ReducedMappingCone.mkBase q₀ hq₀ (ReducedCone.mk x₀ (_, x)) =
        ReducedMappingCone.mkBase q₀ hq₀ (ReducedCone.mk x₀ (_, x)); rw [hs, hs']
  have hx (s t : I) : deformCyl (s, (t, x₀)) = deformBase (s, ReducedCone.basepoint x₀) := by
    dsimp only [deformCyl, deformBase, ganeaCofiberZeroDeformCyl, ganeaCofiberZeroDeformBase]
    change (if (2 - (s : ℝ)) * (t : ℝ) ≤ 1 then _ else _) = _
    rw [ReducedCone.liftProd_basepoint, ContinuousMap.const_apply]
    split_ifs
    · exact ReducedMappingCone.mkCyl_basepoint q₀ hq₀ _
    · rw [ReducedCone.mk_basepoint, ReducedMappingCone.mkBase_basepoint]
  refine ⟨{
    toContinuousMap := ReducedMappingCone.liftProd (hf := hq₀) deformCyl deformBase h0 h1 hx
    map_zero_left c := by
      induction c using ReducedMappingCone.ind with
      | cyl p =>
        rcases p with ⟨t, x⟩
        change (ReducedMappingCone.liftProd (hf := hq₀) deformCyl deformBase h0 h1 hx)
            (0, ReducedMappingCone.mkCyl q₀ hq₀ (t, x)) =
          invCone (ReducedMappingCone.pinch q₀ hq₀ (ReducedMappingCone.mkCyl q₀ hq₀ (t, x)))
        rw [ReducedMappingCone.liftProd_mkCyl, ReducedMappingCone.pinch_mkCyl, hinvCone]
        dsimp only [deformCyl, ganeaCofiberZeroDeformCyl]
        change (if (2 - (0 : ℝ)) * (t : ℝ) ≤ 1 then _ else _) = if (t : ℝ) ≤ 1 / 2 then _ else _
        rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith) h,
            ite_eq_left_iff.mpr fun h ↦ absurd ht h, firstHalf_def]
          change ReducedMappingCone.mkCyl q₀ hq₀ (projIcc _ _ _ ((2 - 0) * t), x) =
            ReducedMappingCone.mkCyl q₀ hq₀ (projIcc _ _ _ (2 * t), x); rw [sub_zero]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
            ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht), secondHalf_def]
          refine congrArg (ReducedMappingCone.mkBase q₀ hq₀)
            (congrArg (fun u ↦ ReducedCone.mk x₀ (u, x)) (Subtype.ext ?_))
          rw [Set.Icc.coe_zero, add_zero, coe_symm_eq, coe_projIcc, coe_projIcc,
            min_eq_right (by linarith), max_eq_right (by linarith [t.2.2]),
            min_eq_right (by linarith [t.2.2]), max_eq_right (by linarith)]; ring
      | base y =>
        change (ReducedMappingCone.liftProd (hf := hq₀) deformCyl deformBase h0 h1 hx)
            (0, ReducedMappingCone.mkBase q₀ hq₀ y) =
          invCone (ReducedMappingCone.pinch q₀ hq₀ (ReducedMappingCone.mkBase q₀ hq₀ y))
        rw [ReducedMappingCone.liftProd_mkBase, ReducedMappingCone.pinch_mkBase]
        change deformBase (0, y) = ganeaCofiberZeroInvFun X x₀ (ReducedSuspension.basepoint x₀)
        rw [ganeaCofiberZeroInvFun_basepoint]
        induction y with | hmk p =>
        dsimp only [deformBase, ganeaCofiberZeroDeformBase]; rw [ReducedCone.liftProd_mk]
        change ReducedMappingCone.mkBase q₀ hq₀
          (ReducedCone.mk x₀ (projIcc _ _ _ ((0 : ℝ) * p.1), p.2)) = bp
        rw [zero_mul, clamp_zero _ le_rfl, ReducedCone.mk_zero,
          ReducedMappingCone.mkBase_basepoint]
    map_one_left c := by
      induction c using ReducedMappingCone.ind with
      | cyl p =>
        rcases p with ⟨t, x⟩
        change (ReducedMappingCone.liftProd (hf := hq₀) deformCyl deformBase h0 h1 hx)
            (1, ReducedMappingCone.mkCyl q₀ hq₀ (t, x)) = ReducedMappingCone.mkCyl q₀ hq₀ (t, x)
        rw [ReducedMappingCone.liftProd_mkCyl]; dsimp only [deformCyl, ganeaCofiberZeroDeformCyl]
        change (if (2 - (1 : ℝ)) * (t : ℝ) ≤ 1 then _ else _) = _
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [t.2.2]) h]
        change ReducedMappingCone.mkCyl q₀ hq₀ (projIcc _ _ _ ((2 - 1) * t), x) = _
        rw [show (2 - (1 : ℝ)) * (t : ℝ) = (t : ℝ) by ring, clamp_eq _ t.2.1 t.2.2]
      | base y =>
        change (ReducedMappingCone.liftProd (hf := hq₀) deformCyl deformBase h0 h1 hx)
            (1, ReducedMappingCone.mkBase q₀ hq₀ y) = ReducedMappingCone.mkBase q₀ hq₀ y
        rw [ReducedMappingCone.liftProd_mkBase]
        induction y with | hmk p =>
        dsimp only [deformBase, ganeaCofiberZeroDeformBase]; rw [ReducedCone.liftProd_mk]
        change ReducedMappingCone.mkBase q₀ hq₀
          (ReducedCone.mk x₀ (projIcc _ _ _ ((1 : ℝ) * p.1), p.2)) = _
        rw [one_mul, clamp_eq _ p.1.2.1 p.1.2.2]
    prop' s c hc := by
      rw [mem_singleton_iff.mp hc]
      change (ReducedMappingCone.liftProd (hf := hq₀) deformCyl deformBase h0 h1 hx) (s, bp) =
        invCone (ReducedMappingCone.pinch q₀ hq₀ bp)
      rw [ReducedMappingCone.liftProd_basepoint, ReducedMappingCone.pinch_basepoint]
      dsimp only [deformBase, ganeaCofiberZeroDeformBase]
      rw [ReducedCone.liftProd_basepoint, ContinuousMap.const_apply]
      exact (ganeaCofiberZeroInvFun_basepoint X x₀).symm }⟩

private theorem ganeaCofiberZeroRightInv (X : Type*) [TopologicalSpace X] (x₀ : X) :
    let q₀ := ReducedCone.incl x₀
    let hq₀ : q₀ x₀ = ReducedCone.basepoint x₀ := ReducedCone.incl_basepoint x₀
    let invCone : C(ReducedSuspension X x₀, ReducedMappingCone q₀ hq₀) :=
      ganeaCofiberZeroInvFun X x₀
    ((ReducedMappingCone.pinch q₀ hq₀).comp invCone).HomotopicRel
      (.id (ReducedSuspension X x₀)) {ReducedSuspension.basepoint x₀} := by
  classical
  let q₀ := ReducedCone.incl x₀
  let hq₀ : q₀ x₀ = ReducedCone.basepoint x₀ := ReducedCone.incl_basepoint x₀
  let bpS := ReducedSuspension.basepoint x₀
  let invCone : C(ReducedSuspension X x₀, ReducedMappingCone q₀ hq₀) :=
    ganeaCofiberZeroInvFun X x₀
  have hinvCone (t : I) (x : X) :
      invCone (ReducedSuspension.mk x₀ (t, x)) =
        @ite _ ((t : ℝ) ≤ 1 / 2) (Classical.propDecidable _)
          (ReducedMappingCone.mkCyl q₀ hq₀ (firstHalf t, x))
          (ReducedMappingCone.mkBase q₀ hq₀ (ReducedCone.mk x₀ (σ (secondHalf t), x))) :=
    ganeaCofiberZeroInvFun_mk X x₀ t x
  let K : C(I × (I × X), ReducedSuspension X x₀) :=
    ⟨fun sp ↦ ReducedSuspension.mk x₀
        (projIcc 0 1 zero_le_one ((2 - (sp.1 : ℝ)) * (sp.2.1 : ℝ)), sp.2.2),
      (ReducedSuspension.mk x₀).continuous.comp
        ((by fun_prop : Continuous fun sp : I × (I × X) ↦
          projIcc 0 1 zero_le_one ((2 - (sp.1 : ℝ)) * (sp.2.1 : ℝ))).prodMk
          (continuous_snd.comp continuous_snd))⟩
  have hK0 (s : I) (x : X) : K (s, (0, x)) = ContinuousMap.const I bpS s := by
    change ReducedSuspension.mk x₀ (projIcc 0 1 zero_le_one ((2 - (s : ℝ)) * 0), x) = bpS
    rw [mul_zero, clamp_zero _ le_rfl, ReducedSuspension.mk_zero]
  have hK1 (s : I) (x : X) : K (s, (1, x)) = ContinuousMap.const I bpS s := by
    change ReducedSuspension.mk x₀ (projIcc 0 1 zero_le_one ((2 - (s : ℝ)) * 1), x) = bpS
    rw [mul_one, clamp_one _ (by linarith [s.2.2]), ReducedSuspension.mk_one]
  have hKx (s t : I) : K (s, (t, x₀)) = ContinuousMap.const I bpS s :=
    ReducedSuspension.mk_basepoint x₀ _
  refine ⟨{
    toContinuousMap := ReducedSuspension.liftProd (x₀ := x₀) K (ContinuousMap.const I bpS)
      hK0 hK1 hKx
    map_zero_left c := by
      induction c with | hmk p =>
      rcases p with ⟨t, x⟩
      change (ReducedSuspension.liftProd (x₀ := x₀) K _ hK0 hK1 hKx)
          (0, ReducedSuspension.mk x₀ (t, x)) =
        ReducedMappingCone.pinch q₀ hq₀ (invCone (ReducedSuspension.mk x₀ (t, x)))
      rw [ReducedSuspension.liftProd_mk, hinvCone]; dsimp only [K]
      change ReducedSuspension.mk x₀
          (projIcc 0 1 zero_le_one ((2 - (0 : ℝ)) * (t : ℝ)), x) =
        ReducedMappingCone.pinch q₀ hq₀ (if (t : ℝ) ≤ 1 / 2 then _ else _)
      rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, ReducedMappingCone.pinch_mkCyl,
          firstHalf_def, sub_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht),
          ReducedMappingCone.pinch_mkBase, ← ReducedSuspension.mk_one x₀ x,
          clamp_one _ (by linarith)]
    map_one_left c := by
      induction c with | hmk p =>
      rcases p with ⟨t, x⟩
      change (ReducedSuspension.liftProd (x₀ := x₀) K _ hK0 hK1 hKx)
          (1, ReducedSuspension.mk x₀ (t, x)) = ReducedSuspension.mk x₀ (t, x)
      rw [ReducedSuspension.liftProd_mk]; dsimp only [K]
      change ReducedSuspension.mk x₀ (projIcc 0 1 zero_le_one ((2 - (1 : ℝ)) * (t : ℝ)), x) = _
      rw [show (2 - (1 : ℝ)) * (t : ℝ) = (t : ℝ) by ring, clamp_eq _ t.2.1 t.2.2]
    prop' s c hc := by
      rw [mem_singleton_iff.mp hc]
      change (ReducedSuspension.liftProd (x₀ := x₀) K _ hK0 hK1 hKx) (s, bpS) =
        ReducedMappingCone.pinch q₀ hq₀ (invCone bpS)
      rw [ReducedSuspension.liftProd_basepoint, ContinuousMap.const_apply]
      change bpS = ReducedMappingCone.pinch _ _ (ganeaCofiberZeroInvFun X x₀ bpS)
      rw [ganeaCofiberZeroInvFun_basepoint, ReducedMappingCone.pinch_basepoint] }⟩

/-- Explicit pointed homotopy equivalence `C_0 X ≃_* Σ(X, x₀)` collapsing the contractible
reduced cone `G_0 X = ReducedCone X x₀` along `ReducedMappingCone.pinch`. -/
def ganeaCofiberZeroEquivReducedSuspension (X : Type*) [TopologicalSpace X] (x₀ : X) :
    PointedHomotopyEquiv (ganeaCofiber X x₀ 0)
      (ReducedMappingCone.basepoint (ganeaMap X x₀ 0) (ganeaMap_basepoint X x₀ 0))
      (ReducedSuspension X x₀) (ReducedSuspension.basepoint x₀) where
  toFun := ReducedMappingCone.pinch (ganeaMap X x₀ 0) (ganeaMap_basepoint X x₀ 0)
  map_basepoint_toFun := ReducedMappingCone.pinch_basepoint _ _
  invFun := ganeaCofiberZeroInvFun X x₀
  map_basepoint_invFun := ganeaCofiberZeroInvFun_basepoint X x₀
  left_inv := ganeaCofiberZeroLeftInv X x₀
  right_inv := ganeaCofiberZeroRightInv X x₀

end GaneaTower

/-! ### 3. Iterated fiber inclusions, Ganea retractions, and inductive cocategory -/

section Indcocat

/-- Iterated fiber inclusion `ι_m^n : C(G_n X, G_m X)` for `m ≤ n`. -/
def ganeaIterIncl (X : Type*) [TopologicalSpace X] (x₀ : X) (m : ℕ) :
    ∀ (n : ℕ), m ≤ n → C(ganeaSpace X x₀ n, ganeaSpace X x₀ m)
  | 0, h => (Nat.le_zero.mp h).symm ▸ ContinuousMap.id _
  | n + 1, h =>
    if hm : m = n + 1 then hm ▸ ContinuousMap.id _
    else (ganeaIterIncl X x₀ m n (Nat.le_of_lt_succ (lt_of_le_of_ne h hm))).comp
      (ganeaFiberIncl X x₀ n)

/-- `ganeaIterIncl X x₀ m n h` preserves the canonical Ganea basepoint. -/
@[simp, grind =] theorem ganeaIterIncl_basepoint (X : Type*) [TopologicalSpace X] (x₀ : X)
    (m : ℕ) : ∀ (n : ℕ) (h : m ≤ n),
      ganeaIterIncl X x₀ m n h (ganeaBasepoint X x₀ n) = ganeaBasepoint X x₀ m
  | 0, h => by obtain rfl := Nat.le_zero.mp h; rfl
  | n + 1, h => by
    rw [ganeaIterIncl]
    split_ifs with hm
    · subst hm; rfl
    · rw [ContinuousMap.comp_apply, ganeaFiberIncl_basepoint, ganeaIterIncl_basepoint]

/-- Identity law `ι_m^m = id` for iterated Ganea fiber inclusions. -/
@[simp, grind =] theorem ganeaIterIncl_refl (X : Type*) [TopologicalSpace X] (x₀ : X) (m : ℕ) :
    ganeaIterIncl X x₀ m m le_rfl = ContinuousMap.id _ := by
  cases m <;> simp [ganeaIterIncl]

/-- Step-1 identity `ι_n^{n+1} = ι_{n+1}`. -/
@[simp, grind =] theorem ganeaIterIncl_succ_self (X : Type*) [TopologicalSpace X] (x₀ : X)
    (n : ℕ) :
    ganeaIterIncl X x₀ n (n + 1) (Nat.le_succ n) = ganeaFiberIncl X x₀ n := by
  rw [ganeaIterIncl]
  split_ifs with hm
  · exact absurd hm (Nat.ne_of_lt (Nat.lt_succ_self n))
  · rw [ganeaIterIncl_refl, ContinuousMap.id_comp]

/-- Inductive step formula for `ganeaIterIncl X x₀ m (n + 1)`. -/
theorem ganeaIterIncl_succ (X : Type*) [TopologicalSpace X] (x₀ : X) {m n : ℕ} (h : m ≤ n) :
    ganeaIterIncl X x₀ m (n + 1) (Nat.le_succ_of_le h) =
      (ganeaIterIncl X x₀ m n h).comp (ganeaFiberIncl X x₀ n) := by
  rw [ganeaIterIncl]
  split_ifs with hm
  · exact absurd hm (Nat.ne_of_lt (Nat.lt_succ_of_le h))
  · rfl

/-- Transitivity law `ι_m^k ∘ ι_k^n = ι_m^n` for iterated Ganea fiber inclusions. -/
theorem ganeaIterIncl_trans (X : Type*) [TopologicalSpace X] (x₀ : X) {m k : ℕ}
    (h₁ : m ≤ k) :
    ∀ {n : ℕ} (h₂ : k ≤ n),
      (ganeaIterIncl X x₀ m k h₁).comp (ganeaIterIncl X x₀ k n h₂) =
        ganeaIterIncl X x₀ m n (h₁.trans h₂)
  | n, h₂ => by
    rcases eq_or_lt_of_le h₂ with rfl | hlt
    · rw [ganeaIterIncl_refl, ContinuousMap.comp_id]
    · cases n with
      | zero => exact absurd hlt (Nat.not_lt_zero _)
      | succ n =>
        have hk : k ≤ n := Nat.lt_succ_iff.mp hlt
        rw [ganeaIterIncl_succ X x₀ hk, ganeaIterIncl_succ X x₀ (h₁.trans hk),
          ← ContinuousMap.comp_assoc, ganeaIterIncl_trans X x₀ h₁ hk]

/-- Strict compatibility `ι_m^n ∘ q_n = q_m` with the Ganea maps. -/
@[simp, grind =] theorem ganeaIterIncl_comp_ganeaMap (X : Type*) [TopologicalSpace X] (x₀ : X)
    {m : ℕ} : ∀ {n : ℕ} (h : m ≤ n),
      (ganeaIterIncl X x₀ m n h).comp (ganeaMap X x₀ n) = ganeaMap X x₀ m
  | 0, h => by obtain rfl := Nat.le_zero.mp h; rw [ganeaIterIncl_refl, ContinuousMap.id_comp]
  | n + 1, h => by
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [ganeaIterIncl_refl, ContinuousMap.id_comp]
    · have hm : m ≤ n := Nat.lt_succ_iff.mp hlt
      rw [ganeaIterIncl_succ X x₀ hm, ContinuousMap.comp_assoc, ganeaFiberIncl_comp_ganeaMap,
        ganeaIterIncl_comp_ganeaMap X x₀ hm]

/-- Predicate asserting that `r : BasedMap (ganeaSpace X x₀ n) X (ganeaBasepoint X x₀ n) x₀`
is a pointed homotopy retraction of `q_n : X → G_n X`, i.e., `r ∘ q_n ≃_* id_X` relative to
`{x₀}`. -/
@[expose] def IsGaneaRetraction (X : Type*) [TopologicalSpace X] (x₀ : X) (n : ℕ)
    (r : BasedMap (ganeaSpace X x₀ n) X (ganeaBasepoint X x₀ n) x₀) : Prop :=
  (r.1.comp (ganeaMap X x₀ n)).HomotopicRel (ContinuousMap.id X) {x₀}

/-- Definitional unfolding of `IsGaneaRetraction`. -/
@[simp, grind =] theorem isGaneaRetraction_iff (X : Type*) [TopologicalSpace X] (x₀ : X) (n : ℕ)
    (r : BasedMap (ganeaSpace X x₀ n) X (ganeaBasepoint X x₀ n) x₀) :
    IsGaneaRetraction X x₀ n r ↔
      (r.1.comp (ganeaMap X x₀ n)).HomotopicRel (ContinuousMap.id X) {x₀} :=
  Iff.rfl

/-- Predicate asserting that the `n`-th Ganea map `q_n : X → G_n X` admits a pointed homotopy
retraction. -/
@[expose] def HasGaneaRetraction (X : Type*) [TopologicalSpace X] (x₀ : X) (n : ℕ) : Prop :=
  ∃ r : BasedMap (ganeaSpace X x₀ n) X (ganeaBasepoint X x₀ n) x₀,
    IsGaneaRetraction X x₀ n r

/-- Definitional unfolding of `HasGaneaRetraction`. -/
theorem hasGaneaRetraction_iff (X : Type*) [TopologicalSpace X] (x₀ : X) (n : ℕ) :
    HasGaneaRetraction X x₀ n ↔
      ∃ r : BasedMap (ganeaSpace X x₀ n) X (ganeaBasepoint X x₀ n) x₀,
        (r.1.comp (ganeaMap X x₀ n)).HomotopicRel (ContinuousMap.id X) {x₀} :=
  Iff.rfl

/-- Monotonicity of `HasGaneaRetraction`: any pointed homotopy retraction at stage `m` pulls back
along `ι_m^n` to a pointed homotopy retraction at any stage `n ≥ m`. -/
theorem HasGaneaRetraction.mono {X : Type*} [TopologicalSpace X] {x₀ : X} {m n : ℕ}
    (hmn : m ≤ n) (h : HasGaneaRetraction X x₀ m) :
    HasGaneaRetraction X x₀ n := by
  obtain ⟨r, hr⟩ := h
  refine ⟨⟨r.1.comp (ganeaIterIncl X x₀ m n hmn), ?_⟩, ?_⟩
  · rw [ContinuousMap.comp_apply, ganeaIterIncl_basepoint, r.2]
  · simpa only [isGaneaRetraction_iff, ContinuousMap.comp_assoc, ganeaIterIncl_comp_ganeaMap]
      using hr

/-- Extended natural-number inductive cocategory `indcocatENat X x₀ : ℕ∞`, defined as the
infimum of stages `n : ℕ` for which `q_n` admits a pointed homotopy retraction (`⊤` if none
exist). -/
def indcocatENat (X : Type*) [TopologicalSpace X] (x₀ : X) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : HasGaneaRetraction X x₀ n), (n : ℕ∞)

/-- Definitional formula for `indcocatENat X x₀`. -/
theorem indcocatENat_def (X : Type*) [TopologicalSpace X] (x₀ : X) :
    indcocatENat X x₀ = ⨅ (n : ℕ) (_ : HasGaneaRetraction X x₀ n), (n : ℕ∞) := by
  rw [indcocatENat]

/-- Predicate asserting that `(X, x₀)` has finite inductive cocategory, i.e., `q_n` admits a
pointed homotopy retraction for some `n : ℕ`. -/
@[expose] def HasFiniteIndcocat (X : Type*) [TopologicalSpace X] (x₀ : X) : Prop :=
  ∃ n : ℕ, HasGaneaRetraction X x₀ n

/-- Definitional unfolding of `HasFiniteIndcocat X x₀`. -/
theorem hasFiniteIndcocat_iff (X : Type*) [TopologicalSpace X] (x₀ : X) :
    HasFiniteIndcocat X x₀ ↔ ∃ n : ℕ, HasGaneaRetraction X x₀ n := Iff.rfl

/-- Natural-number inductive cocategory `indcocat X x₀ : ℕ` (`(indcocatENat X x₀).toNat`,
returning `0` when `¬ HasFiniteIndcocat X x₀`). -/
def indcocat (X : Type*) [TopologicalSpace X] (x₀ : X) : ℕ :=
  (indcocatENat X x₀).toNat

/-- Definitional formula for `indcocat X x₀`. -/
theorem indcocat_def (X : Type*) [TopologicalSpace X] (x₀ : X) :
    indcocat X x₀ = (indcocatENat X x₀).toNat := by
  rw [indcocat]

/-- Characterization of `indcocatENat X x₀ = ⊤`. -/
theorem indcocatENat_eq_top_iff (X : Type*) [TopologicalSpace X] (x₀ : X) :
    indcocatENat X x₀ = ⊤ ↔ ¬ HasFiniteIndcocat X x₀ := by
  constructor
  · intro h ⟨n, hn⟩
    have hle : indcocatENat X x₀ ≤ (n : ℕ∞) := iInf₂_le n hn
    rw [h] at hle; exact (ENat.natCast_lt_top n).not_ge hle
  · exact fun h ↦ iInf_eq_top.mpr fun n ↦ iInf_eq_top.mpr fun hn ↦ False.elim (h ⟨n, hn⟩)

/-- Characterization of `indcocatENat X x₀ ≠ ⊤`. -/
theorem indcocatENat_ne_top_iff (X : Type*) [TopologicalSpace X] (x₀ : X) :
    indcocatENat X x₀ ≠ ⊤ ↔ HasFiniteIndcocat X x₀ := by
  rw [ne_eq, indcocatENat_eq_top_iff, not_not]

/-- Characterization of `indcocatENat X x₀ < ⊤`. -/
theorem indcocatENat_lt_top_iff (X : Type*) [TopologicalSpace X] (x₀ : X) :
    indcocatENat X x₀ < ⊤ ↔ HasFiniteIndcocat X x₀ := by
  rw [lt_top_iff_ne_top, indcocatENat_ne_top_iff]

/-- `indcocatENat X x₀ ≤ n` iff `q_n` admits a pointed homotopy retraction. -/
theorem indcocatENat_le_coe_iff (X : Type*) [TopologicalSpace X] (x₀ : X) (n : ℕ) :
    indcocatENat X x₀ ≤ (n : ℕ∞) ↔ HasGaneaRetraction X x₀ n := by
  constructor
  · intro h
    have hfin : HasFiniteIndcocat X x₀ :=
      (indcocatENat_lt_top_iff X x₀).1 (h.trans_lt (ENat.natCast_lt_top n))
    classical
    let m₀ : ℕ := Nat.find hfin
    have hm₀_le : (m₀ : ℕ∞) ≤ indcocatENat X x₀ :=
      le_iInf₂ fun m hm ↦ Nat.cast_le.mpr (Nat.find_min' hfin hm)
    exact (Nat.find_spec hfin).mono (Nat.cast_le.mp (hm₀_le.trans h))
  · exact fun h ↦ iInf₂_le n h

/-- Exact characterization of `indcocatENat X x₀ = n`. -/
theorem indcocatENat_eq_coe_iff (X : Type*) [TopologicalSpace X] (x₀ : X) (n : ℕ) :
    indcocatENat X x₀ = (n : ℕ∞) ↔
      HasGaneaRetraction X x₀ n ∧ ∀ m < n, ¬ HasGaneaRetraction X x₀ m := by
  constructor
  · intro h
    refine ⟨(indcocatENat_le_coe_iff X x₀ n).1 h.le, fun m hm hret ↦ ?_⟩
    have hle : indcocatENat X x₀ ≤ (m : ℕ∞) := iInf₂_le m hret
    rw [h, Nat.cast_le] at hle; exact hm.not_ge hle
  · rintro ⟨hn, hmin⟩
    exact le_antisymm (iInf₂_le n hn)
      (le_iInf₂ fun m hm ↦ Nat.cast_le.mpr (not_lt.mp fun hlt ↦ hmin m hlt hm))

/-- Under `HasFiniteIndcocat X x₀`, `(indcocat X x₀ : ℕ∞) = indcocatENat X x₀`. -/
theorem coe_indcocat_eq_of_hasFiniteIndcocat {X : Type*} [TopologicalSpace X] {x₀ : X}
    (h : HasFiniteIndcocat X x₀) :
    (indcocat X x₀ : ℕ∞) = indcocatENat X x₀ := by
  rw [indcocat, ENat.natCast_toNat ((indcocatENat_ne_top_iff X x₀).2 h)]

/-- Guarded bound characterization `indcocat X x₀ ≤ n ↔ HasGaneaRetraction X x₀ n` under
`HasFiniteIndcocat X x₀`. -/
theorem indcocat_le_iff {X : Type*} [TopologicalSpace X] {x₀ : X}
    (h : HasFiniteIndcocat X x₀) (n : ℕ) :
    indcocat X x₀ ≤ n ↔ HasGaneaRetraction X x₀ n := by
  rw [← Nat.cast_le (α := ℕ∞), coe_indcocat_eq_of_hasFiniteIndcocat h,
    indcocatENat_le_coe_iff]

/-- Under `HasFiniteIndcocat X x₀`, `q_{indcocat X x₀}` admits a pointed homotopy retraction. -/
theorem hasGaneaRetraction_indcocat {X : Type*} [TopologicalSpace X] {x₀ : X}
    (h : HasFiniteIndcocat X x₀) :
    HasGaneaRetraction X x₀ (indcocat X x₀) :=
  (indcocat_le_iff h (indcocat X x₀)).1 le_rfl

/-- Totalized-value guard: when `¬ HasFiniteIndcocat X x₀`, `indcocat X x₀ = 0`. -/
theorem indcocat_eq_zero_of_not_hasFiniteIndcocat {X : Type*} [TopologicalSpace X] {x₀ : X}
    (h : ¬ HasFiniteIndcocat X x₀) :
    indcocat X x₀ = 0 := by
  rw [indcocat, (indcocatENat_eq_top_iff X x₀).2 h, ENat.toNat_top]

end Indcocat

/-! ### 4. Level-0 characterization, H-space theorem, and separating witnesses -/

section LevelZeroAndHSpace

/-- Level-0 characterization: `q_0 : X → C_* X` admits a pointed homotopy retraction iff `id_X` is
pointed-homotopic to `const x₀` relative to `{x₀}`. -/
theorem hasGaneaRetraction_zero_iff (X : Type*) [TopologicalSpace X]
    (x₀ : X) :
    HasGaneaRetraction X x₀ 0 ↔
      (ContinuousMap.id X).HomotopicRel (ContinuousMap.const X x₀) {x₀} := by
  constructor
  · rintro ⟨r, hr⟩
    have h1 : (r.1.comp (ganeaMap X x₀ 0)).HomotopicRel
        (r.1.comp ((ContinuousMap.const (ReducedCone X x₀) (ReducedCone.basepoint x₀)).comp
          (ReducedCone.incl x₀))) {x₀} :=
      homotopicRel_postcomp r.1
        (homotopicRel_precomp_pt (ReducedCone.incl x₀) (ReducedCone.incl_basepoint x₀)
          (ReducedCone.id_homotopicRel_const X x₀))
    have hconst : r.1.comp ((ContinuousMap.const (ReducedCone X x₀)
        (ReducedCone.basepoint x₀)).comp (ReducedCone.incl x₀)) = ContinuousMap.const X x₀ :=
      ContinuousMap.ext fun _ ↦ r.2
    rw [hconst] at h1
    exact hr.symm.trans h1
  · rintro ⟨H⟩
    let rFun : C(ganeaSpace X x₀ 0, X) :=
      ReducedCone.lift (x₀ := x₀)
        ⟨fun p : I × X ↦ H (σ p.1, p.2),
          H.continuous.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
            continuous_snd)⟩
        x₀
        (fun x ↦ by change H (σ 0, x) = x₀; rw [symm_zero]; exact H.apply_one x)
        (fun t ↦ by
          change H (σ t, x₀) = x₀
          exact (H.prop' (σ t) x₀ (mem_singleton x₀)).trans rfl)
    refine ⟨⟨rFun, ReducedCone.lift_basepoint _ _ _ _⟩, ?_⟩
    have hcomp : rFun.comp (ganeaMap X x₀ 0) = ContinuousMap.id X :=
      ContinuousMap.ext fun x ↦ by
        change H (σ 1, x) = x; rw [symm_one]; exact H.apply_zero x
    rw [isGaneaRetraction_iff, hcomp]; exact .refl _

/-- `indcocatENat X x₀ = 0` iff `id_X` is pointed-homotopic to `const x₀` relative to
`{x₀}`. -/
theorem indcocatENat_eq_zero_iff (X : Type*) [TopologicalSpace X] (x₀ : X) :
    indcocatENat X x₀ = 0 ↔
      (ContinuousMap.id X).HomotopicRel (ContinuousMap.const X x₀) {x₀} := by
  rw [← Nat.cast_zero, indcocatENat_eq_coe_iff,
    hasGaneaRetraction_zero_iff]
  exact ⟨And.left, fun h ↦ ⟨h, fun _ hm ↦ absurd hm (Nat.not_lt_zero _)⟩⟩

private def ganeaStageOneLoop (X : Type*) [TopologicalSpace X] (x₀ : X) :
    C(X, Ω (ganeaCofiber X x₀ 0)
      (ReducedMappingCone.basepoint (ganeaMap X x₀ 0) (ganeaMap_basepoint X x₀ 0))) := by
  classical
  let j₀ := ganeaCofiberIncl X x₀ 0
  let bp₀ := ReducedMappingCone.basepoint (ganeaMap X x₀ 0) (ganeaMap_basepoint X x₀ 0)
  let hj₀ : j₀ (ganeaBasepoint X x₀ 0) = bp₀ := ganeaCofiberIncl_basepoint X x₀ 0
  let conePt (u : I) (x : X) : ganeaSpace X x₀ 0 := ReducedCone.mk x₀ (u, x)
  have hconePt_cont : Continuous fun p : I × X ↦ conePt p.1 p.2 := (ReducedCone.mk x₀).continuous
  let lamFun (x : X) : C(I, ganeaCofiber X x₀ 0) :=
    ⟨fun t ↦
      if (t : ℝ) ≤ 1 / 2 then
        ReducedMappingCone.mkCyl (ganeaMap X x₀ 0) (ganeaMap_basepoint X x₀ 0) (firstHalf t, x)
      else j₀ (conePt (σ (secondHalf t)) x),
      Continuous.if_le
        ((ReducedMappingCone.mkCyl _ _).continuous.comp
          (continuous_firstHalf.prodMk continuous_const))
        (j₀.continuous.comp (hconePt_cont.comp
          ((unitInterval.continuous_symm.comp continuous_secondHalf).prodMk continuous_const)))
        continuous_subtype_val continuous_const
        fun t ht ↦ by
          rw [firstHalf_of_ge_half ht.symm.le, secondHalf_of_le_half ht.le, symm_zero,
            ReducedMappingCone.mkCyl_one]; rfl⟩
  refine ⟨fun x ↦ ⟨lamFun x, ?_, ?_⟩, ?_⟩
  · change (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = bp₀
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2) h,
      firstHalf_zero, ReducedMappingCone.mkCyl_zero]
  · change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = bp₀
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num : ¬ (((1 : I) : ℝ) ≤ 1 / 2)),
      secondHalf_one, symm_one]
    exact (congrArg j₀ (ReducedCone.mk_zero x₀ x)).trans hj₀
  · refine continuous_induced_rng.mpr (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    exact Continuous.if_le
      ((ReducedMappingCone.mkCyl _ _).continuous.comp
        ((continuous_firstHalf.comp continuous_snd).prodMk continuous_fst))
      (j₀.continuous.comp (hconePt_cont.comp
        ((unitInterval.continuous_symm.comp (continuous_secondHalf.comp continuous_snd)).prodMk
          continuous_fst)))
      (continuous_subtype_val.comp continuous_snd) continuous_const
      fun xt hxt ↦ by
        rw [firstHalf_of_ge_half hxt.symm.le, secondHalf_of_le_half hxt.le, symm_zero,
          ReducedMappingCone.mkCyl_one]; rfl

private theorem ganeaStageOneLoop_basepoint (X : Type*) [TopologicalSpace X] (x₀ : X) :
    ganeaStageOneLoop X x₀ x₀ =
      Path.refl (ReducedMappingCone.basepoint (ganeaMap X x₀ 0) (ganeaMap_basepoint X x₀ 0)) := by
  classical
  ext t
  change (if (t : ℝ) ≤ 1 / 2 then _ else _) = _
  split_ifs
  · exact ReducedMappingCone.mkCyl_basepoint _ _ _
  · exact (congrArg (ganeaCofiberIncl X x₀ 0) (ReducedCone.mk_basepoint x₀ _)).trans
      (ganeaCofiberIncl_basepoint X x₀ 0)

private theorem ganeaMap_one_homotopicRel_loopIncl (X : Type*) [TopologicalSpace X] (x₀ : X) :
    (ganeaMap X x₀ 1).HomotopicRel
      ((MappingPathFiber.loopIncl (ganeaCofiberIncl X x₀ 0)
          (ganeaCofiberIncl_basepoint X x₀ 0)).comp
        ⟨fun x ↦ (ganeaStageOneLoop X x₀ x).symm,
          Path.continuous_symm.comp (ganeaStageOneLoop X x₀).continuous⟩) {x₀} := by
  classical
  let j₀ := ganeaCofiberIncl X x₀ 0
  let bp₀ := ReducedMappingCone.basepoint (ganeaMap X x₀ 0) (ganeaMap_basepoint X x₀ 0)
  let hj₀ : j₀ (ganeaBasepoint X x₀ 0) = bp₀ := ganeaCofiberIncl_basepoint X x₀ 0
  let conePt (u : I) (x : X) : ganeaSpace X x₀ 0 := ReducedCone.mk x₀ (u, x)
  have hconePt_cont : Continuous fun p : I × X ↦ conePt p.1 p.2 := (ReducedCone.mk x₀).continuous
  let pathH : C((I × X) × I, ganeaCofiber X x₀ 0) :=
    ⟨fun p ↦
      if 2 * (p.2 : ℝ) ≤ (p.1.1 : ℝ) then
        j₀ (conePt (projIcc 0 1 zero_le_one (1 - (p.1.1 : ℝ) + 2 * (p.2 : ℝ))) p.1.2)
      else
        ReducedMappingCone.mkCyl (ganeaMap X x₀ 0) (ganeaMap_basepoint X x₀ 0)
          (projIcc 0 1 zero_le_one ((2 - 2 * (p.2 : ℝ)) / (2 - (p.1.1 : ℝ))), p.1.2),
      Continuous.if_le
        (j₀.continuous.comp (hconePt_cont.comp
          ((by fun_prop : Continuous fun p : (I × X) × I ↦
            projIcc 0 1 zero_le_one (1 - (p.1.1 : ℝ) + 2 * (p.2 : ℝ))).prodMk
            (continuous_snd.comp continuous_fst))))
        ((ReducedMappingCone.mkCyl _ _).continuous.comp
          ((continuous_projIcc.comp
            ((by fun_prop : Continuous fun p : (I × X) × I ↦ 2 - 2 * (p.2 : ℝ)).div
              (by fun_prop : Continuous fun p : (I × X) × I ↦ 2 - (p.1.1 : ℝ))
              fun p ↦ by linarith [p.1.1.2.2])).prodMk
            (continuous_snd.comp continuous_fst)))
        (by fun_prop) (by fun_prop)
        fun p hp ↦ by
          have h1 : projIcc 0 1 zero_le_one (1 - (p.1.1 : ℝ) + 2 * (p.2 : ℝ)) = 1 :=
            clamp_one _ (by linarith)
          have h2 : projIcc 0 1 zero_le_one ((2 - 2 * (p.2 : ℝ)) / (2 - (p.1.1 : ℝ))) = 1 :=
            clamp_one _ (by rw [le_div_iff₀ (by linarith [p.1.1.2.2])]; linarith)
          rw [h1, h2, ReducedMappingCone.mkCyl_one]; rfl⟩
  let Hfun : C(I × X, ganeaSpace X x₀ 1) :=
    ⟨fun sx ↦
      ⟨(conePt (σ sx.1) sx.2, pathH.curry sx),
        by
          change (if 2 * ((0 : I) : ℝ) ≤ (sx.1 : ℝ) then _ else _) = j₀ (conePt (σ sx.1) sx.2)
          have h0le : 2 * ((0 : I) : ℝ) ≤ (sx.1 : ℝ) := by simp [sx.1.2.1]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h0le h]
          refine congrArg j₀ (congrArg (fun u ↦ conePt u sx.2) (Subtype.ext ?_))
          rw [Set.Icc.coe_zero, mul_zero, add_zero, coe_projIcc, coe_symm_eq,
            min_eq_right (by linarith [sx.1.2.1]), max_eq_right (by linarith [sx.1.2.2])],
        by
          change (if 2 * ((1 : I) : ℝ) ≤ (sx.1 : ℝ) then _ else _) = bp₀
          have h1gt : ¬ 2 * ((1 : I) : ℝ) ≤ (sx.1 : ℝ) := by simp; linarith [sx.1.2.2]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1gt, Set.Icc.coe_one,
            show (2 - 2 * (1 : ℝ)) / (2 - (sx.1 : ℝ)) = 0 by ring, clamp_zero _ le_rfl,
            ReducedMappingCone.mkCyl_zero]⟩,
      ((hconePt_cont.comp
          ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)).prodMk
        pathH.curry.continuous).subtype_mk _⟩
  refine ⟨{
    toContinuousMap := Hfun
    map_zero_left x := by
      apply Subtype.ext; apply Prod.ext
      · change conePt (σ 0) x = conePt 1 x; rw [symm_zero]
      · ext t; change (if 2 * (t : ℝ) ≤ ((0 : I) : ℝ) then _ else _) =
          ReducedMappingCone.mkCyl _ _ (σ t, x)
        rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
        · obtain rfl : t = 0 := Subtype.ext ht0.symm
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (by simp) h, symm_zero,
            ReducedMappingCone.mkCyl_one, clamp_one _ (by simp)]; rfl
        · have hgt : ¬ 2 * (t : ℝ) ≤ ((0 : I) : ℝ) := by rw [Set.Icc.coe_zero]; linarith
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt]
          refine congrArg (fun u ↦ ReducedMappingCone.mkCyl _ _ (u, x)) (Subtype.ext ?_)
          rw [Set.Icc.coe_zero, sub_zero, coe_projIcc, coe_symm_eq,
            show (2 - 2 * (t : ℝ)) / 2 = 1 - (t : ℝ) by ring,
            min_eq_right (by linarith [t.2.1]), max_eq_right (by linarith [t.2.2])]
    map_one_left x := by
      have hloopVal := MappingPathFiber.loopIncl_val j₀ hj₀ (ganeaStageOneLoop X x₀ x).symm
      apply Subtype.ext; refine (Prod.ext ?_ ?_).trans hloopVal.symm
      · change conePt (σ 1) x = ganeaBasepoint X x₀ 0
        rw [symm_one]; exact ReducedCone.mk_zero x₀ x
      · refine ContinuousMap.ext fun t ↦ ?_
        change (if 2 * (t : ℝ) ≤ ((1 : I) : ℝ) then
            j₀ (conePt (projIcc 0 1 zero_le_one (1 - ((1 : I) : ℝ) + 2 * (t : ℝ))) x)
          else ReducedMappingCone.mkCyl (ganeaMap X x₀ 0) (ganeaMap_basepoint X x₀ 0)
            (projIcc 0 1 zero_le_one ((2 - 2 * (t : ℝ)) / (2 - ((1 : I) : ℝ))), x)) =
          if ((σ t : I) : ℝ) ≤ 1 / 2 then
            ReducedMappingCone.mkCyl (ganeaMap X x₀ 0) (ganeaMap_basepoint X x₀ 0)
              (firstHalf (σ t), x)
          else j₀ (conePt (σ (secondHalf (σ t))) x)
        rcases le_or_gt (t : ℝ) (1 / 2) with ht | ht
        · have hl : 2 * (t : ℝ) ≤ ((1 : I) : ℝ) := by simp; linarith
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hl h]
          rcases eq_or_lt_of_le ht with ht_eq | ht_lt
          · have hσ : ((σ t : I) : ℝ) ≤ 1 / 2 := by rw [coe_symm_eq, ht_eq]; norm_num
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hσ h,
              firstHalf_of_ge_half (by rw [coe_symm_eq, ht_eq]; norm_num),
              ReducedMappingCone.mkCyl_one, clamp_one _ (by simp [ht_eq])]; rfl
          · have hσ : ¬ ((σ t : I) : ℝ) ≤ 1 / 2 := by rw [coe_symm_eq]; linarith
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hσ]
            refine congrArg j₀ (congrArg (fun u ↦ conePt u x) (Subtype.ext ?_))
            rw [Set.Icc.coe_one, sub_self, zero_add, coe_projIcc, coe_symm_eq, secondHalf_def,
              coe_projIcc, coe_symm_eq, min_eq_right (by linarith),
              max_eq_right (by linarith [t.2.1]), min_eq_right (by linarith [t.2.1]),
              max_eq_right (by linarith)]; ring
        · have hl : ¬ 2 * (t : ℝ) ≤ ((1 : I) : ℝ) := by simp; linarith
          have hσ : ((σ t : I) : ℝ) ≤ 1 / 2 := by rw [coe_symm_eq]; linarith
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hl,
            ite_eq_left_iff.mpr fun h ↦ absurd hσ h, firstHalf_def]
          refine congrArg (fun u ↦ ReducedMappingCone.mkCyl _ _ (u, x)) (Subtype.ext ?_)
          rw [Set.Icc.coe_one, coe_symm_eq, coe_projIcc, coe_projIcc,
            show (2 - 2 * (t : ℝ)) / (2 - 1) = 2 * (1 - (t : ℝ)) by ring]
    prop' s x hx := by
      rw [mem_singleton_iff.mp hx]
      apply Subtype.ext; apply Prod.ext
      · change conePt (σ s) x₀ = ganeaMap X x₀ 0 x₀
        exact (ReducedCone.mk_basepoint x₀ (σ s)).trans (ganeaMap_basepoint X x₀ 0).symm
      · refine ContinuousMap.ext fun t ↦ ?_
        have hbp_rhs : ReducedMappingCone.mkCyl (ganeaMap X x₀ 0)
            (ganeaMap_basepoint X x₀ 0) (σ t, x₀) = bp₀ :=
          ReducedMappingCone.mkCyl_basepoint _ _ _
        have hbp_lhs : pathH ((s, x₀), t) = bp₀ := by
          change (if 2 * (t : ℝ) ≤ (s : ℝ) then _ else _) = bp₀
          split_ifs
          · exact (congrArg j₀ (ReducedCone.mk_basepoint x₀ _)).trans hj₀
          · exact ReducedMappingCone.mkCyl_basepoint _ _ _
        exact hbp_lhs.trans hbp_rhs.symm }⟩

/-- Every pointed space `(X, x₀)` admitting a stage-1 Ganea homotopy retraction carries a genuine
`HSpace X` structure (with unit `x₀`). -/
theorem nonempty_hSpace_of_hasGaneaRetraction_one (X : Type*) [TopologicalSpace X] (x₀ : X)
    (h : HasGaneaRetraction X x₀ 1) : Nonempty (HSpace X) := by
  obtain ⟨r, hr⟩ := h
  let j₀ := ganeaCofiberIncl X x₀ 0
  let bp₀ := ReducedMappingCone.basepoint (ganeaMap X x₀ 0) (ganeaMap_basepoint X x₀ 0)
  let hj₀ : j₀ (ganeaBasepoint X x₀ 0) = bp₀ := ganeaCofiberIncl_basepoint X x₀ 0
  let lam := ganeaStageOneLoop X x₀
  have hlam_bp : lam x₀ = Path.refl bp₀ := ganeaStageOneLoop_basepoint X x₀
  let loopMap : C(X, ganeaSpace X x₀ 1) :=
    (MappingPathFiber.loopIncl j₀ hj₀).comp
      ⟨fun x ↦ (lam x).symm, Path.continuous_symm.comp lam.continuous⟩
  let μ : C(X × X, X) :=
    r.1.comp ((MappingPathFiber.loopIncl j₀ hj₀).comp
      ⟨fun xy : X × X ↦ (lam xy.1).symm.trans (lam xy.2).symm,
        Path.continuous_trans.comp
          ((Path.continuous_symm.comp (lam.continuous.comp continuous_fst)).prodMk
            (Path.continuous_symm.comp (lam.continuous.comp continuous_snd)))⟩)
  have hμ_ee : μ (x₀, x₀) = x₀ := by
    have hloop : (lam x₀).symm.trans (lam x₀).symm = Path.refl bp₀ := by
      rw [hlam_bp, Path.refl_symm, Path.refl_trans_refl]
    change r.1 (MappingPathFiber.loopIncl j₀ hj₀ ((lam x₀).symm.trans (lam x₀).symm)) = x₀
    rw [hloop, MappingPathFiber.loopIncl_refl]; exact r.2
  have hreq : (r.1.comp loopMap).HomotopicRel (.id X) {x₀} :=
    (homotopicRel_postcomp r.1 (ganeaMap_one_homotopicRel_loopIncl X x₀)).symm.trans hr
  have hleft : (μ.comp ((ContinuousMap.const X x₀).prodMk (ContinuousMap.id X))).HomotopicRel
      (ContinuousMap.id X) {x₀} := by
    have hdelay : (μ.comp ((ContinuousMap.const X x₀).prodMk (ContinuousMap.id X))).HomotopicRel
        (r.1.comp loopMap) {x₀} := by
      refine ⟨{
        toContinuousMap := r.1.comp ((MappingPathFiber.loopIncl j₀ hj₀).comp
          ⟨fun sx : I × X ↦ Path.delayReflLeft sx.1 (lam sx.2).symm,
            Path.continuous_delayReflLeft.comp (continuous_fst.prodMk
              (Path.continuous_symm.comp (lam.continuous.comp continuous_snd)))⟩)
        map_zero_left x := by
          change r.1 (MappingPathFiber.loopIncl j₀ hj₀ (Path.delayReflLeft 0 (lam x).symm)) =
            r.1 (MappingPathFiber.loopIncl j₀ hj₀ ((lam x₀).symm.trans (lam x).symm))
          rw [Path.delayReflLeft_zero, hlam_bp, Path.refl_symm]
        map_one_left x := by
          change r.1 (MappingPathFiber.loopIncl j₀ hj₀ (Path.delayReflLeft 1 (lam x).symm)) = _
          rw [Path.delayReflLeft_one]; rfl
        prop' s x hx := by
          rw [mem_singleton_iff.mp hx]
          have hd : Path.delayReflLeft s (lam x₀).symm = Path.refl bp₀ := by
            rw [hlam_bp, Path.refl_symm]; ext; rfl
          change r.1 (MappingPathFiber.loopIncl j₀ hj₀ (Path.delayReflLeft s (lam x₀).symm)) =
            μ (x₀, x₀)
          rw [hd, MappingPathFiber.loopIncl_refl, hμ_ee]; exact r.2 }⟩
    exact hdelay.trans hreq
  have hright : (μ.comp ((ContinuousMap.id X).prodMk (ContinuousMap.const X x₀))).HomotopicRel
      (ContinuousMap.id X) {x₀} := by
    have hdelay : (μ.comp ((ContinuousMap.id X).prodMk (ContinuousMap.const X x₀))).HomotopicRel
        (r.1.comp loopMap) {x₀} := by
      refine ⟨{
        toContinuousMap := r.1.comp ((MappingPathFiber.loopIncl j₀ hj₀).comp
          ⟨fun sx : I × X ↦ Path.delayReflRight sx.1 (lam sx.2).symm,
            Path.continuous_delayReflRight.comp (continuous_fst.prodMk
              (Path.continuous_symm.comp (lam.continuous.comp continuous_snd)))⟩)
        map_zero_left x := by
          change r.1 (MappingPathFiber.loopIncl j₀ hj₀ (Path.delayReflRight 0 (lam x).symm)) =
            r.1 (MappingPathFiber.loopIncl j₀ hj₀ ((lam x).symm.trans (lam x₀).symm))
          rw [Path.delayReflRight_zero, hlam_bp, Path.refl_symm]
        map_one_left x := by
          change r.1 (MappingPathFiber.loopIncl j₀ hj₀ (Path.delayReflRight 1 (lam x).symm)) = _
          rw [Path.delayReflRight_one]; rfl
        prop' s x hx := by
          rw [mem_singleton_iff.mp hx]
          have hd : Path.delayReflRight s (lam x₀).symm = Path.refl bp₀ := by
            rw [hlam_bp, Path.refl_symm]; ext; rfl
          change r.1 (MappingPathFiber.loopIncl j₀ hj₀
              (Path.delayReflRight s (lam x₀).symm)) = μ (x₀, x₀)
          rw [hd, MappingPathFiber.loopIncl_refl, hμ_ee]; exact r.2 }⟩
    exact hdelay.trans hreq
  exact ⟨{
    hmul := μ, e := x₀, hmul_e_e := hμ_ee, eHmul := hleft.some, hmulE := hright.some }⟩

end LevelZeroAndHSpace

end PaperLib

end

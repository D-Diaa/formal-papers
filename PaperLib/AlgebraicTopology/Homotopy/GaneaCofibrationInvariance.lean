module

public import PaperLib.AlgebraicTopology.Homotopy.GaneaCofibration
public import TauCeti.Topology.Homotopy.MappingPath.Functoriality

/-!
# Functoriality and Pointed Homotopy Invariance of the Ganea Cofibration Tower

This module establishes strict functoriality, pointed homotopy functoriality, and pointed homotopy
invariance for the Ganea cofibration tower `G_n X` and inductive cocategory `indcocatENat` /
`indcocat` defined in `PaperLib.AlgebraicTopology.Homotopy.GaneaCofibration`.

Every pointed continuous map `f : C(X, Y)` (`hf : f x₀ = y₀`) induces stagewise continuous maps
`ganeaMapFun f hf n : C(ganeaSpace X x₀ n, ganeaSpace Y y₀ n)` and cofiber maps
`ganeaCofiberMap f hf n : C(ganeaCofiber X x₀ n, ganeaCofiber Y y₀ n)` satisfying strict
basepoint preservation, strict naturality with `ganeaMap` and `ganeaFiberIncl`, and strict
identity and composition laws. Every pointed homotopy `H : f₀.HomotopyRel f₁ {x₀}` lifts to a
compatible pointed homotopy `ganeaMapHomotopy hf₀ hf₁ H n` from `ganeaMapFun f₀ hf₀ n` to
`ganeaMapFun f₁ hf₁ n`. Consequently, every `PointedHomotopyEquiv X x₀ Y y₀` induces pointed
homotopy equivalences `PointedHomotopyEquiv.ganeaStageEquiv` at every stage `n` and preserves
`HasGaneaRetraction`, `indcocatENat`, `HasFiniteIndcocat`, and `indcocat`.

## Main declarations

* `TauCeti.ReducedCone.mapHomotopy`, `TauCeti.ReducedCone.mapHomotopy_mk`:
  pointed homotopy functoriality for `ReducedCone`.
* `TauCeti.ganeaMapFun`, `TauCeti.ganeaCofiberMap`, `TauCeti.ganeaMapFun_basepoint`,
  `TauCeti.ganeaMapFun_comp_ganeaMap`, `TauCeti.ganeaFiberIncl_comp_ganeaMapFun`,
  `TauCeti.ganeaIterIncl_comp_ganeaMapFun`, `TauCeti.ganeaMapFun_id`, `TauCeti.ganeaMapFun_comp`:
  strict functoriality of the Ganea cofibration tower.
* `TauCeti.ganeaMapHomotopy`, `TauCeti.ganeaMapHomotopy_ganeaMap`,
  `TauCeti.ganeaMapFun_homotopicRel`: pointed homotopy functoriality of `ganeaMapFun`.
* `TauCeti.PointedHomotopyEquiv.ganeaStageEquiv`,
  `TauCeti.PointedHomotopyEquiv.hasGaneaRetraction_iff`,
  `TauCeti.PointedHomotopyEquiv.indcocatENat_eq`,
  `TauCeti.PointedHomotopyEquiv.hasFiniteIndcocat_iff`,
  `TauCeti.PointedHomotopyEquiv.indcocat_eq`:
  pointed homotopy invariance of the Ganea tower and inductive cocategory.
* `TauCeti.hasGaneaRetraction_of_retract`, `TauCeti.indcocatENat_le_of_retract`,
  `TauCeti.hasGaneaRetraction_prod_iff`, `TauCeti.indcocatENat_prod`, `TauCeti.indcocat_prod`,
  `TauCeti.hasGaneaRetraction_pi_iff`, `TauCeti.indcocatENat_pi`:
  pointed homotopy retract monotonicity and unconditional binary/arbitrary product formulas.
-/

public section

noncomputable section

open Function Set Topology Topology.Homotopy unitInterval PaperLib

namespace TauCeti

/-! ### Private pointed-homotopy helpers -/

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

/-! ### 1. Pointed homotopy functoriality for `ReducedCone` -/

namespace ReducedCone

open PaperLib.ReducedCone

section MapHomotopy
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

/-- Functoriality of `ReducedCone` on pointed homotopies relative to `{x₀}`. -/
def mapHomotopy {f₀ f₁ : C(X, Y)} (hf₀ : f₀ x₀ = y₀) (hf₁ : f₁ x₀ = y₀)
    (H : f₀.HomotopyRel f₁ {x₀}) :
    (map f₀ hf₀).HomotopyRel (map f₁ hf₁) {basepoint x₀} :=
  let K : C(I × (I × X), ReducedCone Y y₀) :=
    ⟨fun sp ↦ mk y₀ (sp.2.1, H (sp.1, sp.2.2)),
      (mk y₀).continuous.comp
        ((continuous_fst.comp continuous_snd).prodMk
          (H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))⟩
  have hK0 (s : I) (x : X) : K (s, (0, x)) = ContinuousMap.const I (basepoint y₀) s :=
    mk_zero y₀ (H (s, x))
  have hKx (s t : I) : K (s, (t, x₀)) = ContinuousMap.const I (basepoint y₀) s := by
    have hHs : H (s, x₀) = y₀ := (H.prop' s x₀ (mem_singleton x₀)).trans hf₀
    change mk y₀ (t, H (s, x₀)) = basepoint y₀
    rw [hHs, mk_basepoint]
  { toContinuousMap := liftProd (x₀ := x₀) K (ContinuousMap.const I (basepoint y₀)) hK0 hKx
    map_zero_left c := by
      induction c with | hmk p =>
      change liftProd (x₀ := x₀) K (ContinuousMap.const I (basepoint y₀)) hK0 hKx (0, mk x₀ p) =
        map f₀ hf₀ (mk x₀ p)
      rw [map_mk, liftProd_mk]
      change mk y₀ (p.1, H (0, p.2)) = mk y₀ (p.1, f₀ p.2)
      rw [H.apply_zero]
    map_one_left c := by
      induction c with | hmk p =>
      change liftProd (x₀ := x₀) K (ContinuousMap.const I (basepoint y₀)) hK0 hKx (1, mk x₀ p) =
        map f₁ hf₁ (mk x₀ p)
      rw [map_mk, liftProd_mk]
      change mk y₀ (p.1, H (1, p.2)) = mk y₀ (p.1, f₁ p.2)
      rw [H.apply_one]
    prop' s c hc := by
      rw [mem_singleton_iff.mp hc]
      exact (liftProd_basepoint (x₀ := x₀) K (ContinuousMap.const I (basepoint y₀))
        hK0 hKx s).trans (map_basepoint f₀ hf₀).symm }

/-- Evaluation of `ReducedCone.mapHomotopy` on `(s, mk x₀ (t, x))`. -/
@[simp, grind =] theorem mapHomotopy_mk {f₀ f₁ : C(X, Y)} (hf₀ : f₀ x₀ = y₀)
    (hf₁ : f₁ x₀ = y₀) (H : f₀.HomotopyRel f₁ {x₀}) (s t : I) (x : X) :
    mapHomotopy hf₀ hf₁ H (s, mk x₀ (t, x)) = mk y₀ (t, H (s, x)) := by
  dsimp only [mapHomotopy]; exact liftProd_mk _ _ _ _ _ _

end MapHomotopy

end ReducedCone

/-! ### 2. Strict functoriality of the Ganea cofibration tower -/

section Functoriality
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {x₀ : X} {y₀ : Y} {z₀ : Z}

private def ganeaCofiberStep (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ)
    (g : C(ganeaSpace X x₀ n, ganeaSpace Y y₀ n))
    (hbp : g (ganeaBasepoint X x₀ n) = ganeaBasepoint Y y₀ n)
    (hsq : g.comp (ganeaMap X x₀ n) = (ganeaMap Y y₀ n).comp f) :
    C(ganeaCofiber X x₀ n, ganeaCofiber Y y₀ n) :=
  ReducedMappingCone.lift (hf := ganeaMap_basepoint X x₀ n)
    ⟨fun p ↦ ReducedMappingCone.mkCyl (ganeaMap Y y₀ n) (ganeaMap_basepoint Y y₀ n)
        (p.1, f p.2),
      (ReducedMappingCone.mkCyl _ _).continuous.comp
        (continuous_fst.prodMk (f.continuous.comp continuous_snd))⟩
    ((ganeaCofiberIncl Y y₀ n).comp g)
    (fun x ↦ by
      change ReducedMappingCone.mkCyl _ _ (0, f x) = ganeaCofiberIncl Y y₀ n (g _)
      rw [ReducedMappingCone.mkCyl_zero, hbp, ganeaCofiberIncl_basepoint])
    (fun x ↦ by
      change ReducedMappingCone.mkCyl _ _ (1, f x) =
        ganeaCofiberIncl Y y₀ n (g (ganeaMap X x₀ n x))
      rw [ReducedMappingCone.mkCyl_one, ganeaCofiberIncl_apply]
      exact congrArg (ReducedMappingCone.mkBase _ _)
        (ContinuousMap.congr_fun hsq x).symm)
    (fun t ↦ by
      change ReducedMappingCone.mkCyl _ _ (t, f x₀) = ganeaCofiberIncl Y y₀ n (g _)
      rw [hf, ReducedMappingCone.mkCyl_basepoint, hbp, ganeaCofiberIncl_basepoint])

private def ganeaFunData (f : C(X, Y)) (hf : f x₀ = y₀) :
    ∀ n : ℕ, { g : C(ganeaSpace X x₀ n, ganeaSpace Y y₀ n) //
      g (ganeaBasepoint X x₀ n) = ganeaBasepoint Y y₀ n ∧
      g.comp (ganeaMap X x₀ n) = (ganeaMap Y y₀ n).comp f }
  | 0 =>
    ⟨ReducedCone.map f hf, ReducedCone.map_basepoint f hf, ReducedCone.map_comp_incl f hf⟩
  | n + 1 =>
    let ih := ganeaFunData f hf n
    let cof := ganeaCofiberStep f hf n ih.1 ih.2.1 ih.2.2
    have hcof_sq : cof.comp (ganeaCofiberIncl X x₀ n) =
        (ganeaCofiberIncl Y y₀ n).comp ih.1 :=
      ContinuousMap.ext fun y ↦ by
        rw [ContinuousMap.comp_apply, ganeaCofiberIncl_apply]
        exact ReducedMappingCone.lift_mkBase _ _ _ _ _ y
    have hcof_bp :
        cof (ReducedMappingCone.basepoint (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n)) =
          ReducedMappingCone.basepoint (ganeaMap Y y₀ n) (ganeaMap_basepoint Y y₀ n) :=
      (ReducedMappingCone.lift_basepoint _ _ _ _ _).trans <| by
        rw [ContinuousMap.comp_apply, ih.2.1, ganeaCofiberIncl_basepoint]
    let gNext : C(MappingPathFiber (ganeaCofiberIncl X x₀ n)
        (ReducedMappingCone.basepoint (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n)),
      MappingPathFiber (ganeaCofiberIncl Y y₀ n)
        (ReducedMappingCone.basepoint (ganeaMap Y y₀ n) (ganeaMap_basepoint Y y₀ n))) :=
      MappingPathFiber.map (f := ganeaCofiberIncl X x₀ n) (f' := ganeaCofiberIncl Y y₀ n)
        ih.1 cof hcof_sq hcof_bp
    ⟨gNext,
      by
        apply Subtype.ext
        let bpX := MappingPathFiber.basepoint (ganeaCofiberIncl X x₀ n)
          (ganeaCofiberIncl_basepoint X x₀ n)
        let bpY := MappingPathFiber.basepoint (ganeaCofiberIncl Y y₀ n)
          (ganeaCofiberIncl_basepoint Y y₀ n)
        have hm := MappingPathFiber.map_val (f := ganeaCofiberIncl X x₀ n)
          (f' := ganeaCofiberIncl Y y₀ n) ih.1 cof hcof_sq hcof_bp bpX
        have hbpX := MappingPathFiber.basepoint_val (ganeaCofiberIncl X x₀ n)
          (ganeaCofiberIncl_basepoint X x₀ n)
        have hbpY := MappingPathFiber.basepoint_val (ganeaCofiberIncl Y y₀ n)
          (ganeaCofiberIncl_basepoint Y y₀ n)
        refine hm.trans <| (Prod.ext ?_ ?_).trans hbpY.symm
        · exact (congrArg ih.1 (congrArg Prod.fst hbpX)).trans ih.2.1
        · exact ContinuousMap.ext fun t ↦
            (congrArg cof (ContinuousMap.congr_fun (congrArg Prod.snd hbpX) t)).trans hcof_bp,
      ContinuousMap.ext fun x ↦ by
        apply Subtype.ext
        let qx : MappingPathFiber (ganeaCofiberIncl X x₀ n)
            (ReducedMappingCone.basepoint (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n)) :=
          ganeaMap X x₀ (n + 1) x
        have hm := MappingPathFiber.map_val (f := ganeaCofiberIncl X x₀ n)
          (f' := ganeaCofiberIncl Y y₀ n) ih.1 cof hcof_sq hcof_bp qx
        have hqX := ganeaMap_succ_val X x₀ n x
        have hqY := ganeaMap_succ_val Y y₀ n (f x)
        refine hm.trans <| (Prod.ext ?_ ?_).trans hqY.symm
        · exact (congrArg ih.1 (congrArg Prod.fst hqX)).trans (ContinuousMap.congr_fun ih.2.2 x)
        · exact ContinuousMap.ext fun t ↦
            (congrArg cof (ContinuousMap.congr_fun (congrArg Prod.snd hqX) t)).trans
              (ReducedMappingCone.lift_mkCyl _ _ _ _ _ (σ t, x))⟩

/-- Stagewise map `G_n f : C(G_n X, G_n Y)` induced by a pointed continuous map
`f : C(X, Y)` (`hf : f x₀ = y₀`). -/
def ganeaMapFun (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ) :
    C(ganeaSpace X x₀ n, ganeaSpace Y y₀ n) :=
  (ganeaFunData f hf n).1

/-- `ganeaMapFun f hf n` preserves the canonical Ganea basepoint. -/
@[simp, grind =] theorem ganeaMapFun_basepoint (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ) :
    ganeaMapFun f hf n (ganeaBasepoint X x₀ n) = ganeaBasepoint Y y₀ n :=
  (ganeaFunData f hf n).2.1

/-- Strict naturality `(G_n f) ∘ q_n^X = q_n^Y ∘ f`. -/
@[simp, grind =] theorem ganeaMapFun_comp_ganeaMap (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ) :
    (ganeaMapFun f hf n).comp (ganeaMap X x₀ n) = (ganeaMap Y y₀ n).comp f :=
  (ganeaFunData f hf n).2.2

/-- Stagewise cofiber map `C_n f : C(C_n X, C_n Y)` induced by `f : C(X, Y)`. -/
def ganeaCofiberMap (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ) :
    C(ganeaCofiber X x₀ n, ganeaCofiber Y y₀ n) :=
  ganeaCofiberStep f hf n (ganeaMapFun f hf n) (ganeaMapFun_basepoint f hf n)
    (ganeaMapFun_comp_ganeaMap f hf n)

/-- Evaluation of `ganeaCofiberMap f hf n` on cylinder points. -/
@[simp, grind =] theorem ganeaCofiberMap_mkCyl (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ)
    (t : I) (x : X) :
    ganeaCofiberMap f hf n
        (ReducedMappingCone.mkCyl (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n) (t, x)) =
      ReducedMappingCone.mkCyl (ganeaMap Y y₀ n) (ganeaMap_basepoint Y y₀ n) (t, f x) :=
  ReducedMappingCone.lift_mkCyl _ _ _ _ _ (t, x)

/-- Evaluation of `ganeaCofiberMap f hf n` on base points. -/
@[simp, grind =] theorem ganeaCofiberMap_mkBase (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ)
    (y : ganeaSpace X x₀ n) :
    ganeaCofiberMap f hf n
        (ReducedMappingCone.mkBase (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n) y) =
      ganeaCofiberIncl Y y₀ n (ganeaMapFun f hf n y) :=
  ReducedMappingCone.lift_mkBase _ _ _ _ _ y

/-- `ganeaCofiberMap f hf n` preserves the reduced mapping cone basepoint. -/
@[simp, grind =] theorem ganeaCofiberMap_basepoint (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ) :
    ganeaCofiberMap f hf n
        (ReducedMappingCone.basepoint (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n)) =
      ReducedMappingCone.basepoint (ganeaMap Y y₀ n) (ganeaMap_basepoint Y y₀ n) :=
  (ReducedMappingCone.lift_basepoint _ _ _ _ _).trans <| by
    rw [ContinuousMap.comp_apply, ganeaMapFun_basepoint, ganeaCofiberIncl_basepoint]

/-- Strict naturality `(C_n f) ∘ j_n^X = j_n^Y ∘ (G_n f)`. -/
@[simp, grind =] theorem ganeaCofiberMap_comp_ganeaCofiberIncl (f : C(X, Y)) (hf : f x₀ = y₀)
    (n : ℕ) :
    (ganeaCofiberMap f hf n).comp (ganeaCofiberIncl X x₀ n) =
      (ganeaCofiberIncl Y y₀ n).comp (ganeaMapFun f hf n) :=
  ContinuousMap.ext fun y ↦ by
    rw [ContinuousMap.comp_apply, ganeaCofiberIncl_apply, ganeaCofiberMap_mkBase,
      ContinuousMap.comp_apply]

/-- Stage `0` equation `ganeaMapFun f hf 0 = ReducedCone.map f hf`. -/
theorem ganeaMapFun_zero (f : C(X, Y)) (hf : f x₀ = y₀) :
    ganeaMapFun f hf 0 = ReducedCone.map f hf := by
  rfl

/-- Stage `n + 1` coordinates of `ganeaMapFun f hf (n + 1) p` inside `MappingPathFiber`. -/
theorem ganeaMapFun_succ_val (f : C(X, Y)) (hf : f x₀ = y₀) (n : ℕ)
    (p : ganeaSpace X x₀ (n + 1)) :
    (ganeaMapFun f hf (n + 1) p :
      MappingPathFiber (ganeaCofiberIncl Y y₀ n)
        (ReducedMappingCone.basepoint (ganeaMap Y y₀ n) (ganeaMap_basepoint Y y₀ n))).val =
      (ganeaMapFun f hf n
          (p : MappingPathFiber (ganeaCofiberIncl X x₀ n)
            (ReducedMappingCone.basepoint (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n))).val.1,
        (ganeaCofiberMap f hf n).comp
          (p : MappingPathFiber (ganeaCofiberIncl X x₀ n)
            (ReducedMappingCone.basepoint (ganeaMap X x₀ n)
              (ganeaMap_basepoint X x₀ n))).val.2) := by
  let p' : MappingPathFiber (ganeaCofiberIncl X x₀ n)
      (ReducedMappingCone.basepoint (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n)) := p
  exact MappingPathFiber.map_val (f := ganeaCofiberIncl X x₀ n)
    (f' := ganeaCofiberIncl Y y₀ n) (ganeaMapFun f hf n) (ganeaCofiberMap f hf n)
    (ganeaCofiberMap_comp_ganeaCofiberIncl f hf n) (ganeaCofiberMap_basepoint f hf n) p'

/-- Strict naturality `ι_{n+1}^Y ∘ (G_{n+1} f) = (G_n f) ∘ ι_{n+1}^X`. -/
@[simp, grind =] theorem ganeaFiberIncl_comp_ganeaMapFun (f : C(X, Y)) (hf : f x₀ = y₀)
    (n : ℕ) :
    (ganeaFiberIncl Y y₀ n).comp (ganeaMapFun f hf (n + 1)) =
      (ganeaMapFun f hf n).comp (ganeaFiberIncl X x₀ n) := by
  rw [ganeaFiberIncl_eq_proj, ganeaFiberIncl_eq_proj]
  exact MappingPathFiber.proj_comp_map (f := ganeaCofiberIncl X x₀ n)
    (f' := ganeaCofiberIncl Y y₀ n) _ _ _ _

/-- Strict naturality of iterated fiber inclusions with `ganeaMapFun`. -/
theorem ganeaIterIncl_comp_ganeaMapFun (f : C(X, Y)) (hf : f x₀ = y₀) {m : ℕ} :
    ∀ {n : ℕ} (h : m ≤ n),
      (ganeaIterIncl Y y₀ m n h).comp (ganeaMapFun f hf n) =
        (ganeaMapFun f hf m).comp (ganeaIterIncl X x₀ m n h)
  | 0, h => by
    obtain rfl := Nat.le_zero.mp h
    rw [ganeaIterIncl_refl, ganeaIterIncl_refl, ContinuousMap.id_comp, ContinuousMap.comp_id]
  | n + 1, h => by
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [ganeaIterIncl_refl, ganeaIterIncl_refl, ContinuousMap.id_comp, ContinuousMap.comp_id]
    · have hm : m ≤ n := Nat.lt_succ_iff.mp hlt
      rw [ganeaIterIncl_succ Y y₀ hm, ganeaIterIncl_succ X x₀ hm, ContinuousMap.comp_assoc,
        ganeaFiberIncl_comp_ganeaMapFun, ← ContinuousMap.comp_assoc,
        ganeaIterIncl_comp_ganeaMapFun f hf hm, ContinuousMap.comp_assoc]

/-- Strict functorial identity law `ganeaMapFun id = id`. -/
@[simp, grind =] theorem ganeaMapFun_id :
    ∀ n : ℕ, ganeaMapFun (ContinuousMap.id X) (rfl : ContinuousMap.id X x₀ = x₀) n =
      ContinuousMap.id (ganeaSpace X x₀ n)
  | 0 => ReducedCone.map_id
  | n + 1 => by
    have ih := ganeaMapFun_id n
    have hcof : ganeaCofiberMap (ContinuousMap.id X) rfl n =
        ContinuousMap.id (ganeaCofiber X x₀ n) := by
      refine ReducedMappingCone.hom_ext (fun p ↦ ?_) (fun y ↦ ?_)
      · exact ganeaCofiberMap_mkCyl (.id X) rfl n p.1 p.2
      · rw [ganeaCofiberMap_mkBase, ih]; rfl
    refine ContinuousMap.ext fun p ↦ Subtype.ext ?_
    refine (ganeaMapFun_succ_val (ContinuousMap.id X) rfl n p).trans (Prod.ext ?_ ?_)
    · exact ContinuousMap.congr_fun ih _
    · exact ContinuousMap.ext fun t ↦ ContinuousMap.congr_fun hcof _

/-- Strict functorial composition law `(G_n g) ∘ (G_n f) = G_n (g ∘ f)`. -/
@[simp, grind =] theorem ganeaMapFun_comp (g : C(Y, Z)) (hg : g y₀ = z₀)
    (f : C(X, Y)) (hf : f x₀ = y₀) :
    ∀ n : ℕ, (ganeaMapFun g hg n).comp (ganeaMapFun f hf n) =
      ganeaMapFun (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) n
  | 0 => ReducedCone.map_comp g hg f hf
  | n + 1 => by
    have ih := ganeaMapFun_comp g hg f hf n
    have hcof : (ganeaCofiberMap g hg n).comp (ganeaCofiberMap f hf n) =
        ganeaCofiberMap (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) n := by
      refine ReducedMappingCone.hom_ext (fun p ↦ ?_) (fun y ↦ ?_)
      · rw [ContinuousMap.comp_apply, ganeaCofiberMap_mkCyl, ganeaCofiberMap_mkCyl,
          ganeaCofiberMap_mkCyl, ContinuousMap.comp_apply]
      · rw [ContinuousMap.comp_apply, ganeaCofiberMap_mkBase, ganeaCofiberIncl_apply,
          ganeaCofiberMap_mkBase, ganeaCofiberMap_mkBase]
        exact congrArg (ganeaCofiberIncl Z z₀ n) (ContinuousMap.congr_fun ih y)
    refine ContinuousMap.ext fun p ↦ Subtype.ext ?_
    have h1 := ganeaMapFun_succ_val g hg n (ganeaMapFun f hf (n + 1) p)
    have h2 := ganeaMapFun_succ_val f hf n p
    have h3 := ganeaMapFun_succ_val (g.comp f) (by rw [ContinuousMap.comp_apply, hf, hg]) n p
    refine h1.trans <| (Prod.ext ?_ ?_).trans h3.symm
    · exact (congrArg (ganeaMapFun g hg n) (congrArg Prod.fst h2)).trans
        (ContinuousMap.congr_fun ih _)
    · exact ContinuousMap.ext fun t ↦
        (congrArg (ganeaCofiberMap g hg n)
          (ContinuousMap.congr_fun (congrArg Prod.snd h2) t)).trans
          (ContinuousMap.congr_fun hcof _)

end Functoriality

/-! ### 3. Pointed homotopy functoriality of the Ganea tower -/

section HomotopyFunctoriality
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

private def ganeaHomotopyData {f₀ f₁ : C(X, Y)} (hf₀ : f₀ x₀ = y₀)
    (hf₁ : f₁ x₀ = y₀) (H : f₀.HomotopyRel f₁ {x₀}) :
    ∀ n : ℕ, { K : (ganeaMapFun f₀ hf₀ n).HomotopyRel (ganeaMapFun f₁ hf₁ n)
        {ganeaBasepoint X x₀ n} //
      ∀ s x, K (s, ganeaMap X x₀ n x) = ganeaMap Y y₀ n (H (s, x)) }
  | 0 =>
    ⟨ReducedCone.mapHomotopy hf₀ hf₁ H, fun s x ↦ by
      rw [ganeaMap_zero, ganeaMap_zero]
      change ReducedCone.mapHomotopy hf₀ hf₁ H (s, ReducedCone.incl x₀ x) =
        ReducedCone.incl y₀ (H (s, x))
      rw [ReducedCone.incl_apply, ReducedCone.incl_apply, ReducedCone.mapHomotopy_mk]⟩
  | n + 1 =>
    let ih := ganeaHomotopyData hf₀ hf₁ H n
    have hHbp (s : I) : H (s, x₀) = y₀ :=
      (H.prop' s x₀ (mem_singleton x₀)).trans hf₀
    have hKbp (s : I) : ih.1 (s, ganeaBasepoint X x₀ n) = ganeaBasepoint Y y₀ n :=
      (ih.1.prop' s (ganeaBasepoint X x₀ n) (mem_singleton _)).trans
        (ganeaMapFun_basepoint f₀ hf₀ n)
    let cofCyl : C(I × (I × X), ganeaCofiber Y y₀ n) :=
      ⟨fun sp ↦ ReducedMappingCone.mkCyl (ganeaMap Y y₀ n) (ganeaMap_basepoint Y y₀ n)
          (sp.2.1, H (sp.1, sp.2.2)),
        (ReducedMappingCone.mkCyl _ _).continuous.comp
          ((continuous_fst.comp continuous_snd).prodMk
            (H.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))⟩
    let cofBase : C(I × ganeaSpace X x₀ n, ganeaCofiber Y y₀ n) :=
      (ganeaCofiberIncl Y y₀ n).comp ih.1.toContinuousMap
    have hcof0 (s : I) (x : X) :
        cofCyl (s, (0, x)) = cofBase (s, ganeaBasepoint X x₀ n) := by
      change ReducedMappingCone.mkCyl _ _ (0, H (s, x)) =
        ganeaCofiberIncl Y y₀ n (ih.1 (s, ganeaBasepoint X x₀ n))
      rw [ReducedMappingCone.mkCyl_zero, hKbp s, ganeaCofiberIncl_basepoint]
    have hcof1 (s : I) (x : X) :
        cofCyl (s, (1, x)) = cofBase (s, ganeaMap X x₀ n x) := by
      change ReducedMappingCone.mkCyl _ _ (1, H (s, x)) =
        ganeaCofiberIncl Y y₀ n (ih.1 (s, ganeaMap X x₀ n x))
      rw [ReducedMappingCone.mkCyl_one, ih.2 s x, ganeaCofiberIncl_apply]
    have hcofx (s t : I) :
        cofCyl (s, (t, x₀)) = cofBase (s, ganeaBasepoint X x₀ n) := by
      change ReducedMappingCone.mkCyl _ _ (t, H (s, x₀)) =
        ganeaCofiberIncl Y y₀ n (ih.1 (s, ganeaBasepoint X x₀ n))
      rw [hHbp s, ReducedMappingCone.mkCyl_basepoint, hKbp s, ganeaCofiberIncl_basepoint]
    let cofHomMap : C(I × ganeaCofiber X x₀ n, ganeaCofiber Y y₀ n) :=
      ReducedMappingCone.liftProd (hf := ganeaMap_basepoint X x₀ n)
        cofCyl cofBase hcof0 hcof1 hcofx
    let cofHom : (ganeaCofiberMap f₀ hf₀ n).Homotopy (ganeaCofiberMap f₁ hf₁ n) :=
      { toContinuousMap := cofHomMap
        map_zero_left c := by
          induction c using ReducedMappingCone.ind with
          | cyl p =>
            change cofHomMap (0, ReducedMappingCone.mkCyl _ _ p) = _
            rw [ReducedMappingCone.liftProd_mkCyl, ganeaCofiberMap_mkCyl]
            exact congrArg (fun y ↦ ReducedMappingCone.mkCyl _ _ (p.1, y)) (H.apply_zero p.2)
          | base y =>
            change cofHomMap (0, ReducedMappingCone.mkBase _ _ y) = _
            rw [ReducedMappingCone.liftProd_mkBase, ganeaCofiberMap_mkBase]
            exact congrArg (ganeaCofiberIncl Y y₀ n) (ih.1.apply_zero y)
        map_one_left c := by
          induction c using ReducedMappingCone.ind with
          | cyl p =>
            change cofHomMap (1, ReducedMappingCone.mkCyl _ _ p) = _
            rw [ReducedMappingCone.liftProd_mkCyl, ganeaCofiberMap_mkCyl]
            exact congrArg (fun y ↦ ReducedMappingCone.mkCyl _ _ (p.1, y)) (H.apply_one p.2)
          | base y =>
            change cofHomMap (1, ReducedMappingCone.mkBase _ _ y) = _
            rw [ReducedMappingCone.liftProd_mkBase, ganeaCofiberMap_mkBase]
            exact congrArg (ganeaCofiberIncl Y y₀ n) (ih.1.apply_one y) }
    have hsq (s : I) (y : ganeaSpace X x₀ n) :
        cofHom (s, ganeaCofiberIncl X x₀ n y) = ganeaCofiberIncl Y y₀ n (ih.1 (s, y)) := by
      change cofHomMap (s, ReducedMappingCone.mkBase _ _ y) = _
      exact ReducedMappingCone.liftProd_mkBase _ _ _ _ _ s y
    have hbp (s : I) :
        cofHom (s, ReducedMappingCone.basepoint (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n)) =
          ReducedMappingCone.basepoint (ganeaMap Y y₀ n) (ganeaMap_basepoint Y y₀ n) := by
      change cofHomMap (s, ReducedMappingCone.basepoint _ _) = _
      rw [ReducedMappingCone.liftProd_basepoint]
      change ganeaCofiberIncl Y y₀ n (ih.1 (s, ganeaBasepoint X x₀ n)) = _
      rw [hKbp s, ganeaCofiberIncl_basepoint]
    let fibHom := MappingPathFiber.mapHomotopy (f := ganeaCofiberIncl X x₀ n)
      (f' := ganeaCofiberIncl Y y₀ n) ih.1.toHomotopy cofHom hsq hbp
    let Knext : (ganeaMapFun f₀ hf₀ (n + 1)).HomotopyRel (ganeaMapFun f₁ hf₁ (n + 1))
        {ganeaBasepoint X x₀ (n + 1)} :=
      { toContinuousMap := fibHom.toContinuousMap
        map_zero_left p := by
          let p' : MappingPathFiber (ganeaCofiberIncl X x₀ n)
              (ReducedMappingCone.basepoint (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n)) := p
          refine (fibHom.apply_zero p').trans (Subtype.ext ?_)
          exact (MappingPathFiber.map_val (f := ganeaCofiberIncl X x₀ n)
            (f' := ganeaCofiberIncl Y y₀ n)
            (ganeaMapFun f₀ hf₀ n) (ganeaCofiberMap f₀ hf₀ n)
            _ _ p').trans (ganeaMapFun_succ_val f₀ hf₀ n p).symm
        map_one_left p := by
          let p' : MappingPathFiber (ganeaCofiberIncl X x₀ n)
              (ReducedMappingCone.basepoint (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n)) := p
          refine (fibHom.apply_one p').trans (Subtype.ext ?_)
          exact (MappingPathFiber.map_val (f := ganeaCofiberIncl X x₀ n)
            (f' := ganeaCofiberIncl Y y₀ n)
            (ganeaMapFun f₁ hf₁ n) (ganeaCofiberMap f₁ hf₁ n)
            _ _ p').trans (ganeaMapFun_succ_val f₁ hf₁ n p).symm
        prop' s p hp := by
          rw [mem_singleton_iff.mp hp]
          refine Subtype.ext ?_
          let bpX := MappingPathFiber.basepoint (ganeaCofiberIncl X x₀ n)
            (ganeaCofiberIncl_basepoint X x₀ n)
          let bpY := MappingPathFiber.basepoint (ganeaCofiberIncl Y y₀ n)
            (ganeaCofiberIncl_basepoint Y y₀ n)
          have hmv := MappingPathFiber.mapHomotopy_val (f := ganeaCofiberIncl X x₀ n)
            (f' := ganeaCofiberIncl Y y₀ n) ih.1.toHomotopy cofHom hsq hbp s bpX
          have hbpX := MappingPathFiber.basepoint_val (ganeaCofiberIncl X x₀ n)
            (ganeaCofiberIncl_basepoint X x₀ n)
          have hbpY := MappingPathFiber.basepoint_val (ganeaCofiberIncl Y y₀ n)
            (ganeaCofiberIncl_basepoint Y y₀ n)
          have hgoal : (fibHom (s, bpX)).val = bpY.val := by
            refine hmv.trans <| (Prod.ext ?_ ?_).trans hbpY.symm
            · exact (congrArg (fun z ↦ ih.1 (s, z)) (congrArg Prod.fst hbpX)).trans (hKbp s)
            · exact ContinuousMap.ext fun t ↦
                (congrArg (fun c ↦ cofHom (s, c))
                  (ContinuousMap.congr_fun (congrArg Prod.snd hbpX) t)).trans (hbp s)
          exact hgoal.trans (congrArg Subtype.val (ganeaMapFun_basepoint f₀ hf₀ (n + 1)).symm) }
    ⟨Knext, fun s x ↦ by
      apply Subtype.ext
      let qx : MappingPathFiber (ganeaCofiberIncl X x₀ n)
          (ReducedMappingCone.basepoint (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n)) :=
        ganeaMap X x₀ (n + 1) x
      have hmv := MappingPathFiber.mapHomotopy_val (f := ganeaCofiberIncl X x₀ n)
        (f' := ganeaCofiberIncl Y y₀ n) ih.1.toHomotopy cofHom hsq hbp s qx
      have hqX := ganeaMap_succ_val X x₀ n x
      have hqY := ganeaMap_succ_val Y y₀ n (H (s, x))
      refine hmv.trans <| (Prod.ext ?_ ?_).trans hqY.symm
      · exact (congrArg (fun z ↦ ih.1 (s, z)) (congrArg Prod.fst hqX)).trans (ih.2 s x)
      · exact ContinuousMap.ext fun t ↦
          (congrArg (fun c ↦ cofHom (s, c))
            (ContinuousMap.congr_fun (congrArg Prod.snd hqX) t)).trans
            (ReducedMappingCone.liftProd_mkCyl _ _ _ _ _ s (σ t, x))⟩

/-- Pointed homotopy `(G_n f₀).HomotopyRel (G_n f₁) {ganeaBasepoint X x₀ n}` induced by a
pointed homotopy `H : f₀.HomotopyRel f₁ {x₀}`. -/
def ganeaMapHomotopy {f₀ f₁ : C(X, Y)} (hf₀ : f₀ x₀ = y₀) (hf₁ : f₁ x₀ = y₀)
    (H : f₀.HomotopyRel f₁ {x₀}) (n : ℕ) :
    (ganeaMapFun f₀ hf₀ n).HomotopyRel (ganeaMapFun f₁ hf₁ n) {ganeaBasepoint X x₀ n} :=
  (ganeaHomotopyData hf₀ hf₁ H n).1

/-- Strict naturality of `ganeaMapHomotopy` with the Ganea maps `q_n`. -/
@[simp, grind =] theorem ganeaMapHomotopy_ganeaMap {f₀ f₁ : C(X, Y)} (hf₀ : f₀ x₀ = y₀)
    (hf₁ : f₁ x₀ = y₀) (H : f₀.HomotopyRel f₁ {x₀}) (n : ℕ) (s : I) (x : X) :
    ganeaMapHomotopy hf₀ hf₁ H n (s, ganeaMap X x₀ n x) = ganeaMap Y y₀ n (H (s, x)) :=
  (ganeaHomotopyData hf₀ hf₁ H n).2 s x

/-- Pointed-homotopic maps induce pointed-homotopic maps on every stage of the Ganea tower. -/
theorem ganeaMapFun_homotopicRel {f₀ f₁ : C(X, Y)} (hf₀ : f₀ x₀ = y₀)
    (hf₁ : f₁ x₀ = y₀) (hH : f₀.HomotopicRel f₁ {x₀}) (n : ℕ) :
    (ganeaMapFun f₀ hf₀ n).HomotopicRel (ganeaMapFun f₁ hf₁ n) {ganeaBasepoint X x₀ n} :=
  hH.map fun H ↦ ganeaMapHomotopy hf₀ hf₁ H n

end HomotopyFunctoriality

/-! ### 4. Pointed homotopy invariance of the Ganea tower and `indcocat` -/

namespace PointedHomotopyEquiv

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

/-- A pointed homotopy equivalence `(X, x₀) ≃_* (Y, y₀)` induces a pointed homotopy
equivalence `(G_n X, *) ≃_* (G_n Y, *)` at every stage `n : ℕ`. -/
def ganeaStageEquiv (e : PointedHomotopyEquiv X x₀ Y y₀) (n : ℕ) :
    PointedHomotopyEquiv (ganeaSpace X x₀ n) (ganeaBasepoint X x₀ n)
      (ganeaSpace Y y₀ n) (ganeaBasepoint Y y₀ n) where
  toFun := ganeaMapFun e.toFun e.map_basepoint_toFun n
  map_basepoint_toFun := ganeaMapFun_basepoint e.toFun e.map_basepoint_toFun n
  invFun := ganeaMapFun e.invFun e.map_basepoint_invFun n
  map_basepoint_invFun := ganeaMapFun_basepoint e.invFun e.map_basepoint_invFun n
  left_inv := by
    rw [ganeaMapFun_comp, ← ganeaMapFun_id (X := X) (x₀ := x₀) n]
    exact ganeaMapFun_homotopicRel _ rfl e.left_inv n
  right_inv := by
    rw [ganeaMapFun_comp, ← ganeaMapFun_id (X := Y) (x₀ := y₀) n]
    exact ganeaMapFun_homotopicRel _ rfl e.right_inv n

/-- Forward map of `PointedHomotopyEquiv.ganeaStageEquiv`. -/
@[simp, grind =] theorem ganeaStageEquiv_toFun (e : PointedHomotopyEquiv X x₀ Y y₀) (n : ℕ) :
    (e.ganeaStageEquiv n).toFun = ganeaMapFun e.toFun e.map_basepoint_toFun n := by
  rfl

/-- Inverse map of `PointedHomotopyEquiv.ganeaStageEquiv`. -/
@[simp, grind =] theorem ganeaStageEquiv_invFun (e : PointedHomotopyEquiv X x₀ Y y₀) (n : ℕ) :
    (e.ganeaStageEquiv n).invFun = ganeaMapFun e.invFun e.map_basepoint_invFun n := by
  rfl

private theorem hasGaneaRetraction_of_equiv (e : PointedHomotopyEquiv X x₀ Y y₀) (n : ℕ)
    (h : HasGaneaRetraction X x₀ n) : HasGaneaRetraction Y y₀ n := by
  obtain ⟨r, hr⟩ := h
  refine ⟨⟨e.toFun.comp (r.1.comp (ganeaMapFun e.invFun e.map_basepoint_invFun n)), ?_⟩, ?_⟩
  · rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ganeaMapFun_basepoint, r.2,
      e.map_basepoint_toFun]
  · rw [isGaneaRetraction_iff, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc,
      ganeaMapFun_comp_ganeaMap, ← ContinuousMap.comp_assoc r.1]
    have hmid : (e.toFun.comp ((r.1.comp (ganeaMap X x₀ n)).comp e.invFun)).HomotopicRel
        (e.toFun.comp ((ContinuousMap.id X).comp e.invFun)) {y₀} :=
      homotopicRel_postcomp e.toFun (homotopicRel_precomp_pt e.invFun e.map_basepoint_invFun hr)
    rw [ContinuousMap.id_comp] at hmid
    exact hmid.trans e.right_inv

/-- Existence of a stage-`n` Ganea retraction is invariant under pointed homotopy equivalence. -/
theorem hasGaneaRetraction_iff (e : PointedHomotopyEquiv X x₀ Y y₀) (n : ℕ) :
    HasGaneaRetraction X x₀ n ↔ HasGaneaRetraction Y y₀ n :=
  ⟨e.hasGaneaRetraction_of_equiv n, e.symm.hasGaneaRetraction_of_equiv n⟩

/-- Extended inductive cocategory `indcocatENat` is invariant under pointed homotopy
equivalence. -/
theorem indcocatENat_eq (e : PointedHomotopyEquiv X x₀ Y y₀) :
    indcocatENat X x₀ = indcocatENat Y y₀ := by
  rw [indcocatENat_def, indcocatENat_def]
  exact iInf_congr fun n ↦ by simp only [e.hasGaneaRetraction_iff n]

/-- Finiteness of inductive cocategory is invariant under pointed homotopy equivalence. -/
theorem hasFiniteIndcocat_iff (e : PointedHomotopyEquiv X x₀ Y y₀) :
    HasFiniteIndcocat X x₀ ↔ HasFiniteIndcocat Y y₀ := by
  rw [PaperLib.hasFiniteIndcocat_iff, PaperLib.hasFiniteIndcocat_iff]
  exact exists_congr fun n ↦ e.hasGaneaRetraction_iff n

/-- Natural-number inductive cocategory `indcocat` is invariant under pointed homotopy
equivalence. -/
theorem indcocat_eq (e : PointedHomotopyEquiv X x₀ Y y₀) :
    indcocat X x₀ = indcocat Y y₀ := by
  rw [indcocat_def, indcocat_def, e.indcocatENat_eq]

end PointedHomotopyEquiv

/-! ### 5. Pointed retract monotonicity and unconditional product formulas -/

section RetractAndProducts

/-- If `(X, x₀)` is a pointed homotopy retract of `(Y, y₀)` via `i : X → Y`, `p : Y → X` with
`p ∘ i ≃_* id_X` rel `{x₀}`, then every stage-`n` Ganea retraction on `Y` pulls back to `X`. -/
theorem hasGaneaRetraction_of_retract {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} {i : C(X, Y)} {p : C(Y, X)} (hi : i x₀ = y₀) (hp : p y₀ = x₀)
    (hpi : (p.comp i).HomotopicRel (.id X) {x₀}) {n : ℕ}
    (hY : HasGaneaRetraction Y y₀ n) : HasGaneaRetraction X x₀ n := by
  obtain ⟨r, hr⟩ := hY
  refine ⟨⟨p.comp (r.1.comp (ganeaMapFun i hi n)), ?_⟩, ?_⟩
  · rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ganeaMapFun_basepoint, r.2, hp]
  · rw [isGaneaRetraction_iff, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc,
      ganeaMapFun_comp_ganeaMap, ← ContinuousMap.comp_assoc r.1]
    have hmid : (p.comp ((r.1.comp (ganeaMap Y y₀ n)).comp i)).HomotopicRel
        (p.comp ((ContinuousMap.id Y).comp i)) {x₀} :=
      homotopicRel_postcomp p (homotopicRel_precomp_pt i hi hr)
    rw [ContinuousMap.id_comp] at hmid
    exact hmid.trans hpi

/-- Pointed homotopy retracts do not increase `indcocatENat`. -/
theorem indcocatENat_le_of_retract {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} {i : C(X, Y)} {p : C(Y, X)} (hi : i x₀ = y₀) (hp : p y₀ = x₀)
    (hpi : (p.comp i).HomotopicRel (.id X) {x₀}) :
    indcocatENat X x₀ ≤ indcocatENat Y y₀ := by
  rw [indcocatENat_def, indcocatENat_def]
  exact le_iInf fun n ↦ le_iInf fun hY ↦
    iInf₂_le n (hasGaneaRetraction_of_retract hi hp hpi hY)

/-- Unconditional product characterization for stage-`n` Ganea retractions:
`X × Y` has a stage-`n` Ganea retraction iff both `X` and `Y` do. -/
theorem hasGaneaRetraction_prod_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) (n : ℕ) :
    HasGaneaRetraction (X × Y) (x₀, y₀) n ↔
      HasGaneaRetraction X x₀ n ∧ HasGaneaRetraction Y y₀ n := by
  constructor
  · intro hXY
    refine ⟨?_, ?_⟩
    · refine hasGaneaRetraction_of_retract (i := (ContinuousMap.id X).prodMk
        (ContinuousMap.const X y₀)) (p := ContinuousMap.fst) rfl rfl ?_ hXY
      exact .refl _
    · refine hasGaneaRetraction_of_retract (i := (ContinuousMap.const Y x₀).prodMk
        (ContinuousMap.id Y)) (p := ContinuousMap.snd) rfl rfl ?_ hXY
      exact .refl _
  · rintro ⟨⟨rX, hrX⟩, ⟨rY, hrY⟩⟩
    obtain ⟨HX⟩ := hrX
    obtain ⟨HY⟩ := hrY
    let pX : C(ganeaSpace (X × Y) (x₀, y₀) n, ganeaSpace X x₀ n) :=
      ganeaMapFun (ContinuousMap.fst : C(X × Y, X)) (rfl : ContinuousMap.fst (x₀, y₀) = x₀) n
    let pY : C(ganeaSpace (X × Y) (x₀, y₀) n, ganeaSpace Y y₀ n) :=
      ganeaMapFun (ContinuousMap.snd : C(X × Y, Y)) (rfl : ContinuousMap.snd (x₀, y₀) = y₀) n
    have hpX_bp : pX (ganeaBasepoint (X × Y) (x₀, y₀) n) = ganeaBasepoint X x₀ n :=
      ganeaMapFun_basepoint (ContinuousMap.fst : C(X × Y, X)) rfl n
    have hpY_bp : pY (ganeaBasepoint (X × Y) (x₀, y₀) n) = ganeaBasepoint Y y₀ n :=
      ganeaMapFun_basepoint (ContinuousMap.snd : C(X × Y, Y)) rfl n
    have hpX_q : pX.comp (ganeaMap (X × Y) (x₀, y₀) n) =
        (ganeaMap X x₀ n).comp ContinuousMap.fst :=
      ganeaMapFun_comp_ganeaMap (ContinuousMap.fst : C(X × Y, X)) rfl n
    have hpY_q : pY.comp (ganeaMap (X × Y) (x₀, y₀) n) =
        (ganeaMap Y y₀ n).comp ContinuousMap.snd :=
      ganeaMapFun_comp_ganeaMap (ContinuousMap.snd : C(X × Y, Y)) rfl n
    let rXY : C(ganeaSpace (X × Y) (x₀, y₀) n, X × Y) :=
      (rX.1.comp pX).prodMk (rY.1.comp pY)
    refine ⟨⟨rXY, ?_⟩, ?_⟩
    · refine Prod.ext ?_ ?_
      · change rX.1 (pX (ganeaBasepoint (X × Y) (x₀, y₀) n)) = x₀
        rw [hpX_bp, rX.2]
      · change rY.1 (pY (ganeaBasepoint (X × Y) (x₀, y₀) n)) = y₀
        rw [hpY_bp, rY.2]
    · rw [isGaneaRetraction_iff]
      refine ⟨{
        toContinuousMap :=
          (HX.toContinuousMap.comp (ContinuousMap.fst.prodMk
            (ContinuousMap.fst.comp ContinuousMap.snd))).prodMk
          (HY.toContinuousMap.comp (ContinuousMap.fst.prodMk
            (ContinuousMap.snd.comp ContinuousMap.snd)))
        map_zero_left xy := by
          refine Prod.ext ?_ ?_
          · change HX (0, xy.1) = rX.1 (pX (ganeaMap (X × Y) (x₀, y₀) n xy))
            rw [HX.apply_zero, ContinuousMap.comp_apply, ← ContinuousMap.comp_apply pX, hpX_q]
            rfl
          · change HY (0, xy.2) = rY.1 (pY (ganeaMap (X × Y) (x₀, y₀) n xy))
            rw [HY.apply_zero, ContinuousMap.comp_apply, ← ContinuousMap.comp_apply pY, hpY_q]
            rfl
        map_one_left xy := Prod.ext (HX.apply_one xy.1) (HY.apply_one xy.2)
        prop' s xy hxy := by
          obtain rfl : xy = (x₀, y₀) := mem_singleton_iff.mp hxy
          refine Prod.ext ?_ ?_
          · have hX := HX.prop' s x₀ (mem_singleton x₀)
            change HX (s, x₀) = rX.1 (pX (ganeaMap (X × Y) (x₀, y₀) n (x₀, y₀)))
            refine hX.trans ?_
            rw [ContinuousMap.comp_apply, ganeaMap_basepoint, ganeaMap_basepoint, hpX_bp]
          · have hY := HY.prop' s y₀ (mem_singleton y₀)
            change HY (s, y₀) = rY.1 (pY (ganeaMap (X × Y) (x₀, y₀) n (x₀, y₀)))
            refine hY.trans ?_
            rw [ContinuousMap.comp_apply, ganeaMap_basepoint, ganeaMap_basepoint, hpY_bp] }⟩

/-- Unconditional binary product formula for `indcocatENat`:
`indcocatENat (X × Y) (x₀, y₀) = max (indcocatENat X x₀) (indcocatENat Y y₀)`. -/
theorem indcocatENat_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (x₀ : X) (y₀ : Y) :
    indcocatENat (X × Y) (x₀, y₀) = max (indcocatENat X x₀) (indcocatENat Y y₀) := by
  refine le_antisymm ?_ ?_
  · cases hX : indcocatENat X x₀ with
    | top => simp
    | coe a =>
      cases hY : indcocatENat Y y₀ with
      | top => simp
      | coe b =>
        have hmax : max (a : ℕ∞) (b : ℕ∞) = ((max a b : ℕ) : ℕ∞) :=
          (Monotone.map_max (f := (Nat.cast : ℕ → ℕ∞)) Nat.mono_cast).symm
        rw [hmax, indcocatENat_le_coe_iff, hasGaneaRetraction_prod_iff]
        refine ⟨(indcocatENat_le_coe_iff X x₀ (max a b)).1 ?_,
          (indcocatENat_le_coe_iff Y y₀ (max a b)).1 ?_⟩
        · rw [hX, Nat.cast_le]; exact le_max_left a b
        · rw [hY, Nat.cast_le]; exact le_max_right a b
  · refine max_le ?_ ?_
    · exact indcocatENat_le_of_retract
        (i := (ContinuousMap.id X).prodMk (ContinuousMap.const X y₀))
        (p := ContinuousMap.fst) rfl rfl (.refl _)
    · exact indcocatENat_le_of_retract
        (i := (ContinuousMap.const Y x₀).prodMk (ContinuousMap.id Y))
        (p := ContinuousMap.snd) rfl rfl (.refl _)

/-- Unconditional binary product formula for `indcocat` on spaces of finite inductive cocategory:
`indcocat (X × Y) (x₀, y₀) = max (indcocat X x₀) (indcocat Y y₀)`. -/
theorem indcocat_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (hX : HasFiniteIndcocat X x₀) (hY : HasFiniteIndcocat Y y₀) :
    indcocat (X × Y) (x₀, y₀) = max (indcocat X x₀) (indcocat Y y₀) := by
  have hmax : max (indcocat X x₀ : ℕ∞) (indcocat Y y₀ : ℕ∞) =
      ((max (indcocat X x₀) (indcocat Y y₀) : ℕ) : ℕ∞) :=
    (Monotone.map_max (f := (Nat.cast : ℕ → ℕ∞)) Nat.mono_cast).symm
  rw [indcocat_def, indcocatENat_prod, ← coe_indcocat_eq_of_hasFiniteIndcocat hX,
    ← coe_indcocat_eq_of_hasFiniteIndcocat hY, hmax, ENat.toNat_natCast]

/-- Unconditional arbitrary indexed product characterization for stage-`n` Ganea retractions:
`∀ i, X i` has a stage-`n` Ganea retraction iff every factor `X i` does. -/
theorem hasGaneaRetraction_pi_iff {ι : Type*} {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] (x₀ : ∀ i, X i) (n : ℕ) :
    HasGaneaRetraction (∀ i, X i) x₀ n ↔ ∀ i, HasGaneaRetraction (X i) (x₀ i) n := by
  classical
  constructor
  · intro hPi i
    let inclᵢ : C(X i, ∀ j, X j) :=
      ⟨fun x j ↦ if h : j = i then h ▸ x else x₀ j,
        continuous_pi fun j ↦ by
          by_cases h : j = i
          · subst h; exact continuous_id.congr fun x ↦ by simp
          · simpa [h] using continuous_const⟩
    have hinclᵢ : inclᵢ (x₀ i) = x₀ := by
      funext j
      by_cases h : j = i
      · subst h; simp [inclᵢ]
      · simp [inclᵢ, h]
    refine hasGaneaRetraction_of_retract (i := inclᵢ) (p := ContinuousMap.eval i) hinclᵢ rfl
      ?_ hPi
    have hcomp : (ContinuousMap.eval i).comp inclᵢ = ContinuousMap.id (X i) :=
      ContinuousMap.ext fun x ↦ by simp [inclᵢ]
    rw [hcomp]
    exact .refl _
  · intro hAll
    choose r hr using hAll
    have hHom : ∀ i, Nonempty (((r i).1.comp (ganeaMap (X i) (x₀ i) n)).HomotopyRel
        (.id (X i)) {x₀ i}) := fun i ↦ hr i
    let H : ∀ i, ((r i).1.comp (ganeaMap (X i) (x₀ i) n)).HomotopyRel (.id (X i)) {x₀ i} :=
      fun i ↦ (hHom i).some
    let evG (i : ι) : C(ganeaSpace (∀ j, X j) x₀ n, ganeaSpace (X i) (x₀ i) n) :=
      ganeaMapFun (ContinuousMap.eval i : C(∀ j, X j, X i))
        (rfl : ContinuousMap.eval i x₀ = x₀ i) n
    have hev_bp (i : ι) :
        evG i (ganeaBasepoint (∀ j, X j) x₀ n) = ganeaBasepoint (X i) (x₀ i) n :=
      ganeaMapFun_basepoint (ContinuousMap.eval i : C(∀ j, X j, X i)) rfl n
    have hev_q (i : ι) :
        (evG i).comp (ganeaMap (∀ j, X j) x₀ n) =
          (ganeaMap (X i) (x₀ i) n).comp (ContinuousMap.eval i) :=
      ganeaMapFun_comp_ganeaMap (ContinuousMap.eval i : C(∀ j, X j, X i)) rfl n
    let rPi : C(ganeaSpace (∀ i, X i) x₀ n, ∀ i, X i) :=
      ⟨fun g i ↦ (r i).1 (evG i g),
        continuous_pi fun i ↦ (r i).1.continuous.comp (evG i).continuous⟩
    refine ⟨⟨rPi, funext fun i ↦ by
      change (r i).1 (evG i (ganeaBasepoint (∀ j, X j) x₀ n)) = x₀ i
      rw [hev_bp i, (r i).2]⟩, ?_⟩
    rw [isGaneaRetraction_iff]
    refine ⟨{
      toContinuousMap :=
        ⟨fun sx i ↦ H i (sx.1, sx.2 i),
          continuous_pi fun i ↦ (H i).continuous.comp
            (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))⟩
      map_zero_left x := funext fun i ↦ by
        change H i (0, x i) = (r i).1 (evG i (ganeaMap (∀ j, X j) x₀ n x))
        rw [(H i).apply_zero, ContinuousMap.comp_apply, ← ContinuousMap.comp_apply (evG i),
          hev_q i]
        rfl
      map_one_left x := funext fun i ↦ (H i).apply_one (x i)
      prop' s x hx := by
        have hx₀ : x = x₀ := mem_singleton_iff.mp hx
        subst hx₀
        refine funext fun i ↦ ?_
        have hi := (H i).prop' s (x i) (mem_singleton (x i))
        change H i (s, x i) = (r i).1 (evG i (ganeaMap (∀ j, X j) x n x))
        refine hi.trans ?_
        rw [ContinuousMap.comp_apply, ganeaMap_basepoint, ganeaMap_basepoint, hev_bp i] }⟩

/-- Unconditional arbitrary indexed product formula for `indcocatENat`:
`indcocatENat (∀ i, X i) x₀ = ⨆ i, indcocatENat (X i) (x₀ i)`. -/
theorem indcocatENat_pi {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (x₀ : ∀ i, X i) :
    indcocatENat (∀ i, X i) x₀ = ⨆ i, indcocatENat (X i) (x₀ i) := by
  refine le_antisymm ?_ ?_
  · cases hS : ⨆ i, indcocatENat (X i) (x₀ i) with
    | top => exact le_top
    | coe n =>
      rw [indcocatENat_le_coe_iff, hasGaneaRetraction_pi_iff]
      intro i
      rw [← indcocatENat_le_coe_iff]
      exact (le_iSup (fun j ↦ indcocatENat (X j) (x₀ j)) i).trans (le_of_eq hS)
  · refine iSup_le fun i ↦ ?_
    rw [indcocatENat_def, indcocatENat_def]
    exact le_iInf fun n ↦ le_iInf fun hPi ↦
      iInf₂_le n ((hasGaneaRetraction_pi_iff x₀ n).1 hPi i)

end RetractAndProducts

end TauCeti

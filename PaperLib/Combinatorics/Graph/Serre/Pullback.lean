module

public import PaperLib.Combinatorics.Graph.Serre.GaloisCover

/-!
# Pullbacks and Product-Voltage Realizations of Serre Graphs

This module constructs categorical pullbacks (fiber products) in the category of Serre graphs
(`TauCeti.SerreGraph`), establishes base change of unramified covers, tower morphisms, and Galois
covers along pullbacks, proves the pullback-voltage and iterated-voltage-product isomorphisms over
arbitrary (possibly non-abelian) groups, and exhibits separating finite witnesses (including a
disconnected fiber product of connected Galois covers).

## Main declarations

* **Categorical pullbacks of Serre graphs**:
  `TauCeti.SerreGraph.pullback`, `TauCeti.SerreGraph.pullbackFst`,
  `TauCeti.SerreGraph.pullbackSnd`, `TauCeti.SerreGraph.pullback_comm`,
  `TauCeti.SerreGraph.pullbackLift`, `TauCeti.SerreGraph.existsUnique_pullbackLift`.
* **Base change of covers and Galois groups along pullbacks**:
  `TauCeti.SerreGraph.Hom.IsCover.pullbackFst`, `TauCeti.SerreGraph.Hom.IsCover.pullbackSnd`,
  `TauCeti.SerreGraph.pullbackCompHom`, `TauCeti.SerreGraph.Hom.IsCover.pullbackCompHom`,
  `TauCeti.SerreGraph.Hom.IsGaloisCover.pullbackFst`,
  `TauCeti.SerreGraph.pullbackDeckMulEquiv`,
  `TauCeti.SerreGraph.Hom.IsGaloisCover.pullbackDiag`,
  `TauCeti.SerreGraph.pullbackProdDeckMulEquiv`.
* **Pullbacks of orientations and derived voltage graphs**:
  `TauCeti.SerreGraph.IsOrientation.preimage`,
  `TauCeti.SerreGraph.extendVoltage_preimage`,
  `TauCeti.SerreGraph.derivedPullbackIso`,
  `TauCeti.SerreGraph.pullbackFst_comp_derivedPullbackIso`,
  `TauCeti.SerreGraph.pullbackSnd_comp_derivedPullbackIso`,
  `TauCeti.SerreGraph.existsUnique_derivedPullbackLift`,
  `TauCeti.SerreGraph.isGainAssignment_prod`,
  `TauCeti.SerreGraph.derivedCombineIso`,
  `TauCeti.SerreGraph.derivedProj_comp_derivedCombineIso`.
* **Concrete witnesses and sharpness**:
  `TauCeti.SerreGraph.roseDoubleCover`, `TauCeti.SerreGraph.roseDoubleCoverProj`,
  `TauCeti.SerreGraph.roseDoubleCover_connected`,
  `TauCeti.SerreGraph.isGaloisCover_roseDoubleCoverProj`,
  `TauCeti.SerreGraph.not_connected_pullback_roseDoubleCover`.
-/

@[expose] public section

universe u₁ v₁ u₂ v₂ u₃ v₃ u v w₁ w₂

namespace TauCeti.SerreGraph

/-! ### Categorical pullbacks of Serre graphs -/

section PullbackDefs

variable {Y₁ : SerreGraph.{u₁, v₁}} {Y₂ : SerreGraph.{u₂, v₂}} {X : SerreGraph.{u, v}}

/-- Categorical pullback (fiber product) `Y₁ ×_X Y₂` of two Serre-graph morphisms `p₁ : Y₁.Hom X`
and `p₂ : Y₂.Hom X`, with vertices `(w₁, w₂)` satisfying `p₁.mapV w₁ = p₂.mapV w₂` and darts
`(e₁, e₂)` satisfying `p₁.mapE e₁ = p₂.mapE e₂`. -/
@[instance_reducible]
def pullback (p₁ : Y₁.Hom X) (p₂ : Y₂.Hom X) : SerreGraph.{max u₁ u₂, max v₁ v₂} where
  V := {w : Y₁.V × Y₂.V // p₁.mapV w.1 = p₂.mapV w.2}
  E := {e : Y₁.E × Y₂.E // p₁.mapE e.1 = p₂.mapE e.2}
  src e := ⟨(Y₁.src e.1.1, Y₂.src e.1.2), by
    rw [← p₁.map_src, ← p₂.map_src, e.2]⟩
  rev e := ⟨(Y₁.rev e.1.1, Y₂.rev e.1.2), by
    rw [p₁.map_rev, p₂.map_rev, e.2]⟩
  rev_rev e := Subtype.ext (Prod.ext (Y₁.rev_rev e.1.1) (Y₂.rev_rev e.1.2))
  rev_ne e h := Y₁.rev_ne e.1.1 (congrArg (fun d ↦ d.1.1) h)

@[simp, grind =]
theorem pullback_src_val (p₁ : Y₁.Hom X) (p₂ : Y₂.Hom X) (e : (pullback p₁ p₂).E) :
    ((pullback p₁ p₂).src e).1 = (Y₁.src e.1.1, Y₂.src e.1.2) := rfl

@[simp, grind =]
theorem pullback_rev_val (p₁ : Y₁.Hom X) (p₂ : Y₂.Hom X) (e : (pullback p₁ p₂).E) :
    ((pullback p₁ p₂).rev e).1 = (Y₁.rev e.1.1, Y₂.rev e.1.2) := rfl

@[simp, grind =]
theorem pullback_tgt_val (p₁ : Y₁.Hom X) (p₂ : Y₂.Hom X) (e : (pullback p₁ p₂).E) :
    ((pullback p₁ p₂).tgt e).1 = (Y₁.tgt e.1.1, Y₂.tgt e.1.2) := rfl

/-- First canonical projection `π₁ : (pullback p₁ p₂) → Y₁`. -/
def pullbackFst (p₁ : Y₁.Hom X) (p₂ : Y₂.Hom X) : (pullback p₁ p₂).Hom Y₁ where
  mapV w := w.1.1
  mapE e := e.1.1
  map_src _ := rfl
  map_rev _ := rfl

@[simp, grind =]
theorem pullbackFst_mapV (p₁ : Y₁.Hom X) (p₂ : Y₂.Hom X) (w : (pullback p₁ p₂).V) :
    (pullbackFst p₁ p₂).mapV w = w.1.1 := rfl

@[simp, grind =]
theorem pullbackFst_mapE (p₁ : Y₁.Hom X) (p₂ : Y₂.Hom X) (e : (pullback p₁ p₂).E) :
    (pullbackFst p₁ p₂).mapE e = e.1.1 := rfl

/-- Second canonical projection `π₂ : (pullback p₁ p₂) → Y₂`. -/
def pullbackSnd (p₁ : Y₁.Hom X) (p₂ : Y₂.Hom X) : (pullback p₁ p₂).Hom Y₂ where
  mapV w := w.1.2
  mapE e := e.1.2
  map_src _ := rfl
  map_rev _ := rfl

@[simp, grind =]
theorem pullbackSnd_mapV (p₁ : Y₁.Hom X) (p₂ : Y₂.Hom X) (w : (pullback p₁ p₂).V) :
    (pullbackSnd p₁ p₂).mapV w = w.1.2 := rfl

@[simp, grind =]
theorem pullbackSnd_mapE (p₁ : Y₁.Hom X) (p₂ : Y₂.Hom X) (e : (pullback p₁ p₂).E) :
    (pullbackSnd p₁ p₂).mapE e = e.1.2 := rfl

/-- Commutativity of the pullback square: `p₁ ∘ π₁ = p₂ ∘ π₂`. -/
theorem pullback_comm (p₁ : Y₁.Hom X) (p₂ : Y₂.Hom X) :
    Hom.comp p₁ (pullbackFst p₁ p₂) = Hom.comp p₂ (pullbackSnd p₁ p₂) := by
  apply Hom.ext
  · ext w; rw [Hom.comp_mapV, Hom.comp_mapV, Function.comp_apply, Function.comp_apply]; exact w.2
  · ext e; rw [Hom.comp_mapE, Hom.comp_mapE, Function.comp_apply, Function.comp_apply]; exact e.2

/-- Universal lift `Z → pullback p₁ p₂` of morphisms `g₁ : Z.Hom Y₁` and `g₂ : Z.Hom Y₂`
satisfying `p₁ ∘ g₁ = p₂ ∘ g₂`. -/
def pullbackLift {Z : SerreGraph.{w₁, w₂}} {p₁ : Y₁.Hom X} {p₂ : Y₂.Hom X}
    (g₁ : Z.Hom Y₁) (g₂ : Z.Hom Y₂) (hcomm : Hom.comp p₁ g₁ = Hom.comp p₂ g₂) :
    Z.Hom (pullback p₁ p₂) where
  mapV z := ⟨(g₁.mapV z, g₂.mapV z), by
    simpa only [Hom.comp_mapV, Function.comp_apply] using congrFun (congrArg Hom.mapV hcomm) z⟩
  mapE d := ⟨(g₁.mapE d, g₂.mapE d), by
    simpa only [Hom.comp_mapE, Function.comp_apply] using congrFun (congrArg Hom.mapE hcomm) d⟩
  map_src d := Subtype.ext (Prod.ext (g₁.map_src d) (g₂.map_src d))
  map_rev d := Subtype.ext (Prod.ext (g₁.map_rev d) (g₂.map_rev d))

@[simp, grind =]
theorem pullbackFst_comp_pullbackLift {Z : SerreGraph.{w₁, w₂}} {p₁ : Y₁.Hom X} {p₂ : Y₂.Hom X}
    (g₁ : Z.Hom Y₁) (g₂ : Z.Hom Y₂) (hcomm : Hom.comp p₁ g₁ = Hom.comp p₂ g₂) :
    Hom.comp (pullbackFst p₁ p₂) (pullbackLift g₁ g₂ hcomm) = g₁ := by
  apply Hom.ext
  · ext z; rw [Hom.comp_mapV, Function.comp_apply]; rfl
  · ext d; rw [Hom.comp_mapE, Function.comp_apply]; rfl

@[simp, grind =]
theorem pullbackSnd_comp_pullbackLift {Z : SerreGraph.{w₁, w₂}} {p₁ : Y₁.Hom X} {p₂ : Y₂.Hom X}
    (g₁ : Z.Hom Y₁) (g₂ : Z.Hom Y₂) (hcomm : Hom.comp p₁ g₁ = Hom.comp p₂ g₂) :
    Hom.comp (pullbackSnd p₁ p₂) (pullbackLift g₁ g₂ hcomm) = g₂ := by
  apply Hom.ext
  · ext z; rw [Hom.comp_mapV, Function.comp_apply]; rfl
  · ext d; rw [Hom.comp_mapE, Function.comp_apply]; rfl

/-- Universal property of `pullback p₁ p₂`: existence and uniqueness of the lifted morphism. -/
theorem existsUnique_pullbackLift {Z : SerreGraph.{w₁, w₂}} {p₁ : Y₁.Hom X} {p₂ : Y₂.Hom X}
    (g₁ : Z.Hom Y₁) (g₂ : Z.Hom Y₂) (hcomm : Hom.comp p₁ g₁ = Hom.comp p₂ g₂) :
    ∃! u : Z.Hom (pullback p₁ p₂),
      Hom.comp (pullbackFst p₁ p₂) u = g₁ ∧ Hom.comp (pullbackSnd p₁ p₂) u = g₂ := by
  refine ⟨pullbackLift g₁ g₂ hcomm,
    ⟨pullbackFst_comp_pullbackLift g₁ g₂ hcomm, pullbackSnd_comp_pullbackLift g₁ g₂ hcomm⟩, ?_⟩
  rintro u ⟨hu₁, hu₂⟩
  apply Hom.ext
  · ext z
    have h₁ : (u.mapV z).1.1 = g₁.mapV z := by
      simpa only [Hom.comp_mapV, Function.comp_apply, pullbackFst_mapV] using
        congrFun (congrArg Hom.mapV hu₁) z
    have h₂ : (u.mapV z).1.2 = g₂.mapV z := by
      simpa only [Hom.comp_mapV, Function.comp_apply, pullbackSnd_mapV] using
        congrFun (congrArg Hom.mapV hu₂) z
    exact Subtype.ext (Prod.ext h₁ h₂)
  · ext d
    have h₁ : (u.mapE d).1.1 = g₁.mapE d := by
      simpa only [Hom.comp_mapE, Function.comp_apply, pullbackFst_mapE] using
        congrFun (congrArg Hom.mapE hu₁) d
    have h₂ : (u.mapE d).1.2 = g₂.mapE d := by
      simpa only [Hom.comp_mapE, Function.comp_apply, pullbackSnd_mapE] using
        congrFun (congrArg Hom.mapE hu₂) d
    exact Subtype.ext (Prod.ext h₁ h₂)

end PullbackDefs

/-! ### Base change of covers and Galois groups along pullbacks -/

section PullbackCoversGalois

variable {Y₁ : SerreGraph.{u₁, v₁}} {Y₂ : SerreGraph.{u₂, v₂}} {X : SerreGraph.{u, v}}

/-- **Cover base change**: if `p₂ : Y₂.Hom X` is a cover, then `pullbackFst p₁ p₂` is a cover. -/
theorem Hom.IsCover.pullbackFst (p₁ : Y₁.Hom X) {p₂ : Y₂.Hom X} (hp₂ : p₂.IsCover) :
    (SerreGraph.pullbackFst p₁ p₂).IsCover := by
  refine ⟨fun w₁ ↦ ?_, fun ⟨⟨w₁, w₂⟩, hw⟩ ↦ ⟨fun e he ↦ ?_, ?_, ?_⟩⟩
  · obtain ⟨w₂, hw₂⟩ := hp₂.mapV_surjective (p₁.mapV w₁)
    exact ⟨⟨(w₁, w₂), hw₂.symm⟩, rfl⟩
  · exact congrArg (fun u ↦ u.1.1) he
  · rintro ⟨⟨e₁, e₂⟩, he⟩ he_src ⟨⟨e₁', e₂'⟩, he'⟩ he'_src (rfl : e₁ = e₁')
    apply Subtype.ext
    refine Prod.ext rfl ?_
    have he₂_src : Y₂.src e₂ = w₂ := congrArg (fun u ↦ u.1.2) he_src
    have he₂'_src : Y₂.src e₂' = w₂ := congrArg (fun u ↦ u.1.2) he'_src
    exact (hp₂.bijOn_outDarts w₂).injOn he₂_src he₂'_src (he.symm.trans he')
  · intro e₁ (he₁ : Y₁.src e₁ = w₁)
    have hp₁e : X.src (p₁.mapE e₁) = p₂.mapV w₂ :=
      (p₁.map_src e₁).trans ((congrArg p₁.mapV he₁).trans hw)
    obtain ⟨e₂, he₂_src, he₂_map⟩ := (hp₂.bijOn_outDarts w₂).surjOn hp₁e
    exact ⟨⟨(e₁, e₂), he₂_map.symm⟩, Subtype.ext (Prod.ext he₁ he₂_src), rfl⟩

/-- Symmetric cover base change: if `p₁ : Y₁.Hom X` is a cover, then `pullbackSnd p₁ p₂` is a
cover. -/
theorem Hom.IsCover.pullbackSnd {p₁ : Y₁.Hom X} (hp₁ : p₁.IsCover) (p₂ : Y₂.Hom X) :
    (SerreGraph.pullbackSnd p₁ p₂).IsCover := by
  refine ⟨fun w₂ ↦ ?_, fun ⟨⟨w₁, w₂⟩, hw⟩ ↦ ⟨fun e he ↦ ?_, ?_, ?_⟩⟩
  · obtain ⟨w₁, hw₁⟩ := hp₁.mapV_surjective (p₂.mapV w₂)
    exact ⟨⟨(w₁, w₂), hw₁⟩, rfl⟩
  · exact congrArg (fun u ↦ u.1.2) he
  · rintro ⟨⟨e₁, e₂⟩, he⟩ he_src ⟨⟨e₁', e₂'⟩, he'⟩ he'_src (rfl : e₂ = e₂')
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    have he₁_src : Y₁.src e₁ = w₁ := congrArg (fun u ↦ u.1.1) he_src
    have he₁'_src : Y₁.src e₁' = w₁ := congrArg (fun u ↦ u.1.1) he'_src
    exact (hp₁.bijOn_outDarts w₁).injOn he₁_src he₁'_src (he.trans he'.symm)
  · intro e₂ (he₂ : Y₂.src e₂ = w₂)
    have hp₂e : X.src (p₂.mapE e₂) = p₁.mapV w₁ :=
      (p₂.map_src e₂).trans ((congrArg p₂.mapV he₂).trans hw.symm)
    obtain ⟨e₁, he₁_src, he₁_map⟩ := (hp₁.bijOn_outDarts w₁).surjOn hp₂e
    exact ⟨⟨(e₁, e₂), he₁_map⟩, Subtype.ext (Prod.ext he₁_src he₂), rfl⟩

/-- Canonical transition morphism `Y ×_X X₂ → Y ×_X X₁` induced by pulling back a composition
`q₁ ∘ q₂ : X₂ → X₁ → X` along `f : Y → X`. -/
def pullbackCompHom {Y : SerreGraph.{u₁, v₁}} {X : SerreGraph.{u, v}}
    {X₁ : SerreGraph.{u₂, v₂}} {X₂ : SerreGraph.{u₃, v₃}}
    (f : Y.Hom X) (q₁ : X₁.Hom X) (q₂ : X₂.Hom X₁) :
    (pullback f (Hom.comp q₁ q₂)).Hom (pullback f q₁) :=
  pullbackLift (pullbackFst f (Hom.comp q₁ q₂))
    (Hom.comp q₂ (pullbackSnd f (Hom.comp q₁ q₂)))
    ((pullback_comm f (Hom.comp q₁ q₂)).trans
      (Hom.comp_assoc (pullback f (Hom.comp q₁ q₂))
        (pullbackSnd f (Hom.comp q₁ q₂)) q₂ q₁).symm)

@[simp, grind =]
theorem pullbackFst_comp_pullbackCompHom {Y : SerreGraph.{u₁, v₁}} {X : SerreGraph.{u, v}}
    {X₁ : SerreGraph.{u₂, v₂}} {X₂ : SerreGraph.{u₃, v₃}}
    (f : Y.Hom X) (q₁ : X₁.Hom X) (q₂ : X₂.Hom X₁) :
    Hom.comp (pullbackFst f q₁) (pullbackCompHom f q₁ q₂) = pullbackFst f (Hom.comp q₁ q₂) :=
  pullbackFst_comp_pullbackLift _ _ _

@[simp, grind =]
theorem pullbackSnd_comp_pullbackCompHom {Y : SerreGraph.{u₁, v₁}} {X : SerreGraph.{u, v}}
    {X₁ : SerreGraph.{u₂, v₂}} {X₂ : SerreGraph.{u₃, v₃}}
    (f : Y.Hom X) (q₁ : X₁.Hom X) (q₂ : X₂.Hom X₁) :
    Hom.comp (pullbackSnd f q₁) (pullbackCompHom f q₁ q₂) =
      Hom.comp q₂ (pullbackSnd f (Hom.comp q₁ q₂)) :=
  pullbackSnd_comp_pullbackLift _ _ _

/-- **Tower cover base change**: if `q₁ : X₁ → X` and `q₂ : X₂ → X₁` are covers, then the
induced pullback transition morphism `pullbackCompHom f q₁ q₂` is a cover. -/
theorem Hom.IsCover.pullbackCompHom {Y : SerreGraph.{u₁, v₁}} {X : SerreGraph.{u, v}}
    {X₁ : SerreGraph.{u₂, v₂}} {X₂ : SerreGraph.{u₃, v₃}}
    (f : Y.Hom X) {q₁ : X₁.Hom X} {q₂ : X₂.Hom X₁} (hq₁ : q₁.IsCover) (hq₂ : q₂.IsCover) :
    (SerreGraph.pullbackCompHom f q₁ q₂).IsCover := by
  have hπ₁ : (SerreGraph.pullbackFst f q₁).IsCover := hq₁.pullbackFst f
  have hπ : (SerreGraph.pullbackFst f (Hom.comp q₁ q₂)).IsCover := (hq₁.comp hq₂).pullbackFst f
  refine ⟨fun ⟨⟨w, x₁⟩, hwx₁⟩ ↦ ?_, fun wx₂ ↦ ⟨fun e he ↦ ?_, ?_, ?_⟩⟩
  · obtain ⟨x₂, rfl⟩ := hq₂.mapV_surjective x₁
    have hwx₂ : f.mapV w = (Hom.comp q₁ q₂).mapV x₂ := by
      rw [Hom.comp_mapV, Function.comp_apply]
      exact hwx₁
    refine ⟨⟨(w, x₂), hwx₂⟩, Subtype.ext (Prod.ext rfl ?_)⟩
    change (Hom.comp q₂ (SerreGraph.pullbackSnd f (Hom.comp q₁ q₂))).mapV ⟨(w, x₂), hwx₂⟩ =
      q₂.mapV x₂
    rw [Hom.comp_mapV, Function.comp_apply]
    rfl
  · exact ((SerreGraph.pullbackCompHom f q₁ q₂).map_src e).trans
      (congrArg (SerreGraph.pullbackCompHom f q₁ q₂).mapV he)
  · intro e₁ he₁ e₂ he₂ heq
    have hcomp_eq : (SerreGraph.pullbackFst f (Hom.comp q₁ q₂)).mapE e₁ =
        (SerreGraph.pullbackFst f (Hom.comp q₁ q₂)).mapE e₂ := by
      have hmap := congrArg (SerreGraph.pullbackFst f q₁).mapE heq
      have hcomm_e := congrFun (congrArg Hom.mapE (pullbackFst_comp_pullbackCompHom f q₁ q₂))
      have h₁ := hcomm_e e₁
      have h₂ := hcomm_e e₂
      simp only [Hom.comp_mapE, Function.comp_apply] at h₁ h₂
      exact h₁.symm.trans (hmap.trans h₂)
    exact (hπ.bijOn_outDarts wx₂).injOn he₁ he₂ hcomp_eq
  · intro e₁ he₁
    have he₁_Y : (SerreGraph.pullbackFst f q₁).mapE e₁ ∈ Y.dartStar wx₂.1.1 :=
      (hπ₁.bijOn_outDarts _).mapsTo he₁
    obtain ⟨e₂, he₂_src, he₂_map⟩ := (hπ.bijOn_outDarts wx₂).surjOn he₁_Y
    refine ⟨e₂, he₂_src, ?_⟩
    have hmap_src : (SerreGraph.pullbackCompHom f q₁ q₂).mapE e₂ ∈
        (pullback f q₁).dartStar ((SerreGraph.pullbackCompHom f q₁ q₂).mapV wx₂) :=
      ((SerreGraph.pullbackCompHom f q₁ q₂).map_src e₂).trans
        (congrArg (SerreGraph.pullbackCompHom f q₁ q₂).mapV he₂_src)
    have hcomm_e₂ := congrFun (congrArg Hom.mapE (pullbackFst_comp_pullbackCompHom f q₁ q₂)) e₂
    simp only [Hom.comp_mapE, Function.comp_apply] at hcomm_e₂
    exact (hπ₁.bijOn_outDarts _).injOn hmap_src he₁ (hcomm_e₂.trans he₂_map)

/-- Automorphism of `pullback p₁ p₂` acting on the two factors by `(σ₁, σ₂)` where
`σ₁ ∈ p₁.deckSubgroup` and `σ₂ ∈ p₂.deckSubgroup`. -/
def pullbackProdAut (p₁ : Y₁.Hom X) (p₂ : Y₂.Hom X) (σ₁ : p₁.deckSubgroup)
    (σ₂ : p₂.deckSubgroup) : (pullback p₁ p₂).Aut where
  equivV :=
    { toFun := fun w ↦ ⟨(σ₁.1 • w.1.1, σ₂.1 • w.1.2), by
        rw [p₁.mapV_smul_of_mem_deckSubgroup σ₁.2, p₂.mapV_smul_of_mem_deckSubgroup σ₂.2, w.2]⟩
      invFun := fun w ↦ ⟨(σ₁.1⁻¹ • w.1.1, σ₂.1⁻¹ • w.1.2), by
        rw [p₁.mapV_smul_of_mem_deckSubgroup (p₁.deckSubgroup.inv_mem σ₁.2),
          p₂.mapV_smul_of_mem_deckSubgroup (p₂.deckSubgroup.inv_mem σ₂.2), w.2]⟩
      left_inv := fun w ↦ Subtype.ext (Prod.ext (inv_smul_smul _ _) (inv_smul_smul _ _))
      right_inv := fun w ↦ Subtype.ext (Prod.ext (smul_inv_smul _ _) (smul_inv_smul _ _)) }
  equivE :=
    { toFun := fun e ↦ ⟨(σ₁.1 • e.1.1, σ₂.1 • e.1.2), by
        rw [p₁.mapE_smul_of_mem_deckSubgroup σ₁.2, p₂.mapE_smul_of_mem_deckSubgroup σ₂.2, e.2]⟩
      invFun := fun e ↦ ⟨(σ₁.1⁻¹ • e.1.1, σ₂.1⁻¹ • e.1.2), by
        rw [p₁.mapE_smul_of_mem_deckSubgroup (p₁.deckSubgroup.inv_mem σ₁.2),
          p₂.mapE_smul_of_mem_deckSubgroup (p₂.deckSubgroup.inv_mem σ₂.2), e.2]⟩
      left_inv := fun e ↦ Subtype.ext (Prod.ext (inv_smul_smul _ _) (inv_smul_smul _ _))
      right_inv := fun e ↦ Subtype.ext (Prod.ext (smul_inv_smul _ _) (smul_inv_smul _ _)) }
  map_src e := Subtype.ext (Prod.ext (Aut.src_smul _ _) (Aut.src_smul _ _))
  map_rev e := Subtype.ext (Prod.ext (Aut.rev_smul _ _).symm (Aut.rev_smul _ _).symm)

@[simp, grind =]
theorem pullbackProdAut_smul_vertex_val (p₁ : Y₁.Hom X) (p₂ : Y₂.Hom X)
    (σ₁ : p₁.deckSubgroup) (σ₂ : p₂.deckSubgroup) (w : (pullback p₁ p₂).V) :
    (pullbackProdAut p₁ p₂ σ₁ σ₂ • w).1 = (σ₁.1 • w.1.1, σ₂.1 • w.1.2) := rfl

@[simp, grind =]
theorem pullbackProdAut_smul_dart_val (p₁ : Y₁.Hom X) (p₂ : Y₂.Hom X)
    (σ₁ : p₁.deckSubgroup) (σ₂ : p₂.deckSubgroup) (e : (pullback p₁ p₂).E) :
    (pullbackProdAut p₁ p₂ σ₁ σ₂ • e).1 = (σ₁.1 • e.1.1, σ₂.1 • e.1.2) := rfl

/-- Canonical homomorphism `p₂.deckSubgroup →* (pullbackFst p₁ p₂).deckSubgroup` acting via
`(w₁, w₂) ↦ (w₁, σ • w₂)`. -/
def pullbackDeckHom (p₁ : Y₁.Hom X) (p₂ : Y₂.Hom X) :
    p₂.deckSubgroup →* (pullbackFst p₁ p₂).deckSubgroup where
  toFun σ := ⟨pullbackProdAut p₁ p₂ 1 σ, by
    rw [Hom.mem_deckSubgroup_iff]
    apply Hom.ext
    · ext w; simp [Hom.comp_mapV, ← Aut.smul_vertex_def]
    · ext e; simp [Hom.comp_mapE, ← Aut.smul_dart_def]⟩
  map_one' := Subtype.ext <| Iso.ext
    (fun w ↦ Subtype.ext (Prod.ext (one_smul _ _) (one_smul _ _)))
    (fun e ↦ Subtype.ext (Prod.ext (one_smul _ _) (one_smul _ _)))
  map_mul' σ τ := Subtype.ext <| Iso.ext
    (fun w ↦ Subtype.ext (Prod.ext
      ((one_smul _ _).trans ((one_smul _ _).symm.trans (one_smul _ _).symm))
      (mul_smul σ.1 τ.1 w.1.2)))
    (fun e ↦ Subtype.ext (Prod.ext
      ((one_smul _ _).trans ((one_smul _ _).symm.trans (one_smul _ _).symm))
      (mul_smul σ.1 τ.1 e.1.2)))

/-- **Galois base change along pullbacks**: if `pullback p₁ p₂` is connected and `p₂` is a Galois
cover, then `pullbackFst p₁ p₂` is a Galois cover. -/
theorem Hom.IsGaloisCover.pullbackFst (p₁ : Y₁.Hom X) {p₂ : Y₂.Hom X} (hp₂ : p₂.IsGaloisCover)
    (hconn : (pullback p₁ p₂).Connected) :
    (SerreGraph.pullbackFst p₁ p₂).IsGaloisCover := by
  refine ⟨hp₂.isCover.pullbackFst p₁, hconn, ?_⟩
  rintro ⟨⟨w₁, w₂⟩, hw⟩ ⟨⟨w₁', w₂'⟩, hw'⟩ hfst
  have hw₁_eq : w₁ = w₁' := hfst
  subst hw₁_eq
  obtain ⟨σ, hσ⟩ := (hp₂.existsUnique_deck_of_mapV_eq (hw.symm.trans hw')).exists
  refine ⟨(pullbackDeckHom p₁ p₂ σ).1, (pullbackDeckHom p₁ p₂ σ).2, ?_⟩
  exact Subtype.ext (Prod.ext (one_smul _ w₁) hσ)

/-- **Galois group isomorphism under pullback**: when `pullback p₁ p₂` is connected and `p₂` is a
Galois cover, `p₂.deckSubgroup ≃* (pullbackFst p₁ p₂).deckSubgroup`. -/
noncomputable def pullbackDeckMulEquiv (p₁ : Y₁.Hom X) {p₂ : Y₂.Hom X} (hp₂ : p₂.IsGaloisCover)
    (hconn : (pullback p₁ p₂).Connected) :
    p₂.deckSubgroup ≃* (pullbackFst p₁ p₂).deckSubgroup := by
  let w₀ : (pullback p₁ p₂).V := Classical.choice (((pullback p₁ p₂).connected_iff.mp hconn).1)
  refine MulEquiv.ofBijective (pullbackDeckHom p₁ p₂) ⟨fun σ₁ σ₂ h ↦ ?_, fun ⟨τ, hτ⟩ ↦ ?_⟩
  · have heq : ((pullbackDeckHom p₁ p₂ σ₁) : (pullback p₁ p₂).Aut) =
        ((pullbackDeckHom p₁ p₂ σ₂) : (pullback p₁ p₂).Aut) := congrArg Subtype.val h
    have hev : σ₁.1 • w₀.1.2 = σ₂.1 • w₀.1.2 :=
      congrArg (fun u : (pullback p₁ p₂).V ↦ u.1.2) (congrArg (· • w₀) heq)
    exact Subtype.ext (hp₂.isCover.aut_eq_of_comp_eq_of_smul_eq hp₂.connected
      (σ₁.2.trans σ₂.2.symm) hev)
  · have hw₁ : (τ • w₀).1.1 = w₀.1.1 :=
      (pullbackFst p₁ p₂).mapV_smul_of_mem_deckSubgroup hτ w₀
    have hp₂_eq : p₂.mapV w₀.1.2 = p₂.mapV (τ • w₀).1.2 :=
      w₀.2.symm.trans ((congrArg p₁.mapV hw₁.symm).trans (τ • w₀).2)
    obtain ⟨σ, hσ⟩ := (hp₂.existsUnique_deck_of_mapV_eq hp₂_eq).exists
    refine ⟨σ, Subtype.ext ?_⟩
    apply (hp₂.isCover.pullbackFst p₁).aut_eq_of_comp_eq_of_smul_eq hconn
      ((pullbackDeckHom p₁ p₂ σ).2.trans hτ.symm) (w₀ := w₀)
    exact Subtype.ext (Prod.ext ((one_smul _ _).trans hw₁.symm) hσ)

/-- Canonical homomorphism
`p₁.deckSubgroup × p₂.deckSubgroup →* (p₁ ∘ pullbackFst p₁ p₂).deckSubgroup`. -/
def pullbackProdDeckHom (p₁ : Y₁.Hom X) (p₂ : Y₂.Hom X) :
    p₁.deckSubgroup × p₂.deckSubgroup →* (Hom.comp p₁ (pullbackFst p₁ p₂)).deckSubgroup where
  toFun σ := ⟨pullbackProdAut p₁ p₂ σ.1 σ.2, by
    rw [Hom.mem_deckSubgroup_iff]
    apply Hom.ext
    · ext w
      simp only [Hom.comp_mapV, Function.comp_apply, Iso.toHom_mapV, ← Aut.smul_vertex_def,
        pullbackFst_mapV, pullbackProdAut_smul_vertex_val]
      exact p₁.mapV_smul_of_mem_deckSubgroup σ.1.2 w.1.1
    · ext e
      simp only [Hom.comp_mapE, Function.comp_apply, Iso.toHom_mapE, ← Aut.smul_dart_def,
        pullbackFst_mapE, pullbackProdAut_smul_dart_val]
      exact p₁.mapE_smul_of_mem_deckSubgroup σ.1.2 e.1.1⟩
  map_one' := Subtype.ext <| Iso.ext
    (fun w ↦ Subtype.ext (Prod.ext (one_smul _ _) (one_smul _ _)))
    (fun e ↦ Subtype.ext (Prod.ext (one_smul _ _) (one_smul _ _)))
  map_mul' σ τ := Subtype.ext <| Iso.ext
    (fun w ↦ Subtype.ext (Prod.ext (mul_smul _ _ _) (mul_smul _ _ _)))
    (fun e ↦ Subtype.ext (Prod.ext (mul_smul _ _ _) (mul_smul _ _ _)))

/-- **Diagonal Galois cover of a connected fiber product**: if `pullback p₁ p₂` is connected and
both `p₁` and `p₂` are Galois covers, then `p₁ ∘ pullbackFst p₁ p₂` is a Galois cover. -/
theorem Hom.IsGaloisCover.pullbackDiag {p₁ : Y₁.Hom X} {p₂ : Y₂.Hom X}
    (hp₁ : p₁.IsGaloisCover) (hp₂ : p₂.IsGaloisCover) (hconn : (pullback p₁ p₂).Connected) :
    (Hom.comp p₁ (SerreGraph.pullbackFst p₁ p₂)).IsGaloisCover := by
  refine ⟨hp₁.isCover.comp (hp₂.isCover.pullbackFst p₁), hconn, fun w w' hww' ↦ ?_⟩
  have hp₁_eq : p₁.mapV w.1.1 = p₁.mapV w'.1.1 := by
    simpa only [Hom.comp_mapV, Function.comp_apply, pullbackFst_mapV] using hww'
  have hp₂_eq : p₂.mapV w.1.2 = p₂.mapV w'.1.2 := w.2.symm.trans (hp₁_eq.trans w'.2)
  obtain ⟨σ₁, hσ₁⟩ := (hp₁.existsUnique_deck_of_mapV_eq hp₁_eq).exists
  obtain ⟨σ₂, hσ₂⟩ := (hp₂.existsUnique_deck_of_mapV_eq hp₂_eq).exists
  exact ⟨(pullbackProdDeckHom p₁ p₂ (σ₁, σ₂)).1, (pullbackProdDeckHom p₁ p₂ (σ₁, σ₂)).2,
    Subtype.ext (Prod.ext hσ₁ hσ₂)⟩

/-- **Product Galois group isomorphism for a connected fiber product**:
`p₁.deckSubgroup × p₂.deckSubgroup ≃* (Hom.comp p₁ (pullbackFst p₁ p₂)).deckSubgroup`. -/
noncomputable def pullbackProdDeckMulEquiv {p₁ : Y₁.Hom X} {p₂ : Y₂.Hom X}
    (hp₁ : p₁.IsGaloisCover) (hp₂ : p₂.IsGaloisCover) (hconn : (pullback p₁ p₂).Connected) :
    p₁.deckSubgroup × p₂.deckSubgroup ≃* (Hom.comp p₁ (pullbackFst p₁ p₂)).deckSubgroup := by
  let w₀ : (pullback p₁ p₂).V := Classical.choice (((pullback p₁ p₂).connected_iff.mp hconn).1)
  refine MulEquiv.ofBijective (pullbackProdDeckHom p₁ p₂) ⟨fun σ τ h ↦ ?_, fun ⟨γ, hγ⟩ ↦ ?_⟩
  · have heq : ((pullbackProdDeckHom p₁ p₂ σ) : (pullback p₁ p₂).Aut) =
        ((pullbackProdDeckHom p₁ p₂ τ) : (pullback p₁ p₂).Aut) := congrArg Subtype.val h
    have h₁ : σ.1.1 • w₀.1.1 = τ.1.1 • w₀.1.1 :=
      congrArg (fun u : (pullback p₁ p₂).V ↦ u.1.1) (congrArg (· • w₀) heq)
    have h₂ : σ.2.1 • w₀.1.2 = τ.2.1 • w₀.1.2 :=
      congrArg (fun u : (pullback p₁ p₂).V ↦ u.1.2) (congrArg (· • w₀) heq)
    exact Prod.ext
      (Subtype.ext (hp₁.isCover.aut_eq_of_comp_eq_of_smul_eq hp₁.connected
        (σ.1.2.trans τ.1.2.symm) h₁))
      (Subtype.ext (hp₂.isCover.aut_eq_of_comp_eq_of_smul_eq hp₂.connected
        (σ.2.2.trans τ.2.2.symm) h₂))
  · have hproj := (Hom.comp p₁ (pullbackFst p₁ p₂)).mapV_smul_of_mem_deckSubgroup hγ w₀
    have hp₁_eq : p₁.mapV w₀.1.1 = p₁.mapV (γ • w₀).1.1 := by
      simpa only [Hom.comp_mapV, Function.comp_apply, pullbackFst_mapV] using hproj.symm
    have hp₂_eq : p₂.mapV w₀.1.2 = p₂.mapV (γ • w₀).1.2 :=
      w₀.2.symm.trans (hp₁_eq.trans (γ • w₀).2)
    obtain ⟨σ₁, hσ₁⟩ := (hp₁.existsUnique_deck_of_mapV_eq hp₁_eq).exists
    obtain ⟨σ₂, hσ₂⟩ := (hp₂.existsUnique_deck_of_mapV_eq hp₂_eq).exists
    refine ⟨(σ₁, σ₂), Subtype.ext ?_⟩
    apply (hp₁.isCover.comp (hp₂.isCover.pullbackFst p₁)).aut_eq_of_comp_eq_of_smul_eq hconn
      ((pullbackProdDeckHom p₁ p₂ (σ₁, σ₂)).2.trans hγ.symm) (w₀ := w₀)
    exact Subtype.ext (Prod.ext hσ₁ hσ₂)

end PullbackCoversGalois

/-! ### Pullbacks of orientations and derived voltage graphs -/

section PullbackVoltage

/-- Pulling back an orientation `O` of `X` along any morphism `f : Y.Hom X` yields an orientation
`f.mapE ⁻¹' O` of `Y`. -/
theorem IsOrientation.preimage {Y : SerreGraph.{u₁, v₁}} {X : SerreGraph.{u, v}}
    {O : Set X.E} (hO : X.IsOrientation O) (f : Y.Hom X) :
    Y.IsOrientation (f.mapE ⁻¹' O) := by
  rw [Y.isOrientation_iff]
  intro e
  simp only [Set.mem_preimage, f.map_rev]
  exact (X.isOrientation_iff O).mp hO (f.mapE e)

/-- Compatibility of `extendVoltage` with orientation pullback along `f : Y.Hom X`. -/
theorem extendVoltage_preimage {Y : SerreGraph.{u₁, v₁}} {X : SerreGraph.{u, v}}
    {G : Type w₁} [Group G] {O : Set X.E} (hO : X.IsOrientation O) (f : Y.Hom X) (α₀ : O → G) :
    Y.extendVoltage (hO.preimage f) (fun e ↦ α₀ ⟨f.mapE e.1, e.2⟩) =
      X.extendVoltage hO α₀ ∘ f.mapE := by
  ext e
  by_cases he : f.mapE e ∈ O
  · have he' : e ∈ f.mapE ⁻¹' O := he
    rw [Y.extendVoltage_of_mem (hO.preimage f) _ he', Function.comp_apply,
      X.extendVoltage_of_mem hO α₀ he]
  · have he' : e ∉ f.mapE ⁻¹' O := he
    rw [Y.extendVoltage_of_notMem (hO.preimage f) _ he', Function.comp_apply,
      X.extendVoltage_of_notMem hO α₀ he]
    congr 2
    exact Subtype.ext (f.map_rev e)

/-- Functorial morphism `(Y.derivedGraph (ψ ∘ f.mapE) ...) → (X.derivedGraph ψ hψ)` over
`f : Y → X` acting as the identity on group sheets. -/
def derivedBaseMapHom {Y : SerreGraph.{u₁, v₁}} {X : SerreGraph.{u, v}} {G : Type w₁} [Group G]
    (f : Y.Hom X) {ψ : X.E → G} (hψ : X.IsGainAssignment ψ) :
    (Y.derivedGraph (ψ ∘ f.mapE) (hψ.comp_hom f)).Hom (X.derivedGraph ψ hψ) where
  mapV gw := (gw.1, f.mapV gw.2)
  mapE ge := (ge.1, f.mapE ge.2)
  map_src := fun ⟨_, e⟩ ↦ Prod.ext rfl (f.map_src e)
  map_rev := fun ⟨_, e⟩ ↦ Prod.ext rfl (f.map_rev e)

/-- **Pullback realization of pulled-back voltages**: for any morphism `f : Y.Hom X` and gain
assignment `ψ : X.E → G`, `Y.derivedGraph (ψ ∘ f.mapE) (hψ.comp_hom f)` is canonically isomorphic
to `pullback f (X.derivedProj hψ)`. -/
def derivedPullbackIso {Y : SerreGraph.{u₁, v₁}} {X : SerreGraph.{u, v}} {G : Type w₁} [Group G]
    (f : Y.Hom X) {ψ : X.E → G} (hψ : X.IsGainAssignment ψ) :
    (Y.derivedGraph (ψ ∘ f.mapE) (hψ.comp_hom f)).Iso (pullback f (X.derivedProj hψ)) where
  equivV :=
    { toFun := fun gw ↦ ⟨(gw.2, (gw.1, f.mapV gw.2)), rfl⟩
      invFun := fun w ↦ (w.1.2.1, w.1.1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, ⟨_, _⟩⟩, hw⟩ ↦ Subtype.ext (Prod.ext rfl (Prod.ext rfl hw)) }
  equivE :=
    { toFun := fun ge ↦ ⟨(ge.2, (ge.1, f.mapE ge.2)), rfl⟩
      invFun := fun e ↦ (e.1.2.1, e.1.1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, ⟨_, _⟩⟩, he⟩ ↦ Subtype.ext (Prod.ext rfl (Prod.ext rfl he)) }
  map_src := fun ⟨_, e⟩ ↦ Subtype.ext (Prod.ext rfl (Prod.ext rfl (f.map_src e)))
  map_rev := fun ⟨_, e⟩ ↦ Subtype.ext (Prod.ext rfl (Prod.ext rfl (f.map_rev e)))

@[simp, grind =]
theorem pullbackFst_comp_derivedPullbackIso {Y : SerreGraph.{u₁, v₁}} {X : SerreGraph.{u, v}}
    {G : Type w₁} [Group G] (f : Y.Hom X) {ψ : X.E → G} (hψ : X.IsGainAssignment ψ) :
    Hom.comp (pullbackFst f (X.derivedProj hψ)) (derivedPullbackIso f hψ).toHom =
      Y.derivedProj (hψ.comp_hom f) := by
  apply Hom.ext
  · ext gw; rw [Hom.comp_mapV, Function.comp_apply]; rfl
  · ext ge; rw [Hom.comp_mapE, Function.comp_apply]; rfl

@[simp, grind =]
theorem pullbackSnd_comp_derivedPullbackIso {Y : SerreGraph.{u₁, v₁}} {X : SerreGraph.{u, v}}
    {G : Type w₁} [Group G] (f : Y.Hom X) {ψ : X.E → G} (hψ : X.IsGainAssignment ψ) :
    Hom.comp (pullbackSnd f (X.derivedProj hψ)) (derivedPullbackIso f hψ).toHom =
      derivedBaseMapHom f hψ := by
  apply Hom.ext
  · ext gw; rw [Hom.comp_mapV, Function.comp_apply]; rfl
  · ext ge; rw [Hom.comp_mapE, Function.comp_apply]; rfl

/-- Universal pullback property for `Y.derivedGraph (ψ ∘ f.mapE) (hψ.comp_hom f)`. -/
theorem existsUnique_derivedPullbackLift {Z : SerreGraph.{u₂, v₂}} {Y : SerreGraph.{u₁, v₁}}
    {X : SerreGraph.{u, v}} {G : Type w₁} [Group G] (f : Y.Hom X) {ψ : X.E → G}
    (hψ : X.IsGainAssignment ψ) (g₁ : Z.Hom Y) (g₂ : Z.Hom (X.derivedGraph ψ hψ))
    (hcomm : Hom.comp f g₁ = Hom.comp (X.derivedProj hψ) g₂) :
    ∃! u : Z.Hom (Y.derivedGraph (ψ ∘ f.mapE) (hψ.comp_hom f)),
      Hom.comp (Y.derivedProj (hψ.comp_hom f)) u = g₁ ∧
        Hom.comp (derivedBaseMapHom f hψ) u = g₂ := by
  let φ := derivedPullbackIso f hψ
  let L := pullbackLift g₁ g₂ hcomm
  refine ⟨Hom.comp φ.symm.toHom L, ⟨?_, ?_⟩, fun u ⟨hu₁, hu₂⟩ ↦ ?_⟩
  · calc
      Hom.comp (Y.derivedProj (hψ.comp_hom f)) (Hom.comp φ.symm.toHom L)
        = Hom.comp (Hom.comp (pullbackFst f (X.derivedProj hψ)) φ.toHom)
            (Hom.comp φ.symm.toHom L) := by rw [pullbackFst_comp_derivedPullbackIso]
      _ = Hom.comp (pullbackFst f (X.derivedProj hψ))
            (Hom.comp (Hom.comp φ.toHom φ.symm.toHom) L) := by
          rw [← Hom.comp_assoc Z, Hom.comp_assoc Z L φ.symm.toHom φ.toHom]
      _ = g₁ := by rw [φ.toHom_comp_symm, Hom.id_comp, pullbackFst_comp_pullbackLift]
  · calc
      Hom.comp (derivedBaseMapHom f hψ) (Hom.comp φ.symm.toHom L)
        = Hom.comp (Hom.comp (pullbackSnd f (X.derivedProj hψ)) φ.toHom)
            (Hom.comp φ.symm.toHom L) := by rw [pullbackSnd_comp_derivedPullbackIso]
      _ = Hom.comp (pullbackSnd f (X.derivedProj hψ))
            (Hom.comp (Hom.comp φ.toHom φ.symm.toHom) L) := by
          rw [← Hom.comp_assoc Z, Hom.comp_assoc Z L φ.symm.toHom φ.toHom]
      _ = g₂ := by rw [φ.toHom_comp_symm, Hom.id_comp, pullbackSnd_comp_pullbackLift]
  · have hu' : Hom.comp φ.toHom u = L := by
      refine (existsUnique_pullbackLift g₁ g₂ hcomm).unique ⟨?_, ?_⟩
        ⟨pullbackFst_comp_pullbackLift _ _ _, pullbackSnd_comp_pullbackLift _ _ _⟩
      · rw [Hom.comp_assoc Z u φ.toHom, pullbackFst_comp_derivedPullbackIso, hu₁]
      · rw [Hom.comp_assoc Z u φ.toHom, pullbackSnd_comp_derivedPullbackIso, hu₂]
    calc
      u = Hom.comp (Hom.comp φ.symm.toHom φ.toHom) u := by rw [φ.symm_comp_toHom, Hom.id_comp]
      _ = Hom.comp φ.symm.toHom (Hom.comp φ.toHom u) :=
          (Hom.comp_assoc Z u φ.toHom φ.symm.toHom).symm
      _ = Hom.comp φ.symm.toHom L := by rw [hu']

/-- Pairing two gain assignments `β : X.E → G₂` and `α : X.E → G₁` gives a product gain assignment
`X.E → G₂ × G₁` for arbitrary (possibly non-abelian) groups `G₁, G₂`. -/
theorem isGainAssignment_prod {X : SerreGraph.{u, v}} {G₁ : Type w₁} {G₂ : Type w₂}
    [Group G₁] [Group G₂] {β : X.E → G₂} {α : X.E → G₁}
    (hβ : X.IsGainAssignment β) (hα : X.IsGainAssignment α) :
    X.IsGainAssignment (fun e ↦ (β e, α e)) :=
  fun e ↦ Prod.ext (hβ e) (hα e)

/-- **Combining iterated derived voltage covers**: for arbitrary groups `G₁, G₂` and gain
assignments `β : X.E → G₂` and `α : X.E → G₁`, the product-group derived graph
`X.derivedGraph (fun e ↦ (β e, α e)) ...` is canonically isomorphic over `X` to the iterated
derived graph `(X.derivedGraph β hβ).derivedGraph (α ∘ (X.derivedProj hβ).mapE) ...`. -/
def derivedCombineIso {X : SerreGraph.{u, v}} {G₁ : Type w₁} {G₂ : Type w₂} [Group G₁] [Group G₂]
    {β : X.E → G₂} {α : X.E → G₁} (hβ : X.IsGainAssignment β) (hα : X.IsGainAssignment α) :
    (X.derivedGraph (fun e ↦ (β e, α e)) (isGainAssignment_prod hβ hα)).Iso
      ((X.derivedGraph β hβ).derivedGraph
        (α ∘ (X.derivedProj hβ).mapE) (hα.comp_hom (X.derivedProj hβ))) where
  equivV :=
    { toFun := fun g₂₁v ↦ (g₂₁v.1.2, (g₂₁v.1.1, g₂₁v.2))
      invFun := fun g₁g₂v ↦ ((g₁g₂v.2.1, g₁g₂v.1), g₁g₂v.2.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  equivE :=
    { toFun := fun g₂₁e ↦ (g₂₁e.1.2, (g₂₁e.1.1, g₂₁e.2))
      invFun := fun g₁g₂e ↦ ((g₁g₂e.2.1, g₁g₂e.1), g₁g₂e.2.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  map_src := fun _ ↦ rfl
  map_rev := fun _ ↦ rfl

@[simp, grind =]
theorem derivedCombineIso_equivV_apply {X : SerreGraph.{u, v}} {G₁ : Type w₁} {G₂ : Type w₂}
    [Group G₁] [Group G₂] {β : X.E → G₂} {α : X.E → G₁}
    (hβ : X.IsGainAssignment β) (hα : X.IsGainAssignment α) (g₂ : G₂) (g₁ : G₁) (v : X.V) :
    (derivedCombineIso hβ hα).equivV ((g₂, g₁), v) = (g₁, (g₂, v)) := rfl

@[simp, grind =]
theorem derivedCombineIso_equivE_apply {X : SerreGraph.{u, v}} {G₁ : Type w₁} {G₂ : Type w₂}
    [Group G₁] [Group G₂] {β : X.E → G₂} {α : X.E → G₁}
    (hβ : X.IsGainAssignment β) (hα : X.IsGainAssignment α) (g₂ : G₂) (g₁ : G₁) (e : X.E) :
    (derivedCombineIso hβ hα).equivE ((g₂, g₁), e) = (g₁, (g₂, e)) := rfl

/-- `derivedCombineIso` commutes with the canonical projections to the base graph `X`. -/
@[simp, grind =]
theorem derivedProj_comp_derivedCombineIso {X : SerreGraph.{u, v}} {G₁ : Type w₁} {G₂ : Type w₂}
    [Group G₁] [Group G₂] {β : X.E → G₂} {α : X.E → G₁}
    (hβ : X.IsGainAssignment β) (hα : X.IsGainAssignment α) :
    Hom.comp (Hom.comp (X.derivedProj hβ)
        ((X.derivedGraph β hβ).derivedProj (hα.comp_hom (X.derivedProj hβ))))
      (derivedCombineIso hβ hα).toHom =
      X.derivedProj (isGainAssignment_prod hβ hα) := by
  apply Hom.ext
  · ext ⟨⟨_, _⟩, _⟩
    rw [Hom.comp_mapV, Function.comp_apply, Hom.comp_mapV, Function.comp_apply]; rfl
  · ext ⟨⟨_, _⟩, _⟩
    rw [Hom.comp_mapE, Function.comp_apply, Hom.comp_mapE, Function.comp_apply]; rfl

end PullbackVoltage

/-! ### Concrete witnesses: connected double cover and disconnected self-pullback -/

section Witnesses

/-- Connected double cover of the one-petal rose `rose Unit`, constructed as the `ℤˣ`-derived
voltage graph of `roseSignGain` (two vertices joined by two parallel undirected edges). -/
abbrev roseDoubleCover : SerreGraph.{0, 0} :=
  (rose Unit).derivedGraph roseSignGain isGainAssignment_roseSignGain

/-- Covering projection `roseDoubleCover → rose Unit`. -/
abbrev roseDoubleCoverProj : roseDoubleCover.Hom (rose Unit) :=
  (rose Unit).derivedProj isGainAssignment_roseSignGain

/-- `roseDoubleCover` is connected because the petal loop has monodromy `-1`, generating `ℤˣ`. -/
theorem roseDoubleCover_connected : roseDoubleCover.Connected := by
  let v₀ : (rose Unit).V := PUnit.unit
  rw [(rose Unit).derivedGraph_connected_iff_surjective_lift (rose_connected Unit) v₀
    isGainAssignment_roseSignGain]
  intro u
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact ⟨1, map_one _⟩
  · refine ⟨PathGroup.ofPath (rosePetal ()), ?_⟩
    rw [PathGroup.lift_ofPath, rosePetal_eq_toPath]
    exact ((rose Unit).pathGain_toPath roseSignGain ((rose Unit).dart ((), true))).trans rfl

/-- `roseDoubleCoverProj` is a Galois cover of `rose Unit` of degree `2`. -/
theorem isGaloisCover_roseDoubleCoverProj :
    roseDoubleCoverProj.IsGaloisCover ∧ roseDoubleCoverProj.degree = 2 := by
  have hgal : roseDoubleCoverProj.IsGaloisCover :=
    (rose Unit).isGaloisCover_derivedProj isGainAssignment_roseSignGain roseDoubleCover_connected
  refine ⟨hgal, ?_⟩
  rw [← hgal.card_deckSubgroup_eq_degree,
    ← Nat.card_congr ((rose Unit).derivedDeckMulEquiv isGainAssignment_roseSignGain
      roseDoubleCover_connected).toEquiv,
    Nat.card_eq_fintype_card (α := ℤˣ)]
  decide

/-- **Sharpness witness**: although `rose Unit` and `roseDoubleCover` are connected and
`roseDoubleCoverProj` is a Galois cover, the fiber product
`pullback roseDoubleCoverProj roseDoubleCoverProj` is disconnected (two disjoint copies of
`roseDoubleCover`). -/
theorem not_connected_pullback_roseDoubleCover :
    ¬ (pullback roseDoubleCoverProj roseDoubleCoverProj).Connected := by
  let P := pullback roseDoubleCoverProj roseDoubleCoverProj
  let ratio : P.V → ℤˣ := fun u ↦ u.1.1.1 * u.1.2.1⁻¹
  intro hconn
  obtain ⟨_, hpre⟩ := P.connected_iff.mp hconn
  let v_diag : P.V := ⟨(((1 : ℤˣ), PUnit.unit), ((1 : ℤˣ), PUnit.unit)), rfl⟩
  let v_off : P.V := ⟨(((1 : ℤˣ), PUnit.unit), ((-1 : ℤˣ), PUnit.unit)), rfl⟩
  obtain ⟨q⟩ := P.preconnected_iff.mp hpre v_diag v_off
  have hratio : ∀ {a b : P.V}, P.Path a b → ratio a = ratio b := by
    intro a b p
    induction p with
    | nil => rfl
    | @cons x y _ e ih =>
      refine ih.trans
        ((congrArg ratio e.2.1).symm.trans (?_ : ratio (P.src e.1) = ratio (P.tgt e.1))
          |>.trans (congrArg ratio e.2.2))
      change e.1.1.1.1 * e.1.1.2.1⁻¹ =
        (e.1.1.1.1 * roseSignGain e.1.1.1.2) * (e.1.1.2.1 * roseSignGain e.1.1.2.2)⁻¹
      simp only [roseSignGain_apply]
      rcases Int.units_eq_one_or e.1.1.1.1 with h1 | h1 <;>
        rcases Int.units_eq_one_or e.1.1.2.1 with h2 | h2 <;>
        rw [h1, h2] <;> decide
  have habs := hratio q
  change (1 : ℤˣ) * (1 : ℤˣ)⁻¹ = (1 : ℤˣ) * (-1 : ℤˣ)⁻¹ at habs
  revert habs
  decide

end Witnesses

end TauCeti.SerreGraph

module

public import PaperLib.AlgebraicTopology.Homotopy.FiberMonodromy
public import PaperLib.Topology.CompactOpen.MappingSpace.Group

import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected

/-!
# Homotopy Pullback Comparison, Universal Lifts, and Loop-Fiber Torsors

This module develops the universal lift characterization into a homotopy pullback
(`homotopyPullbackComparison`, `homotopic_homotopyPullbackComparison_comp_iff`), topological-group
structures on pointed homotopy sets `[L, G]_*` (`instGroupPointedHomotopySet`,
`TauCeti.PointedHomotopySet.mapRightMonoidHom`), and general, topological-group, and loop-map
homotopy-fiber orbit and torsor classifications (`pointedHomotopySetFiberEquivOrbit`,
`pointedHomotopySetFiberEquivQuotientOfHom`, `pointedHomotopySetFiberEquivOfSurjectiveLoopMap`,
`pointedHomotopySetFiberEquivOfSection`, `pointedHomotopySetLoopFiberEquivOrbit`,
`pointedHomotopySetLoopFiberEquivOfSurjective`), together with positive `[Nontrivial]` and
sharpness witnesses on `Circle`.

## Main declarations

* `homotopyPullbackComparison`, `homotopyPullbackComparison_def`,
  `fst_comp_homotopyPullbackComparison`, `snd_comp_homotopyPullbackComparison`,
  `path_homotopyPullbackComparison_apply`, `homotopic_homotopyPullbackComparison_comp_iff`.
* `instMulPointedHomotopySetGroup`, `instOnePointedHomotopySetGroup`,
  `instInvPointedHomotopySetGroup`, `instGroupPointedHomotopySet`,
  `TauCeti.PointedHomotopySet.mapRightMonoidHom`.
* `pointedHomotopySetFiberEquivOrbit`, `pointedHomotopySetFiberEquivQuotientOfHom`,
  `pointedHomotopySetFiberEquivOfSurjectiveLoopMap`, `pointedHomotopySetFiberEquivOfSection`,
  `pointedHomotopySetLoopFiberEquivOrbit`, `pointedHomotopySetLoopFiberEquivOfSurjective`.
* `instNontrivialPointedHomotopySetCircle`, `instNontrivialPointedHomotopySetLoopCircle`,
  `instNontrivialPointedHomotopySetLoopFiberCircleConst`,
  `isEmpty_equiv_mappingPathFiber_circleSq_fiber`,
  `exists_smul_circleSq_const_eq_antipode`.
-/

public section

noncomputable section

open Function Set Topology Topology.Homotopy unitInterval
open scoped ContinuousMap PaperLib.ContinuousMap PaperLib.BasedMap

/-! ### 1. Homotopy pullback comparison and universal lifts -/

section PullbackComparisonAndLift

variable {L Θ BO Φ BU : Type*} [TopologicalSpace L] [TopologicalSpace Θ]
  [TopologicalSpace BO] [TopologicalSpace Φ] [TopologicalSpace BU]

/-- Canonical comparison map `Θ → HomotopyPullback c q` for a commutative square `c ∘ u = q ∘ p`.
-/
@[expose] def homotopyPullbackComparison (u : C(Θ, BO)) (p : C(Θ, Φ)) (c : C(BO, BU))
    (q : C(Φ, BU)) (hsq : c.comp u = q.comp p) : C(Θ, HomotopyPullback c q) :=
  HomotopyPullback.lift u p
    { toFun tθ := c (u tθ.2)
      continuous_toFun := c.continuous.comp (u.continuous.comp continuous_snd)
      map_zero_left _ := rfl, map_one_left θ := ContinuousMap.congr_fun hsq θ }

/-- Definitional unfolding of `homotopyPullbackComparison`. -/
theorem homotopyPullbackComparison_def (u : C(Θ, BO)) (p : C(Θ, Φ)) (c : C(BO, BU))
    (q : C(Φ, BU)) (hsq : c.comp u = q.comp p) :
    homotopyPullbackComparison u p c q hsq = HomotopyPullback.lift u p
      { toFun tθ := c (u tθ.2)
        continuous_toFun := c.continuous.comp (u.continuous.comp continuous_snd)
        map_zero_left _ := rfl, map_one_left θ := ContinuousMap.congr_fun hsq θ } := rfl

/-- Left projection cancellation for `homotopyPullbackComparison`. -/
@[simp, grind =] theorem fst_comp_homotopyPullbackComparison (u : C(Θ, BO)) (p : C(Θ, Φ))
    (c : C(BO, BU)) (q : C(Φ, BU)) (hsq : c.comp u = q.comp p) :
    (HomotopyPullback.fst c q).comp (homotopyPullbackComparison u p c q hsq) = u := rfl

/-- Right projection cancellation for `homotopyPullbackComparison`. -/
@[simp, grind =] theorem snd_comp_homotopyPullbackComparison (u : C(Θ, BO)) (p : C(Θ, Φ))
    (c : C(BO, BU)) (q : C(Φ, BU)) (hsq : c.comp u = q.comp p) :
    (HomotopyPullback.snd c q).comp (homotopyPullbackComparison u p c q hsq) = p := rfl

/-- Path coordinate of `homotopyPullbackComparison` is the constant path at `c (u θ)`. -/
@[grind =] theorem path_homotopyPullbackComparison_apply (u : C(Θ, BO)) (p : C(Θ, Φ))
    (c : C(BO, BU)) (q : C(Φ, BU)) (hsq : c.comp u = q.comp p) (θ : Θ) (t : I) :
    HomotopyPullback.path c q (homotopyPullbackComparison u p c q hsq θ) t = c (u θ) := rfl

/-- Universal lift characterization into `HomotopyPullback c q`: a continuous map `m : C(L, Θ)`
lifts `Ψ : C(L, HomotopyPullback c q)` up to homotopy iff `u.comp m` and `p.comp m` admit
homotopies to the two projections of `Ψ` together with a compatible filling homotopy over `BU`. -/
theorem homotopic_homotopyPullbackComparison_comp_iff {u : C(Θ, BO)} {p : C(Θ, Φ)} {c : C(BO, BU)}
    {q : C(Φ, BU)} (hsq : c.comp u = q.comp p) (m : C(L, Θ)) (Ψ : C(L, HomotopyPullback c q)) :
    ((homotopyPullbackComparison u p c q hsq).comp m).Homotopic Ψ ↔
      ∃ (k₁ : (u.comp m).Homotopy ((HomotopyPullback.fst c q).comp Ψ))
        (k₂ : (p.comp m).Homotopy ((HomotopyPullback.snd c q).comp Ψ))
        (S : (c.comp k₁.toContinuousMap).Homotopy (q.comp k₂.toContinuousMap)),
        (∀ t l, S (t, (0, l)) = c (u (m l))) ∧
          (∀ t l, S (t, (1, l)) = HomotopyPullback.path c q (Ψ l) t) := by
  constructor
  · rintro ⟨K⟩
    let k₁ := (ContinuousMap.Homotopy.refl (HomotopyPullback.fst c q)).comp K
    let k₂ := (ContinuousMap.Homotopy.refl (HomotopyPullback.snd c q)).comp K
    refine ⟨k₁, k₂,
      { toFun tsl := HomotopyPullback.path c q (K tsl.2) tsl.1
        continuous_toFun :=
          ((HomotopyPullback.path c q).continuous.comp (K.continuous.comp continuous_snd)).eval
            continuous_fst
        map_zero_left sl := (K sl).property.1, map_one_left sl := (K sl).property.2 },
      fun t l ↦ by change HomotopyPullback.path c q (K (0, l)) t = _; rw [K.apply_zero]; rfl,
      fun t l ↦ by change HomotopyPullback.path c q (K (1, l)) t = _; rw [K.apply_one] ⟩
  · rintro ⟨k₁, k₂, S, hS0, hS1⟩
    exact ⟨{
      toFun sl := ⟨(k₁ sl, k₂ sl, (S.toContinuousMap.comp ContinuousMap.prodSwap).curry sl),
        S.apply_zero sl, S.apply_one sl⟩
      continuous_toFun := (k₁.continuous.prodMk (k₂.continuous.prodMk
        (S.toContinuousMap.comp ContinuousMap.prodSwap).curry.continuous)).subtype_mk _
      map_zero_left l := HomotopyPullback.ext (k₁.apply_zero l) (k₂.apply_zero l)
        (ContinuousMap.ext fun t ↦ hS0 t l)
      map_one_left l := HomotopyPullback.ext (k₁.apply_one l) (k₂.apply_one l)
        (ContinuousMap.ext fun t ↦ hS1 t l) }⟩

end PullbackComparisonAndLift

/-! ### 2. Topological-group pointed homotopy sets and fiber torsor classification -/

section PointedHomotopyGroupAndTorsor

open TauCeti

section TopologicalGroupPointedSet

variable {L G H : Type*} [TopologicalSpace L] {l₀ : L}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Pointwise multiplication descended to `PointedHomotopySet L l₀ G 1` for a topological group `G`.
-/
@[instance_reducible]
def instMulPointedHomotopySetGroup : Mul (PointedHomotopySet L l₀ G 1) where
  mul := Quotient.map₂ (sa := pointedHomotopySetoid l₀ 1) (sb := pointedHomotopySetoid l₀ 1)
    (sc := pointedHomotopySetoid l₀ 1) (· * ·) fun u₁ u₂ hu v₁ v₂ hv ↦
      pointedHomotopySetoid_iff.mpr <| by
        obtain ⟨Fu⟩ := pointedHomotopySetoid_iff.mp hu
        obtain ⟨Fv⟩ := pointedHomotopySetoid_iff.mp hv
        exact ⟨{
          toFun tl := Fu tl * Fv tl, continuous_toFun := Fu.continuous.mul Fv.continuous
          map_zero_left l := by simp [Fu.apply_zero, Fv.apply_zero]
          map_one_left l := by simp [Fu.apply_one, Fv.apply_one]
          prop' t l hl := by
            change Fu (t, l) * Fv (t, l) = (u₁ * v₁).1 l
            rw [Fu.eq_fst t hl, Fv.eq_fst t hl]; rfl }⟩
attribute [instance] instMulPointedHomotopySetGroup

/-- Group identity `1 = const` on `PointedHomotopySet L l₀ G 1` for a topological group `G`. -/
@[instance_reducible]
def instOnePointedHomotopySetGroup : One (PointedHomotopySet L l₀ G 1) :=
  ⟨PointedHomotopySet.const L l₀ G 1⟩
attribute [instance] instOnePointedHomotopySetGroup

/-- Pointwise inversion descended to `PointedHomotopySet L l₀ G 1` for a topological group `G`. -/
@[instance_reducible]
def instInvPointedHomotopySetGroup : Inv (PointedHomotopySet L l₀ G 1) where
  inv := Quotient.map (sa := pointedHomotopySetoid l₀ 1) (sb := pointedHomotopySetoid l₀ 1)
    Inv.inv fun u₁ _ hu ↦ pointedHomotopySetoid_iff.mpr <| by
      obtain ⟨Fu⟩ := pointedHomotopySetoid_iff.mp hu
      exact ⟨{
        toFun tl := (Fu tl)⁻¹, continuous_toFun := Fu.continuous.inv
        map_zero_left l := by simp [Fu.apply_zero], map_one_left l := by simp [Fu.apply_one]
        prop' t l hl := by change (Fu (t, l))⁻¹ = (u₁⁻¹).1 l; rw [Fu.eq_fst t hl]; rfl }⟩
attribute [instance] instInvPointedHomotopySetGroup

/-- Representative multiplication formula in `[L, G]_*` for a topological group `G`. -/
@[simp, grind =] theorem TauCeti.PointedHomotopySet.mk_mul_group (u v : BasedMap L G l₀ 1) :
    PointedHomotopySet.mk u * PointedHomotopySet.mk v = PointedHomotopySet.mk (u * v) := by
  change Quotient.map₂ _ _ (PointedHomotopySet.mk u) (PointedHomotopySet.mk v) = _
  rw [PointedHomotopySet.mk_def, PointedHomotopySet.mk_def, PointedHomotopySet.mk_def]; rfl

/-- Representative inversion formula in `[L, G]_*` for a topological group `G`. -/
@[simp, grind =] theorem TauCeti.PointedHomotopySet.mk_inv_group (u : BasedMap L G l₀ 1) :
    (PointedHomotopySet.mk u)⁻¹ = PointedHomotopySet.mk (u⁻¹) := by
  change Quotient.map _ _ (PointedHomotopySet.mk u) = _
  rw [PointedHomotopySet.mk_def, PointedHomotopySet.mk_def]; rfl

omit [IsTopologicalGroup G] in
/-- The group identity `1` of `[L, G]_*` equals `const`. -/
theorem TauCeti.PointedHomotopySet.one_group_eq_const :
    (1 : PointedHomotopySet L l₀ G 1) = PointedHomotopySet.const L l₀ G 1 := by
  rfl

omit [IsTopologicalGroup G] in
/-- The constant class in `[L, G]_*` equals `1`. -/
@[simp, grind =] theorem TauCeti.PointedHomotopySet.const_eq_one_group :
    PointedHomotopySet.const L l₀ G 1 = (1 : PointedHomotopySet L l₀ G 1) :=
  (PointedHomotopySet.one_group_eq_const).symm

/-- Group structure on `[L, G]_*` for any topological group `G`. -/
instance instGroupPointedHomotopySet : Group (PointedHomotopySet L l₀ G 1) where
  mul_assoc a b c := by
    induction a with | hmk u => induction b with | hmk v => induction c with | hmk w =>
    simp only [PointedHomotopySet.mk_mul_group, mul_assoc]
  one_mul a := by
    induction a with | hmk u =>
    rw [PointedHomotopySet.one_group_eq_const, PointedHomotopySet.const_def,
      PointedHomotopySet.mk_mul_group]; congr 1; exact one_mul u
  mul_one a := by
    induction a with | hmk u =>
    rw [PointedHomotopySet.one_group_eq_const, PointedHomotopySet.const_def,
      PointedHomotopySet.mk_mul_group]; congr 1; exact mul_one u
  inv_mul_cancel a := by
    induction a with | hmk u =>
    rw [PointedHomotopySet.mk_inv_group, PointedHomotopySet.mk_mul_group,
      PointedHomotopySet.one_group_eq_const, PointedHomotopySet.const_def]; congr 1
    exact inv_mul_cancel u

/-- Postcomposition along a continuous group homomorphism `r : G →ₜ* H` as a group homomorphism
`[L, G]_* →* [L, H]_*`. -/
def TauCeti.PointedHomotopySet.mapRightMonoidHom (r : G →ₜ* H) :
    PointedHomotopySet L l₀ G 1 →* PointedHomotopySet L l₀ H 1 where
  toFun := PointedHomotopySet.mapRight r.toContinuousMap (map_one r)
  map_one' := PointedHomotopySet.mapRight_const r.toContinuousMap (map_one r)
  map_mul' a b := by
    induction a with | hmk u => induction b with | hmk v =>
    simp only [PointedHomotopySet.mk_mul_group, PointedHomotopySet.mapRight_mk]
    congr 1; apply Subtype.ext; ext l; simp

/-- Evaluation of `TauCeti.PointedHomotopySet.mapRightMonoidHom r`. -/
@[simp, grind =] theorem TauCeti.PointedHomotopySet.mapRightMonoidHom_apply (r : G →ₜ* H)
    (a : PointedHomotopySet L l₀ G 1) :
    PointedHomotopySet.mapRightMonoidHom (L := L) (l₀ := l₀) r a =
      PointedHomotopySet.mapRight r.toContinuousMap (map_one r) a := by
  rw [PointedHomotopySet.mapRightMonoidHom]; rfl

end TopologicalGroupPointedSet

section GeneralAndGroupFiberTorsor

variable {L Θ P : Type*} [TopologicalSpace L] [TopologicalSpace Θ] [TopologicalSpace P]
  {l₀ : L} {θ₀ : Θ} {p₀ : P}

/-- **General homotopy-fiber orbit classification:** for any pointed map `r : C(Θ, P)`
(`hr : r θ₀ = p₀`) with homotopy fiber `Q = MappingPathFiber r p₀`, the fiber of
`r_* : [L, Θ]_* → [L, P]_*` over `const` is in canonical bijection with the
`[L, Ω P]_*`-monodromy orbit quotient of `[L, Q]_*`. -/
def pointedHomotopySetFiberEquivOrbit (r : C(Θ, P)) (hr : r θ₀ = p₀) :
    Quotient (MulAction.orbitRel (PointedHomotopySet L l₀ (Ω P p₀) (Path.refl p₀))
      (PointedHomotopySet L l₀ (MappingPathFiber r p₀) (MappingPathFiber.basepoint r hr))) ≃
      {u : PointedHomotopySet L l₀ Θ θ₀ //
        PointedHomotopySet.mapRight r hr u = PointedHomotopySet.const L l₀ P p₀} :=
  Equiv.ofBijective
    (Quotient.lift
      (fun v ↦ ⟨PointedHomotopySet.mapRight (MappingPathFiber.proj r p₀)
          (MappingPathFiber.proj_basepoint r hr) v,
        PointedHomotopySet.mapRight_proj_comp_mapRight r hr v⟩)
      fun _ v₂ h ↦ Subtype.ext <| by
        obtain ⟨ε, hε⟩ := h; change ε • v₂ = _ at hε; rw [← hε]
        exact PointedHomotopySet.mapRight_proj_smul hr ε v₂)
    ⟨fun a b hab ↦ by
      induction a using Quotient.ind with | _ v₁ =>
      induction b using Quotient.ind with | _ v₂ =>
      apply Quotient.sound; change (MulAction.orbitRel _ _) v₁ v₂
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      exact (PointedHomotopySet.mapRight_proj_eq_iff hr).1 (congrArg Subtype.val hab).symm,
    fun ⟨u, hu⟩ ↦ by
      obtain ⟨v, hv⟩ := (PointedHomotopySet.mapRight_eq_const_iff_mem_range_proj r hr u).1 hu
      exact ⟨Quotient.mk _ v, Subtype.ext hv⟩⟩

/-- Forward evaluation of `pointedHomotopySetFiberEquivOrbit`. -/
@[simp, grind =] theorem pointedHomotopySetFiberEquivOrbit_mk (r : C(Θ, P)) (hr : r θ₀ = p₀)
    (v : PointedHomotopySet L l₀ (MappingPathFiber r p₀) (MappingPathFiber.basepoint r hr)) :
    (pointedHomotopySetFiberEquivOrbit (L := L) (l₀ := l₀) r hr (Quotient.mk _ v)).1 =
      PointedHomotopySet.mapRight (MappingPathFiber.proj r p₀)
        (MappingPathFiber.proj_basepoint r hr) v := by
  rw [pointedHomotopySetFiberEquivOrbit]; rfl

section GroupHomFiberTorsor

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

private def basedMapFiberMul (r : G →ₜ* H)
    (a b : BasedMap L (MappingPathFiber r.toContinuousMap 1) l₀
      (MappingPathFiber.basepoint r.toContinuousMap (map_one r))) :
    BasedMap L (MappingPathFiber r.toContinuousMap 1) l₀
      (MappingPathFiber.basepoint r.toContinuousMap (map_one r)) :=
  ⟨⟨fun l ↦ ⟨((a.1 l).val.1 * (b.1 l).val.1, (a.1 l).val.2 * (b.1 l).val.2),
      by simp [(a.1 l).property.1, (b.1 l).property.1],
      by simp [(a.1 l).property.2, (b.1 l).property.2]⟩,
    (((continuous_subtype_val.fst.comp a.1.continuous).mul
      (continuous_subtype_val.fst.comp b.1.continuous)).prodMk
      ((continuous_subtype_val.snd.comp a.1.continuous).mul
        (continuous_subtype_val.snd.comp b.1.continuous))).subtype_mk _⟩,
    Subtype.ext <| by
      rw [MappingPathFiber.basepoint_val]
      refine Prod.ext (by change (a.1 l₀).val.1 * (b.1 l₀).val.1 = 1
                          rw [a.2, b.2, MappingPathFiber.basepoint_val, one_mul])
        (by change (a.1 l₀).val.2 * (b.1 l₀).val.2 = ContinuousMap.const I 1
            rw [a.2, b.2, MappingPathFiber.basepoint_val]; ext t; simp)⟩

private theorem basedMapFiberMul_homotopicRel_const (r : G →ₜ* H)
    (g k : BasedMap L (MappingPathFiber r.toContinuousMap 1) l₀
      (MappingPathFiber.basepoint r.toContinuousMap (map_one r)))
    (hk : k.1.HomotopicRel (ContinuousMap.const L
      (MappingPathFiber.basepoint r.toContinuousMap (map_one r))) {l₀}) :
    (basedMapFiberMul r g k).1.HomotopicRel g.1 {l₀} := by
  obtain ⟨K⟩ := hk
  exact ⟨{
    toFun sl := ⟨((g.1 sl.2).val.1 * (K sl).val.1, (g.1 sl.2).val.2 * (K sl).val.2),
      by simp [(g.1 sl.2).property.1, (K sl).property.1],
      by simp [(g.1 sl.2).property.2, (K sl).property.2]⟩
    continuous_toFun :=
      (((continuous_subtype_val.fst.comp (g.1.continuous.comp continuous_snd)).mul
        (continuous_subtype_val.fst.comp K.continuous)).prodMk
        ((continuous_subtype_val.snd.comp (g.1.continuous.comp continuous_snd)).mul
          (continuous_subtype_val.snd.comp K.continuous))).subtype_mk _
    map_zero_left l := Subtype.ext <| Prod.ext
      (congrArg (fun p : MappingPathFiber r.toContinuousMap 1 ↦ (g.1 l).val.1 * p.val.1)
        (K.apply_zero l))
      (congrArg (fun p : MappingPathFiber r.toContinuousMap 1 ↦ (g.1 l).val.2 * p.val.2)
        (K.apply_zero l))
    map_one_left l := Subtype.ext <| Prod.ext
      (by change (g.1 l).val.1 * (K (1, l)).val.1 = (g.1 l).val.1
          rw [K.apply_one l, ContinuousMap.const_apply, MappingPathFiber.basepoint_val, mul_one])
      (ContinuousMap.ext fun t ↦ by
        change (g.1 l).val.2 t * (K (1, l)).val.2 t = (g.1 l).val.2 t
        rw [K.apply_one l, ContinuousMap.const_apply, MappingPathFiber.basepoint_val]; simp)
    prop' s l hl := Subtype.ext <| Prod.ext
      (congrArg (fun p : MappingPathFiber r.toContinuousMap 1 ↦ (g.1 l).val.1 * p.val.1)
        (K.eq_fst s hl))
      (congrArg (fun p : MappingPathFiber r.toContinuousMap 1 ↦ (g.1 l).val.2 * p.val.2)
        (K.eq_fst s hl)) }⟩

private theorem smul_eq_basedMapFiberMul_loopIncl (r : G →ₜ* H)
    (u : BasedMap L (Ω H 1) l₀ (Path.refl 1))
    (g : BasedMap L (MappingPathFiber r.toContinuousMap 1) l₀
      (MappingPathFiber.basepoint r.toContinuousMap (map_one r))) :
    (BasedMap.mappingPathFiberAct r.toContinuousMap (map_one r) u g).1.HomotopicRel
      (basedMapFiberMul r g (BasedMap.map (MappingPathFiber.loopIncl r.toContinuousMap (map_one r))
        (MappingPathFiber.loopIncl_refl r.toContinuousMap (map_one r))
        (BasedMap.loopSymm u))).1 {l₀} := by
  let γ : ∀ l, Path (r (g.1 l).val.1) 1 := fun l ↦
    ⟨(g.1 l).val.2, (g.1 l).property.1, (g.1 l).property.2⟩
  let ℓ : ∀ l, Path (1 : H) 1 := fun l ↦ (u.1 l).symm
  have hγ : Continuous ↿γ :=
    (continuous_subtype_val.snd.comp (g.1.continuous.comp continuous_fst)).eval continuous_snd
  have hℓ : Continuous ↿ℓ :=
    Path.symm_continuous_family (fun l ↦ u.1 l) (Path.continuous_uncurry_iff.2 u.1.continuous)
  have hDR : Continuous fun p : (I × L) × I ↦ Path.delayReflRight p.1.1 (γ p.1.2) p.2 :=
    hγ.comp ((continuous_snd.comp continuous_fst).prodMk (unitInterval.continuous_qRight.comp
      (continuous_snd.prodMk (continuous_fst.comp continuous_fst))))
  have hDL : Continuous fun p : (I × L) × I ↦ Path.delayReflLeft p.1.1 (ℓ p.1.2) p.2 :=
    hℓ.comp ((continuous_snd.comp continuous_fst).prodMk (unitInterval.continuous_symm.comp
      (unitInterval.continuous_qRight.comp
        ((unitInterval.continuous_symm.comp continuous_snd).prodMk
          (continuous_fst.comp continuous_fst)))))
  let P : C((I × L) × I, H) :=
    ⟨fun p ↦ Path.delayReflRight p.1.1 (γ p.1.2) p.2 * Path.delayReflLeft p.1.1 (ℓ p.1.2) p.2,
      hDR.mul hDL⟩
  exact ⟨{
    toFun sl := ⟨((g.1 sl.2).val.1, P.curry sl),
      by change Path.delayReflRight sl.1 (γ sl.2) 0 * Path.delayReflLeft sl.1 (ℓ sl.2) 0 = _
         rw [(Path.delayReflRight sl.1 (γ sl.2)).source, (Path.delayReflLeft sl.1 (ℓ sl.2)).source,
           mul_one]; rfl,
      by change Path.delayReflRight sl.1 (γ sl.2) 1 * Path.delayReflLeft sl.1 (ℓ sl.2) 1 = 1
         rw [(Path.delayReflRight sl.1 (γ sl.2)).target, (Path.delayReflLeft sl.1 (ℓ sl.2)).target,
           one_mul]⟩
    continuous_toFun := ((continuous_subtype_val.fst.comp
      (g.1.continuous.comp continuous_snd)).prodMk P.curry.continuous).subtype_mk _
    map_zero_left l := Subtype.ext <| by
      rw [BasedMap.mappingPathFiberAct_val]
      refine Prod.ext rfl (ContinuousMap.ext fun t ↦ ?_)
      change Path.delayReflRight 0 (γ l) t * Path.delayReflLeft 0 (ℓ l) t = ((γ l).trans (ℓ l)) t
      rw [Path.delayReflRight_zero, Path.delayReflLeft_zero, Path.trans_apply, Path.trans_apply,
        Path.trans_apply]; split_ifs <;> simp
    map_one_left l := Subtype.ext <| by
      simp only [basedMapFiberMul, BasedMap.map_apply, MappingPathFiber.loopIncl_val,
        BasedMap.loopSymm_apply]
      refine Prod.ext (mul_one _).symm (ContinuousMap.ext fun t ↦ ?_)
      change Path.delayReflRight 1 (γ l) t * Path.delayReflLeft 1 (ℓ l) t =
        (g.1 l).val.2 t * ((u.1 l).symm t)
      rw [Path.delayReflRight_one, Path.delayReflLeft_one]; rfl
    prop' s l hl := Subtype.ext <| by
      rw [mem_singleton_iff.mp hl, BasedMap.mappingPathFiberAct_val]
      refine Prod.ext rfl (ContinuousMap.ext fun t ↦ ?_)
      have hg0 : ∀ x, γ l₀ x = 1 := fun x ↦ by
        change (g.1 l₀).val.2 x = 1; rw [g.2, MappingPathFiber.basepoint_val]; rfl
      have hu0 : ∀ x, ℓ l₀ x = 1 := fun x ↦ by change (u.1 l₀).symm x = 1; rw [u.2]; rfl
      have hdr : Path.delayReflRight s (γ l₀) t = 1 := hg0 _
      have hdl : Path.delayReflLeft s (ℓ l₀) t = 1 := hu0 _
      change Path.delayReflRight s (γ l₀) t * Path.delayReflLeft s (ℓ l₀) t =
        ((γ l₀).trans (ℓ l₀)) t
      rw [hdr, hdl, one_mul, Path.trans_apply]; split_ifs <;> simp [hg0, hu0] }⟩

/-- **Topological-group fiber classification (orbit quotient over any lifted class `r_* u₀`)**:
for a continuous group homomorphism `r : G →ₜ* H` and any `u₀ : [L, G]_*`, the fiber
`{u : [L, G]_* // r_* u = r_* u₀}` is in explicit bijection with the `[L, Ω H]_*`-orbit quotient
of `[L, MappingPathFiber r 1]_*`. -/
def pointedHomotopySetFiberEquivQuotientOfHom (r : G →ₜ* H)
    (u₀ : PointedHomotopySet L l₀ G 1) :
    Quotient (MulAction.orbitRel (PointedHomotopySet L l₀ (Ω H 1) (Path.refl 1))
      (PointedHomotopySet L l₀ (MappingPathFiber r.toContinuousMap 1)
        (MappingPathFiber.basepoint r.toContinuousMap (map_one r)))) ≃
      {u : PointedHomotopySet L l₀ G 1 //
        PointedHomotopySet.mapRight r.toContinuousMap (map_one r) u =
          PointedHomotopySet.mapRight r.toContinuousMap (map_one r) u₀} :=
  (pointedHomotopySetFiberEquivOrbit r.toContinuousMap (map_one r)).trans
    { toFun u := ⟨u₀ * u.1, by
        rw [← PointedHomotopySet.mapRightMonoidHom_apply, _root_.map_mul,
          PointedHomotopySet.mapRightMonoidHom_apply, PointedHomotopySet.mapRightMonoidHom_apply,
          u.2, PointedHomotopySet.const_eq_one_group, mul_one]⟩
      invFun u := ⟨u₀⁻¹ * u.1, by
        rw [← PointedHomotopySet.mapRightMonoidHom_apply, _root_.map_mul, _root_.map_inv,
          PointedHomotopySet.mapRightMonoidHom_apply, PointedHomotopySet.mapRightMonoidHom_apply,
          u.2, inv_mul_cancel, PointedHomotopySet.one_group_eq_const]⟩
      left_inv u := Subtype.ext (inv_mul_cancel_left u₀ u.1)
      right_inv u := Subtype.ext (mul_inv_cancel_left u₀ u.1) }

/-- **Torsor bijection under `Ω`-surjectivity:** if `r : G →ₜ* H` induces a surjective map
`(Ω r)_* : [L, Ω G]_* → [L, Ω H]_*`, then `[L, MappingPathFiber r 1]_*` injects and bijects
explicitly onto the fiber `{u : [L, G]_* // r_* u = r_* u₀}` for every `u₀ : [L, G]_*`. -/
def pointedHomotopySetFiberEquivOfSurjectiveLoopMap (r : G →ₜ* H)
    (hsurj : Surjective
      (PointedHomotopySet.loopMapRight (W := L) (w₀ := l₀) r.toContinuousMap (map_one r)))
    (u₀ : PointedHomotopySet L l₀ G 1) :
    PointedHomotopySet L l₀ (MappingPathFiber r.toContinuousMap 1)
      (MappingPathFiber.basepoint r.toContinuousMap (map_one r)) ≃
      {u : PointedHomotopySet L l₀ G 1 //
        PointedHomotopySet.mapRight r.toContinuousMap (map_one r) u =
          PointedHomotopySet.mapRight r.toContinuousMap (map_one r) u₀} :=
  have htriv : ∀ (ε : PointedHomotopySet L l₀ (Ω H 1) (Path.refl 1))
      (v : PointedHomotopySet L l₀ (MappingPathFiber r.toContinuousMap 1)
        (MappingPathFiber.basepoint r.toContinuousMap (map_one r))), ε • v = v := fun ε v ↦ by
    obtain ⟨α, hα⟩ := hsurj (ε⁻¹)
    induction α with | hmk a => induction v with | hmk g =>
    have hε : ε = (PointedHomotopySet.mk (BasedMap.map (r.toContinuousMap.loopMap (map_one r))
        (r.toContinuousMap.loopMap_refl (map_one r)) a))⁻¹ := by
      rw [← PointedHomotopySet.loopMapRight_mk, hα, inv_inv]
    rw [hε, PointedHomotopySet.inv_mk_loop, PointedHomotopySet.smul_mk_mappingPathFiber,
      PointedHomotopySet.mk_eq_mk_iff]
    let u := BasedMap.map (r.toContinuousMap.loopMap (map_one r))
      (r.toContinuousMap.loopMap_refl (map_one r)) a
    let jv := BasedMap.map (MappingPathFiber.loopIncl r.toContinuousMap (map_one r))
      (MappingPathFiber.loopIncl_refl r.toContinuousMap (map_one r)) u
    have h2 : jv.1.HomotopicRel (ContinuousMap.const L
        (MappingPathFiber.basepoint r.toContinuousMap (map_one r))) {l₀} := by
      rw [← PointedHomotopySet.mk_eq_const_iff, ← PointedHomotopySet.mapRight_mk,
        ← PointedHomotopySet.loopMapRight_mk]
      exact PointedHomotopySet.loopMapRight_comp_mapRight_loopIncl r.toContinuousMap (map_one r) _
    have hss : BasedMap.loopSymm (BasedMap.loopSymm u) = u :=
      Subtype.ext (ContinuousMap.ext fun l ↦ Path.ext <| funext fun t ↦ by
        rw [BasedMap.loopSymm_apply, BasedMap.loopSymm_apply, Path.symm_symm])
    have h1 := smul_eq_basedMapFiberMul_loopIncl r (BasedMap.loopSymm u) g
    rw [hss] at h1; exact h1.trans (basedMapFiberMul_homotopicRel_const r g jv h2)
  (Equiv.ofBijective (Quotient.mk _)
    ⟨fun v₁ v₂ h ↦ by
      obtain ⟨ε, hε⟩ := Quotient.exact h; change ε • v₂ = v₁ at hε
      rw [htriv ε v₂] at hε; exact hε.symm,
    Quotient.mk_surjective⟩).trans (pointedHomotopySetFiberEquivQuotientOfHom r u₀)

/-- **Torsor bijection under a pointed homotopy section:** if `r : G →ₜ* H` admits a pointed
homotopy section `s : C(H, G)` (`hs : s 1 = 1`), then `[L, MappingPathFiber r 1]_*` bijects
explicitly onto `{u : [L, G]_* // r_* u = r_* u₀}`. -/
def pointedHomotopySetFiberEquivOfSection (r : G →ₜ* H) (s : C(H, G)) (hs : s 1 = 1)
    (hrs : (r.toContinuousMap.comp s).HomotopicRel (ContinuousMap.id H) {1})
    (u₀ : PointedHomotopySet L l₀ G 1) :
    PointedHomotopySet L l₀ (MappingPathFiber r.toContinuousMap 1)
      (MappingPathFiber.basepoint r.toContinuousMap (map_one r)) ≃
      {u : PointedHomotopySet L l₀ G 1 //
        PointedHomotopySet.mapRight r.toContinuousMap (map_one r) u =
          PointedHomotopySet.mapRight r.toContinuousMap (map_one r) u₀} :=
  pointedHomotopySetFiberEquivOfSurjectiveLoopMap r (fun β ↦ by
    refine ⟨PointedHomotopySet.loopMapRight s hs β, ?_⟩
    rw [PointedHomotopySet.loopMapRight_comp, PointedHomotopySet.loopMapRight_def]
    have h1 : (r.toContinuousMap.comp s) 1 = 1 := by simp [hs, map_one r]
    have hloop : ((r.toContinuousMap.comp s).loopMap h1).HomotopicRel
        (ContinuousMap.id (Ω H 1)) {Path.refl 1} := by
      obtain ⟨K⟩ := hrs
      refine ⟨{
        toFun tℓ := ⟨⟨fun u ↦ K (tℓ.1, tℓ.2 u),
          K.continuous.comp (continuous_const.prodMk tℓ.2.continuous)⟩,
          by simp [K.eq_fst tℓ.1 (mem_singleton (1 : H)), tℓ.2.source, hs, map_one r],
          by simp [K.eq_fst tℓ.1 (mem_singleton (1 : H)), tℓ.2.target, hs, map_one r]⟩
        continuous_toFun := Path.continuous_uncurry_iff.1 <| K.continuous.comp
          ((continuous_fst.comp continuous_fst).prodMk
            (Path.continuous_uncurry_iff.2 continuous_snd))
        map_zero_left ℓ := Path.ext <| funext fun u ↦ by
          change K (0, ℓ u) = ((r.toContinuousMap.comp s).loopMap h1 ℓ) u
          rw [K.apply_zero, ContinuousMap.loopMap_apply]
        map_one_left ℓ := Path.ext <| funext fun u ↦ K.apply_one (ℓ u)
        prop' t ℓ hℓ := by
          rw [mem_singleton_iff.mp hℓ]; ext u
          change K (t, (Path.refl 1) u) = ((r.toContinuousMap.comp s).loopMap h1 (Path.refl 1)) u
          rw [ContinuousMap.loopMap_apply]; exact K.eq_fst t (mem_singleton (1 : H)) }⟩
    exact (congrFun (PointedHomotopySet.mapRight_eq_of_homotopicRel _ rfl hloop) β).trans
      (PointedHomotopySet.mapRight_id β)) u₀

end GroupHomFiberTorsor

section LoopMapFiberTorsor

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

/-- **Loop-map fiber orbit classification:** for any pointed map `f : C(X, Y)` (`hf : f x₀ = y₀`)
and any class `α₀ : [L, Ω X x₀]_*`, the fiber of `(Ω f)_* : [L, Ω X x₀]_* → [L, Ω Y y₀]_*` over
`(Ω f)_*(α₀)` is in explicit bijection with the `[L, Ω (Ω Y y₀)]_*`-monodromy orbit quotient of
`[L, MappingPathFiber (f.loopMap hf) (Path.refl y₀)]_*`. -/
def pointedHomotopySetLoopFiberEquivOrbit (f : C(X, Y)) (hf : f x₀ = y₀)
    (α₀ : PointedHomotopySet L l₀ (Ω X x₀) (Path.refl x₀)) :
    Quotient (MulAction.orbitRel
      (PointedHomotopySet L l₀ (Ω (Ω Y y₀) (Path.refl y₀)) (Path.refl (Path.refl y₀)))
      (PointedHomotopySet L l₀ (MappingPathFiber (f.loopMap hf) (Path.refl y₀))
        (MappingPathFiber.basepoint (f.loopMap hf) (f.loopMap_refl hf)))) ≃
      {α : PointedHomotopySet L l₀ (Ω X x₀) (Path.refl x₀) //
        PointedHomotopySet.loopMapRight f hf α = PointedHomotopySet.loopMapRight f hf α₀} :=
  (pointedHomotopySetFiberEquivOrbit (f.loopMap hf) (f.loopMap_refl hf)).trans
    { toFun α := ⟨α₀ * α.1, by
        rw [← PointedHomotopySet.loopMapRightHom_apply, _root_.map_mul,
          PointedHomotopySet.loopMapRightHom_apply, PointedHomotopySet.loopMapRightHom_apply,
          PointedHomotopySet.loopMapRight_def]
        exact (congrArg (_ * ·) α.2).trans (mul_one _)⟩
      invFun α := ⟨α₀⁻¹ * α.1, by
        rw [← PointedHomotopySet.loopMapRight_def, ← PointedHomotopySet.loopMapRightHom_apply,
          _root_.map_mul, _root_.map_inv, PointedHomotopySet.loopMapRightHom_apply,
          PointedHomotopySet.loopMapRightHom_apply, α.2, inv_mul_cancel]; rfl⟩
      left_inv α := Subtype.ext (inv_mul_cancel_left α₀ α.1)
      right_inv α := Subtype.ext (mul_inv_cancel_left α₀ α.1) }

/-- **Loop-map torsor bijection under `Ω²`-surjectivity:** if `(Ω² f)_* : [L, Ω² X]_* → [L, Ω² Y]_*`
is surjective, then `[L, MappingPathFiber (f.loopMap hf) (Path.refl y₀)]_*` is in explicit bijection
with `{α : [L, Ω X x₀]_* // (Ω f)_* α = (Ω f)_* α₀}`. -/
def pointedHomotopySetLoopFiberEquivOfSurjective (f : C(X, Y)) (hf : f x₀ = y₀)
    (hsurj : Surjective (PointedHomotopySet.loopMapRight (W := L) (w₀ := l₀)
      (f.loopMap hf) (f.loopMap_refl hf)))
    (α₀ : PointedHomotopySet L l₀ (Ω X x₀) (Path.refl x₀)) :
    PointedHomotopySet L l₀ (MappingPathFiber (f.loopMap hf) (Path.refl y₀))
      (MappingPathFiber.basepoint (f.loopMap hf) (f.loopMap_refl hf)) ≃
      {α : PointedHomotopySet L l₀ (Ω X x₀) (Path.refl x₀) //
        PointedHomotopySet.loopMapRight f hf α = PointedHomotopySet.loopMapRight f hf α₀} := by
  let Q := MappingPathFiber (f.loopMap hf) (Path.refl y₀)
  let q₀ := MappingPathFiber.basepoint (f.loopMap hf) (f.loopMap_refl hf)
  have htriv : ∀ (ε : PointedHomotopySet L l₀ (Ω (Ω Y y₀) (Path.refl y₀))
        (Path.refl (Path.refl y₀))) (v : PointedHomotopySet L l₀ Q q₀), ε • v = v := fun ε v ↦ by
    obtain ⟨β, hβ⟩ := hsurj ε; rw [← hβ]
    induction β with | hmk b => induction v with | hmk g =>
    rw [PointedHomotopySet.loopMapRight_mk, PointedHomotopySet.smul_mk_mappingPathFiber,
      PointedHomotopySet.mk_eq_mk_iff]
    let u := BasedMap.map ((f.loopMap hf).loopMap (f.loopMap_refl hf))
      ((f.loopMap hf).loopMap_refl (f.loopMap_refl hf)) b
    let α : ∀ l, Ω X x₀ := fun l ↦ (g.1 l).val.1
    let Γ : ∀ l, Path (f.loopMap hf (α l)) (Path.refl y₀) := fun l ↦
      ⟨(g.1 l).val.2, (g.1 l).property.1, (g.1 l).property.2⟩
    let βp : ∀ l, Path (Path.refl x₀) (Path.refl x₀) := fun l ↦ (b.1 l).symm
    let ℓ : ∀ l, Ω (Ω Y y₀) (Path.refl y₀) := fun l ↦ (u.1 l).symm
    have hα : Continuous ↿α := Path.continuous_uncurry_iff.2
      (continuous_induced_rng.2 (continuous_induced_dom.comp
        (continuous_subtype_val.fst.comp g.1.continuous)))
    have hΓ : Continuous ↿Γ :=
      (continuous_subtype_val.snd.comp (g.1.continuous.comp continuous_fst)).eval continuous_snd
    have hβp : Continuous ↿βp :=
      Path.symm_continuous_family (fun l ↦ b.1 l) (Path.continuous_uncurry_iff.2 b.1.continuous)
    have hℓ : Continuous ↿ℓ :=
      Path.symm_continuous_family (fun l ↦ u.1 l) (Path.continuous_uncurry_iff.2 u.1.continuous)
    let splitD : ∀ (s : I) (l : L) (t : I), Ω Y y₀ := fun s l t ↦
      if (t : ℝ) ≤ 1 / 2 then
        Path.delayReflRight (σ s) (Γ l (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ))))
      else
        Path.delayReflLeft (σ s) (ℓ l (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)))
    have hsplitD : Continuous fun p : (I × L) × I ↦ splitD p.1.1 p.1.2 p.2 := by
      refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd)
        continuous_const fun q hq ↦ ?_
      · exact Path.continuous_delayReflRight.comp
          ((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst)).prodMk
            (hΓ.comp ((continuous_snd.comp continuous_fst).prodMk
              ((continuous_projIcc (h := zero_le_one)).comp
                (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))))
      · exact Path.continuous_delayReflLeft.comp
          ((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst)).prodMk
            (hℓ.comp ((continuous_snd.comp continuous_fst).prodMk
              ((continuous_projIcc (h := zero_le_one)).comp
                ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub
                  continuous_const)))))
      · have ht1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((q.2 : I) : ℝ)) = 1 :=
          Set.projIcc_of_right_le zero_le_one (by linarith)
        have ht0 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((q.2 : I) : ℝ) - 1) = 0 :=
          Set.projIcc_of_le_left zero_le_one (by linarith)
        change Path.delayReflRight (σ q.1.1) (Γ q.1.2 _) = Path.delayReflLeft (σ q.1.1) (ℓ q.1.2 _)
        rw [ht1, ht0, (Γ q.1.2).target, (ℓ q.1.2).source]; ext v; rfl
    let midPath : ∀ (s : I) (l : L) (t : I), Ω Y y₀ := fun s l t ↦
      if (t : ℝ) ≤ 1 / 2 then (Γ l (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ)))).trans (ℓ l s)
      else (Path.refl y₀).trans (ℓ l (Set.Icc.convexComb s 1
        (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1))))
    have hmidPath : Continuous fun q : (I × L) × I ↦ midPath q.1.1 q.1.2 q.2 := by
      refine Continuous.if_le ?_ ?_ (continuous_subtype_val.comp continuous_snd)
        continuous_const fun q hq ↦ ?_
      · exact Path.continuous_trans.comp
          ((hΓ.comp ((continuous_snd.comp continuous_fst).prodMk
            ((continuous_projIcc (h := zero_le_one)).comp
              (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))).prodMk
            (hℓ.comp ((continuous_snd.comp continuous_fst).prodMk
              (continuous_fst.comp continuous_fst))))
      · exact Path.continuous_trans.comp (continuous_const.prodMk (hℓ.comp
          ((continuous_snd.comp continuous_fst).prodMk (Set.Icc.continuous_convexComb_prod.comp
            ((continuous_fst.comp continuous_fst).prodMk (continuous_const.prodMk
              ((continuous_projIcc (h := zero_le_one)).comp ((continuous_const.mul
                (continuous_subtype_val.comp continuous_snd)).sub continuous_const))))))))
      · have ht1 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((q.2 : I) : ℝ)) = 1 :=
          Set.projIcc_of_right_le zero_le_one (by linarith)
        have ht0 : Set.projIcc (0 : ℝ) 1 zero_le_one (2 * ((q.2 : I) : ℝ) - 1) = 0 :=
          Set.projIcc_of_le_left zero_le_one (by linarith)
        change ((Γ q.1.2 _).trans (ℓ q.1.2 q.1.1)) =
          ((Path.refl y₀).trans (ℓ q.1.2 (Set.Icc.convexComb q.1.1 1 _)))
        rw [ht1, ht0, (Γ q.1.2).target, Set.Icc.convexComb_zero]
    have hmid0 : Continuous fun lt : L × I ↦ midPath 0 lt.1 lt.2 :=
      hmidPath.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
    have hmid1 : Continuous fun lt : L × I ↦ midPath 1 lt.1 lt.2 :=
      hmidPath.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
    let M0 : C(L, Q) := ⟨fun l ↦ ⟨((α l).trans (Path.refl x₀),
        ⟨fun t ↦ midPath 0 l t, hmid0.comp (continuous_const.prodMk continuous_id)⟩),
      by ext v; change (midPath 0 l 0 : Ω Y y₀) v = _; dsimp [midPath]
         rw [ite_eq_left (by norm_num), Set.projIcc_of_le_left zero_le_one (by norm_num)]
         change ((Γ l 0).trans (ℓ l 0)) v = f.loopMap hf ((α l).trans (Path.refl x₀)) v
         rw [ContinuousMap.loopMap_trans, f.loopMap_refl hf, (Γ l).source, (ℓ l).source],
      by ext v; change (midPath 0 l 1 : Ω Y y₀) v = y₀; dsimp [midPath]
         rw [ite_eq_right (by norm_num), Set.projIcc_of_right_le zero_le_one (by norm_num)]
         change ((Path.refl y₀).trans (ℓ l (Set.Icc.convexComb 0 1 1))) v = y₀
         rw [Set.Icc.convexComb_one, (ℓ l).target, Path.refl_trans_refl]; rfl⟩,
      ((Path.continuous_uncurry_iff.1 (Path.trans_continuous_family α hα
          (fun _ ↦ Path.refl x₀) continuous_const)).prodMk
        (ContinuousMap.continuous_of_continuous_uncurry _ hmid0)).subtype_mk _⟩
    let M1 : C(L, Q) := ⟨fun l ↦ ⟨((α l).trans (Path.refl x₀),
        ⟨fun t ↦ midPath 1 l t, hmid1.comp (continuous_const.prodMk continuous_id)⟩),
      by ext v; change (midPath 1 l 0 : Ω Y y₀) v = _; dsimp [midPath]
         rw [ite_eq_left (by norm_num), Set.projIcc_of_le_left zero_le_one (by norm_num)]
         change ((Γ l 0).trans (ℓ l 1)) v = f.loopMap hf ((α l).trans (Path.refl x₀)) v
         rw [ContinuousMap.loopMap_trans, f.loopMap_refl hf, (Γ l).source, (ℓ l).target],
      by ext v; change (midPath 1 l 1 : Ω Y y₀) v = y₀; dsimp [midPath]
         rw [ite_eq_right (by norm_num), Set.projIcc_of_right_le zero_le_one (by norm_num)]
         change ((Path.refl y₀).trans (ℓ l (Set.Icc.convexComb 1 1 1))) v = y₀
         rw [Set.Icc.convexComb_eq, (ℓ l).target, Path.refl_trans_refl]; rfl⟩,
      ((Path.continuous_uncurry_iff.1 (Path.trans_continuous_family α hα
          (fun _ ↦ Path.refl x₀) continuous_const)).prodMk
        (ContinuousMap.continuous_of_continuous_uncurry _ hmid1)).subtype_mk _⟩
    let splitMap : C(I × L, C(I, Ω Y y₀)) :=
      ContinuousMap.curry ⟨fun p : (I × L) × I ↦ splitD p.1.1 p.1.2 p.2, hsplitD⟩
    let H₁ : (BasedMap.mappingPathFiberAct (f.loopMap hf) (f.loopMap_refl hf) u g).1.HomotopicRel
        M0 {l₀} := ⟨{
      toFun sl := ⟨(Path.delayReflRight (σ sl.1) (α sl.2), splitMap sl),
        by ext v; change splitD sl.1 sl.2 0 v = _; dsimp [splitD]
           rw [ite_eq_left (by norm_num), Set.projIcc_of_le_left zero_le_one (by norm_num)]
           change Path.delayReflRight (σ sl.1) (Γ sl.2 0) v = _
           rw [(Γ sl.2).source]; simp [Path.delayReflRight, ContinuousMap.loopMap_apply],
        by ext v; change splitD sl.1 sl.2 1 v = y₀; dsimp [splitD]
           rw [ite_eq_right (by norm_num), Set.projIcc_of_right_le zero_le_one (by norm_num)]
           change Path.delayReflLeft (σ sl.1) (ℓ sl.2 1) v = y₀
           rw [(ℓ sl.2).target]; rfl⟩
      continuous_toFun := ((Path.continuous_delayReflRight.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          (Path.continuous_uncurry_iff.1 (hα.comp
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))).prodMk
        splitMap.continuous).subtype_mk _
      map_zero_left l := Subtype.ext <| by
        rw [BasedMap.mappingPathFiberAct_val]
        refine Prod.ext (by change Path.delayReflRight (σ 0) (α l) = α l
                            rw [symm_zero, Path.delayReflRight_one])
          (ContinuousMap.ext fun t ↦ Path.ext <| funext fun v ↦ ?_)
        change splitD 0 l t v = ((Γ l).trans (ℓ l)) t v
        dsimp [splitD]; rw [symm_zero, Path.trans_apply]
        by_cases ht : (t : ℝ) ≤ 1 / 2
        · have hmem : 2 * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg zero_le_two t.2.1, by linarith⟩
          simp only [ht, ↓reduceIte, ↓reduceDIte, Path.delayReflRight_one,
            Set.projIcc_of_mem zero_le_one hmem]
        · have hmem : 2 * (t : ℝ) - 1 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [t.2.2]⟩
          simp only [ht, ↓reduceIte, ↓reduceDIte, Path.delayReflLeft_one,
            Set.projIcc_of_mem zero_le_one hmem]
      map_one_left l := Subtype.ext <| Prod.ext
        (by change Path.delayReflRight (σ 1) (α l) = (α l).trans (Path.refl x₀)
            rw [symm_one, Path.delayReflRight_zero])
        (ContinuousMap.ext fun t ↦ Path.ext <| funext fun v ↦ by
          change splitD 1 l t v = midPath 0 l t v
          dsimp [splitD, midPath]; rw [symm_one]; split_ifs
          · rw [Path.delayReflRight_zero, (ℓ l).source]
          · rw [Path.delayReflLeft_zero, Set.Icc.convexComb_zero_one])
      prop' s l hl := Subtype.ext <| by
        rw [mem_singleton_iff.mp hl, BasedMap.mappingPathFiberAct_val]
        have hα0 : ∀ v, α l₀ v = x₀ := fun v ↦ by
          change (g.1 l₀).val.1 v = x₀; rw [g.2, MappingPathFiber.basepoint_val]; rfl
        have hΓ0 : ∀ t v, Γ l₀ t v = y₀ := fun t v ↦ by
          change (g.1 l₀).val.2 t v = y₀; rw [g.2, MappingPathFiber.basepoint_val]; rfl
        have hℓ0 : ℓ l₀ = Path.refl (Path.refl y₀) := by simp [ℓ, u.2]
        refine Prod.ext (Path.ext <| funext fun v ↦ by
          change Path.delayReflRight (σ s) (α l₀) v = α l₀ v
          rw [Path.delayReflRight, Path.coe_mk_mk, hα0, hα0])
          (ContinuousMap.ext fun t ↦ Path.ext <| funext fun v ↦ by
            change splitD s l₀ t v = ((Γ l₀).trans (ℓ l₀)) t v
            dsimp [splitD]; rw [hℓ0, Path.trans_apply]; split_ifs
            · change Path.delayReflRight (σ s) (Γ l₀ _) v = Γ l₀ _ v
              rw [Path.delayReflRight, Path.coe_mk_mk, hΓ0, hΓ0]
            · change Path.delayReflLeft (σ s) (Path.refl y₀) v = y₀; rfl) }⟩
    let midMap : C(I × L, C(I, Ω Y y₀)) :=
      ContinuousMap.curry ⟨fun q : (I × L) × I ↦ midPath q.1.1 q.1.2 q.2, hmidPath⟩
    let H₂ : M0.HomotopicRel M1 {l₀} := ⟨{
      toFun sl := ⟨((α sl.2).trans (βp sl.2 sl.1), midMap sl),
        by ext v; change midPath sl.1 sl.2 0 v = _; dsimp [midPath]
           rw [ite_eq_left (by norm_num), Set.projIcc_of_le_left zero_le_one (by norm_num)]
           change ((Γ sl.2 0).trans (ℓ sl.2 sl.1)) v =
             f.loopMap hf ((α sl.2).trans (βp sl.2 sl.1)) v
           have hℓβ : ℓ sl.2 sl.1 = f.loopMap hf (βp sl.2 sl.1) := by
             ext w; simp [ℓ, u, βp, ContinuousMap.loopMap_apply]
           rw [ContinuousMap.loopMap_trans, (Γ sl.2).source, hℓβ],
        by ext v; change midPath sl.1 sl.2 1 v = y₀; dsimp [midPath]
           rw [ite_eq_right (by norm_num), Set.projIcc_of_right_le zero_le_one (by norm_num)]
           change ((Path.refl y₀).trans (ℓ sl.2 (Set.Icc.convexComb sl.1 1 1))) v = y₀
           rw [Set.Icc.convexComb_one, (ℓ sl.2).target, Path.refl_trans_refl]; rfl⟩
      continuous_toFun := ((Path.continuous_uncurry_iff.1 (Path.trans_continuous_family
        (fun sl : I × L ↦ α sl.2)
        (hα.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
        (fun sl : I × L ↦ βp sl.2 sl.1)
        (Path.continuous_uncurry_iff.2
          (hβp.comp (continuous_snd.prodMk continuous_fst))))).prodMk
        midMap.continuous).subtype_mk _
      map_zero_left l := Subtype.ext <| Prod.ext (congrArg ((α l).trans) (βp l).source) rfl
      map_one_left l := Subtype.ext <| Prod.ext (congrArg ((α l).trans) (βp l).target) rfl
      prop' s l hl := Subtype.ext <| by
        rw [mem_singleton_iff.mp hl]
        have hb0 : b.1 l₀ = Path.refl (Path.refl x₀) := b.2
        have hℓ0 : ℓ l₀ = Path.refl (Path.refl y₀) := by simp [ℓ, u.2]
        refine Prod.ext (by simp [βp, hb0]; rfl)
          (ContinuousMap.ext fun t ↦ Path.ext <| funext fun v ↦ by
            change midPath s l₀ t v = midPath 0 l₀ t v
            dsimp [midPath]; rw [hℓ0]; split_ifs <;> simp) }⟩
    have hDR_Γ : Continuous fun p : (I × L) × I ↦ Path.delayReflRight p.1.1 (Γ p.1.2) p.2 :=
      hΓ.comp ((continuous_snd.comp continuous_fst).prodMk (unitInterval.continuous_qRight.comp
        (continuous_snd.prodMk (continuous_fst.comp continuous_fst))))
    let H₃Map : C(I × L, C(I, Ω Y y₀)) := ContinuousMap.curry
      ⟨fun q : (I × L) × I ↦ Path.delayReflRight q.1.1 (Path.delayReflRight q.1.1 (Γ q.1.2) q.2),
        Path.continuous_delayReflRight.comp ((continuous_fst.comp continuous_fst).prodMk hDR_Γ)⟩
    let H₃ : M1.HomotopicRel g.1 {l₀} := ⟨{
      toFun sl := ⟨(Path.delayReflRight sl.1 (α sl.2), H₃Map sl),
        by ext v; change Path.delayReflRight sl.1 (Path.delayReflRight sl.1 (Γ sl.2) 0) v = _
           rw [(Path.delayReflRight sl.1 (Γ sl.2)).source]
           simp [Path.delayReflRight, ContinuousMap.loopMap_apply],
        by ext v; change Path.delayReflRight sl.1 (Path.delayReflRight sl.1 (Γ sl.2) 1) v = y₀
           rw [(Path.delayReflRight sl.1 (Γ sl.2)).target]; rfl⟩
      continuous_toFun := ((Path.continuous_delayReflRight.comp (continuous_fst.prodMk
        (Path.continuous_uncurry_iff.1 (hα.comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))).prodMk
        H₃Map.continuous).subtype_mk _
      map_zero_left l := Subtype.ext <| Prod.ext (Path.delayReflRight_zero (α l))
        (ContinuousMap.ext fun t ↦ Path.ext <| funext fun v ↦ by
          change Path.delayReflRight 0 (Path.delayReflRight 0 (Γ l) t) v = midPath 1 l t v
          rw [Path.delayReflRight_zero, Path.delayReflRight_zero]; dsimp [midPath]
          rw [Path.trans_apply (Γ l)]
          by_cases ht : (t : ℝ) ≤ 1 / 2
          · have hmem : 2 * (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨mul_nonneg zero_le_two t.2.1, by linarith⟩
            simp only [ht, ↓reduceIte, ↓reduceDIte, (ℓ l).target,
              Set.projIcc_of_mem zero_le_one hmem]
          · simp only [ht, ↓reduceIte, ↓reduceDIte, Set.Icc.convexComb_eq, (ℓ l).target,
              Path.refl_apply])
      map_one_left l := Subtype.ext <| Prod.ext (Path.delayReflRight_one (α l))
        (ContinuousMap.ext fun t ↦ Path.ext <| funext fun v ↦ by
          change Path.delayReflRight 1 (Path.delayReflRight 1 (Γ l) t) v = (g.1 l).val.2 t v
          rw [Path.delayReflRight_one, Path.delayReflRight_one]; rfl)
      prop' s l hl := Subtype.ext <| by
        rw [mem_singleton_iff.mp hl]
        have hα0 : α l₀ = Path.refl x₀ := Path.ext <| funext fun v ↦ by
          change (g.1 l₀).val.1 v = x₀; rw [g.2, MappingPathFiber.basepoint_val]; rfl
        have hΓ0 : ∀ t v, Γ l₀ t v = y₀ := fun t v ↦ by
          change (g.1 l₀).val.2 t v = y₀; rw [g.2, MappingPathFiber.basepoint_val]; rfl
        have hℓ0 : ℓ l₀ = Path.refl (Path.refl y₀) := by simp [ℓ, u.2]
        refine Prod.ext (Path.ext <| funext fun v ↦ by
          change Path.delayReflRight s (α l₀) v = ((α l₀).trans (Path.refl x₀)) v
          rw [hα0, Path.refl_trans_refl]; rfl)
          (ContinuousMap.ext fun t ↦ Path.ext <| funext fun v ↦ by
            change Path.delayReflRight s (Path.delayReflRight s (Γ l₀) t) v = midPath 1 l₀ t v
            dsimp [midPath]; rw [hℓ0]
            have hL : Path.delayReflRight s (Path.delayReflRight s (Γ l₀) t) v = y₀ := by
              change (Γ l₀ (unitInterval.qRight (t, s))) (unitInterval.qRight (v, s)) = y₀
              exact hΓ0 _ _
            rw [hL]; split_ifs
            · rw [Path.refl_apply, Path.trans_apply]; split_ifs <;> simp [hΓ0]
            · simp) }⟩
    exact H₁.trans (H₂.trans H₃)
  exact (Equiv.ofBijective (Quotient.mk _)
    ⟨fun v₁ v₂ h ↦ by
      obtain ⟨ε, hε⟩ := Quotient.exact h; change ε • v₂ = v₁ at hε
      rw [htriv ε v₂] at hε; exact hε.symm,
    Quotient.mk_surjective⟩).trans (pointedHomotopySetLoopFiberEquivOrbit f hf α₀)

end LoopMapFiberTorsor

end GeneralAndGroupFiberTorsor

end PointedHomotopyGroupAndTorsor

/-! ### 3. Concrete `[Nontrivial]` positive and sharpness witnesses on `Circle` -/

section CircleLiftTorsorWitnesses

open TauCeti

/-- **Positive group witness on `Circle`:** the pointed homotopy group `[Circle, Circle]_*` is
nontrivial, witnessed by `id ≠ const`. -/
instance instNontrivialPointedHomotopySetCircle :
    Nontrivial (PointedHomotopySet Circle (1 : Circle) Circle (1 : Circle)) := by
  refine ⟨⟨PointedHomotopySet.mk ⟨ContinuousMap.id Circle, rfl⟩,
    PointedHomotopySet.const Circle (1 : Circle) Circle (1 : Circle), fun h ↦ ?_⟩⟩
  rw [PointedHomotopySet.const_def, PointedHomotopySet.mk_eq_mk_iff] at h
  have : ContractibleSpace Circle := (contractible_iff_id_nullhomotopic Circle).2 ⟨1, h.homotopic⟩
  obtain ⟨a, b, hab⟩ := Circle.nontrivial_fundamentalGroup (1 : Circle)
  exact hab (Subsingleton.elim a b)

/-- **Positive loop-space witness on `Circle`:** `[S^0, Ω Circle 1]_*` is nontrivial, reflecting
nontriviality of `π₁(Circle, 1)`. -/
instance instNontrivialPointedHomotopySetLoopCircle :
    Nontrivial (PointedHomotopySet Bool false (Ω Circle (1 : Circle)) (Path.refl (1 : Circle))) :=
  @Equiv.nontrivial _ _
    ((PointedHomotopySet.boolEquivZerothHomotopy (Ω Circle (1 : Circle)) (Path.refl 1)).trans
      (HomotopyGroup.zerothHomotopyLoopSpaceEquivFundamentalGroup (X := Circle) (x := 1)))
    (Circle.nontrivial_fundamentalGroup (1 : Circle))

/-- **Positive loop-fiber torsor witness on `Circle`:** for `const : Circle → PUnit`,
`(Ω² const)_*` is trivially surjective, so `pointedHomotopySetLoopFiberEquivOfSurjective` yields a
nontrivial `[S^0, MappingPathFiber (Ω const) _]_*` classifying all loop lifts in
`[S^0, Ω Circle 1]_*`. -/
instance instNontrivialPointedHomotopySetLoopFiberCircleConst :
    Nontrivial (PointedHomotopySet Bool false
      (MappingPathFiber
        ((ContinuousMap.const Circle PUnit.unit.{1}).loopMap (x := (1 : Circle)) rfl)
        (Path.refl PUnit.unit.{1}))
      (MappingPathFiber.basepoint
        ((ContinuousMap.const Circle PUnit.unit.{1}).loopMap (x := (1 : Circle)) rfl)
        ((ContinuousMap.const Circle PUnit.unit.{1}).loopMap_refl (x := (1 : Circle)) rfl))) := by
  let f : C(Circle, PUnit.{1}) := ContinuousMap.const Circle PUnit.unit.{1}
  have hf : f (1 : Circle) = PUnit.unit.{1} := rfl
  have hsurj : Surjective (PointedHomotopySet.loopMapRight (W := Bool) (w₀ := false)
      (f.loopMap hf) (f.loopMap_refl hf)) := fun β ↦ by
    refine ⟨PointedHomotopySet.const Bool false _ _, ?_⟩
    induction β with | hmk b =>
    rw [PointedHomotopySet.const_def, PointedHomotopySet.loopMapRight_mk]
    congr 1
    exact Subtype.ext (ContinuousMap.ext fun _ ↦ Path.ext <| funext fun _ ↦
      Path.ext <| funext fun _ ↦ Subsingleton.elim _ _)
  let e := pointedHomotopySetLoopFiberEquivOfSurjective f hf hsurj
    (PointedHomotopySet.const Bool false (Ω Circle (1 : Circle)) (Path.refl 1))
  have hntFiber : Nontrivial {α : PointedHomotopySet Bool false (Ω Circle (1 : Circle))
        (Path.refl 1) // PointedHomotopySet.loopMapRight f hf α =
      PointedHomotopySet.loopMapRight f hf
        (PointedHomotopySet.const Bool false (Ω Circle (1 : Circle)) (Path.refl 1))} := by
    obtain ⟨a, b, hab⟩ := instNontrivialPointedHomotopySetLoopCircle
    have hconst : ∀ α : PointedHomotopySet Bool false (Ω Circle (1 : Circle)) (Path.refl 1),
        PointedHomotopySet.loopMapRight f hf α =
          PointedHomotopySet.loopMapRight f hf
            (PointedHomotopySet.const Bool false (Ω Circle (1 : Circle)) (Path.refl 1)) := by
      intro α; induction α with | hmk u =>
      rw [PointedHomotopySet.const_def, PointedHomotopySet.loopMapRight_mk,
        PointedHomotopySet.loopMapRight_mk]
      congr 1
      exact Subtype.ext (ContinuousMap.ext fun _ ↦ Path.ext <| funext fun _ ↦
        Subsingleton.elim _ _)
    exact ⟨⟨⟨a, hconst a⟩, ⟨b, hconst b⟩, fun h ↦ hab (congrArg Subtype.val h)⟩⟩
  exact @Equiv.nontrivial _ _ e hntFiber

/-- **Sharpness witness for `Ω`-surjectivity in `pointedHomotopySetFiberEquivOfSurjectiveLoopMap`:**
for `circleSqMap : Circle → Circle` (`z ↦ z^2`) at `L = Bool`,
`[S^0, MappingPathFiber circleSqMap 1]_*` is nontrivial (cardinality `2`, witnessed by
`circleSqFiberAntipode`), whereas the fiber of `(circleSqMap)_*` in `[S^0, Circle]_*` is a
subsingleton (`Circle` is path-connected), so no bijection exists without `Ω`-surjectivity. -/
theorem isEmpty_equiv_mappingPathFiber_circleSq_fiber :
    IsEmpty (PointedHomotopySet Bool false (MappingPathFiber circleSqMap 1)
        (MappingPathFiber.basepoint circleSqMap circleSqMap_one) ≃
      {u : PointedHomotopySet Bool false Circle (1 : Circle) //
        PointedHomotopySet.mapRight circleSqMap circleSqMap_one u =
          PointedHomotopySet.const Bool false Circle (1 : Circle)}) := by
  refine ⟨fun e ↦ ?_⟩
  have hsubCircle : Subsingleton (PointedHomotopySet Bool false Circle (1 : Circle)) :=
    (PointedHomotopySet.boolEquivZerothHomotopy Circle (1 : Circle)).subsingleton
  have hsubFiber : Subsingleton {u : PointedHomotopySet Bool false Circle (1 : Circle) //
      PointedHomotopySet.mapRight circleSqMap circleSqMap_one u =
        PointedHomotopySet.const Bool false Circle (1 : Circle)} :=
    ⟨fun a b ↦ Subtype.ext (hsubCircle.elim a.1 b.1)⟩
  exact circleSqFiberAntipode_mk_ne_const (e.injective (hsubFiber.elim _ _))

/-- **Nontrivial monodromy orbit witness for `pointedHomotopySetFiberEquivOrbit`:** in the orbit
classification of `circleSqMap : Circle → Circle` over `L = Bool`, there exists a monodromy element
`ε : [S^0, Ω Circle 1]_*` moving the basepoint class `const` to the distinct antipodal fiber class
`circleSqFiberAntipode`. -/
theorem exists_smul_circleSq_const_eq_antipode :
    ∃ ε : PointedHomotopySet Bool false (Ω Circle (1 : Circle)) (Path.refl (1 : Circle)),
      ε • PointedHomotopySet.const Bool false (MappingPathFiber circleSqMap 1)
            (MappingPathFiber.basepoint circleSqMap circleSqMap_one) =
        PointedHomotopySet.mk
          ((BasedMap.boolHomeomorph (MappingPathFiber circleSqMap 1)
            (MappingPathFiber.basepoint circleSqMap circleSqMap_one)).symm
            circleSqFiberAntipode) := by
  let e := pointedHomotopySetFiberEquivOrbit (L := Bool) (l₀ := false) circleSqMap circleSqMap_one
  have hsubCircle : Subsingleton (PointedHomotopySet Bool false Circle (1 : Circle)) :=
    (PointedHomotopySet.boolEquivZerothHomotopy Circle (1 : Circle)).subsingleton
  let c₀ := PointedHomotopySet.const Bool false (MappingPathFiber circleSqMap 1)
    (MappingPathFiber.basepoint circleSqMap circleSqMap_one)
  let c₁ := PointedHomotopySet.mk
    ((BasedMap.boolHomeomorph (MappingPathFiber circleSqMap 1)
      (MappingPathFiber.basepoint circleSqMap circleSqMap_one)).symm circleSqFiberAntipode)
  have hq : (Quotient.mk
      (MulAction.orbitRel (PointedHomotopySet Bool false (Ω Circle (1 : Circle)) (Path.refl 1))
        (PointedHomotopySet Bool false (MappingPathFiber circleSqMap 1)
          (MappingPathFiber.basepoint circleSqMap circleSqMap_one))) c₁) =
      Quotient.mk _ c₀ :=
    e.injective (Subtype.ext (hsubCircle.elim _ _))
  exact Quotient.exact hq

end CircleLiftTorsorWitnesses

end

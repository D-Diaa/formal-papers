module

public import PaperLib.AlgebraicTopology.Homotopy.CofiberSequence.Exactness
public import PaperLib.AlgebraicTopology.Homotopy.FiberMonodromy

import TauCeti.AlgebraicTopology.UniversalCover.Circle.NotSimplyConnected

/-!
# Cofibration--Fibration Retraction Comparison and Counterexample to the Unrestricted Converse

Building on the Barratt--Puppe orbit exactness and pointed monodromy action in
`PaperLib.AlgebraicTopology.Homotopy.FiberMonodromy`, this module establishes:

* `TauCeti.PointedHomotopySet.mapLeft_fiberIncl_eq_of_mapRight_proj_eq_of_exact`: non-abelian
  abstract cofibration--fibration retraction comparison.
* `TauCeti.ReducedMappingCone.comp_proj_eq_of_comp_fiberProj_eq`: concrete topological retraction
  comparison for `A → X → C_* a` and `Fib_*(p) → E → B`.
* `TauCeti.ReducedMappingCone.comp_proj_eq_iff_comp_fiberProj_eq_of_injective`: sharp repaired
  bidirectional equivalence under fiber-reflection.
* `TauCeti.exists_counterexample_retraction_comparison_converse`: explicit topological
  counterexample on `(PUnit, Circle)` refuting the unrestricted converse.
-/

@[expose] public section

noncomputable section

open Function Set Topology Topology.Homotopy unitInterval

/-! ### 4. Cofibration--fibration retraction comparison, sharp `↔`, and `Circle` counterexample -/

namespace TauCeti

section RetractionComparison
variable {A X C F E B : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace C]
  [TopologicalSpace F] [TopologicalSpace E] [TopologicalSpace B]
  {a₀ : A} {x₀ : X} {c₀ : C} {f₀ : F} {e₀ : E} {b₀ : B}

/-- **Abstract cofibration--fibration retraction comparison**: given `A →[a] X →[j] C`, `ι : F → X`
with `j ∘ ι ≃_* const`, a homotopy retraction `r : X → A` of `a` (`r ∘ a ≃_* id_A`), and a based
map `p : E → B`, if `[C, Ω B]_* →[j^*] [X, Ω B]_* →[a^*] [A, Ω B]_*` is exact at `[X, Ω B]_*`,
then `proj_*(g) = proj_*(g ∘ a ∘ r)` implies `g ∘ ι = g ∘ a ∘ r ∘ ι`. -/
theorem PointedHomotopySet.mapLeft_fiberIncl_eq_of_mapRight_proj_eq_of_exact
    (a : C(A, X)) (ha : a a₀ = x₀) (j : C(X, C)) (hj : j x₀ = c₀)
    (ι : C(F, X)) (hι : ι f₀ = x₀) (r : C(X, A)) (hr : r x₀ = a₀)
    (p : C(E, B)) (hp : p e₀ = b₀)
    (hra : (r.comp a).HomotopicRel (ContinuousMap.id A) {a₀})
    (hjι : (j.comp ι).HomotopicRel (ContinuousMap.const F c₀) {f₀})
    (hexact : ∀ δ : PointedHomotopySet X x₀ (Ω B b₀) (Path.refl b₀),
      PointedHomotopySet.mapLeft a ha δ = 1 →
        ∃ ψ : PointedHomotopySet C c₀ (Ω B b₀) (Path.refl b₀),
          PointedHomotopySet.mapLeft j hj ψ = δ)
    (g : PointedHomotopySet X x₀ (MappingPathFiber p b₀) (MappingPathFiber.basepoint p hp))
    (hproj :
      PointedHomotopySet.mapRight (MappingPathFiber.proj p b₀)
          (MappingPathFiber.proj_basepoint p hp) g =
        PointedHomotopySet.mapRight (MappingPathFiber.proj p b₀)
          (MappingPathFiber.proj_basepoint p hp)
          (PointedHomotopySet.mapLeft r hr (PointedHomotopySet.mapLeft a ha g))) :
    PointedHomotopySet.mapLeft ι hι g =
      PointedHomotopySet.mapLeft ι hι
        (PointedHomotopySet.mapLeft r hr (PointedHomotopySet.mapLeft a ha g)) := by
  have har_fib (z : PointedHomotopySet A a₀ (MappingPathFiber p b₀)
      (MappingPathFiber.basepoint p hp)) :
      PointedHomotopySet.mapLeft a ha (PointedHomotopySet.mapLeft r hr z) = z := by
    rw [PointedHomotopySet.mapLeft_comp]
    exact (congrFun (PointedHomotopySet.mapLeft_eq_of_homotopicRel _
      (rfl : ContinuousMap.id A a₀ = a₀) hra) z).trans (PointedHomotopySet.mapLeft_id z)
  have har_loop (z : PointedHomotopySet A a₀ (Ω B b₀) (Path.refl b₀)) :
      PointedHomotopySet.mapLeft a ha (PointedHomotopySet.mapLeft r hr z) = z := by
    rw [PointedHomotopySet.mapLeft_comp]
    exact (congrFun (PointedHomotopySet.mapLeft_eq_of_homotopicRel _
      (rfl : ContinuousMap.id A a₀ = a₀) hra) z).trans (PointedHomotopySet.mapLeft_id z)
  obtain ⟨ε, hε⟩ := (PointedHomotopySet.mapRight_proj_eq_iff hp).mp hproj.symm
  have hstab : PointedHomotopySet.mapLeft a ha ε • PointedHomotopySet.mapLeft a ha g =
      PointedHomotopySet.mapLeft a ha g := by
    have h1 := congrArg (PointedHomotopySet.mapLeft a ha) hε
    rw [PointedHomotopySet.mapLeft_smul, har_fib] at h1; exact h1
  let εar := PointedHomotopySet.mapLeft r hr (PointedHomotopySet.mapLeft a ha ε)
  have hker : PointedHomotopySet.mapLeft a ha (ε * εar⁻¹) = 1 := by
    rw [← PointedHomotopySet.loopMapLeftHom_apply a ha, map_mul, map_inv,
      PointedHomotopySet.loopMapLeftHom_apply, PointedHomotopySet.loopMapLeftHom_apply]
    dsimp only [εar]; rw [har_loop, mul_inv_cancel]
  obtain ⟨ψ, hψ⟩ := hexact (ε * εar⁻¹) hker
  have hεeq : ε = PointedHomotopySet.mapLeft j hj ψ * εar := by rw [hψ, inv_mul_cancel_right]
  have hjι_eq : PointedHomotopySet.mapLeft ι hι (PointedHomotopySet.mapLeft j hj ψ) = 1 := by
    induction ψ with | hmk u =>
    rw [PointedHomotopySet.mapLeft_comp, PointedHomotopySet.mapLeft_mk,
      PointedHomotopySet.one_loop_def, PointedHomotopySet.mk_eq_const_iff]
    refine (hjι.comp_continuousMap u.1).trans ?_
    rw [show u.1.comp (ContinuousMap.const F c₀) = ContinuousMap.const F (Path.refl b₀) from
      ContinuousMap.ext fun _ ↦ u.2]; exact ContinuousMap.HomotopicRel.refl _
  calc PointedHomotopySet.mapLeft ι hι g
      = PointedHomotopySet.mapLeft ι hι
          (ε • PointedHomotopySet.mapLeft r hr (PointedHomotopySet.mapLeft a ha g)) :=
        congrArg (PointedHomotopySet.mapLeft ι hι) hε.symm
    _ = (PointedHomotopySet.mapLeft ι hι (PointedHomotopySet.mapLeft j hj ψ) *
          PointedHomotopySet.mapLeft ι hι εar) •
          PointedHomotopySet.mapLeft ι hι
            (PointedHomotopySet.mapLeft r hr (PointedHomotopySet.mapLeft a ha g)) := by
        rw [hεeq, PointedHomotopySet.mapLeft_smul, ← PointedHomotopySet.loopMapLeftHom_apply ι hι,
          map_mul, PointedHomotopySet.loopMapLeftHom_apply,
          PointedHomotopySet.loopMapLeftHom_apply]
    _ = PointedHomotopySet.mapLeft ι hι
          (PointedHomotopySet.mapLeft r hr
            (PointedHomotopySet.mapLeft a ha ε • PointedHomotopySet.mapLeft a ha g)) := by
        rw [hjι_eq, one_mul, PointedHomotopySet.mapLeft_smul, PointedHomotopySet.mapLeft_smul]
    _ = PointedHomotopySet.mapLeft ι hι
          (PointedHomotopySet.mapLeft r hr (PointedHomotopySet.mapLeft a ha g)) := by rw [hstab]

/-- **Cofibration--fibration retraction comparison (forward)**: for `a : (A, a₀) → (X, x₀)` with
cofiber `j = ReducedMappingCone.mkBase a ha`, fiber `ι = MappingPathFiber.proj j c₀`, retraction
`r : X → A` (`r ∘ a ≃_* id_A`), and `p : E → B`, `(p_p)_*(g) = (p_p)_*(g ∘ a ∘ r)` implies
`g ∘ ι = g ∘ a ∘ r ∘ ι`. -/
theorem ReducedMappingCone.comp_proj_eq_of_comp_fiberProj_eq
    (a : C(A, X)) (ha : a a₀ = x₀) (r : C(X, A)) (hr : r x₀ = a₀)
    (p : C(E, B)) (hp : p e₀ = b₀)
    (hra : (r.comp a).HomotopicRel (ContinuousMap.id A) {a₀})
    (g : PointedHomotopySet X x₀ (MappingPathFiber p b₀) (MappingPathFiber.basepoint p hp))
    (hproj :
      PointedHomotopySet.mapRight (MappingPathFiber.proj p b₀)
          (MappingPathFiber.proj_basepoint p hp) g =
        PointedHomotopySet.mapRight (MappingPathFiber.proj p b₀)
          (MappingPathFiber.proj_basepoint p hp)
          (PointedHomotopySet.mapLeft r hr (PointedHomotopySet.mapLeft a ha g))) :
    let j := ReducedMappingCone.mkBase a ha
    let hj := ReducedMappingCone.mkBase_basepoint a ha
    let ι := MappingPathFiber.proj j (ReducedMappingCone.basepoint a ha)
    let hι := MappingPathFiber.proj_basepoint j hj
    PointedHomotopySet.mapLeft ι hι g =
      PointedHomotopySet.mapLeft ι hι
        (PointedHomotopySet.mapLeft r hr (PointedHomotopySet.mapLeft a ha g)) := by
  let j := ReducedMappingCone.mkBase a ha
  let hj := ReducedMappingCone.mkBase_basepoint a ha
  let ι := MappingPathFiber.proj j (ReducedMappingCone.basepoint a ha)
  let hι := MappingPathFiber.proj_basepoint j hj
  have hjι : (j.comp ι).HomotopicRel
      (ContinuousMap.const (MappingPathFiber j (ReducedMappingCone.basepoint a ha))
        (ReducedMappingCone.basepoint a ha))
      {MappingPathFiber.basepoint j hj} := by
    have h1 := PointedHomotopySet.mapRight_proj_comp_mapRight j hj
      (PointedHomotopySet.mk ⟨ContinuousMap.id _, rfl⟩)
    rw [PointedHomotopySet.mapRight_mk, PointedHomotopySet.mapRight_mk,
      PointedHomotopySet.mk_eq_const_iff] at h1
    have hEq : (BasedMap.map j hj (BasedMap.map ι hι ⟨ContinuousMap.id _, rfl⟩)).1 = j.comp ι :=
      ContinuousMap.ext fun q ↦ by rw [BasedMap.map_apply, BasedMap.map_apply]; rfl
    exact hEq ▸ h1
  refine PointedHomotopySet.mapLeft_fiberIncl_eq_of_mapRight_proj_eq_of_exact
    a ha j hj ι hι r hr p hp hra hjι (fun δ hδ ↦ ?_) g hproj
  exact (PointedHomotopySet.mapLeft_eq_const_iff_mem_range_mkBase a ha δ).mp hδ

/-- **Sharp `↔` characterization under fiber-reflection**: if `ι^* : [X, E]_* → [Fib_*(j), E]_*` is
injective, then `(p_p)_*(g) = (p_p)_*(g ∘ a ∘ r) ↔ g ∘ ι = g ∘ a ∘ r ∘ ι`. -/
theorem ReducedMappingCone.comp_proj_eq_iff_comp_fiberProj_eq_of_injective
    (a : C(A, X)) (ha : a a₀ = x₀) (r : C(X, A)) (hr : r x₀ = a₀)
    (p : C(E, B)) (hp : p e₀ = b₀)
    (hra : (r.comp a).HomotopicRel (ContinuousMap.id A) {a₀})
    (hinj : Injective
      (PointedHomotopySet.mapLeft
        (MappingPathFiber.proj (ReducedMappingCone.mkBase a ha)
          (ReducedMappingCone.basepoint a ha))
        (MappingPathFiber.proj_basepoint (ReducedMappingCone.mkBase a ha)
          (ReducedMappingCone.mkBase_basepoint a ha)) :
        PointedHomotopySet X x₀ E e₀ →
          PointedHomotopySet
            (MappingPathFiber (ReducedMappingCone.mkBase a ha)
              (ReducedMappingCone.basepoint a ha))
            (MappingPathFiber.basepoint (ReducedMappingCone.mkBase a ha)
              (ReducedMappingCone.mkBase_basepoint a ha)) E e₀))
    (g : PointedHomotopySet X x₀ (MappingPathFiber p b₀) (MappingPathFiber.basepoint p hp)) :
    let j := ReducedMappingCone.mkBase a ha
    let hj := ReducedMappingCone.mkBase_basepoint a ha
    let ι := MappingPathFiber.proj j (ReducedMappingCone.basepoint a ha)
    let hι := MappingPathFiber.proj_basepoint j hj
    PointedHomotopySet.mapRight (MappingPathFiber.proj p b₀)
        (MappingPathFiber.proj_basepoint p hp) g =
      PointedHomotopySet.mapRight (MappingPathFiber.proj p b₀)
        (MappingPathFiber.proj_basepoint p hp)
        (PointedHomotopySet.mapLeft r hr (PointedHomotopySet.mapLeft a ha g)) ↔
      PointedHomotopySet.mapLeft ι hι g =
        PointedHomotopySet.mapLeft ι hι
          (PointedHomotopySet.mapLeft r hr (PointedHomotopySet.mapLeft a ha g)) := by
  refine ⟨ReducedMappingCone.comp_proj_eq_of_comp_fiberProj_eq a ha r hr p hp hra g, fun hιg ↦ ?_⟩
  apply hinj
  rw [PointedHomotopySet.mapLeft_mapRight, PointedHomotopySet.mapLeft_mapRight, hιg]

end RetractionComparison

section CircleCounterexample

private theorem circle_id_not_homotopicRel_const :
    ¬ (ContinuousMap.id Circle).HomotopicRel (ContinuousMap.const Circle 1) {1} := by
  rintro ⟨H⟩
  exact Circle.not_contractibleSpace
    { hequiv_unit' := ⟨{ toFun := ContinuousMap.const Circle ()
                         invFun := ContinuousMap.const Unit (1 : Circle)
                         left_inv := ⟨H.toHomotopy.symm⟩
                         right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩ }

/-- **Counterexample to the unconditioned converse of the retraction comparison**:
on `a : PUnit → Circle` (basepoint inclusion into `S¹`), `r = p = const : Circle → PUnit`, and
`g = [z ↦ (z, const PUnit.unit)] ∈ [Circle, Fib_*(p)]_*`, we have `g ∘ ι = g ∘ a ∘ r ∘ ι` (both
pointed-nullhomotopic since `j : Circle → C_* a` has a strict left inverse) while
`(p_p)_*(g) = [id_{Circle}] ≠ [const_1] = (p_p)_*(g ∘ a ∘ r)`. -/
theorem exists_counterexample_retraction_comparison_converse :
    let a : C(PUnit, Circle) := ContinuousMap.const PUnit 1
    let ha : a PUnit.unit = (1 : Circle) := rfl
    let r : C(Circle, PUnit) := ContinuousMap.const Circle PUnit.unit
    let hr : r (1 : Circle) = PUnit.unit := rfl
    let p : C(Circle, PUnit) := ContinuousMap.const Circle PUnit.unit
    let hp : p (1 : Circle) = PUnit.unit := rfl
    let j := ReducedMappingCone.mkBase a ha
    let hj := ReducedMappingCone.mkBase_basepoint a ha
    let ι := MappingPathFiber.proj j (ReducedMappingCone.basepoint a ha)
    let hι := MappingPathFiber.proj_basepoint j hj
    (r.comp a).HomotopicRel (ContinuousMap.id PUnit) {PUnit.unit} ∧
      ∃ g : PointedHomotopySet Circle (1 : Circle) (MappingPathFiber p PUnit.unit)
          (MappingPathFiber.basepoint p hp),
        PointedHomotopySet.mapLeft ι hι g =
          PointedHomotopySet.mapLeft ι hι
            (PointedHomotopySet.mapLeft r hr (PointedHomotopySet.mapLeft a ha g)) ∧
        PointedHomotopySet.mapRight (MappingPathFiber.proj p PUnit.unit)
            (MappingPathFiber.proj_basepoint p hp) g ≠
          PointedHomotopySet.mapRight (MappingPathFiber.proj p PUnit.unit)
            (MappingPathFiber.proj_basepoint p hp)
            (PointedHomotopySet.mapLeft r hr (PointedHomotopySet.mapLeft a ha g)) := by
  intro a ha r hr p hp j hj ι hι
  refine ⟨ContinuousMap.HomotopicRel.refl _, ?_⟩
  let gMap : BasedMap Circle (MappingPathFiber p PUnit.unit) (1 : Circle)
      (MappingPathFiber.basepoint p hp) :=
    ⟨⟨fun z ↦ ⟨(z, ContinuousMap.const I PUnit.unit), rfl, rfl⟩,
        (continuous_id.prodMk continuous_const).subtype_mk _⟩,
      Subtype.ext (MappingPathFiber.basepoint_val p hp).symm⟩
  refine ⟨PointedHomotopySet.mk gMap, ?_, ?_⟩
  · let jInv : C(ReducedMappingCone a ha, Circle) :=
      ReducedMappingCone.lift (hf := ha) (ContinuousMap.const (I × PUnit) 1)
        (ContinuousMap.id Circle) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hjInv_bp : jInv (ReducedMappingCone.basepoint a ha) = (1 : Circle) :=
      ReducedMappingCone.lift_basepoint _ _ _ _ _
    have hι_null : ι.HomotopicRel
        (ContinuousMap.const (MappingPathFiber j (ReducedMappingCone.basepoint a ha)) 1)
        {MappingPathFiber.basepoint j hj} :=
      ⟨{ toFun sq := jInv (sq.2.1.2 sq.1)
         continuous_toFun := jInv.continuous.comp
           ((continuous_subtype_val.snd.comp continuous_snd).eval continuous_fst)
         map_zero_left q := (congrArg jInv q.2.1).trans
           ((ReducedMappingCone.lift_mkBase _ _ _ _ _ q.1.1).trans
             (MappingPathFiber.proj_apply j _ q).symm)
         map_one_left q := (congrArg jInv q.2.2).trans hjInv_bp
         prop' s q hq := by
           rw [mem_singleton_iff.mp hq]
           change jInv ((MappingPathFiber.basepoint j hj).1.2 s) =
             ι (MappingPathFiber.basepoint j hj)
           rw [MappingPathFiber.basepoint_val, ContinuousMap.const_apply, hjInv_bp,
             MappingPathFiber.proj_basepoint] }⟩
    have hconst : PointedHomotopySet.mapLeft ι hι (PointedHomotopySet.mk gMap) =
        PointedHomotopySet.const _ _ _ _ := by
      rw [PointedHomotopySet.mapLeft_mk, PointedHomotopySet.mk_eq_const_iff]
      refine (hι_null.comp_continuousMap gMap.1).trans ?_
      rw [show gMap.1.comp (ContinuousMap.const _ (1 : Circle)) =
          ContinuousMap.const _ (MappingPathFiber.basepoint p hp) from
        ContinuousMap.ext fun _ ↦ gMap.2]; exact ContinuousMap.HomotopicRel.refl _
    have hconst2 : PointedHomotopySet.mapLeft ι hι
        (PointedHomotopySet.mapLeft r hr (PointedHomotopySet.mapLeft a ha
          (PointedHomotopySet.mk gMap))) = PointedHomotopySet.const _ _ _ _ := by
      rw [PointedHomotopySet.mapLeft_mk, PointedHomotopySet.mapLeft_mk,
        PointedHomotopySet.mapLeft_mk, PointedHomotopySet.mk_eq_const_iff]
      have hconstEq : ((gMap.1.comp a).comp r).comp ι =
          ContinuousMap.const (MappingPathFiber j (ReducedMappingCone.basepoint a ha))
            (MappingPathFiber.basepoint p hp) := ContinuousMap.ext fun _ ↦ gMap.2
      exact ⟨(ContinuousMap.HomotopyRel.refl (S := {MappingPathFiber.basepoint j hj})
        (ContinuousMap.const (MappingPathFiber j (ReducedMappingCone.basepoint a ha))
          (MappingPathFiber.basepoint p hp))).cast hconstEq.symm rfl⟩
    exact hconst.trans hconst2.symm
  · intro heq
    rw [PointedHomotopySet.mapLeft_mk, PointedHomotopySet.mapLeft_mk,
      PointedHomotopySet.mapRight_mk, PointedHomotopySet.mapRight_mk,
      PointedHomotopySet.mk_eq_mk_iff] at heq
    obtain ⟨H⟩ := heq
    have hL : (BasedMap.map (MappingPathFiber.proj p PUnit.unit)
        (MappingPathFiber.proj_basepoint p hp) gMap).1 = ContinuousMap.id Circle :=
      ContinuousMap.ext fun z ↦ by rw [BasedMap.map_apply, MappingPathFiber.proj_apply]; rfl
    have hR : (BasedMap.map (MappingPathFiber.proj p PUnit.unit)
        (MappingPathFiber.proj_basepoint p hp)
        (⟨(⟨gMap.1.comp a, gMap.2⟩ :
          BasedMap PUnit (MappingPathFiber p PUnit.unit) PUnit.unit
            (MappingPathFiber.basepoint p hp)).1.comp r, gMap.2⟩ :
          BasedMap Circle (MappingPathFiber p PUnit.unit) (1 : Circle)
            (MappingPathFiber.basepoint p hp))).1 =
        ContinuousMap.const Circle (1 : Circle) :=
      ContinuousMap.ext fun z ↦ by
        rw [BasedMap.map_apply, MappingPathFiber.proj_apply]; rfl
    exact circle_id_not_homotopicRel_const ⟨H.cast hL hR⟩

end CircleCounterexample
end TauCeti

module

public import PaperLib.AlgebraicTopology.Homotopy.GaneaLocalization

import PaperLib.AlgebraicTopology.Homotopy.GaneaCofibrationExamples
import PaperLib.AlgebraicTopology.Homotopy.RetractionComparison

/-!
# Ganea Retraction Diamond and Arithmetic-Square Inductive Cocategory Bound

This module establishes the Ganea retraction diamond identity on the canonical Ganea cofibration
tower `PaperLib.ganeaSpace X x₀` (`PaperLib.AlgebraicTopology.Homotopy.GaneaCofibration`) and
connects it to arithmetic-square retraction patching
(`PaperLib.AlgebraicTopology.Homotopy.GaneaLocalization`):

1. **Contractible-stage persistence**: if `(X, x₀)` is pointed-contractible
   (`id_X ≃_* const x₀` rel `{x₀}`), then every Ganea stage `(ganeaSpace X x₀ m, *)` is
   pointed-contractible (`TauCeti.ganeaSpace_id_homotopicRel_const`).
2. **Ganea Retraction Diamond**: for any stage-`k` pointed homotopy retraction `r` of `q_k` and
   any indices `m, n : ℕ` with `k + m ≤ n`, the iterated fiber inclusion factors up to pointed
   homotopy as `ι_m^n ≃_* q_m ∘ r ∘ ι_k^n` relative to `{ganeaBasepoint X x₀ n}`
   (`TauCeti.ganeaRetraction_diamond`). The case `k = 0` follows from contractibility of all Ganea
   stages; the case `k ≥ 1` proceeds by induction on `m`, applying the cofibration--fibration
   retraction comparison (`TauCeti.ReducedMappingCone.comp_proj_eq_of_comp_fiberProj_eq`) at each
   step.
3. **Retraction comparison and arithmetic-square global-from-local bound**: any stage-`m` and
   stage-`k` Ganea retractions become pointed-homotopic after pulling back to stage `n ≥ k + m`
   (`TauCeti.ganeaRetraction_comp_ganeaIterIncl_homotopicRel`). Combining the diamond identity on
   the rationalization `X0` with `TauCeti.hasGaneaRetraction_of_arithmeticSquare` yields
   `indcocatENat X x₀ ≤ k + m` from `indcocatENat X0 x0 ≤ k` and `indcocatENat XP xP ≤ m`
   (`TauCeti.indcocatENat_le_add_of_arithmeticSquare` and its prime-indexed specialization
   `TauCeti.indcocatENat_le_add_of_primeArithmeticSquare`).
4. **`[Nontrivial]` witnesses**: concrete diamond witnesses on `(ℝ, 0)` at `k = 0` and on
   `(Bool, false)` at `k = 1, m = 1, n = 2`.

## Main declarations

* `TauCeti.ganeaSpace_id_homotopicRel_const`: pointed-contractibility of every Ganea stage `G_m X`
  for a pointed-contractible space `(X, x₀)`.
* `TauCeti.ganeaRetraction_diamond`, `TauCeti.ganeaRetraction_diamond_pointedHomotopySet`,
  `TauCeti.ganeaRetraction_comp_ganeaIterIncl_homotopicRel`,
  `TauCeti.exists_ganeaIterIncl_homotopicRel_comp_ganeaMap`,
  `TauCeti.ganeaRetraction_diamond_of_indcocatENat_le`: Ganea retraction diamond identity in
  `HomotopicRel` and `PointedHomotopySet`, retraction comparison at stage `n ≥ k + m`, and
  existential forms under `HasGaneaRetraction` and `indcocatENat ≤ k`.
* `TauCeti.hasGaneaRetraction_add_of_arithmeticSquare`,
  `TauCeti.indcocatENat_le_add_of_arithmeticSquare`,
  `TauCeti.indcocatENat_le_add_of_primeArithmeticSquare`: global-from-local arithmetic-square
  bound `indcocatENat X x₀ ≤ k + m`.
* `TauCeti.ganeaRetraction_diamond_real`, `TauCeti.ganeaRetraction_diamond_bool`: `[Nontrivial]`
  witnesses on `ℝ` (`k = 0`) and `Bool` (`k = 1, m = 1, n = 2`).
-/

public section

noncomputable section

open Function Set Topology Topology.Homotopy unitInterval PaperLib
open scoped ContinuousMap

namespace TauCeti

/-! ### Private pointed-homotopy helpers -/

private theorem homotopicRel_precomp_pt {W X Y : Type*} [TopologicalSpace W] [TopologicalSpace X]
    [TopologicalSpace Y] {w₀ : W} {x₀ : X} {f g : C(X, Y)} (e : C(W, X)) (he : e w₀ = x₀)
    (H : f.HomotopicRel g {x₀}) : (f.comp e).HomotopicRel (g.comp e) {w₀} :=
  (H.precomp e).mono fun _ hw ↦ by rw [mem_singleton_iff.mp hw]; exact he

private theorem homotopicRel_of_id_homotopicRel_const {W Y : Type*} [TopologicalSpace W]
    [TopologicalSpace Y] {w₀ : W} {y₀ : Y}
    (hY : (ContinuousMap.id Y).HomotopicRel (ContinuousMap.const Y y₀) {y₀})
    {f g : C(W, Y)} (hf : f w₀ = y₀) (hg : g w₀ = y₀) :
    f.HomotopicRel g {w₀} := by
  have hf' : f.HomotopicRel (ContinuousMap.const W y₀) {w₀} := by
    simpa only [ContinuousMap.id_comp, ContinuousMap.const_comp] using
      homotopicRel_precomp_pt f hf hY
  have hg' : g.HomotopicRel (ContinuousMap.const W y₀) {w₀} := by
    simpa only [ContinuousMap.id_comp, ContinuousMap.const_comp] using
      homotopicRel_precomp_pt g hg hY
  exact hf'.trans hg'.symm

private theorem homotopyPullback_comm_homotopicRel {A B C : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] {a₀ : A} {b₀ : B} {c₀ : C}
    {f : C(A, C)} {g : C(B, C)} (hf : f a₀ = c₀) (hg : g b₀ = c₀) :
    (f.comp (HomotopyPullback.fst f g)).HomotopicRel (g.comp (HomotopyPullback.snd f g))
      {HomotopyPullback.basepoint hf hg} :=
  ⟨{ toContinuousMap := (HomotopyPullback.commHomotopy f g).toContinuousMap
     map_zero_left p := (HomotopyPullback.commHomotopy f g).apply_zero p
     map_one_left p := (HomotopyPullback.commHomotopy f g).apply_one p
     prop' s p hp := by
       rw [mem_singleton_iff.mp hp]
       change HomotopyPullback.path f g (HomotopyPullback.basepoint hf hg) s =
         f (HomotopyPullback.fst f g (HomotopyPullback.basepoint hf hg))
       rw [HomotopyPullback.path_basepoint, ContinuousMap.const_apply,
         HomotopyPullback.fst_basepoint, hf] }⟩

/-! ### 1. Pointed-contractibility of Ganea stages for pointed-contractible spaces -/

section ContractibleStages

private theorem ganeaMapFun_const {X : Type*} [TopologicalSpace X] (x₀ : X) :
    ∀ m : ℕ,
      ganeaMapFun (ContinuousMap.const X x₀) (ContinuousMap.const_apply x₀ x₀) m =
        ContinuousMap.const (ganeaSpace X x₀ m) (ganeaBasepoint X x₀ m)
  | 0 =>
    (ganeaMapFun_zero (ContinuousMap.const X x₀) (ContinuousMap.const_apply x₀ x₀)).trans <|
      ReducedCone.hom_ext fun ⟨t, x⟩ ↦
        (ReducedCone.map_mk (ContinuousMap.const X x₀) (ContinuousMap.const_apply x₀ x₀) t x).trans
          (ReducedCone.mk_basepoint x₀ t)
  | m + 1 => by
    have ih := ganeaMapFun_const x₀ m
    have hcof :
        ganeaCofiberMap (ContinuousMap.const X x₀) (ContinuousMap.const_apply x₀ x₀) m =
          ContinuousMap.const (ganeaCofiber X x₀ m)
            (ReducedMappingCone.basepoint (ganeaMap X x₀ m) (ganeaMap_basepoint X x₀ m)) := by
      refine ReducedMappingCone.hom_ext (fun ⟨t, x⟩ ↦ ?_) (fun y ↦ ?_)
      · rw [ganeaCofiberMap_mkCyl (ContinuousMap.const X x₀) (ContinuousMap.const_apply x₀ x₀)
          m t x, ContinuousMap.const_apply, ContinuousMap.const_apply,
          ReducedMappingCone.mkCyl_basepoint]
      · rw [ganeaCofiberMap_mkBase (ContinuousMap.const X x₀) (ContinuousMap.const_apply x₀ x₀)
          m y, ih, ContinuousMap.const_apply, ContinuousMap.const_apply,
          ganeaCofiberIncl_basepoint]
    refine ContinuousMap.ext fun p ↦ Subtype.ext ?_
    have hval := ganeaMapFun_succ_val (ContinuousMap.const X x₀)
      (ContinuousMap.const_apply x₀ x₀) m p
    have hbp := MappingPathFiber.basepoint_val (ganeaCofiberIncl X x₀ m)
      (ganeaCofiberIncl_basepoint X x₀ m)
    refine hval.trans <| (Prod.ext ?_ ?_).trans hbp.symm
    · exact ContinuousMap.congr_fun ih _
    · exact ContinuousMap.ext fun t ↦ ContinuousMap.congr_fun hcof _

/-- If `(X, x₀)` is pointed-contractible (`id_X ≃_* const x₀` rel `{x₀}`), then every stage
`ganeaSpace X x₀ m` of its Ganea cofibration tower is pointed-contractible relative to
`{ganeaBasepoint X x₀ m}`. -/
theorem ganeaSpace_id_homotopicRel_const {X : Type*} [TopologicalSpace X] {x₀ : X}
    (hX : (ContinuousMap.id X).HomotopicRel (ContinuousMap.const X x₀) {x₀}) (m : ℕ) :
    (ContinuousMap.id (ganeaSpace X x₀ m)).HomotopicRel
      (ContinuousMap.const (ganeaSpace X x₀ m) (ganeaBasepoint X x₀ m))
      {ganeaBasepoint X x₀ m} := by
  have h := ganeaMapFun_homotopicRel (X := X) (Y := X) (x₀ := x₀) (y₀ := x₀)
    (rfl : ContinuousMap.id X x₀ = x₀) (ContinuousMap.const_apply x₀ x₀) hX m
  exact (ganeaMapFun_id (X := X) (x₀ := x₀) m) ▸ (ganeaMapFun_const x₀ m) ▸ h

end ContractibleStages

/-! ### 2. The Ganea retraction diamond theorem and corollaries -/

section Diamond

private theorem ganeaRetraction_diamond_succ {X : Type*} [TopologicalSpace X] {x₀ : X}
    {k : ℕ} {r : BasedMap (ganeaSpace X x₀ (k + 1)) X (ganeaBasepoint X x₀ (k + 1)) x₀}
    (hr : IsGaneaRetraction X x₀ (k + 1) r) :
    ∀ (m n : ℕ) (h : k + 1 + m ≤ n),
      (ganeaIterIncl X x₀ m n (by omega)).HomotopicRel
        (((ganeaMap X x₀ m).comp r.1).comp (ganeaIterIncl X x₀ (k + 1) n (by omega)))
        {ganeaBasepoint X x₀ n}
  | 0, n, h =>
    homotopicRel_of_id_homotopicRel_const
      (Y := ganeaSpace X x₀ 0) (y₀ := ganeaBasepoint X x₀ 0)
      (ReducedCone.id_homotopicRel_const X x₀)
      (ganeaIterIncl_basepoint X x₀ 0 n (by omega))
      (by
        change ganeaMap X x₀ 0 (r.1 (ganeaIterIncl X x₀ (k + 1) n (by omega)
          (ganeaBasepoint X x₀ n))) = ganeaBasepoint X x₀ 0
        rw [ganeaIterIncl_basepoint, r.2, ganeaMap_basepoint])
  | m + 1, 0, h => by omega
  | m + 1, n + 1, h => by
    have ih := ganeaRetraction_diamond_succ hr m n (by omega)
    let a : C(X, ganeaSpace X x₀ n) := ganeaMap X x₀ n
    have ha : a x₀ = ganeaBasepoint X x₀ n := ganeaMap_basepoint X x₀ n
    let r' : C(ganeaSpace X x₀ n, X) := r.1.comp (ganeaIterIncl X x₀ (k + 1) n (by omega))
    have hr' : r' (ganeaBasepoint X x₀ n) = x₀ := by
      rw [ContinuousMap.comp_apply, ganeaIterIncl_basepoint, r.2]
    have hra : (r'.comp a).HomotopicRel (ContinuousMap.id X) {x₀} := by
      have hcomp : r'.comp a = r.1.comp (ganeaMap X x₀ (k + 1)) := by
        dsimp only [r', a]
        rw [ContinuousMap.comp_assoc, ganeaIterIncl_comp_ganeaMap]
      rw [hcomp]
      exact hr
    let p : C(ganeaSpace X x₀ m, ganeaCofiber X x₀ m) := ganeaCofiberIncl X x₀ m
    have hp : p (ganeaBasepoint X x₀ m) =
        ReducedMappingCone.basepoint (ganeaMap X x₀ m) (ganeaMap_basepoint X x₀ m) :=
      ganeaCofiberIncl_basepoint X x₀ m
    let gMap : BasedMap (ganeaSpace X x₀ n)
        (MappingPathFiber p
          (ReducedMappingCone.basepoint (ganeaMap X x₀ m) (ganeaMap_basepoint X x₀ m)))
        (ganeaBasepoint X x₀ n) (MappingPathFiber.basepoint p hp) :=
      ⟨ganeaIterIncl X x₀ (m + 1) n (by omega), ganeaIterIncl_basepoint X x₀ (m + 1) n (by omega)⟩
    have hproj_lhs :
        (BasedMap.map (MappingPathFiber.proj p _) (MappingPathFiber.proj_basepoint p hp) gMap).1 =
          ganeaIterIncl X x₀ m n (by omega) := by
      refine ContinuousMap.ext fun y ↦ ?_
      rw [BasedMap.map_apply]
      dsimp only [p, gMap]
      rw [← ganeaFiberIncl_eq_proj]
      change ganeaFiberIncl X x₀ m (ganeaIterIncl X x₀ (m + 1) n (by omega) y) = _
      rw [← ContinuousMap.comp_apply, ← ganeaIterIncl_succ_self X x₀ m, ganeaIterIncl_trans]
    have hproj_rhs :
        (BasedMap.map (MappingPathFiber.proj p _) (MappingPathFiber.proj_basepoint p hp)
            ⟨(⟨gMap.1.comp a, (ContinuousMap.comp_apply _ _ _).trans
                ((congrArg gMap.1 ha).trans gMap.2)⟩ : BasedMap X _ x₀ _).1.comp r',
              (ContinuousMap.comp_apply _ _ _).trans
                ((congrArg _ hr').trans ((ContinuousMap.comp_apply _ _ _).trans
                  ((congrArg gMap.1 ha).trans gMap.2)))⟩).1 =
          ((ganeaMap X x₀ m).comp r.1).comp (ganeaIterIncl X x₀ (k + 1) n (by omega)) := by
      refine ContinuousMap.ext fun y ↦ ?_
      rw [BasedMap.map_apply]
      dsimp only [p, gMap]
      rw [← ganeaFiberIncl_eq_proj]
      change ganeaFiberIncl X x₀ m (ganeaIterIncl X x₀ (m + 1) n (by omega) (a (r' y))) = _
      rw [← ContinuousMap.comp_apply, ← ganeaIterIncl_succ_self X x₀ m, ganeaIterIncl_trans,
        ← ContinuousMap.comp_apply, ganeaIterIncl_comp_ganeaMap]
      rfl
    have hproj :
        PointedHomotopySet.mapRight (MappingPathFiber.proj p _)
            (MappingPathFiber.proj_basepoint p hp) (PointedHomotopySet.mk gMap) =
          PointedHomotopySet.mapRight (MappingPathFiber.proj p _)
            (MappingPathFiber.proj_basepoint p hp)
            (PointedHomotopySet.mapLeft r' hr'
              (PointedHomotopySet.mapLeft a ha (PointedHomotopySet.mk gMap))) := by
      rw [PointedHomotopySet.mapLeft_mk, PointedHomotopySet.mapLeft_mk,
        PointedHomotopySet.mapRight_mk, PointedHomotopySet.mapRight_mk,
        PointedHomotopySet.mk_eq_mk_iff, hproj_lhs, hproj_rhs]
      exact ih
    have hstep := ReducedMappingCone.comp_proj_eq_of_comp_fiberProj_eq a ha r' hr' p hp hra
      (PointedHomotopySet.mk gMap) hproj
    dsimp only at hstep
    rw [PointedHomotopySet.mapLeft_mk, PointedHomotopySet.mapLeft_mk,
      PointedHomotopySet.mapLeft_mk, PointedHomotopySet.mapLeft_mk,
      PointedHomotopySet.mk_eq_mk_iff] at hstep
    have hstep_lhs :
        gMap.1.comp (MappingPathFiber.proj (ReducedMappingCone.mkBase a ha)
          (ReducedMappingCone.basepoint a ha)) =
          ganeaIterIncl X x₀ (m + 1) (n + 1) (by omega) := by
      dsimp only [gMap, a]
      change (ganeaIterIncl X x₀ (m + 1) n (by omega)).comp
          (MappingPathFiber.proj (ganeaCofiberIncl X x₀ n)
            (ReducedMappingCone.basepoint (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n))) = _
      rw [← ganeaFiberIncl_eq_proj]
      exact (ganeaIterIncl_succ X x₀ (by omega)).symm
    have hstep_rhs :
        ((gMap.1.comp a).comp r').comp
            (MappingPathFiber.proj (ReducedMappingCone.mkBase a ha)
              (ReducedMappingCone.basepoint a ha)) =
          ((ganeaMap X x₀ (m + 1)).comp r.1).comp
            (ganeaIterIncl X x₀ (k + 1) (n + 1) (by omega)) := by
      dsimp only [gMap, a, r']
      change (((ganeaIterIncl X x₀ (m + 1) n (by omega)).comp (ganeaMap X x₀ n)).comp
          (r.1.comp (ganeaIterIncl X x₀ (k + 1) n (by omega)))).comp
          (MappingPathFiber.proj (ganeaCofiberIncl X x₀ n)
            (ReducedMappingCone.basepoint (ganeaMap X x₀ n) (ganeaMap_basepoint X x₀ n))) = _
      rw [← ganeaFiberIncl_eq_proj, ganeaIterIncl_comp_ganeaMap]
      change ((ganeaMap X x₀ (m + 1)).comp
          (r.1.comp (ganeaIterIncl X x₀ (k + 1) n (by omega)))).comp (ganeaFiberIncl X x₀ n) = _
      rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc,
        ← ganeaIterIncl_succ X x₀ (by omega), ← ContinuousMap.comp_assoc]
    exact hstep_lhs ▸ hstep_rhs ▸ hstep

/-- **Ganea Retraction Diamond Theorem**: if `r` is a stage-`k` pointed homotopy retraction of the
`k`-th Ganea map `q_k : X → G_k X`, then for all `m, n : ℕ` with `k + m ≤ n`, the iterated fiber
inclusion satisfies `ι_m^n ≃_* q_m ∘ r ∘ ι_k^n` relative to `{ganeaBasepoint X x₀ n}`. -/
theorem ganeaRetraction_diamond {X : Type*} [TopologicalSpace X] {x₀ : X} {k : ℕ}
    {r : BasedMap (ganeaSpace X x₀ k) X (ganeaBasepoint X x₀ k) x₀}
    (hr : IsGaneaRetraction X x₀ k r) {m n : ℕ} (h : k + m ≤ n) :
    (ganeaIterIncl X x₀ m n (by omega)).HomotopicRel
      (((ganeaMap X x₀ m).comp r.1).comp (ganeaIterIncl X x₀ k n (by omega)))
      {ganeaBasepoint X x₀ n} := by
  cases k with
  | zero =>
    have hX : (ContinuousMap.id X).HomotopicRel (ContinuousMap.const X x₀) {x₀} :=
      (hasGaneaRetraction_zero_iff X x₀).1 ⟨r, hr⟩
    exact homotopicRel_of_id_homotopicRel_const (ganeaSpace_id_homotopicRel_const hX m)
      (ganeaIterIncl_basepoint X x₀ m n (by omega))
      (by rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ganeaIterIncl_basepoint, r.2,
        ganeaMap_basepoint])
  | succ k =>
    exact ganeaRetraction_diamond_succ hr m n h

/-- The Ganea retraction diamond identity phrased in `PointedHomotopySet`:
`[ι_m^n] = (q_m)_* ((ι_k^n)^* [r])` in `[G_n X, G_m X]_*` whenever `k + m ≤ n`. -/
theorem ganeaRetraction_diamond_pointedHomotopySet {X : Type*} [TopologicalSpace X] {x₀ : X}
    {k : ℕ} {r : BasedMap (ganeaSpace X x₀ k) X (ganeaBasepoint X x₀ k) x₀}
    (hr : IsGaneaRetraction X x₀ k r) {m n : ℕ} (h : k + m ≤ n) :
    PointedHomotopySet.mk
        (⟨ganeaIterIncl X x₀ m n (by omega), ganeaIterIncl_basepoint X x₀ m n (by omega)⟩ :
          BasedMap (ganeaSpace X x₀ n) (ganeaSpace X x₀ m)
            (ganeaBasepoint X x₀ n) (ganeaBasepoint X x₀ m)) =
      PointedHomotopySet.mapRight (ganeaMap X x₀ m) (ganeaMap_basepoint X x₀ m)
        (PointedHomotopySet.mapLeft (ganeaIterIncl X x₀ k n (by omega))
          (ganeaIterIncl_basepoint X x₀ k n (by omega)) (PointedHomotopySet.mk r)) := by
  rw [PointedHomotopySet.mapLeft_mk, PointedHomotopySet.mapRight_mk,
    PointedHomotopySet.mk_eq_mk_iff]
  have hrhs :
      (BasedMap.map (ganeaMap X x₀ m) (ganeaMap_basepoint X x₀ m)
          ⟨r.1.comp (ganeaIterIncl X x₀ k n (by omega)),
            (ContinuousMap.comp_apply _ _ _).trans
              ((congrArg r.1 (ganeaIterIncl_basepoint X x₀ k n (by omega))).trans r.2)⟩).1 =
        ((ganeaMap X x₀ m).comp r.1).comp (ganeaIterIncl X x₀ k n (by omega)) :=
    ContinuousMap.ext fun y ↦ by rw [BasedMap.map_apply]; rfl
  rw [hrhs]
  exact ganeaRetraction_diamond hr h

/-- **Comparison of Ganea retractions at stage `n ≥ k + m`**: any stage-`k` Ganea retraction `r_k`
and any stage-`m` Ganea retraction `τ` pull back to pointed-homotopic maps on `ganeaSpace X x₀ n`:
`τ ∘ ι_m^n ≃_* r_k ∘ ι_k^n` relative to `{ganeaBasepoint X x₀ n}`. -/
theorem ganeaRetraction_comp_ganeaIterIncl_homotopicRel {X : Type*} [TopologicalSpace X] {x₀ : X}
    {k m n : ℕ}
    {r_k : BasedMap (ganeaSpace X x₀ k) X (ganeaBasepoint X x₀ k) x₀}
    {τ : BasedMap (ganeaSpace X x₀ m) X (ganeaBasepoint X x₀ m) x₀}
    (hr_k : IsGaneaRetraction X x₀ k r_k) (hτ : IsGaneaRetraction X x₀ m τ) (h : k + m ≤ n) :
    (τ.1.comp (ganeaIterIncl X x₀ m n (by omega))).HomotopicRel
      (r_k.1.comp (ganeaIterIncl X x₀ k n (by omega))) {ganeaBasepoint X x₀ n} := by
  have h1 : (τ.1.comp (ganeaIterIncl X x₀ m n (by omega))).HomotopicRel
      ((τ.1.comp (ganeaMap X x₀ m)).comp (r_k.1.comp (ganeaIterIncl X x₀ k n (by omega))))
      {ganeaBasepoint X x₀ n} :=
    (ganeaRetraction_diamond hr_k h).comp_continuousMap τ.1
  have h2 : ((τ.1.comp (ganeaMap X x₀ m)).comp
        (r_k.1.comp (ganeaIterIncl X x₀ k n (by omega)))).HomotopicRel
      ((ContinuousMap.id X).comp (r_k.1.comp (ganeaIterIncl X x₀ k n (by omega))))
      {ganeaBasepoint X x₀ n} :=
    homotopicRel_precomp_pt (r_k.1.comp (ganeaIterIncl X x₀ k n (by omega)))
      (by rw [ContinuousMap.comp_apply, ganeaIterIncl_basepoint, r_k.2]) hτ
  rw [ContinuousMap.id_comp] at h2
  exact h1.trans h2

/-- Existential diamond corollary from `HasGaneaRetraction X x₀ k`. -/
theorem exists_ganeaIterIncl_homotopicRel_comp_ganeaMap {X : Type*} [TopologicalSpace X] {x₀ : X}
    {k : ℕ} (hk : HasGaneaRetraction X x₀ k) {m n : ℕ} (h : k + m ≤ n) :
    ∃ r : BasedMap (ganeaSpace X x₀ k) X (ganeaBasepoint X x₀ k) x₀,
      IsGaneaRetraction X x₀ k r ∧
        (ganeaIterIncl X x₀ m n (by omega)).HomotopicRel
          (((ganeaMap X x₀ m).comp r.1).comp (ganeaIterIncl X x₀ k n (by omega)))
          {ganeaBasepoint X x₀ n} := by
  obtain ⟨r, hr⟩ := hk
  exact ⟨r, hr, ganeaRetraction_diamond hr h⟩

/-- Existential diamond corollary from `indcocatENat X x₀ ≤ k`. -/
theorem ganeaRetraction_diamond_of_indcocatENat_le {X : Type*} [TopologicalSpace X] {x₀ : X}
    {k : ℕ} (hk : indcocatENat X x₀ ≤ (k : ℕ∞)) {m n : ℕ} (h : k + m ≤ n) :
    ∃ r : BasedMap (ganeaSpace X x₀ k) X (ganeaBasepoint X x₀ k) x₀,
      IsGaneaRetraction X x₀ k r ∧
        (ganeaIterIncl X x₀ m n (by omega)).HomotopicRel
          (((ganeaMap X x₀ m).comp r.1).comp (ganeaIterIncl X x₀ k n (by omega)))
          {ganeaBasepoint X x₀ n} :=
  exists_ganeaIterIncl_homotopicRel_comp_ganeaMap ((indcocatENat_le_coe_iff X x₀ k).1 hk) h

end Diamond

/-! ### 3. Global-from-local arithmetic-square bound via the diamond theorem -/

section ArithmeticSquareBound
universe u

/-- **Global-from-local Ganea retraction patching via the diamond theorem**: given an arithmetic
square presenting `(X, x₀)` as `HomotopyPullback aX bX` over a rational corner `(X0P, x0P)` such
that `eX0 : X → X0` and `ganeaMapFun eX0 _ m : G_m X → G_m X0` are rationalizations, local
detection of pointed self-homotopy equivalences on `X`, a stage-`k` Ganea retraction on `X0`, and a
stage-`m` Ganea retraction on `XP`, the diamond identity on `X0` patches the two retractions into a
global stage-`(k + m)` Ganea retraction on `X`. -/
theorem hasGaneaRetraction_add_of_arithmeticSquare
    {X X0 XP X0P : Type u} [TopologicalSpace X] [TopologicalSpace X0] [TopologicalSpace XP]
    [TopologicalSpace X0P] {x₀ : X} {x0 : X0} {xP : XP} {x0P : X0P} {k m : ℕ}
    {aX : C(X0, X0P)} {bX : C(XP, X0P)}
    (haX : aX x0 = x0P) (hbX : bX xP = x0P)
    (φX : PointedHomotopyEquiv X x₀ (HomotopyPullback aX bX)
      (HomotopyPullback.basepoint haX hbX))
    (hX0P : TopologicalSpace.IsRationalSpace X0P x0P)
    (heX0 : ((HomotopyPullback.fst aX bX).comp φX.toFun).IsRationalization x₀ x0)
    (heGm : (ganeaMapFun ((HomotopyPullback.fst aX bX).comp φX.toFun)
      heX0.map_basepoint m).IsRationalization (ganeaBasepoint X x₀ m) (ganeaBasepoint X0 x0 m))
    (hdetect : ∀ f : C(X, X), f x₀ = x₀ →
      (((HomotopyPullback.fst aX bX).comp φX.toFun).comp f).HomotopicRel
        ((HomotopyPullback.fst aX bX).comp φX.toFun) {x₀} →
      (((HomotopyPullback.snd aX bX).comp φX.toFun).comp f).HomotopicRel
        ((HomotopyPullback.snd aX bX).comp φX.toFun) {x₀} →
      ∃ e : PointedHomotopyEquiv X x₀ X x₀, f.HomotopicRel e.toFun {x₀})
    (hX0 : HasGaneaRetraction X0 x0 k) (hXP : HasGaneaRetraction XP xP m) :
    HasGaneaRetraction X x₀ (k + m) := by
  let n := k + m
  let eX0 : C(X, X0) := (HomotopyPullback.fst aX bX).comp φX.toFun
  let eXP : C(X, XP) := (HomotopyPullback.snd aX bX).comp φX.toFun
  have heX0_bp : eX0 x₀ = x0 := heX0.map_basepoint
  have heXP_bp : eXP x₀ = xP := by
    rw [ContinuousMap.comp_apply, φX.map_basepoint_toFun, HomotopyPullback.snd_basepoint]
  have hcomm_X : (aX.comp eX0).HomotopicRel (bX.comp eXP) {x₀} :=
    homotopicRel_precomp_pt φX.toFun φX.map_basepoint_toFun
      (homotopyPullback_comm_homotopicRel haX hbX)
  obtain ⟨r_k, hr_k⟩ := hX0
  obtain ⟨τ, hτ⟩ := hXP
  let eG0 : C(ganeaSpace X x₀ n, ganeaSpace X0 x0 n) := ganeaMapFun eX0 heX0_bp n
  let eGP : C(ganeaSpace X x₀ n, ganeaSpace XP xP n) := ganeaMapFun eXP heXP_bp n
  let r0 : C(ganeaSpace X0 x0 n, X0) := r_k.1.comp (ganeaIterIncl X0 x0 k n (Nat.le_add_right k m))
  let rP : C(ganeaSpace XP xP n, XP) := τ.1.comp (ganeaIterIncl XP xP m n (Nat.le_add_left m k))
  have hr0_bp : r0 (ganeaBasepoint X0 x0 n) = x0 := by
    rw [ContinuousMap.comp_apply, ganeaIterIncl_basepoint, r_k.2]
  have hrP_bp : rP (ganeaBasepoint XP xP n) = xP := by
    rw [ContinuousMap.comp_apply, ganeaIterIncl_basepoint, τ.2]
  let f : C(ganeaSpace X x₀ m, X0P) := bX.comp (τ.1.comp (ganeaMapFun eXP heXP_bp m))
  have hf_bp : f (ganeaBasepoint X x₀ m) = x0P := by
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ganeaMapFun_basepoint, τ.2, hbX]
  obtain ⟨u, hu_bp, hu_comm⟩ := heGm.exists_factor hX0P f hf_bp
  have hu_q : (u.comp (ganeaMap X0 x0 m)).HomotopicRel aX {x0} := by
    refine heX0.factor_unique hX0P (by rw [ContinuousMap.comp_apply, ganeaMap_basepoint, hu_bp])
      haX ?_
    have h1 : ((u.comp (ganeaMap X0 x0 m)).comp eX0).HomotopicRel
        (f.comp (ganeaMap X x₀ m)) {x₀} := by
      have hEq : (u.comp (ganeaMap X0 x0 m)).comp eX0 =
          (u.comp (ganeaMapFun eX0 heX0_bp m)).comp (ganeaMap X x₀ m) := by
        rw [ContinuousMap.comp_assoc, ← ganeaMapFun_comp_ganeaMap, ContinuousMap.comp_assoc]
      rw [hEq]
      exact homotopicRel_precomp_pt (ganeaMap X x₀ m) (ganeaMap_basepoint X x₀ m) hu_comm
    have h2 : (f.comp (ganeaMap X x₀ m)).HomotopicRel (bX.comp eXP) {x₀} := by
      have hEq : f.comp (ganeaMap X x₀ m) =
          bX.comp ((τ.1.comp (ganeaMap XP xP m)).comp eXP) := by
        dsimp only [f]
        rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, ganeaMapFun_comp_ganeaMap,
          ← ContinuousMap.comp_assoc τ.1]
      rw [hEq]
      simpa only [ContinuousMap.id_comp] using
        (homotopicRel_precomp_pt eXP heXP_bp hτ).comp_continuousMap bX
    exact h1.trans (h2.trans hcomm_X.symm)
  have hdiam : (ganeaIterIncl X0 x0 m n (Nat.le_add_left m k)).HomotopicRel
      ((ganeaMap X0 x0 m).comp r0) {ganeaBasepoint X0 x0 n} := by
    simpa only [r0, ContinuousMap.comp_assoc] using ganeaRetraction_diamond hr_k (le_refl n)
  have hpatch : (aX.comp (r0.comp eG0)).HomotopicRel (bX.comp (rP.comp eGP))
      {ganeaBasepoint X x₀ n} := by
    have hA : (aX.comp (r0.comp eG0)).HomotopicRel
        ((u.comp (ganeaMap X0 x0 m)).comp (r0.comp eG0)) {ganeaBasepoint X x₀ n} :=
      homotopicRel_precomp_pt (r0.comp eG0)
        (by rw [ContinuousMap.comp_apply, ganeaMapFun_basepoint, hr0_bp]) hu_q.symm
    have hB : ((u.comp (ganeaMap X0 x0 m)).comp (r0.comp eG0)).HomotopicRel
        (u.comp ((ganeaIterIncl X0 x0 m n (Nat.le_add_left m k)).comp eG0))
        {ganeaBasepoint X x₀ n} :=
      (homotopicRel_precomp_pt eG0 (ganeaMapFun_basepoint eX0 heX0_bp n)
        hdiam.symm).comp_continuousMap u
    have hC : u.comp ((ganeaIterIncl X0 x0 m n (Nat.le_add_left m k)).comp eG0) =
        (u.comp (ganeaMapFun eX0 heX0_bp m)).comp
          (ganeaIterIncl X x₀ m n (Nat.le_add_left m k)) := by
      dsimp only [eG0]
      rw [ganeaIterIncl_comp_ganeaMapFun, ContinuousMap.comp_assoc]
    have hD : ((u.comp (ganeaMapFun eX0 heX0_bp m)).comp
          (ganeaIterIncl X x₀ m n (Nat.le_add_left m k))).HomotopicRel
        (f.comp (ganeaIterIncl X x₀ m n (Nat.le_add_left m k))) {ganeaBasepoint X x₀ n} :=
      homotopicRel_precomp_pt (ganeaIterIncl X x₀ m n (Nat.le_add_left m k))
        (ganeaIterIncl_basepoint X x₀ m n _) hu_comm
    have hE : f.comp (ganeaIterIncl X x₀ m n (Nat.le_add_left m k)) =
        bX.comp (rP.comp eGP) := by
      dsimp only [f, rP, eGP]
      rw [ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, ← ganeaIterIncl_comp_ganeaMapFun,
        ← ContinuousMap.comp_assoc τ.1]
    rw [hC] at hB
    rw [hE] at hD
    exact hA.trans (hB.trans hD)
  refine hasGaneaRetraction_of_arithmeticSquare haX hbX φX
    (ganeaMapFun_basepoint eX0 heX0_bp n) (ganeaMapFun_basepoint eXP heXP_bp n)
    (by rw [ganeaMapFun_comp_ganeaMap]; exact .refl _)
    (by rw [ganeaMapFun_comp_ganeaMap]; exact .refl _)
    hr0_bp hrP_bp
    (by
      rw [show r0.comp (ganeaMap X0 x0 n) = r_k.1.comp (ganeaMap X0 x0 k) from by
        dsimp only [r0]; rw [ContinuousMap.comp_assoc, ganeaIterIncl_comp_ganeaMap]]
      exact hr_k)
    (by
      rw [show rP.comp (ganeaMap XP xP n) = τ.1.comp (ganeaMap XP xP m) from by
        dsimp only [rP]; rw [ContinuousMap.comp_assoc, ganeaIterIncl_comp_ganeaMap]]
      exact hτ)
    hpatch hdetect

/-- **Global-from-local `indcocatENat` arithmetic-square bound**: under the hypotheses of
`TauCeti.hasGaneaRetraction_add_of_arithmeticSquare`, `indcocatENat X0 x0 ≤ k` and
`indcocatENat XP xP ≤ m` imply `indcocatENat X x₀ ≤ k + m`. -/
theorem indcocatENat_le_add_of_arithmeticSquare
    {X X0 XP X0P : Type u} [TopologicalSpace X] [TopologicalSpace X0] [TopologicalSpace XP]
    [TopologicalSpace X0P] {x₀ : X} {x0 : X0} {xP : XP} {x0P : X0P} {k m : ℕ}
    {aX : C(X0, X0P)} {bX : C(XP, X0P)}
    (haX : aX x0 = x0P) (hbX : bX xP = x0P)
    (φX : PointedHomotopyEquiv X x₀ (HomotopyPullback aX bX)
      (HomotopyPullback.basepoint haX hbX))
    (hX0P : TopologicalSpace.IsRationalSpace X0P x0P)
    (heX0 : ((HomotopyPullback.fst aX bX).comp φX.toFun).IsRationalization x₀ x0)
    (heGm : (ganeaMapFun ((HomotopyPullback.fst aX bX).comp φX.toFun)
      heX0.map_basepoint m).IsRationalization (ganeaBasepoint X x₀ m) (ganeaBasepoint X0 x0 m))
    (hdetect : ∀ f : C(X, X), f x₀ = x₀ →
      (((HomotopyPullback.fst aX bX).comp φX.toFun).comp f).HomotopicRel
        ((HomotopyPullback.fst aX bX).comp φX.toFun) {x₀} →
      (((HomotopyPullback.snd aX bX).comp φX.toFun).comp f).HomotopicRel
        ((HomotopyPullback.snd aX bX).comp φX.toFun) {x₀} →
      ∃ e : PointedHomotopyEquiv X x₀ X x₀, f.HomotopicRel e.toFun {x₀})
    (hX0 : indcocatENat X0 x0 ≤ (k : ℕ∞)) (hXP : indcocatENat XP xP ≤ (m : ℕ∞)) :
    indcocatENat X x₀ ≤ (k : ℕ∞) + (m : ℕ∞) := by
  rw [← Nat.cast_add, indcocatENat_le_coe_iff]
  exact hasGaneaRetraction_add_of_arithmeticSquare haX hbX φX hX0P heX0 heGm hdetect
    ((indcocatENat_le_coe_iff X0 x0 k).1 hX0) ((indcocatENat_le_coe_iff XP xP m).1 hXP)

/-- **Prime-indexed arithmetic-square bound**: specialization of
`TauCeti.indcocatENat_le_add_of_arithmeticSquare` to the local expansion `XP = ∀ p, Xp p` over
`Nat.Primes`, combining `indcocatENat X0 x0 ≤ k` and `∀ p, indcocatENat (Xp p) (xp p) ≤ m` into
`indcocatENat X x₀ ≤ k + m`. -/
theorem indcocatENat_le_add_of_primeArithmeticSquare
    {X X0 X0P : Type u} [TopologicalSpace X] [TopologicalSpace X0] [TopologicalSpace X0P]
    {Xp : Nat.Primes → Type u} [∀ p, TopologicalSpace (Xp p)]
    {x₀ : X} {x0 : X0} {xp : ∀ p, Xp p} {x0P : X0P} {k m : ℕ}
    {aX : C(X0, X0P)} {bX : C(∀ p, Xp p, X0P)}
    (haX : aX x0 = x0P) (hbX : bX xp = x0P)
    (φX : PointedHomotopyEquiv X x₀ (HomotopyPullback aX bX)
      (HomotopyPullback.basepoint haX hbX))
    (hX0P : TopologicalSpace.IsRationalSpace X0P x0P)
    (heX0 : ((HomotopyPullback.fst aX bX).comp φX.toFun).IsRationalization x₀ x0)
    (heGm : (ganeaMapFun ((HomotopyPullback.fst aX bX).comp φX.toFun)
      heX0.map_basepoint m).IsRationalization (ganeaBasepoint X x₀ m) (ganeaBasepoint X0 x0 m))
    (hdetect : ∀ f : C(X, X), f x₀ = x₀ →
      (((HomotopyPullback.fst aX bX).comp φX.toFun).comp f).HomotopicRel
        ((HomotopyPullback.fst aX bX).comp φX.toFun) {x₀} →
      (((HomotopyPullback.snd aX bX).comp φX.toFun).comp f).HomotopicRel
        ((HomotopyPullback.snd aX bX).comp φX.toFun) {x₀} →
      ∃ e : PointedHomotopyEquiv X x₀ X x₀, f.HomotopicRel e.toFun {x₀})
    (hX0 : indcocatENat X0 x0 ≤ (k : ℕ∞))
    (hXp : ∀ p : Nat.Primes, indcocatENat (Xp p) (xp p) ≤ (m : ℕ∞)) :
    indcocatENat X x₀ ≤ (k : ℕ∞) + (m : ℕ∞) :=
  indcocatENat_le_add_of_arithmeticSquare haX hbX φX hX0P heX0 heGm hdetect hX0
    (by rw [indcocatENat_pi]; exact iSup_le hXp)

end ArithmeticSquareBound

/-! ### 4. `[Nontrivial]` witnesses on `ℝ` and `Bool` -/

section Witnesses

/-- `[Nontrivial]` `k = 0` diamond witness on `(ℝ, 0)` for all `m ≤ n`. -/
theorem ganeaRetraction_diamond_real {m n : ℕ} (h : m ≤ n) :
    ∃ r : BasedMap (ganeaSpace ℝ (0 : ℝ) 0) ℝ (ganeaBasepoint ℝ (0 : ℝ) 0) 0,
      IsGaneaRetraction ℝ (0 : ℝ) 0 r ∧
        (ganeaIterIncl ℝ (0 : ℝ) m n h).HomotopicRel
          (((ganeaMap ℝ (0 : ℝ) m).comp r.1).comp (ganeaIterIncl ℝ (0 : ℝ) 0 n (Nat.zero_le n)))
          {ganeaBasepoint ℝ (0 : ℝ) n} :=
  ganeaRetraction_diamond_of_indcocatENat_le (k := 0) (by rw [indcocatENat_real]; rfl) (by omega)

/-- `[Nontrivial]` `k = 1, m = 1, n = 2` diamond witness on discrete `(Bool, false)`. -/
theorem ganeaRetraction_diamond_bool :
    ∃ r : BasedMap (ganeaSpace Bool false 1) Bool (ganeaBasepoint Bool false 1) false,
      IsGaneaRetraction Bool false 1 r ∧
        (ganeaIterIncl Bool false 1 2 (by omega)).HomotopicRel
          (((ganeaMap Bool false 1).comp r.1).comp (ganeaIterIncl Bool false 1 2 (by omega)))
          {ganeaBasepoint Bool false 2} :=
  exists_ganeaIterIncl_homotopicRel_comp_ganeaMap hasGaneaRetraction_bool_one
    (m := 1) (n := 2) (by omega)

end Witnesses

end TauCeti

end

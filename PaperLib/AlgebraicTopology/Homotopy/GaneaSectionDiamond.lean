module

public import PaperLib.AlgebraicTopology.Homotopy.Basic
public import PaperLib.AlgebraicTopology.Homotopy.GaneaFibration

import PaperLib.AlgebraicTopology.Homotopy.CofiberSequence.Exactness

/-!
# Mapping-Cone Coaction, Cofiber Orbit Exactness, and Ganea's Section Diamond

For a based continuous map `f : C(A, X)` (`hf : f a₀ = x₀`), this module constructs the pointed
left action of the suspension group `[Σ(A, a₀), (Z, z₀)]_*` on `[C_* f, (Z, z₀)]_*` induced by
pinching the lower half of the reduced mapping cone cylinder onto `Σ(A, a₀)`:

* **Mapping-cone coaction**: `PointedHomotopySet.coneCoactionAct f hf` defines a natural left group
  action (`coneCoactionAct_one`, `coneCoactionAct_mul`, `coneCoactionAct_natural`,
  `coneCoactionAct_const`) whose orbits lie inside the fibers of
  `(mkBase f hf)^* : [C_* f, Z]_* → [X, Z]_*` (`mapLeft_mkBase_coneCoactionAct`).
* **Barratt--Puppe cofiber orbit exactness**: `mapLeft_mkBase_eq_iff_exists_coneCoactionAct` proves
  that two classes `g₁, g₂ ∈ [C_* f, Z]_*` have equal restrictions along `mkBase f hf : X → C_* f`
  if and only if `g₂ = coneCoactionAct f hf α g₁` for some `α ∈ [Σ(A, a₀), Z]_*`.
* **Dual fibration--cofibration section comparison**:
  `cofiberFiber_section_comp_eq_of_mkBase_comp_eq` combines cofiber orbit exactness with Puppe
  fiber exactness: given a cofibration `A →^a Y →^{i_a} C_* a` and a fibration
  `F = Fib_*(p) →^i E →^p B` with pointed homotopy section `s : B → E` and cofiber
  `e = mkBase i : E → C_* i`, any `g ∈ [C_* a, E]_*` satisfying `i_a^*(g) = i_a^*(s_* p_* g)`
  satisfies `e_*(g) = e_*(s_* p_* g)`.
* **Ganea's Section Diamond Theorem**: `ganeaSection_diamond` proves that if `s : X → E_k X` is a
  pointed homotopy section of the `k`-th Ganea fibration `p_k : E_k X → X`, then for all
  `m, n : ℕ` with `k + m ≤ n`, the iterated cofiber inclusion `j_m^n : E_m X → E_n X` satisfies
  `j_m^n ≃_* j_k^n ∘ s ∘ p_m` relative to `{ganeaFibBasepoint X x₀ m}`, and
  `ganeaSection_comp_iterIncl_homotopicRel` compares arbitrary stage-`k` and stage-`m` sections at
  any stage `n ≥ k + m`.

## Main declarations

* `TauCeti.ReducedMappingCone.coneCoactionActMap`,
  `TauCeti.PointedHomotopySet.coneCoactionAct`,
  `TauCeti.PointedHomotopySet.coneCoactionAct_one`,
  `TauCeti.PointedHomotopySet.coneCoactionAct_mul`,
  `TauCeti.PointedHomotopySet.coneCoactionAct_natural`,
  `TauCeti.PointedHomotopySet.coneCoactionAct_const`,
  `TauCeti.PointedHomotopySet.mapLeft_mkBase_coneCoactionAct`,
  `TauCeti.PointedHomotopySet.mapLeft_mkBase_eq_iff_exists_coneCoactionAct`:
  reduced mapping-cone coaction, group action laws, naturality, and cofiber orbit exactness.
* `TauCeti.PointedHomotopySet.mapRight_mkBase_comp_eq_const`,
  `TauCeti.PointedHomotopySet.cofiberFiber_section_comp_eq_of_mkBase_comp_eq`,
  `TauCeti.cofiberFiber_section_homotopicRel_of_mkBase_comp`:
  dual fibration--cofibration section comparison lemma.
* `TauCeti.ganeaFibTotal_zero_id_homotopicRel_const`,
  `TauCeti.ganeaFibTotal_id_homotopicRel_const_of_id_homotopicRel_const`,
  `TauCeti.ganeaSection_diamond`,
  `TauCeti.ganeaSection_comp_iterIncl_homotopicRel`,
  `TauCeti.exists_ganeaFibIterIncl_homotopicRel_comp_proj`,
  `TauCeti.exists_ganeaFibIterIncl_homotopicRel_comp_proj_of_lsCatENat_le`:
  pointed contractibility of stage `0` and contractible towers, Ganea's Section Diamond Theorem,
  and factorization corollaries.
* `TauCeti.exists_coneCoactionAct_const_ne_const_circle`,
  `TauCeti.ganeaSection_diamond_real`,
  `TauCeti.ganeaSection_diamond_circle`,
  `TauCeti.not_id_homotopicRel_const_ganeaFibTotal_circle_one`:
  `[Nontrivial]` non-vacuity and sharpness witnesses on `ℝ` and `Circle`.
-/

public section

noncomputable section

open Function Set Topology Topology.Homotopy unitInterval

namespace TauCeti

/-! ### 1. Mapping-cone coaction and Barratt--Puppe cofiber orbit exactness -/

section ConeCoaction

variable {A X Z W : Type*} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Z]
  [TopologicalSpace W] {a₀ : A} {x₀ : X} {z₀ : Z} {w₀ : W}

private theorem cone_homotopicRel_of_liftProd {f : C(A, X)} {hf : f a₀ = x₀}
    {u v : BasedMap (ReducedMappingCone f hf) Z (ReducedMappingCone.basepoint f hf) z₀}
    (Hcyl : C(I × (I × A), Z)) (Gbase : C(I × X, Z))
    (h0 : ∀ s a, Hcyl (s, (0, a)) = Gbase (s, x₀))
    (h1 : ∀ s a, Hcyl (s, (1, a)) = Gbase (s, f a))
    (hx : ∀ s t, Hcyl (s, (t, a₀)) = Gbase (s, x₀))
    (hCyl0 : ∀ t a, Hcyl (0, (t, a)) = u.1 (ReducedMappingCone.mkCyl f hf (t, a)))
    (hBase0 : ∀ x, Gbase (0, x) = u.1 (ReducedMappingCone.mkBase f hf x))
    (hCyl1 : ∀ t a, Hcyl (1, (t, a)) = v.1 (ReducedMappingCone.mkCyl f hf (t, a)))
    (hBase1 : ∀ x, Gbase (1, x) = v.1 (ReducedMappingCone.mkBase f hf x))
    (hbp : ∀ s, Gbase (s, x₀) = z₀) :
    u.1.HomotopicRel v.1 {ReducedMappingCone.basepoint f hf} := by
  let K := ReducedMappingCone.liftProd (hf := hf) Hcyl Gbase h0 h1 hx
  exact ⟨{
    toContinuousMap := K
    map_zero_left c := by
      induction c with
      | cyl p =>
        change K (0, ReducedMappingCone.mkCyl f hf p) = _
        rw [ReducedMappingCone.liftProd_mkCyl]; exact hCyl0 p.1 p.2
      | base x =>
        change K (0, ReducedMappingCone.mkBase f hf x) = _
        rw [ReducedMappingCone.liftProd_mkBase]; exact hBase0 x
    map_one_left c := by
      induction c with
      | cyl p =>
        change K (1, ReducedMappingCone.mkCyl f hf p) = _
        rw [ReducedMappingCone.liftProd_mkCyl]; exact hCyl1 p.1 p.2
      | base x =>
        change K (1, ReducedMappingCone.mkBase f hf x) = _
        rw [ReducedMappingCone.liftProd_mkBase]; exact hBase1 x
    prop' s c hc := by
      rw [mem_singleton_iff.mp hc]
      change K (s, ReducedMappingCone.basepoint f hf) = u.1 (ReducedMappingCone.basepoint f hf)
      rw [ReducedMappingCone.liftProd_basepoint, hbp, u.2] }⟩

private theorem cone_reparam_homotopicRel {f : C(A, X)} {hf : f a₀ = x₀}
    (u v : BasedMap (ReducedMappingCone f hf) Z (ReducedMappingCone.basepoint f hf) z₀)
    (φ : C(I, I)) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hBase : ∀ x, u.1 (ReducedMappingCone.mkBase f hf x) = v.1 (ReducedMappingCone.mkBase f hf x))
    (hCyl : ∀ t a, u.1 (ReducedMappingCone.mkCyl f hf (φ t, a)) =
      v.1 (ReducedMappingCone.mkCyl f hf (t, a))) :
    u.1.HomotopicRel v.1 {ReducedMappingCone.basepoint f hf} :=
  cone_homotopicRel_of_liftProd
    ⟨fun p ↦ u.1 (ReducedMappingCone.mkCyl f hf (Set.Icc.convexComb p.2.1 (φ p.2.1) p.1, p.2.2)),
      u.1.continuous.comp ((ReducedMappingCone.mkCyl f hf).continuous.comp
        ((by fun_prop : Continuous fun p : I × (I × A) ↦
          Set.Icc.convexComb p.2.1 (φ p.2.1) p.1).prodMk
          (continuous_snd.comp continuous_snd)))⟩
    ⟨fun p ↦ u.1 (ReducedMappingCone.mkBase f hf p.2),
      u.1.continuous.comp ((ReducedMappingCone.mkBase f hf).continuous.comp continuous_snd)⟩
    (fun s a ↦ by
      change u.1 (ReducedMappingCone.mkCyl f hf (Set.Icc.convexComb 0 (φ 0) s, a)) =
        u.1 (ReducedMappingCone.mkBase f hf x₀)
      rw [hφ0, Set.Icc.convexComb_eq, ReducedMappingCone.mkCyl_zero,
        ReducedMappingCone.mkBase_basepoint])
    (fun s a ↦ by
      change u.1 (ReducedMappingCone.mkCyl f hf (Set.Icc.convexComb 1 (φ 1) s, a)) =
        u.1 (ReducedMappingCone.mkBase f hf (f a))
      rw [hφ1, Set.Icc.convexComb_eq, ReducedMappingCone.mkCyl_one])
    (fun s t ↦ by
      change u.1 (ReducedMappingCone.mkCyl f hf (_, a₀)) = u.1 (ReducedMappingCone.mkBase f hf x₀)
      rw [ReducedMappingCone.mkCyl_basepoint, ReducedMappingCone.mkBase_basepoint])
    (fun t a ↦ by
      change u.1 (ReducedMappingCone.mkCyl f hf (Set.Icc.convexComb t (φ t) 0, a)) = _
      rw [Set.Icc.convexComb_zero])
    (fun _ ↦ rfl)
    (fun t a ↦ by
      change u.1 (ReducedMappingCone.mkCyl f hf (Set.Icc.convexComb t (φ t) 1, a)) = _
      rw [Set.Icc.convexComb_one, hCyl])
    hBase
    (fun _ ↦ by
      change u.1 (ReducedMappingCone.mkBase f hf x₀) = z₀
      rw [ReducedMappingCone.mkBase_basepoint, u.2])

namespace ReducedMappingCone

private def coneCoactionCyl {f : C(A, X)} {hf : f a₀ = x₀}
    (α : BasedMap (ReducedSuspension A a₀) Z (ReducedSuspension.basepoint a₀) z₀)
    (g : BasedMap (ReducedMappingCone f hf) Z (ReducedMappingCone.basepoint f hf) z₀) :
    C(I × A, Z) := by
  classical
  exact
    ⟨fun p ↦
      if (p.1 : ℝ) ≤ 1 / 2 then α.1 (ReducedSuspension.mk a₀ (firstHalf p.1, p.2))
      else g.1 (mkCyl f hf (secondHalf p.1, p.2)),
      Continuous.if_le
        (α.1.continuous.comp ((ReducedSuspension.mk a₀).continuous.comp
          ((continuous_firstHalf.comp continuous_fst).prodMk continuous_snd)))
        (g.1.continuous.comp ((mkCyl f hf).continuous.comp
          ((continuous_secondHalf.comp continuous_fst).prodMk continuous_snd)))
        (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp ↦ by
          rw [firstHalf_of_ge_half hp.symm.le, secondHalf_of_le_half hp.le,
            ReducedSuspension.mk_one, mkCyl_zero, α.2, g.2]⟩

/-- Map-level coaction `(α, g) ↦ α ⊢ g` on `ReducedMappingCone f hf`, evaluating `α` on the lower
half `t ≤ 1/2` of the cone cylinder via `unitInterval.firstHalf` and `g` on the upper half
`t ≥ 1/2` via `unitInterval.secondHalf` and on the base `X`. -/
def coneCoactionActMap {f : C(A, X)} {hf : f a₀ = x₀}
    (α : BasedMap (ReducedSuspension A a₀) Z (ReducedSuspension.basepoint a₀) z₀)
    (g : BasedMap (ReducedMappingCone f hf) Z (ReducedMappingCone.basepoint f hf) z₀) :
    BasedMap (ReducedMappingCone f hf) Z (ReducedMappingCone.basepoint f hf) z₀ :=
  ⟨lift (hf := hf) (coneCoactionCyl α g) (g.1.comp (mkBase f hf))
    (fun a ↦ by
      change (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = g.1 (mkBase f hf x₀)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2) h,
        firstHalf_zero, ReducedSuspension.mk_zero, mkBase_basepoint, α.2, g.2])
    (fun a ↦ by
      change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = g.1 (mkBase f hf (f a))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num : ¬ ((1 : I) : ℝ) ≤ 1 / 2),
        secondHalf_one, mkCyl_one])
    (fun t ↦ by
      change (if (t : ℝ) ≤ 1 / 2 then _ else _) = g.1 (mkBase f hf x₀)
      split_ifs <;> simp [α.2, g.2]),
    by rw [lift_basepoint, ContinuousMap.comp_apply, mkBase_basepoint, g.2]⟩

/-- Base evaluation of `coneCoactionActMap α g` agrees strictly with `g`. -/
@[simp, grind =] theorem coneCoactionActMap_mkBase {f : C(A, X)} {hf : f a₀ = x₀}
    (α : BasedMap (ReducedSuspension A a₀) Z (ReducedSuspension.basepoint a₀) z₀)
    (g : BasedMap (ReducedMappingCone f hf) Z (ReducedMappingCone.basepoint f hf) z₀) (x : X) :
    (coneCoactionActMap α g).1 (mkBase f hf x) = g.1 (mkBase f hf x) := by
  rw [coneCoactionActMap, lift_mkBase, ContinuousMap.comp_apply]

/-- Lower-half (`t ≤ 1/2`) cylinder evaluation of `coneCoactionActMap α g`. -/
theorem coneCoactionActMap_mkCyl_of_le {f : C(A, X)} {hf : f a₀ = x₀}
    (α : BasedMap (ReducedSuspension A a₀) Z (ReducedSuspension.basepoint a₀) z₀)
    (g : BasedMap (ReducedMappingCone f hf) Z (ReducedMappingCone.basepoint f hf) z₀)
    {t : I} (ht : (t : ℝ) ≤ 1 / 2) (a : A) :
    (coneCoactionActMap α g).1 (mkCyl f hf (t, a)) =
      α.1 (ReducedSuspension.mk a₀ (firstHalf t, a)) := by
  rw [coneCoactionActMap, lift_mkCyl]
  change (if (t : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Upper-half (`¬ t ≤ 1/2`) cylinder evaluation of `coneCoactionActMap α g`. -/
theorem coneCoactionActMap_mkCyl_of_not_le {f : C(A, X)} {hf : f a₀ = x₀}
    (α : BasedMap (ReducedSuspension A a₀) Z (ReducedSuspension.basepoint a₀) z₀)
    (g : BasedMap (ReducedMappingCone f hf) Z (ReducedMappingCone.basepoint f hf) z₀)
    {t : I} (ht : ¬ (t : ℝ) ≤ 1 / 2) (a : A) :
    (coneCoactionActMap α g).1 (mkCyl f hf (t, a)) =
      g.1 (mkCyl f hf (secondHalf t, a)) := by
  rw [coneCoactionActMap, lift_mkCyl]
  change (if (t : ℝ) ≤ 1 / 2 then _ else _) = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]

/-- Upper-half (`1/2 ≤ t`) cylinder evaluation of `coneCoactionActMap α g`. -/
theorem coneCoactionActMap_mkCyl_of_ge {f : C(A, X)} {hf : f a₀ = x₀}
    (α : BasedMap (ReducedSuspension A a₀) Z (ReducedSuspension.basepoint a₀) z₀)
    (g : BasedMap (ReducedMappingCone f hf) Z (ReducedMappingCone.basepoint f hf) z₀)
    {t : I} (ht : 1 / 2 ≤ (t : ℝ)) (a : A) :
    (coneCoactionActMap α g).1 (mkCyl f hf (t, a)) =
      g.1 (mkCyl f hf (secondHalf t, a)) := by
  by_cases hle : (t : ℝ) ≤ 1 / 2
  · rw [coneCoactionActMap_mkCyl_of_le α g hle a, firstHalf_of_ge_half ht,
      secondHalf_of_le_half hle, ReducedSuspension.mk_one, mkCyl_zero, α.2, g.2]
  · exact coneCoactionActMap_mkCyl_of_not_le α g hle a

/-- Piecewise formula for `coneCoactionActMap α g` on cone cylinder points `mkCyl f hf (t, a)`. -/
theorem coneCoactionActMap_mkCyl {f : C(A, X)} {hf : f a₀ = x₀}
    (α : BasedMap (ReducedSuspension A a₀) Z (ReducedSuspension.basepoint a₀) z₀)
    (g : BasedMap (ReducedMappingCone f hf) Z (ReducedMappingCone.basepoint f hf) z₀)
    (t : I) (a : A) :
    (coneCoactionActMap α g).1 (mkCyl f hf (t, a)) =
      if (t : ℝ) ≤ 1 / 2 then α.1 (ReducedSuspension.mk a₀ (firstHalf t, a))
      else g.1 (mkCyl f hf (secondHalf t, a)) := by
  split_ifs with ht
  · exact coneCoactionActMap_mkCyl_of_le α g ht a
  · exact coneCoactionActMap_mkCyl_of_not_le α g ht a

end ReducedMappingCone

namespace PointedHomotopySet

private theorem coneCoactionActMap_homotopicRel {f : C(A, X)} {hf : f a₀ = x₀}
    {α₁ α₂ : BasedMap (ReducedSuspension A a₀) Z (ReducedSuspension.basepoint a₀) z₀}
    {g₁ g₂ : BasedMap (ReducedMappingCone f hf) Z (ReducedMappingCone.basepoint f hf) z₀}
    (hα : α₁.1.HomotopicRel α₂.1 {ReducedSuspension.basepoint a₀})
    (hg : g₁.1.HomotopicRel g₂.1 {ReducedMappingCone.basepoint f hf}) :
    (ReducedMappingCone.coneCoactionActMap α₁ g₁).1.HomotopicRel
      (ReducedMappingCone.coneCoactionActMap α₂ g₂).1 {ReducedMappingCone.basepoint f hf} := by
  classical
  obtain ⟨Hα⟩ := hα; obtain ⟨Hg⟩ := hg
  have hαbp (s : I) : Hα (s, ReducedSuspension.basepoint a₀) = z₀ :=
    (Hα.eq_fst s (mem_singleton _)).trans α₁.2
  have hgbp (s : I) : Hg (s, ReducedMappingCone.basepoint f hf) = z₀ :=
    (Hg.eq_fst s (mem_singleton _)).trans g₁.2
  refine cone_homotopicRel_of_liftProd
    ⟨fun p ↦ if (p.2.1 : ℝ) ≤ 1 / 2 then Hα (p.1, ReducedSuspension.mk a₀ (firstHalf p.2.1, p.2.2))
      else Hg (p.1, ReducedMappingCone.mkCyl f hf (secondHalf p.2.1, p.2.2)),
      Continuous.if_le
        (Hα.continuous.comp (continuous_fst.prodMk ((ReducedSuspension.mk a₀).continuous.comp
          ((continuous_firstHalf.comp (continuous_fst.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_snd)))))
        (Hg.continuous.comp (continuous_fst.prodMk ((ReducedMappingCone.mkCyl f hf).continuous.comp
          ((continuous_secondHalf.comp (continuous_fst.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_snd)))))
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)) continuous_const
        fun p hp ↦ by
          rw [firstHalf_of_ge_half hp.symm.le, secondHalf_of_le_half hp.le,
            ReducedSuspension.mk_one, ReducedMappingCone.mkCyl_zero, hαbp, hgbp]⟩
    ⟨fun p ↦ Hg (p.1, ReducedMappingCone.mkBase f hf p.2),
      Hg.continuous.comp (continuous_fst.prodMk
        ((ReducedMappingCone.mkBase f hf).continuous.comp continuous_snd))⟩
    (fun s a ↦ by
      change (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = Hg (s, ReducedMappingCone.mkBase f hf x₀)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2) h,
        firstHalf_zero, ReducedSuspension.mk_zero, ReducedMappingCone.mkBase_basepoint, hαbp, hgbp])
    (fun s a ↦ by
      change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = Hg (s, ReducedMappingCone.mkBase f hf (f a))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num : ¬ ((1 : I) : ℝ) ≤ 1 / 2),
        secondHalf_one, ReducedMappingCone.mkCyl_one])
    (fun s t ↦ by
      change (if (t : ℝ) ≤ 1 / 2 then _ else _) = Hg (s, ReducedMappingCone.mkBase f hf x₀)
      rw [ReducedMappingCone.mkBase_basepoint, hgbp]; split_ifs <;> simp [hαbp, hgbp])
    (fun t a ↦ by
      rw [ReducedMappingCone.coneCoactionActMap_mkCyl]
      change (if (t : ℝ) ≤ 1 / 2 then _ else _) = _
      split_ifs <;> [exact Hα.apply_zero _; exact Hg.apply_zero _])
    (fun x ↦ (Hg.apply_zero _).trans (ReducedMappingCone.coneCoactionActMap_mkBase α₁ g₁ x).symm)
    (fun t a ↦ by
      rw [ReducedMappingCone.coneCoactionActMap_mkCyl]
      change (if (t : ℝ) ≤ 1 / 2 then _ else _) = _
      split_ifs <;> [exact Hα.apply_one _; exact Hg.apply_one _])
    (fun x ↦ (Hg.apply_one _).trans (ReducedMappingCone.coneCoactionActMap_mkBase α₂ g₂ x).symm)
    (fun s ↦ by
      change Hg (s, ReducedMappingCone.mkBase f hf x₀) = z₀
      rw [ReducedMappingCone.mkBase_basepoint, hgbp])

/-- Pointed left coaction `[Σ(A, a₀), (Z, z₀)]_* × [C_* f, (Z, z₀)]_* → [C_* f, (Z, z₀)]_*`
induced by pinching the lower half of the reduced mapping cone cylinder onto `Σ(A, a₀)`. -/
def coneCoactionAct (f : C(A, X)) (hf : f a₀ = x₀) :
    PointedHomotopySet (ReducedSuspension A a₀) (ReducedSuspension.basepoint a₀) Z z₀ →
    PointedHomotopySet (ReducedMappingCone f hf) (ReducedMappingCone.basepoint f hf) Z z₀ →
    PointedHomotopySet (ReducedMappingCone f hf) (ReducedMappingCone.basepoint f hf) Z z₀ :=
  Quotient.lift₂ (fun α g ↦ mk (ReducedMappingCone.coneCoactionActMap α g))
    fun _ _ _ _ hα hg ↦ mk_eq_mk_iff.mpr <|
      coneCoactionActMap_homotopicRel (pointedHomotopySetoid_iff.mp hα)
        (pointedHomotopySetoid_iff.mp hg)

/-- Representative evaluation of `PointedHomotopySet.coneCoactionAct`. -/
@[simp, grind =] theorem coneCoactionAct_mk (f : C(A, X)) (hf : f a₀ = x₀)
    (α : BasedMap (ReducedSuspension A a₀) Z (ReducedSuspension.basepoint a₀) z₀)
    (g : BasedMap (ReducedMappingCone f hf) Z (ReducedMappingCone.basepoint f hf) z₀) :
    coneCoactionAct f hf (mk α) (mk g) = mk (ReducedMappingCone.coneCoactionActMap α g) := by
  rw [coneCoactionAct, mk_def, mk_def]; rfl

/-- Identity law for the mapping-cone coaction: `1 ⊢ g = g`. -/
@[simp, grind =] theorem coneCoactionAct_one (f : C(A, X)) (hf : f a₀ = x₀)
    (g : PointedHomotopySet (ReducedMappingCone f hf) (ReducedMappingCone.basepoint f hf) Z z₀) :
    coneCoactionAct f hf 1 g = g := by
  induction g with | hmk g =>
    rw [one_reducedSuspension_def, const_def, coneCoactionAct_mk, mk_eq_mk_iff]
    refine (cone_reparam_homotopicRel g (ReducedMappingCone.coneCoactionActMap _ g) secondHalf
      secondHalf_zero secondHalf_one (fun x ↦ by simp) fun t a ↦ ?_).symm
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [ReducedMappingCone.coneCoactionActMap_mkCyl_of_le _ g ht a, secondHalf_of_le_half ht,
        ReducedMappingCone.mkCyl_zero, g.2]; rfl
    · rw [ReducedMappingCone.coneCoactionActMap_mkCyl_of_not_le _ g ht a]

private def assocReparam : C(I, I) :=
  ⟨fun t ↦ projIcc 0 1 zero_le_one (max ((t : ℝ) / 2) (max ((t : ℝ) - 1 / 4) (2 * (t : ℝ) - 1))),
    by fun_prop⟩

private theorem assocReparam_zero : assocReparam 0 = 0 :=
  Subtype.ext (by simp [assocReparam])

private theorem assocReparam_one : assocReparam 1 = 1 :=
  Subtype.ext (by simp [assocReparam]; norm_num)

private theorem coe_assocReparam_of_le_half {t : I} (ht : (t : ℝ) ≤ 1 / 2) :
    (assocReparam t : ℝ) = (t : ℝ) / 2 := by
  have hmax : max ((t : ℝ) / 2) (max ((t : ℝ) - 1 / 4) (2 * (t : ℝ) - 1)) = (t : ℝ) / 2 :=
    max_eq_left (max_le (by linarith) (by linarith))
  rw [assocReparam, ContinuousMap.coe_mk, hmax, Set.coe_projIcc,
    min_eq_right (by linarith), max_eq_right (by linarith [t.2.1])]

private theorem coe_assocReparam_of_mid {t : I} (h1 : 1 / 2 ≤ (t : ℝ)) (h2 : (t : ℝ) ≤ 3 / 4) :
    (assocReparam t : ℝ) = (t : ℝ) - 1 / 4 := by
  have hm1 : 2 * (t : ℝ) - 1 ≤ (t : ℝ) - 1 / 4 := by linarith
  have hm2 : (t : ℝ) / 2 ≤ (t : ℝ) - 1 / 4 := by linarith
  have hmax : max ((t : ℝ) / 2) (max ((t : ℝ) - 1 / 4) (2 * (t : ℝ) - 1)) = (t : ℝ) - 1 / 4 := by
    rw [max_eq_left hm1, max_eq_right hm2]
  rw [assocReparam, ContinuousMap.coe_mk, hmax, Set.coe_projIcc,
    min_eq_right (by linarith), max_eq_right (by linarith)]

private theorem coe_assocReparam_of_ge {t : I} (ht : 3 / 4 ≤ (t : ℝ)) :
    (assocReparam t : ℝ) = 2 * (t : ℝ) - 1 := by
  have hm1 : (t : ℝ) - 1 / 4 ≤ 2 * (t : ℝ) - 1 := by linarith
  have hm2 : (t : ℝ) / 2 ≤ 2 * (t : ℝ) - 1 := by linarith
  have hmax : max ((t : ℝ) / 2) (max ((t : ℝ) - 1 / 4) (2 * (t : ℝ) - 1)) =
      2 * (t : ℝ) - 1 := by
    rw [max_eq_right hm1, max_eq_right hm2]
  rw [assocReparam, ContinuousMap.coe_mk, hmax, Set.coe_projIcc,
    min_eq_right (by linarith [t.2.2]), max_eq_right (by linarith)]

/-- Associativity law for the mapping-cone coaction: `(α * β) ⊢ g = α ⊢ (β ⊢ g)`. -/
theorem coneCoactionAct_mul (f : C(A, X)) (hf : f a₀ = x₀)
    (α β : PointedHomotopySet (ReducedSuspension A a₀) (ReducedSuspension.basepoint a₀) Z z₀)
    (g : PointedHomotopySet (ReducedMappingCone f hf) (ReducedMappingCone.basepoint f hf) Z z₀) :
    coneCoactionAct f hf (α * β) g =
      coneCoactionAct f hf α (coneCoactionAct f hf β g) := by
  induction α with | hmk α =>
  induction β with | hmk β =>
  induction g with | hmk g =>
    rw [mk_mul_mk_reducedSuspension, coneCoactionAct_mk, coneCoactionAct_mk, coneCoactionAct_mk,
      mk_eq_mk_iff]
    refine cone_reparam_homotopicRel
      (ReducedMappingCone.coneCoactionActMap (ReducedSuspension.wedgeMul α β) g)
      (ReducedMappingCone.coneCoactionActMap α (ReducedMappingCone.coneCoactionActMap β g))
      assocReparam assocReparam_zero assocReparam_one (fun x ↦ by simp) fun t a ↦ ?_
    by_cases h1 : (t : ℝ) ≤ 1 / 2
    · have hφ := coe_assocReparam_of_le_half h1
      have hφ_le : (assocReparam t : ℝ) ≤ 1 / 2 := by linarith
      have hfh_le : (firstHalf (assocReparam t) : ℝ) ≤ 1 / 2 := by
        rw [coe_firstHalf_of_le_half hφ_le, hφ]; linarith
      rw [ReducedMappingCone.coneCoactionActMap_mkCyl_of_le _ g hφ_le a,
        ReducedMappingCone.coneCoactionActMap_mkCyl_of_le α _ h1 a,
        ReducedSuspension.wedgeMul_def, ContinuousMap.comp_apply,
        ReducedSuspension.comul_mk_of_le hfh_le a, WedgeSum.lift_incl]
      refine congrArg (fun u : I ↦ α.1 (ReducedSuspension.mk a₀ (u, a))) (Subtype.ext ?_)
      rw [Set.coe_projIcc, coe_firstHalf_of_le_half hφ_le, coe_firstHalf_of_le_half h1, hφ,
        min_eq_right (by linarith), max_eq_right (by linarith [t.2.1])]
      ring
    · have h1' : 1 / 2 < (t : ℝ) := not_le.mp h1
      rw [ReducedMappingCone.coneCoactionActMap_mkCyl_of_not_le α _ h1 a]
      by_cases h2 : (t : ℝ) ≤ 3 / 4
      · have hφ := coe_assocReparam_of_mid h1'.le h2
        have hφ_le : (assocReparam t : ℝ) ≤ 1 / 2 := by linarith
        have hfh_gt : ¬ (firstHalf (assocReparam t) : ℝ) ≤ 1 / 2 := by
          rw [coe_firstHalf_of_le_half hφ_le, hφ]; linarith
        have hsh_le : (secondHalf t : ℝ) ≤ 1 / 2 := by
          rw [coe_secondHalf_of_ge_half h1'.le]; linarith
        rw [ReducedMappingCone.coneCoactionActMap_mkCyl_of_le _ g hφ_le a,
          ReducedMappingCone.coneCoactionActMap_mkCyl_of_le β g hsh_le a,
          ReducedSuspension.wedgeMul_def, ContinuousMap.comp_apply,
          ReducedSuspension.comul_mk_of_not_le hfh_gt a, WedgeSum.lift_incl]
        refine congrArg (fun u : I ↦ β.1 (ReducedSuspension.mk a₀ (u, a))) (Subtype.ext ?_)
        rw [Set.coe_projIcc, coe_firstHalf_of_le_half hφ_le, coe_firstHalf_of_le_half hsh_le,
          coe_secondHalf_of_ge_half h1'.le, hφ,
          min_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      · have h2' : 3 / 4 < (t : ℝ) := not_le.mp h2
        have hφ := coe_assocReparam_of_ge h2'.le
        have hφ_ge : 1 / 2 ≤ (assocReparam t : ℝ) := by linarith
        have hsh_gt : ¬ (secondHalf t : ℝ) ≤ 1 / 2 := by
          rw [coe_secondHalf_of_ge_half h1'.le]; linarith
        rw [ReducedMappingCone.coneCoactionActMap_mkCyl_of_ge _ g hφ_ge a,
          ReducedMappingCone.coneCoactionActMap_mkCyl_of_not_le β g hsh_gt a]
        refine congrArg (fun u : I ↦ g.1 (ReducedMappingCone.mkCyl f hf (u, a))) (Subtype.ext ?_)
        rw [coe_secondHalf_of_ge_half hφ_ge, coe_secondHalf_of_ge_half (le_of_not_ge hsh_gt),
          coe_secondHalf_of_ge_half h1'.le, hφ]

/-- Covariant naturality of `coneCoactionAct` under postcomposition `h : C(Z, W)`. -/
theorem coneCoactionAct_natural (f : C(A, X)) (hf : f a₀ = x₀) (h : C(Z, W)) (hh : h z₀ = w₀)
    (α : PointedHomotopySet (ReducedSuspension A a₀) (ReducedSuspension.basepoint a₀) Z z₀)
    (g : PointedHomotopySet (ReducedMappingCone f hf) (ReducedMappingCone.basepoint f hf) Z z₀) :
    mapRight h hh (coneCoactionAct f hf α g) =
      coneCoactionAct f hf (mapRight h hh α) (mapRight h hh g) := by
  induction α with | hmk α =>
  induction g with | hmk g =>
    rw [coneCoactionAct_mk, mapRight_mk, mapRight_mk, mapRight_mk, coneCoactionAct_mk]
    congr 1; apply Subtype.ext
    refine ReducedMappingCone.hom_ext (fun ⟨t, a⟩ ↦ ?_) fun x ↦ by simp [BasedMap.map_apply]
    rw [BasedMap.map_apply, ReducedMappingCone.coneCoactionActMap_mkCyl,
      ReducedMappingCone.coneCoactionActMap_mkCyl]
    split_ifs <;> simp [BasedMap.map_apply]

/-- Acting on the constant class recovers precomposition with `ReducedMappingCone.pinch f hf`. -/
@[simp, grind =] theorem coneCoactionAct_const (f : C(A, X)) (hf : f a₀ = x₀)
    (α : PointedHomotopySet (ReducedSuspension A a₀) (ReducedSuspension.basepoint a₀) Z z₀) :
    coneCoactionAct f hf α
        (const (ReducedMappingCone f hf) (ReducedMappingCone.basepoint f hf) Z z₀) =
      mapLeft (ReducedMappingCone.pinch f hf) (ReducedMappingCone.pinch_basepoint f hf) α := by
  induction α with | hmk α =>
    rw [const_def, coneCoactionAct_mk, mapLeft_mk, mk_eq_mk_iff]
    refine (cone_reparam_homotopicRel
      ⟨α.1.comp (ReducedMappingCone.pinch f hf),
        (ContinuousMap.comp_apply _ _ _).trans
          ((congrArg α.1 (ReducedMappingCone.pinch_basepoint f hf)).trans α.2)⟩
      (ReducedMappingCone.coneCoactionActMap α _) firstHalf firstHalf_zero firstHalf_one
      (fun x ↦ by simp [α.2]) fun t a ↦ ?_).symm
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [ReducedMappingCone.coneCoactionActMap_mkCyl_of_le α _ ht a,
        ContinuousMap.comp_apply, ReducedMappingCone.pinch_mkCyl]
    · rw [ReducedMappingCone.coneCoactionActMap_mkCyl_of_not_le α _ ht a,
        ContinuousMap.comp_apply, ReducedMappingCone.pinch_mkCyl,
        firstHalf_of_ge_half (le_of_not_ge ht), ReducedSuspension.mk_one, α.2]; rfl

/-- Precomposing with `mkBase f hf : X → C_* f` kills the mapping-cone coaction. -/
@[simp, grind =] theorem mapLeft_mkBase_coneCoactionAct (f : C(A, X)) (hf : f a₀ = x₀)
    (α : PointedHomotopySet (ReducedSuspension A a₀) (ReducedSuspension.basepoint a₀) Z z₀)
    (g : PointedHomotopySet (ReducedMappingCone f hf) (ReducedMappingCone.basepoint f hf) Z z₀) :
    mapLeft (ReducedMappingCone.mkBase f hf) (ReducedMappingCone.mkBase_basepoint f hf)
        (coneCoactionAct f hf α g) =
      mapLeft (ReducedMappingCone.mkBase f hf) (ReducedMappingCone.mkBase_basepoint f hf) g := by
  induction α with | hmk α =>
  induction g with | hmk g =>
    rw [coneCoactionAct_mk, mapLeft_mk, mapLeft_mk]
    congr 1; apply Subtype.ext; ext x; simp

private def orbitDiffCyl {f : C(A, X)} {hf : f a₀ = x₀}
    {u₁ u₂ : BasedMap (ReducedMappingCone f hf) Z (ReducedMappingCone.basepoint f hf) z₀}
    (H : (u₁.1.comp (ReducedMappingCone.mkBase f hf)).HomotopyRel
      (u₂.1.comp (ReducedMappingCone.mkBase f hf)) {x₀}) : C(I × A, Z) := by
  classical
  exact
    ⟨fun p ↦
      if (p.1 : ℝ) ≤ 1 / 2 then u₂.1 (ReducedMappingCone.mkCyl f hf (firstHalf p.1, p.2))
      else if (secondHalf p.1 : ℝ) ≤ 1 / 2 then H (σ (firstHalf (secondHalf p.1)), f p.2)
      else u₁.1 (ReducedMappingCone.mkCyl f hf (σ (secondHalf (secondHalf p.1)), p.2)),
      Continuous.if_le
        (u₂.1.continuous.comp ((ReducedMappingCone.mkCyl f hf).continuous.comp
          ((continuous_firstHalf.comp continuous_fst).prodMk continuous_snd)))
        (Continuous.if_le
          (H.continuous.comp ((unitInterval.continuous_symm.comp
            (continuous_firstHalf.comp (continuous_secondHalf.comp continuous_fst))).prodMk
            (f.continuous.comp continuous_snd)))
          (u₁.1.continuous.comp ((ReducedMappingCone.mkCyl f hf).continuous.comp
            ((unitInterval.continuous_symm.comp
              (continuous_secondHalf.comp (continuous_secondHalf.comp continuous_fst))).prodMk
              continuous_snd)))
          (continuous_subtype_val.comp (continuous_secondHalf.comp continuous_fst))
          continuous_const fun p hp ↦ by
            rw [firstHalf_of_ge_half hp.symm.le, secondHalf_of_le_half hp.le, symm_one, symm_zero,
              ReducedMappingCone.mkCyl_one]
            exact H.apply_zero (f p.2))
        (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp ↦ by
          have hsh : secondHalf p.1 = 0 := secondHalf_of_le_half hp.le
          rw [firstHalf_of_ge_half hp.symm.le, ReducedMappingCone.mkCyl_one, hsh,
            ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2) h,
            firstHalf_zero, symm_zero]
          exact (H.apply_one (f p.2)).symm⟩

private def orbitDiffMap {f : C(A, X)} {hf : f a₀ = x₀}
    {u₁ u₂ : BasedMap (ReducedMappingCone f hf) Z (ReducedMappingCone.basepoint f hf) z₀}
    (H : (u₁.1.comp (ReducedMappingCone.mkBase f hf)).HomotopyRel
      (u₂.1.comp (ReducedMappingCone.mkBase f hf)) {x₀}) :
    BasedMap (ReducedSuspension A a₀) Z (ReducedSuspension.basepoint a₀) z₀ :=
  ⟨ReducedSuspension.lift (orbitDiffCyl H) z₀
    (fun a ↦ by
      change (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = z₀
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2) h,
        firstHalf_zero, ReducedMappingCone.mkCyl_zero, u₂.2])
    (fun a ↦ by
      change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = z₀
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num : ¬ ((1 : I) : ℝ) ≤ 1 / 2),
        secondHalf_one,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num : ¬ ((1 : I) : ℝ) ≤ 1 / 2),
        secondHalf_one, symm_one, ReducedMappingCone.mkCyl_zero, u₁.2])
    (fun t ↦ by
      change (if (t : ℝ) ≤ 1 / 2 then _ else _) = z₀
      have hHbp (s : I) : H (s, f a₀) = z₀ := by
        rw [hf, H.eq_fst s (mem_singleton x₀), ContinuousMap.comp_apply,
          ReducedMappingCone.mkBase_basepoint, u₁.2]
      split_ifs <;> simp [u₁.2, u₂.2, hHbp]),
    ReducedSuspension.lift_basepoint _ _ _ _ _⟩

private def orbitMidMap {f : C(A, X)} {hf : f a₀ = x₀}
    {u₁ u₂ : BasedMap (ReducedMappingCone f hf) Z (ReducedMappingCone.basepoint f hf) z₀}
    (H : (u₁.1.comp (ReducedMappingCone.mkBase f hf)).HomotopyRel
      (u₂.1.comp (ReducedMappingCone.mkBase f hf)) {x₀}) :
    BasedMap (ReducedMappingCone f hf) Z (ReducedMappingCone.basepoint f hf) z₀ := by
  classical
  have hHbp (s : I) : H (s, x₀) = z₀ :=
    (H.eq_fst s (mem_singleton x₀)).trans
      ((ContinuousMap.comp_apply _ _ _).trans
        ((congrArg u₁.1 (ReducedMappingCone.mkBase_basepoint f hf)).trans u₁.2))
  let Wcyl : C(I × A, Z) :=
    ⟨fun p ↦
      if (p.1 : ℝ) ≤ 1 / 2 then u₂.1 (ReducedMappingCone.mkCyl f hf (firstHalf p.1, p.2))
      else H (σ (secondHalf p.1), f p.2),
      Continuous.if_le
        (u₂.1.continuous.comp ((ReducedMappingCone.mkCyl f hf).continuous.comp
          ((continuous_firstHalf.comp continuous_fst).prodMk continuous_snd)))
        (H.continuous.comp ((unitInterval.continuous_symm.comp
          (continuous_secondHalf.comp continuous_fst)).prodMk (f.continuous.comp continuous_snd)))
        (continuous_subtype_val.comp continuous_fst) continuous_const fun p hp ↦ by
          rw [firstHalf_of_ge_half hp.symm.le, secondHalf_of_le_half hp.le, symm_zero,
            ReducedMappingCone.mkCyl_one]
          exact (H.apply_one (f p.2)).symm⟩
  exact ⟨ReducedMappingCone.lift (hf := hf) Wcyl (u₁.1.comp (ReducedMappingCone.mkBase f hf))
    (fun a ↦ by
      change (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = u₁.1 (ReducedMappingCone.mkBase f hf x₀)
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2) h,
        firstHalf_zero, ReducedMappingCone.mkCyl_zero, ReducedMappingCone.mkBase_basepoint,
        u₁.2, u₂.2])
    (fun a ↦ by
      change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = u₁.1 (ReducedMappingCone.mkBase f hf (f a))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num : ¬ ((1 : I) : ℝ) ≤ 1 / 2),
        secondHalf_one, symm_one]
      exact H.apply_zero (f a))
    (fun t ↦ by
      change (if (t : ℝ) ≤ 1 / 2 then _ else _) = u₁.1 (ReducedMappingCone.mkBase f hf x₀)
      rw [ReducedMappingCone.mkBase_basepoint, u₁.2]
      split_ifs <;> simp [u₂.2, hf, hHbp]),
    by rw [ReducedMappingCone.lift_basepoint, ContinuousMap.comp_apply,
      ReducedMappingCone.mkBase_basepoint, u₁.2]⟩

private def tentReparam : C(I, I) :=
  ⟨fun t ↦ projIcc 0 1 zero_le_one (min 1 (max (2 * (t : ℝ)) (4 * (t : ℝ) - 1 / 2))),
    by fun_prop⟩

private theorem tentReparam_zero : tentReparam 0 = 0 :=
  Subtype.ext (by simp [tentReparam])

private theorem tentReparam_one : tentReparam 1 = 1 :=
  Subtype.ext (by simp [tentReparam])

private theorem coe_tentReparam_of_le_quarter {t : I} (ht : (t : ℝ) ≤ 1 / 4) :
    (tentReparam t : ℝ) = 2 * (t : ℝ) := by
  rw [tentReparam, ContinuousMap.coe_mk, max_eq_left (by linarith), min_eq_right (by linarith),
    Set.coe_projIcc, min_eq_right (by linarith), max_eq_right (by linarith [t.2.1])]

private theorem coe_tentReparam_of_mid {t : I} (h1 : 1 / 4 ≤ (t : ℝ)) (h2 : (t : ℝ) ≤ 3 / 8) :
    (tentReparam t : ℝ) = 4 * (t : ℝ) - 1 / 2 := by
  rw [tentReparam, ContinuousMap.coe_mk, max_eq_right (by linarith), min_eq_right (by linarith),
    Set.coe_projIcc, min_eq_right (by linarith), max_eq_right (by linarith)]

private theorem tentReparam_of_ge {t : I} (ht : 3 / 8 ≤ (t : ℝ)) : tentReparam t = 1 := by
  apply Subtype.ext
  rw [tentReparam, ContinuousMap.coe_mk, max_eq_right (by linarith), min_eq_left (by linarith),
    Set.coe_projIcc]
  norm_num

private def orbitActTentCyl {f : C(A, X)} {hf : f a₀ = x₀}
    {u₁ u₂ : BasedMap (ReducedMappingCone f hf) Z (ReducedMappingCone.basepoint f hf) z₀}
    (H : (u₁.1.comp (ReducedMappingCone.mkBase f hf)).HomotopyRel
      (u₂.1.comp (ReducedMappingCone.mkBase f hf)) {x₀}) :
    C(I × (I × A), Z) := by
  classical
  exact ⟨fun p ↦
    if (p.2.1 : ℝ) ≤ 1 / 2 then
      if (firstHalf p.2.1 : ℝ) ≤ 1 / 2 then
        u₂.1 (ReducedMappingCone.mkCyl f hf (firstHalf (firstHalf p.2.1), p.2.2))
      else if (secondHalf (firstHalf p.2.1) : ℝ) ≤ 1 / 2 then
        H (σ (firstHalf (secondHalf (firstHalf p.2.1))), f p.2.2)
      else
        u₁.1 (ReducedMappingCone.mkCyl f hf
          (Set.Icc.convexComb (σ (secondHalf (secondHalf (firstHalf p.2.1)))) 1 p.1, p.2.2))
    else
      u₁.1 (ReducedMappingCone.mkCyl f hf (Set.Icc.convexComb (secondHalf p.2.1) 1 p.1, p.2.2)),
    Continuous.if_le
      (Continuous.if_le
        (u₂.1.continuous.comp ((ReducedMappingCone.mkCyl f hf).continuous.comp
          ((continuous_firstHalf.comp (continuous_firstHalf.comp
            (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))))
        (Continuous.if_le
          (H.continuous.comp ((unitInterval.continuous_symm.comp
            (continuous_firstHalf.comp (continuous_secondHalf.comp
              (continuous_firstHalf.comp (continuous_fst.comp continuous_snd))))).prodMk
            (f.continuous.comp (continuous_snd.comp continuous_snd))))
          (u₁.1.continuous.comp ((ReducedMappingCone.mkCyl f hf).continuous.comp
            ((by fun_prop : Continuous fun p : I × (I × A) ↦
              Set.Icc.convexComb (σ (secondHalf (secondHalf (firstHalf p.2.1)))) 1 p.1).prodMk
              (continuous_snd.comp continuous_snd))))
          (continuous_subtype_val.comp (continuous_secondHalf.comp
            (continuous_firstHalf.comp (continuous_fst.comp continuous_snd)))) continuous_const
          fun p hp ↦ by
            rw [firstHalf_of_ge_half hp.symm.le, secondHalf_of_le_half hp.le, symm_one, symm_zero,
              Set.Icc.convexComb_eq, ReducedMappingCone.mkCyl_one]
            exact H.apply_zero (f p.2.2))
        (continuous_subtype_val.comp (continuous_firstHalf.comp
          (continuous_fst.comp continuous_snd))) continuous_const fun p hp ↦ by
          have hsh : secondHalf (firstHalf p.2.1) = 0 := secondHalf_of_le_half hp.le
          rw [firstHalf_of_ge_half hp.symm.le, ReducedMappingCone.mkCyl_one, hsh,
            ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2) h,
            firstHalf_zero, symm_zero]
          exact (H.apply_one (f p.2.2)).symm)
      (u₁.1.continuous.comp ((ReducedMappingCone.mkCyl f hf).continuous.comp
        ((by fun_prop : Continuous fun p : I × (I × A) ↦
          Set.Icc.convexComb (secondHalf p.2.1) 1 p.1).prodMk
          (continuous_snd.comp continuous_snd))))
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)) continuous_const
      fun p hp ↦ by
        rw [firstHalf_of_ge_half hp.symm.le, secondHalf_of_le_half hp.le,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num : ¬ ((1 : I) : ℝ) ≤ 1 / 2),
          secondHalf_one,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num : ¬ ((1 : I) : ℝ) ≤ 1 / 2),
          secondHalf_one, symm_one]⟩

private theorem orbitAct_homotopicRel_mid {f : C(A, X)} {hf : f a₀ = x₀}
    {u₁ u₂ : BasedMap (ReducedMappingCone f hf) Z (ReducedMappingCone.basepoint f hf) z₀}
    (H : (u₁.1.comp (ReducedMappingCone.mkBase f hf)).HomotopyRel
      (u₂.1.comp (ReducedMappingCone.mkBase f hf)) {x₀}) :
    (ReducedMappingCone.coneCoactionActMap (orbitDiffMap H) u₁).1.HomotopicRel
      (orbitMidMap H).1 {ReducedMappingCone.basepoint f hf} := by
  classical
  have hHbp (s : I) : H (s, x₀) = z₀ :=
    (H.eq_fst s (mem_singleton x₀)).trans
      ((ContinuousMap.comp_apply _ _ _).trans
        ((congrArg u₁.1 (ReducedMappingCone.mkBase_basepoint f hf)).trans u₁.2))
  let Hcyl : C(I × (I × A), Z) := orbitActTentCyl H
  let Gbase : C(I × X, Z) :=
    ⟨fun p ↦ u₁.1 (ReducedMappingCone.mkBase f hf p.2),
      u₁.1.continuous.comp ((ReducedMappingCone.mkBase f hf).continuous.comp continuous_snd)⟩
  have h0 (s : I) (a : A) : Hcyl (s, (0, a)) = Gbase (s, x₀) := by
    change (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = u₁.1 (ReducedMappingCone.mkBase f hf x₀)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2) h,
      firstHalf_zero, ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2) h,
      firstHalf_zero, ReducedMappingCone.mkCyl_zero, ReducedMappingCone.mkBase_basepoint,
      u₁.2, u₂.2]
  have h1 (s : I) (a : A) : Hcyl (s, (1, a)) = Gbase (s, f a) := by
    change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = u₁.1 (ReducedMappingCone.mkBase f hf (f a))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num : ¬ ((1 : I) : ℝ) ≤ 1 / 2),
      secondHalf_one, Set.Icc.convexComb_eq, ReducedMappingCone.mkCyl_one]
  have hx (s t : I) : Hcyl (s, (t, a₀)) = Gbase (s, x₀) := by
    change (if (t : ℝ) ≤ 1 / 2 then _ else _) = u₁.1 (ReducedMappingCone.mkBase f hf x₀)
    rw [ReducedMappingCone.mkBase_basepoint, u₁.2]
    split_ifs <;> simp [u₁.2, u₂.2, hf, hHbp]
  let K := ReducedMappingCone.liftProd (hf := hf) Hcyl Gbase h0 h1 hx
  let v₁ : BasedMap (ReducedMappingCone f hf) Z (ReducedMappingCone.basepoint f hf) z₀ :=
    ⟨⟨fun c ↦ K (1, c), K.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      by change K (1, ReducedMappingCone.basepoint f hf) = z₀
         rw [ReducedMappingCone.liftProd_basepoint]
         change u₁.1 (ReducedMappingCone.mkBase f hf x₀) = z₀
         rw [ReducedMappingCone.mkBase_basepoint, u₁.2]⟩
  have hTent : (ReducedMappingCone.coneCoactionActMap (orbitDiffMap H) u₁).1.HomotopicRel
      v₁.1 {ReducedMappingCone.basepoint f hf} :=
    cone_homotopicRel_of_liftProd Hcyl Gbase h0 h1 hx
      (fun t a ↦ by
        rw [ReducedMappingCone.coneCoactionActMap_mkCyl]
        dsimp only [Hcyl, orbitActTentCyl, ContinuousMap.coe_mk]
        split_ifs with ht h1 h2
        · rw [orbitDiffMap, ReducedSuspension.lift_mk]
          dsimp only [orbitDiffCyl, ContinuousMap.coe_mk]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h]
        · rw [orbitDiffMap, ReducedSuspension.lift_mk]
          dsimp only [orbitDiffCyl, ContinuousMap.coe_mk]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        · rw [orbitDiffMap, ReducedSuspension.lift_mk]
          dsimp only [orbitDiffCyl, ContinuousMap.coe_mk]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
            Set.Icc.convexComb_zero]
        · rw [Set.Icc.convexComb_zero])
      (fun x ↦ (ReducedMappingCone.coneCoactionActMap_mkBase _ _ x).symm)
      (fun t a ↦ (ReducedMappingCone.liftProd_mkCyl Hcyl Gbase h0 h1 hx 1 (t, a)).symm)
      (fun x ↦ (ReducedMappingCone.liftProd_mkBase Hcyl Gbase h0 h1 hx 1 x).symm)
      (fun _ ↦ by
        change u₁.1 (ReducedMappingCone.mkBase f hf x₀) = z₀
        rw [ReducedMappingCone.mkBase_basepoint, u₁.2])
  have hReparam : (orbitMidMap H).1.HomotopicRel v₁.1 {ReducedMappingCone.basepoint f hf} := by
    refine cone_reparam_homotopicRel (orbitMidMap H) v₁ tentReparam tentReparam_zero
      tentReparam_one (fun x ↦ by
        change (orbitMidMap H).1 (ReducedMappingCone.mkBase f hf x) =
          K (1, ReducedMappingCone.mkBase f hf x)
        rw [orbitMidMap, ReducedMappingCone.lift_mkBase, ReducedMappingCone.liftProd_mkBase]; rfl)
      fun t a ↦ ?_
    change (orbitMidMap H).1 (ReducedMappingCone.mkCyl f hf (tentReparam t, a)) =
      K (1, ReducedMappingCone.mkCyl f hf (t, a))
    rw [orbitMidMap, ReducedMappingCone.lift_mkCyl, ReducedMappingCone.liftProd_mkCyl]
    change (if (tentReparam t : ℝ) ≤ 1 / 2 then _ else _) =
      if (t : ℝ) ≤ 1 / 2 then _ else _
    by_cases h1 : (t : ℝ) ≤ 1 / 4
    · have hψ := coe_tentReparam_of_le_quarter h1
      have ht_le : (t : ℝ) ≤ 1 / 2 := by linarith
      have hψ_le : (tentReparam t : ℝ) ≤ 1 / 2 := by linarith
      have hfh_le : (firstHalf t : ℝ) ≤ 1 / 2 := by rw [coe_firstHalf_of_le_half ht_le]; linarith
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hψ_le h,
        ite_eq_left_iff.mpr fun h ↦ absurd ht_le h,
        ite_eq_left_iff.mpr fun h ↦ absurd hfh_le h]
      refine congrArg (fun u : I ↦ u₂.1 (ReducedMappingCone.mkCyl f hf (u, a))) (Subtype.ext ?_)
      rw [coe_firstHalf_of_le_half hψ_le, coe_firstHalf_of_le_half hfh_le,
        coe_firstHalf_of_le_half ht_le, hψ]
    · have h1' : 1 / 4 < (t : ℝ) := not_le.mp h1
      by_cases h2 : (t : ℝ) ≤ 3 / 8
      · have hψ := coe_tentReparam_of_mid h1'.le h2
        have ht_le : (t : ℝ) ≤ 1 / 2 := by linarith
        have hψ_gt : ¬ (tentReparam t : ℝ) ≤ 1 / 2 := by linarith
        have hfh_gt : ¬ (firstHalf t : ℝ) ≤ 1 / 2 := by
          rw [coe_firstHalf_of_le_half ht_le]; linarith
        have hsh_le : (secondHalf (firstHalf t) : ℝ) ≤ 1 / 2 := by
          rw [coe_secondHalf_of_ge_half (le_of_not_ge hfh_gt), coe_firstHalf_of_le_half ht_le]
          linarith
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hψ_gt,
          ite_eq_left_iff.mpr fun h ↦ absurd ht_le h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hfh_gt,
          ite_eq_left_iff.mpr fun h ↦ absurd hsh_le h]
        refine congrArg (fun u : I ↦ H (u, f a)) (Subtype.ext ?_)
        simp only [coe_symm_eq]
        rw [coe_secondHalf_of_ge_half (le_of_not_ge hψ_gt), coe_firstHalf_of_le_half hsh_le,
          coe_secondHalf_of_ge_half (le_of_not_ge hfh_gt), coe_firstHalf_of_le_half ht_le, hψ]
        ring
      · have h2' : 3 / 8 < (t : ℝ) := not_le.mp h2
        rw [tentReparam_of_ge h2'.le,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num : ¬ ((1 : I) : ℝ) ≤ 1 / 2),
          secondHalf_one, symm_one]
        by_cases h3 : (t : ℝ) ≤ 1 / 2
        · have hfh_gt : ¬ (firstHalf t : ℝ) ≤ 1 / 2 := by
            rw [coe_firstHalf_of_le_half h3]; linarith
          have hsh_gt : ¬ (secondHalf (firstHalf t) : ℝ) ≤ 1 / 2 := by
            rw [coe_secondHalf_of_ge_half (le_of_not_ge hfh_gt), coe_firstHalf_of_le_half h3]
            linarith
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h3 h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hfh_gt,
            ite_eq_right_iff.mpr fun h ↦ absurd h hsh_gt,
            Set.Icc.convexComb_one, ReducedMappingCone.mkCyl_one]
          exact H.apply_zero (f a)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3, Set.Icc.convexComb_one,
            ReducedMappingCone.mkCyl_one]
          exact H.apply_zero (f a)
  exact hTent.trans hReparam.symm

private theorem orbitMid_homotopicRel_target {f : C(A, X)} {hf : f a₀ = x₀}
    {u₁ u₂ : BasedMap (ReducedMappingCone f hf) Z (ReducedMappingCone.basepoint f hf) z₀}
    (H : (u₁.1.comp (ReducedMappingCone.mkBase f hf)).HomotopyRel
      (u₂.1.comp (ReducedMappingCone.mkBase f hf)) {x₀}) :
    (orbitMidMap H).1.HomotopicRel u₂.1 {ReducedMappingCone.basepoint f hf} := by
  classical
  have hHbp (s : I) : H (s, x₀) = z₀ :=
    (H.eq_fst s (mem_singleton x₀)).trans
      ((ContinuousMap.comp_apply _ _ _).trans
        ((congrArg u₁.1 (ReducedMappingCone.mkBase_basepoint f hf)).trans u₁.2))
  let Hcyl : C(I × (I × A), Z) :=
    ⟨fun p ↦
      if (p.2.1 : ℝ) ≤ 1 / 2 then u₂.1 (ReducedMappingCone.mkCyl f hf (firstHalf p.2.1, p.2.2))
      else H (Set.Icc.convexComb 1 p.1 (secondHalf p.2.1), f p.2.2),
      Continuous.if_le
        (u₂.1.continuous.comp ((ReducedMappingCone.mkCyl f hf).continuous.comp
          ((continuous_firstHalf.comp (continuous_fst.comp continuous_snd)).prodMk
            (continuous_snd.comp continuous_snd))))
        (H.continuous.comp
          ((by fun_prop : Continuous fun p : I × (I × A) ↦
            Set.Icc.convexComb 1 p.1 (secondHalf p.2.1)).prodMk
            (f.continuous.comp (continuous_snd.comp continuous_snd))))
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)) continuous_const
        fun p hp ↦ by
          rw [firstHalf_of_ge_half hp.symm.le, secondHalf_of_le_half hp.le,
            Set.Icc.convexComb_zero, ReducedMappingCone.mkCyl_one]
          exact (H.apply_one (f p.2.2)).symm⟩
  have h0 (s : I) (a : A) : Hcyl (s, (0, a)) = H (s, x₀) := by
    change (if ((0 : I) : ℝ) ≤ 1 / 2 then _ else _) = H (s, x₀)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2) h,
      firstHalf_zero, ReducedMappingCone.mkCyl_zero, u₂.2, hHbp]
  have h1 (s : I) (a : A) : Hcyl (s, (1, a)) = H (s, f a) := by
    change (if ((1 : I) : ℝ) ≤ 1 / 2 then _ else _) = H (s, f a)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num : ¬ ((1 : I) : ℝ) ≤ 1 / 2),
      secondHalf_one, Set.Icc.convexComb_one]
  have hx (s t : I) : Hcyl (s, (t, a₀)) = H (s, x₀) := by
    change (if (t : ℝ) ≤ 1 / 2 then _ else _) = H (s, x₀)
    rw [hHbp]; split_ifs <;> simp [u₂.2, hf, hHbp]
  let K := ReducedMappingCone.liftProd (hf := hf) Hcyl H.toContinuousMap h0 h1 hx
  let v₂ : BasedMap (ReducedMappingCone f hf) Z (ReducedMappingCone.basepoint f hf) z₀ :=
    ⟨⟨fun c ↦ K (1, c), K.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      by change K (1, ReducedMappingCone.basepoint f hf) = z₀
         rw [ReducedMappingCone.liftProd_basepoint]; exact hHbp 1⟩
  have hSlide : (orbitMidMap H).1.HomotopicRel v₂.1 {ReducedMappingCone.basepoint f hf} :=
    cone_homotopicRel_of_liftProd Hcyl H.toContinuousMap h0 h1 hx
      (fun t a ↦ by
        rw [orbitMidMap, ReducedMappingCone.lift_mkCyl]
        change (if (t : ℝ) ≤ 1 / 2 then _ else _) = if (t : ℝ) ≤ 1 / 2 then _ else _
        split_ifs
        · rfl
        · refine congrArg (fun u : I ↦ H (u, f a)) (Subtype.ext ?_)
          simp [Set.Icc.coe_convexComb, coe_symm_eq])
      (fun x ↦ (H.apply_zero x).trans (by
        rw [orbitMidMap, ReducedMappingCone.lift_mkBase]))
      (fun t a ↦ (ReducedMappingCone.liftProd_mkCyl Hcyl H.toContinuousMap h0 h1 hx 1 (t, a)).symm)
      (fun x ↦ (ReducedMappingCone.liftProd_mkBase Hcyl H.toContinuousMap h0 h1 hx 1 x).symm)
      hHbp
  have hReparam : u₂.1.HomotopicRel v₂.1 {ReducedMappingCone.basepoint f hf} :=
    cone_reparam_homotopicRel u₂ v₂ firstHalf firstHalf_zero firstHalf_one
      (fun x ↦ by
        change u₂.1 (ReducedMappingCone.mkBase f hf x) = K (1, ReducedMappingCone.mkBase f hf x)
        rw [ReducedMappingCone.liftProd_mkBase]; exact (H.apply_one x).symm)
      fun t a ↦ by
        change u₂.1 (ReducedMappingCone.mkCyl f hf (firstHalf t, a)) =
          K (1, ReducedMappingCone.mkCyl f hf (t, a))
        rw [ReducedMappingCone.liftProd_mkCyl]
        change u₂.1 (ReducedMappingCone.mkCyl f hf (firstHalf t, a)) =
          if (t : ℝ) ≤ 1 / 2 then _ else _
        split_ifs with ht
        · rfl
        · rw [firstHalf_of_ge_half (le_of_not_ge ht), ReducedMappingCone.mkCyl_one,
            Set.Icc.convexComb_eq]
          exact (H.apply_one (f a)).symm
  exact hSlide.trans hReparam.symm

/-- **Barratt--Puppe cofiber orbit exactness**: two classes `g₁, g₂ ∈ [C_* f, Z]_*` have equal
restrictions along `mkBase f hf : X → C_* f` if and only if `g₂` lies in the `coneCoactionAct`
orbit of `g₁` under `[Σ(A, a₀), Z]_*`. -/
theorem mapLeft_mkBase_eq_iff_exists_coneCoactionAct (f : C(A, X)) (hf : f a₀ = x₀)
    (g₁ g₂ : PointedHomotopySet (ReducedMappingCone f hf) (ReducedMappingCone.basepoint f hf)
      Z z₀) :
    mapLeft (ReducedMappingCone.mkBase f hf) (ReducedMappingCone.mkBase_basepoint f hf) g₁ =
        mapLeft (ReducedMappingCone.mkBase f hf) (ReducedMappingCone.mkBase_basepoint f hf) g₂ ↔
      ∃ α : PointedHomotopySet (ReducedSuspension A a₀) (ReducedSuspension.basepoint a₀) Z z₀,
        coneCoactionAct f hf α g₁ = g₂ := by
  refine ⟨fun hg ↦ ?_, fun ⟨α, hα⟩ ↦ hα ▸ (mapLeft_mkBase_coneCoactionAct f hf α g₁).symm⟩
  induction g₁ with | hmk u₁ =>
  induction g₂ with | hmk u₂ =>
    rw [mapLeft_mk, mapLeft_mk, mk_eq_mk_iff] at hg
    obtain ⟨H⟩ := hg
    refine ⟨mk (orbitDiffMap H), ?_⟩
    rw [coneCoactionAct_mk, mk_eq_mk_iff]
    exact (orbitAct_homotopicRel_mid H).trans (orbitMid_homotopicRel_target H)

end PointedHomotopySet

end ConeCoaction

/-! ### 2. Dual fibration--cofibration section comparison lemma -/

section DualComparison

variable {A Y E B W : Type*} [TopologicalSpace A] [TopologicalSpace Y] [TopologicalSpace E]
  [TopologicalSpace B] [TopologicalSpace W] {a₀ : A} {y₀ : Y} {e₀ : E} {b₀ : B} {w₀ : W}

namespace PointedHomotopySet

/-- Postcomposing `f_* : [W, A]_* → [W, Y]_*` with `(mkBase f hf)_* : [W, Y]_* → [W, C_* f]_*`
is identically `const`. -/
@[grind =] theorem mapRight_mkBase_comp_eq_const (f : C(A, Y)) (hf : f a₀ = y₀)
    (u : PointedHomotopySet W w₀ A a₀) :
    mapRight (ReducedMappingCone.mkBase f hf) (ReducedMappingCone.mkBase_basepoint f hf)
        (mapRight f hf u) =
      const W w₀ (ReducedMappingCone f hf) (ReducedMappingCone.basepoint f hf) := by
  have hnull : ((ReducedMappingCone.mkBase f hf).comp f).HomotopicRel
      (ContinuousMap.const A (ReducedMappingCone.basepoint f hf)) {a₀} :=
    ⟨{ toFun ta := ReducedMappingCone.mkCyl f hf (σ ta.1, ta.2)
       continuous_toFun := (ReducedMappingCone.mkCyl f hf).continuous.comp
         ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
       map_zero_left a := by
         change ReducedMappingCone.mkCyl f hf (σ 0, a) = ReducedMappingCone.mkBase f hf (f a)
         rw [symm_zero, ReducedMappingCone.mkCyl_one]
       map_one_left a := by
         change ReducedMappingCone.mkCyl f hf (σ 1, a) = ReducedMappingCone.basepoint f hf
         rw [symm_one, ReducedMappingCone.mkCyl_zero]
       prop' t a ha := by
         rw [mem_singleton_iff.mp ha]
         change ReducedMappingCone.mkCyl f hf (σ t, a₀) = ReducedMappingCone.mkBase f hf (f a₀)
         rw [ReducedMappingCone.mkCyl_basepoint, hf, ReducedMappingCone.mkBase_basepoint] }⟩
  rw [mapRight_comp]
  have heq := congrFun (mapRight_eq_of_homotopicRel (W := W) (w₀ := w₀)
    (y₀ := ReducedMappingCone.basepoint f hf)
    (g₀ := (ReducedMappingCone.mkBase f hf).comp f)
    (g₁ := ContinuousMap.const A (ReducedMappingCone.basepoint f hf))
    ((ContinuousMap.comp_apply _ _ _).trans
      ((congrArg (ReducedMappingCone.mkBase f hf) hf).trans
        (ReducedMappingCone.mkBase_basepoint f hf)))
    (ContinuousMap.const_apply _ a₀) hnull) u
  rw [heq]
  induction u with | hmk u =>
    rw [mapRight_mk, const_def]
    congr 1; apply Subtype.ext; exact ContinuousMap.ext fun w ↦ by simp [BasedMap.map_apply]

private theorem mapRight_section_cancel {p : C(E, B)} {hp : p e₀ = b₀}
    {s : BasedMap B E b₀ e₀} (hs : (p.comp s.1).HomotopicRel (ContinuousMap.id B) {b₀})
    (c : PointedHomotopySet W w₀ B b₀) :
    mapRight p hp (mapRight s.1 s.2 c) = c := by
  rw [mapRight_comp]
  have heq := congrFun (mapRight_eq_of_homotopicRel (W := W) (w₀ := w₀) (y₀ := b₀)
    (g₀ := p.comp s.1) (g₁ := ContinuousMap.id B)
    ((ContinuousMap.comp_apply p s.1 b₀).trans ((congrArg p s.2).trans hp))
    (ContinuousMap.id_apply b₀) hs) c
  exact heq.trans (mapRight_id c)

/-- **Dual section comparison lemma**: given a cofibration `A →^a Y →^{i_a} C_* a`, a fibration
`F = Fib_*(p) →^i E →^p B` with pointed homotopy section `s : B → E` and cofiber
`e = mkBase i : E → C_* i`, any `g ∈ [C_* a, E]_*` whose restriction along `i_a` agrees with
`i_a^*(s_* p_* g)` satisfies `e_*(g) = e_*(s_* p_* g)`. -/
theorem cofiberFiber_section_comp_eq_of_mkBase_comp_eq
    (a : C(A, Y)) (ha : a a₀ = y₀) (p : C(E, B)) (hp : p e₀ = b₀)
    (s : BasedMap B E b₀ e₀) (hs : (p.comp s.1).HomotopicRel (ContinuousMap.id B) {b₀})
    (g : PointedHomotopySet (ReducedMappingCone a ha) (ReducedMappingCone.basepoint a ha) E e₀)
    (hg : mapLeft (ReducedMappingCone.mkBase a ha) (ReducedMappingCone.mkBase_basepoint a ha) g =
      mapLeft (ReducedMappingCone.mkBase a ha) (ReducedMappingCone.mkBase_basepoint a ha)
        (mapRight s.1 s.2 (mapRight p hp g))) :
    mapRight (ReducedMappingCone.mkBase (MappingPathFiber.proj p b₀)
        (MappingPathFiber.proj_basepoint p hp))
      (ReducedMappingCone.mkBase_basepoint _ _) g =
    mapRight (ReducedMappingCone.mkBase (MappingPathFiber.proj p b₀)
        (MappingPathFiber.proj_basepoint p hp))
      (ReducedMappingCone.mkBase_basepoint _ _) (mapRight s.1 s.2 (mapRight p hp g)) := by
  let spg := mapRight s.1 s.2 (mapRight p hp g)
  obtain ⟨α, hα⟩ := (mapLeft_mkBase_eq_iff_exists_coneCoactionAct a ha spg g).mp hg.symm
  let β := mapRight s.1 s.2 (mapRight p hp α)
  let α' := α * β⁻¹
  have hpα' : mapRight p hp α' =
      const (ReducedSuspension A a₀) (ReducedSuspension.basepoint a₀) B b₀ := by
    rw [← suspensionMapRightHom_apply p hp, map_mul, map_inv, suspensionMapRightHom_apply,
      suspensionMapRightHom_apply, mapRight_section_cancel hs, mul_inv_cancel,
      const_eq_one_reducedSuspension]
  obtain ⟨ψ, hψ⟩ := (mapRight_eq_const_iff_mem_range_proj p hp α').mp hpα'
  have hβ_act : coneCoactionAct a ha β spg = spg := by
    calc coneCoactionAct a ha β spg
        = mapRight s.1 s.2 (coneCoactionAct a ha (mapRight p hp α) (mapRight p hp g)) :=
          (coneCoactionAct_natural a ha s.1 s.2 _ _).symm
      _ = mapRight s.1 s.2 (coneCoactionAct a ha (mapRight p hp α) (mapRight p hp spg)) := by
          rw [mapRight_section_cancel hs]
      _ = mapRight s.1 s.2 (mapRight p hp (coneCoactionAct a ha α spg)) := by
          rw [coneCoactionAct_natural a ha p hp]
      _ = spg := by rw [hα]
  have hg_eq : g = coneCoactionAct a ha
      (mapRight (MappingPathFiber.proj p b₀) (MappingPathFiber.proj_basepoint p hp) ψ) spg := by
    calc g = coneCoactionAct a ha α spg := hα.symm
      _ = coneCoactionAct a ha (α' * β) spg := by rw [inv_mul_cancel_right]
      _ = coneCoactionAct a ha α' (coneCoactionAct a ha β spg) :=
          coneCoactionAct_mul a ha α' β spg
      _ = coneCoactionAct a ha α' spg := by rw [hβ_act]
      _ = coneCoactionAct a ha
            (mapRight (MappingPathFiber.proj p b₀) (MappingPathFiber.proj_basepoint p hp) ψ) spg :=
          by rw [hψ]
  let e := ReducedMappingCone.mkBase (MappingPathFiber.proj p b₀)
    (MappingPathFiber.proj_basepoint p hp)
  have he := ReducedMappingCone.mkBase_basepoint (MappingPathFiber.proj p b₀)
    (MappingPathFiber.proj_basepoint p hp)
  calc mapRight e he g
      = mapRight e he (coneCoactionAct a ha
          (mapRight (MappingPathFiber.proj p b₀) (MappingPathFiber.proj_basepoint p hp) ψ) spg) :=
        congrArg (mapRight e he) hg_eq
    _ = coneCoactionAct a ha
          (mapRight e he
            (mapRight (MappingPathFiber.proj p b₀) (MappingPathFiber.proj_basepoint p hp) ψ))
          (mapRight e he spg) :=
        coneCoactionAct_natural a ha e he _ _
    _ = coneCoactionAct a ha 1 (mapRight e he spg) := by
        rw [mapRight_mkBase_comp_eq_const, const_eq_one_reducedSuspension]
    _ = mapRight e he spg := coneCoactionAct_one a ha _

end PointedHomotopySet

/-- Pointed-homotopy (`HomotopicRel`) formulation of the dual section comparison lemma. -/
theorem cofiberFiber_section_homotopicRel_of_mkBase_comp
    (a : C(A, Y)) (ha : a a₀ = y₀) (p : C(E, B)) (hp : p e₀ = b₀)
    (s : BasedMap B E b₀ e₀) (hs : (p.comp s.1).HomotopicRel (ContinuousMap.id B) {b₀})
    (g : BasedMap (ReducedMappingCone a ha) E (ReducedMappingCone.basepoint a ha) e₀)
    (hg : (g.1.comp (ReducedMappingCone.mkBase a ha)).HomotopicRel
      (((s.1.comp p).comp g.1).comp (ReducedMappingCone.mkBase a ha)) {y₀}) :
    ((ReducedMappingCone.mkBase (MappingPathFiber.proj p b₀)
        (MappingPathFiber.proj_basepoint p hp)).comp g.1).HomotopicRel
      ((ReducedMappingCone.mkBase (MappingPathFiber.proj p b₀)
        (MappingPathFiber.proj_basepoint p hp)).comp ((s.1.comp p).comp g.1))
      {ReducedMappingCone.basepoint a ha} := by
  let e := ReducedMappingCone.mkBase (MappingPathFiber.proj p b₀)
    (MappingPathFiber.proj_basepoint p hp)
  have hspg : (BasedMap.map s.1 s.2 (BasedMap.map p hp g)).1 = (s.1.comp p).comp g.1 :=
    ContinuousMap.ext fun c ↦ by simp [BasedMap.map_apply]
  have hg' : PointedHomotopySet.mapLeft (ReducedMappingCone.mkBase a ha)
        (ReducedMappingCone.mkBase_basepoint a ha) (PointedHomotopySet.mk g) =
      PointedHomotopySet.mapLeft (ReducedMappingCone.mkBase a ha)
        (ReducedMappingCone.mkBase_basepoint a ha)
        (PointedHomotopySet.mapRight s.1 s.2
          (PointedHomotopySet.mapRight p hp (PointedHomotopySet.mk g))) := by
    rw [PointedHomotopySet.mapLeft_mk, PointedHomotopySet.mapRight_mk,
      PointedHomotopySet.mapRight_mk, PointedHomotopySet.mapLeft_mk,
      PointedHomotopySet.mk_eq_mk_iff]
    change (g.1.comp (ReducedMappingCone.mkBase a ha)).HomotopicRel
      ((BasedMap.map s.1 s.2 (BasedMap.map p hp g)).1.comp (ReducedMappingCone.mkBase a ha)) {y₀}
    rwa [hspg]
  have hres := PointedHomotopySet.cofiberFiber_section_comp_eq_of_mkBase_comp_eq a ha p hp s hs
    (PointedHomotopySet.mk g) hg'
  rw [PointedHomotopySet.mapRight_mk, PointedHomotopySet.mapRight_mk,
    PointedHomotopySet.mapRight_mk, PointedHomotopySet.mapRight_mk,
    PointedHomotopySet.mk_eq_mk_iff] at hres
  have hl : (BasedMap.map e (ReducedMappingCone.mkBase_basepoint _ _) g).1 = e.comp g.1 :=
    ContinuousMap.ext fun c ↦ by simp [BasedMap.map_apply]
  have hr : (BasedMap.map e (ReducedMappingCone.mkBase_basepoint _ _)
      (BasedMap.map s.1 s.2 (BasedMap.map p hp g))).1 = e.comp ((s.1.comp p).comp g.1) :=
    ContinuousMap.ext fun c ↦ by simp [BasedMap.map_apply]
  rwa [hl, hr] at hres

end DualComparison

/-! ### 3. Ganea's Section Diamond Theorem -/

section GaneaSectionDiamond

universe u

private theorem homotopicRel_of_id_homotopicRel_const {W Z : Type*} [TopologicalSpace W]
    [TopologicalSpace Z] {w₀ : W} {z₀ : Z}
    (hc : (ContinuousMap.id W).HomotopicRel (ContinuousMap.const W w₀) {w₀})
    {u v : C(W, Z)} (hu : u w₀ = z₀) (hv : v w₀ = z₀) :
    u.HomotopicRel v {w₀} := by
  have hu' : u.HomotopicRel (ContinuousMap.const W z₀) {w₀} := by
    have h1 := hc.comp_continuousMap u
    have hcomp : u.comp (ContinuousMap.const W w₀) = ContinuousMap.const W z₀ := by
      ext w; simp [hu]
    rwa [ContinuousMap.comp_id, hcomp] at h1
  have hv' : v.HomotopicRel (ContinuousMap.const W z₀) {w₀} := by
    have h1 := hc.comp_continuousMap v
    have hcomp : v.comp (ContinuousMap.const W w₀) = ContinuousMap.const W z₀ := by
      ext w; simp [hv]
    rwa [ContinuousMap.comp_id, hcomp] at h1
  exact hu'.trans hv'.symm

/-- Stage `0` of the Ganea fibration tower (`E_0 X = MappingPathFiber id x₀`) is
pointed-contractible relative to `{ganeaFibBasepoint X x₀ 0}`. -/
theorem ganeaFibTotal_zero_id_homotopicRel_const (X : Type u) [TopologicalSpace X] (x₀ : X) :
    (ContinuousMap.id (ganeaFibTotal X x₀ 0)).HomotopicRel
      (ContinuousMap.const (ganeaFibTotal X x₀ 0) (ganeaFibBasepoint X x₀ 0))
      {ganeaFibBasepoint X x₀ 0} := by
  refine ⟨{
    toFun sq :=
      ⟨(sq.2.val.2 sq.1,
        ⟨fun t ↦ sq.2.val.2 (Set.Icc.convexComb sq.1 1 t),
          sq.2.val.2.continuous.comp (by fun_prop)⟩),
        by
          change sq.2.val.2 (Set.Icc.convexComb sq.1 1 0) = ContinuousMap.id X (sq.2.val.2 sq.1)
          rw [Set.Icc.convexComb_zero, ContinuousMap.id_apply],
        by
          change sq.2.val.2 (Set.Icc.convexComb sq.1 1 1) = x₀
          rw [Set.Icc.convexComb_one, sq.2.property.2]⟩
    continuous_toFun := by
      refine (((continuous_subtype_val.snd.comp continuous_snd).eval continuous_fst).prodMk
        ?_).subtype_mk _
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact (continuous_subtype_val.snd.comp (continuous_snd.comp continuous_fst)).eval
        (by fun_prop : Continuous fun p : (I × ganeaFibTotal X x₀ 0) × I ↦
          Set.Icc.convexComb p.1.1 1 p.2)
    map_zero_left q := by
      apply Subtype.ext
      refine Prod.ext q.property.1 (ContinuousMap.ext fun t ↦ ?_)
      change q.val.2 (Set.Icc.convexComb 0 1 t) = q.val.2 t
      rw [Set.Icc.convexComb_zero_one]
    map_one_left q := by
      apply Subtype.ext
      have hbp : (ganeaFibBasepoint X x₀ 0).val = (x₀, ContinuousMap.const I x₀) :=
        ganeaFibBasepoint_zero_val X x₀
      change (q.val.2 1, ⟨fun t ↦ q.val.2 (Set.Icc.convexComb 1 1 t), _⟩) =
        (ganeaFibBasepoint X x₀ 0).val
      rw [hbp]
      refine Prod.ext q.property.2 (ContinuousMap.ext fun t ↦ ?_)
      change q.val.2 (Set.Icc.convexComb 1 1 t) = x₀
      rw [Set.Icc.convexComb_eq, q.property.2]
    prop' s q hq := by
      rw [mem_singleton_iff.mp hq]
      apply Subtype.ext
      have hbp : (ganeaFibBasepoint X x₀ 0).val = (x₀, ContinuousMap.const I x₀) :=
        ganeaFibBasepoint_zero_val X x₀
      change ((ganeaFibBasepoint X x₀ 0).val.2 s,
        ⟨fun t ↦ (ganeaFibBasepoint X x₀ 0).val.2 (Set.Icc.convexComb s 1 t), _⟩) =
        (ganeaFibBasepoint X x₀ 0).val
      rw [hbp]
      exact Prod.ext rfl (ContinuousMap.ext fun _ ↦ rfl) }⟩

private theorem subsingleton_ganeaFibTotal_punit :
    ∀ n : ℕ, Subsingleton (ganeaFibTotal PUnit.{u + 1} PUnit.unit n)
  | 0 => ⟨fun a b ↦ Subtype.ext (Prod.ext (Subsingleton.elim _ _)
      (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _))⟩
  | n + 1 => by
    have hsub := subsingleton_ganeaFibTotal_punit n
    have hfib : Subsingleton (ganeaFiber PUnit.{u + 1} PUnit.unit n) :=
      ⟨fun a b ↦ Subtype.ext (Prod.ext (hsub.elim _ _)
        (ContinuousMap.ext fun _ ↦ Subsingleton.elim _ _))⟩
    refine ⟨fun a b ↦ ?_⟩
    have hbp (c : ganeaFibTotal PUnit.{u + 1} PUnit.unit (n + 1)) :
        c = ganeaFibBasepoint PUnit.{u + 1} PUnit.unit (n + 1) := by
      induction c using ganeaFibTotal_succ_ind with
      | cyl t q =>
        rw [hfib.elim q (ganeaFiberBasepoint PUnit.{u + 1} PUnit.unit n), ganeaFibCyl_basepoint]
      | base e =>
        rw [hsub.elim e (ganeaFibBasepoint PUnit.{u + 1} PUnit.unit n),
          ganeaFibCofiberIncl_basepoint]
    exact (hbp a).trans (hbp b).symm

/-- If `(X, x₀)` is pointed-contractible, then every stage `ganeaFibTotal X x₀ m` of its Ganea
fibration tower is pointed-contractible relative to `{ganeaFibBasepoint X x₀ m}`. -/
theorem ganeaFibTotal_id_homotopicRel_const_of_id_homotopicRel_const {X : Type u}
    [TopologicalSpace X] {x₀ : X}
    (hc : (ContinuousMap.id X).HomotopicRel (ContinuousMap.const X x₀) {x₀}) (m : ℕ) :
    (ContinuousMap.id (ganeaFibTotal X x₀ m)).HomotopicRel
      (ContinuousMap.const (ganeaFibTotal X x₀ m) (ganeaFibBasepoint X x₀ m))
      {ganeaFibBasepoint X x₀ m} := by
  let e : PointedHomotopyEquiv X x₀ PUnit.{u + 1} PUnit.unit :=
    { toFun := ContinuousMap.const X PUnit.unit
      map_basepoint_toFun := rfl
      invFun := ContinuousMap.const PUnit.{u + 1} x₀
      map_basepoint_invFun := rfl
      left_inv := hc.symm
      right_inv := ⟨{
        toContinuousMap := ContinuousMap.const (I × PUnit.{u + 1}) PUnit.unit
        map_zero_left _ := Subsingleton.elim _ _
        map_one_left _ := Subsingleton.elim _ _
        prop' _ _ _ := Subsingleton.elim _ _ }⟩ }
  let em := e.ganeaFibStageEquiv m
  have hsub := subsingleton_ganeaFibTotal_punit.{u} m
  have hconst : em.invFun.comp em.toFun =
      ContinuousMap.const (ganeaFibTotal X x₀ m) (ganeaFibBasepoint X x₀ m) := by
    ext z
    rw [ContinuousMap.comp_apply, ContinuousMap.const_apply,
      hsub.elim (em.toFun z) (ganeaFibBasepoint PUnit.{u + 1} PUnit.unit m),
      em.map_basepoint_invFun]
  exact hconst ▸ em.left_inv.symm

/-- **Ganea's Section Diamond Theorem**: if `s : BasedMap X (E_k X) x₀ bp_k` is a pointed homotopy
section of `ganeaFibProj X x₀ k`, then for all `m, n : ℕ` with `k + m ≤ n`,
`j_m^n ≃_* j_k^n ∘ s ∘ p_m` relative to `{ganeaFibBasepoint X x₀ m}`. -/
theorem ganeaSection_diamond {X : Type u} [TopologicalSpace X] {x₀ : X} {k : ℕ}
    {s : BasedMap X (ganeaFibTotal X x₀ k) x₀ (ganeaFibBasepoint X x₀ k)}
    (hs : IsGaneaSection X x₀ k s) (m n : ℕ) (h : k + m ≤ n) :
    (ganeaFibIterIncl X x₀ m n (by omega)).HomotopicRel
      (((ganeaFibIterIncl X x₀ k n (by omega)).comp s.1).comp (ganeaFibProj X x₀ m))
      {ganeaFibBasepoint X x₀ m} := by
  by_cases hk : k = 0
  · subst hk
    have hc := (hasGaneaSection_zero_iff_id_homotopicRel_const X x₀).mp ⟨s, hs⟩
    exact homotopicRel_of_id_homotopicRel_const
      (ganeaFibTotal_id_homotopicRel_const_of_id_homotopicRel_const hc m)
      (ganeaFibIterIncl_basepoint (by omega)) (by simp [s.2])
  · induction m generalizing n with
    | zero =>
      exact homotopicRel_of_id_homotopicRel_const
        (ganeaFibTotal_zero_id_homotopicRel_const X x₀)
        (ganeaFibIterIncl_basepoint (by omega)) (by simp [s.2])
    | succ m ih =>
      obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hkn' : k + m ≤ n' := by omega
      have hm1n' : m + 1 ≤ n' := by omega
      have hkn'le : k ≤ n' := by omega
      let g : BasedMap (ganeaFibTotal X x₀ (m + 1)) (ganeaFibTotal X x₀ n')
          (ganeaFibBasepoint X x₀ (m + 1)) (ganeaFibBasepoint X x₀ n') :=
        ⟨ganeaFibIterIncl X x₀ (m + 1) n' hm1n', ganeaFibIterIncl_basepoint hm1n'⟩
      let s' : BasedMap X (ganeaFibTotal X x₀ n') x₀ (ganeaFibBasepoint X x₀ n') :=
        BasedMap.map (ganeaFibIterIncl X x₀ k n' hkn'le) (ganeaFibIterIncl_basepoint hkn'le) s
      have hs' : ((ganeaFibProj X x₀ n').comp s'.1).HomotopicRel (ContinuousMap.id X) {x₀} :=
        (isGaneaSection_iff X x₀ n' s').mp (hs.mono hkn'le)
      have hg_lhs : g.1.comp (ganeaFibCofiberIncl X x₀ m) =
          ganeaFibIterIncl X x₀ m n' (by omega) := by
        rw [← ganeaFibIterIncl_succ_self (X := X) (x₀ := x₀) m]
        exact ganeaFibIterIncl_trans m.le_succ hm1n'
      have hg_rhs : (((s'.1.comp (ganeaFibProj X x₀ n')).comp g.1).comp
          (ganeaFibCofiberIncl X x₀ m)) =
          ((ganeaFibIterIncl X x₀ k n' hkn'le).comp s.1).comp (ganeaFibProj X x₀ m) := by
        ext e; simp [s', g, BasedMap.map_apply]
      have hg_comp : (g.1.comp (ganeaFibCofiberIncl X x₀ m)).HomotopicRel
          (((s'.1.comp (ganeaFibProj X x₀ n')).comp g.1).comp (ganeaFibCofiberIncl X x₀ m))
          {ganeaFibBasepoint X x₀ m} := by
        rw [hg_lhs, hg_rhs]; exact ih n' hkn'
      have hres : ((ganeaFibCofiberIncl X x₀ n').comp g.1).HomotopicRel
          ((ganeaFibCofiberIncl X x₀ n').comp ((s'.1.comp (ganeaFibProj X x₀ n')).comp g.1))
          {ganeaFibBasepoint X x₀ (m + 1)} :=
        cofiberFiber_section_homotopicRel_of_mkBase_comp
          (ganeaFibIncl X x₀ m) (ganeaFibIncl_basepoint X x₀ m)
          (ganeaFibProj X x₀ n') (ganeaFibProj_basepoint X x₀ n') s' hs' g hg_comp
      have hres_lhs : (ganeaFibCofiberIncl X x₀ n').comp g.1 =
          ganeaFibIterIncl X x₀ (m + 1) (n' + 1) (by omega) :=
        (ganeaFibIterIncl_succ_right hm1n').symm
      have hres_rhs : (ganeaFibCofiberIncl X x₀ n').comp
          ((s'.1.comp (ganeaFibProj X x₀ n')).comp g.1) =
          ((ganeaFibIterIncl X x₀ k (n' + 1) (by omega)).comp s.1).comp
            (ganeaFibProj X x₀ (m + 1)) := by
        ext c
        simp only [ContinuousMap.comp_apply, s', g, BasedMap.map_apply, ganeaFibProj_iterIncl]
        rw [← ContinuousMap.comp_apply (ganeaFibCofiberIncl X x₀ n'),
          ← ganeaFibIterIncl_succ_right hkn'le]
      rwa [hres_lhs, hres_rhs] at hres

/-- If `s_k` is a stage-`k` Ganea section and `τ` is a stage-`m` Ganea section on `(X, x₀)`,
then for every `n ≥ k + m`, `j_m^n ∘ τ ≃_* j_k^n ∘ s_k` relative to `{x₀}`. -/
theorem ganeaSection_comp_iterIncl_homotopicRel {X : Type u} [TopologicalSpace X] {x₀ : X}
    {k m n : ℕ}
    {s_k : BasedMap X (ganeaFibTotal X x₀ k) x₀ (ganeaFibBasepoint X x₀ k)}
    {τ : BasedMap X (ganeaFibTotal X x₀ m) x₀ (ganeaFibBasepoint X x₀ m)}
    (hs_k : IsGaneaSection X x₀ k s_k) (hτ : IsGaneaSection X x₀ m τ) (h : k + m ≤ n) :
    ((ganeaFibIterIncl X x₀ m n (by omega)).comp τ.1).HomotopicRel
      ((ganeaFibIterIncl X x₀ k n (by omega)).comp s_k.1) {x₀} := by
  have h1 : ((ganeaFibIterIncl X x₀ m n (by omega)).comp τ.1).HomotopicRel
      (((ganeaFibIterIncl X x₀ k n (by omega)).comp s_k.1).comp
        ((ganeaFibProj X x₀ m).comp τ.1)) {x₀} := by
    have hpre := ((ganeaSection_diamond hs_k m n h).precomp τ.1).mono (T := {x₀}) fun x hx ↦ by
      rw [mem_singleton_iff.mp hx]; exact τ.2
    simpa only [ContinuousMap.comp_assoc] using hpre
  have h2 : (((ganeaFibIterIncl X x₀ k n (by omega)).comp s_k.1).comp
        ((ganeaFibProj X x₀ m).comp τ.1)).HomotopicRel
      (((ganeaFibIterIncl X x₀ k n (by omega)).comp s_k.1).comp (ContinuousMap.id X)) {x₀} :=
    ((isGaneaSection_iff X x₀ m τ).mp hτ).comp_continuousMap
      ((ganeaFibIterIncl X x₀ k n (by omega)).comp s_k.1)
  rw [ContinuousMap.comp_id] at h2
  exact h1.trans h2

/-- Factorization corollary of `ganeaSection_diamond`: if `(X, x₀)` has a stage-`k` Ganea section,
then for all `m, n : ℕ` with `k + m ≤ n`, `j_m^n : E_m X → E_n X` factors up to pointed homotopy
through `p_m : E_m X → X`. -/
theorem exists_ganeaFibIterIncl_homotopicRel_comp_proj {X : Type u} [TopologicalSpace X] {x₀ : X}
    {k : ℕ} (hk : HasGaneaSection X x₀ k) (m n : ℕ) (h : k + m ≤ n) :
    ∃ φ : BasedMap X (ganeaFibTotal X x₀ n) x₀ (ganeaFibBasepoint X x₀ n),
      (ganeaFibIterIncl X x₀ m n (by omega)).HomotopicRel
        (φ.1.comp (ganeaFibProj X x₀ m)) {ganeaFibBasepoint X x₀ m} := by
  obtain ⟨s, hs⟩ := hk
  refine ⟨⟨(ganeaFibIterIncl X x₀ k n (by omega)).comp s.1, by simp [s.2]⟩, ?_⟩
  exact ganeaSection_diamond hs m n h

/-- `lsCatENat`-guarded form of `exists_ganeaFibIterIncl_homotopicRel_comp_proj`. -/
theorem exists_ganeaFibIterIncl_homotopicRel_comp_proj_of_lsCatENat_le {X : Type u}
    [TopologicalSpace X] {x₀ : X} {k : ℕ} (hk : lsCatENat X x₀ ≤ k) (m n : ℕ) (h : k + m ≤ n) :
    ∃ φ : BasedMap X (ganeaFibTotal X x₀ n) x₀ (ganeaFibBasepoint X x₀ n),
      (ganeaFibIterIncl X x₀ m n (by omega)).HomotopicRel
        (φ.1.comp (ganeaFibProj X x₀ m)) {ganeaFibBasepoint X x₀ m} :=
  exists_ganeaFibIterIncl_homotopicRel_comp_proj (lsCatENat_le_coe_iff.mp hk) m n h

end GaneaSectionDiamond

/-! ### 4. Non-vacuity and sharpness witnesses on `ℝ` and `Circle` -/

section Witnesses

/-- Nontriviality witness for `coneCoactionAct`: on the reduced mapping cone of
`const Bool PUnit.unit` into `[Nontrivial]` `Circle`, the coaction of
`[Σ(Bool, false), (Circle, 1)]_*` on `const` is nontrivial. -/
theorem exists_coneCoactionAct_const_ne_const_circle :
    ∃ α : PointedHomotopySet (ReducedSuspension Bool false)
        (ReducedSuspension.basepoint false) Circle (1 : Circle),
      PointedHomotopySet.coneCoactionAct (ContinuousMap.const Bool PUnit.unit) rfl α
          (PointedHomotopySet.const
            (ReducedMappingCone (ContinuousMap.const Bool PUnit.unit) rfl)
            (ReducedMappingCone.basepoint _ _) Circle (1 : Circle)) ≠
        PointedHomotopySet.const
          (ReducedMappingCone (ContinuousMap.const Bool PUnit.unit) rfl)
          (ReducedMappingCone.basepoint _ _) Circle (1 : Circle) := by
  let f : C(Bool, PUnit) := ContinuousMap.const Bool PUnit.unit
  have hf : f false = PUnit.unit := rfl
  let α : PointedHomotopySet (ReducedSuspension Bool false)
      (ReducedSuspension.basepoint false) Circle (1 : Circle) :=
    boolReducedSuspensionCircleMulEquivInt.symm (Multiplicative.ofAdd (1 : ℤ))
  refine ⟨α, fun hEq ↦ ?_⟩
  rw [PointedHomotopySet.coneCoactionAct_const] at hEq
  let e : ReducedMappingCone f hf ≃ₜ ReducedSuspension Bool false :=
    ReducedMappingCone.pinchHomeomorphOfUnique f hf
  let eInv : C(ReducedSuspension Bool false, ReducedMappingCone f hf) :=
    ⟨e.symm, e.symm.continuous⟩
  have hinv_bp : eInv (ReducedSuspension.basepoint false) =
      ReducedMappingCone.basepoint f hf := by
    apply e.injective
    rw [show e (eInv (ReducedSuspension.basepoint false)) = e (e.symm _) from rfl,
      e.apply_symm_apply, ReducedMappingCone.pinchHomeomorphOfUnique_apply,
      ReducedMappingCone.pinch_basepoint]
  have hα_const : α = PointedHomotopySet.const (ReducedSuspension Bool false)
      (ReducedSuspension.basepoint false) Circle (1 : Circle) := by
    have hpre := congrArg (PointedHomotopySet.mapLeft eInv hinv_bp) hEq
    rw [PointedHomotopySet.mapLeft_comp, PointedHomotopySet.mapLeft_const] at hpre
    have hcomp : (ReducedMappingCone.pinch f hf).comp eInv =
        ContinuousMap.id (ReducedSuspension Bool false) :=
      ContinuousMap.ext fun s ↦ by
        rw [ContinuousMap.comp_apply, ContinuousMap.id_apply,
          ← ReducedMappingCone.pinchHomeomorphOfUnique_apply f hf]
        exact e.apply_symm_apply s
    have hid := congrFun (PointedHomotopySet.mapLeft_eq_of_homotopicRel
      (e₀ := (ReducedMappingCone.pinch f hf).comp eInv)
      (e₁ := ContinuousMap.id (ReducedSuspension Bool false))
      (w₀ := ReducedSuspension.basepoint false)
      ((ContinuousMap.comp_apply _ _ _).trans
        ((congrArg (ReducedMappingCone.pinch f hf) hinv_bp).trans
          (ReducedMappingCone.pinch_basepoint f hf)))
      rfl (by rw [hcomp]; exact ContinuousMap.HomotopicRel.refl _)) α
    exact (PointedHomotopySet.mapLeft_id α).symm.trans (hid.symm.trans hpre)
  have h1 : (Multiplicative.ofAdd (1 : ℤ) : Multiplicative ℤ) = 1 := by
    have h := congrArg boolReducedSuspensionCircleMulEquivInt hα_const
    rw [PointedHomotopySet.const_eq_one_reducedSuspension, map_one] at h
    exact (boolReducedSuspensionCircleMulEquivInt.apply_symm_apply _).symm.trans h
  exact one_ne_zero (Multiplicative.ofAdd.injective h1)

/-- Positive `[Nontrivial]` witness of `ganeaSection_diamond` on `(ℝ, 0)` with `k = 0`:
for all `m ≤ n`, `j_m^n : E_m ℝ → E_n ℝ` factors up to pointed homotopy through `p_m`. -/
theorem ganeaSection_diamond_real (m n : ℕ) (h : m ≤ n) :
    ∃ φ : BasedMap ℝ (ganeaFibTotal ℝ (0 : ℝ) n) (0 : ℝ) (ganeaFibBasepoint ℝ (0 : ℝ) n),
      (ganeaFibIterIncl ℝ (0 : ℝ) m n h).HomotopicRel
        (φ.1.comp (ganeaFibProj ℝ (0 : ℝ) m)) {ganeaFibBasepoint ℝ (0 : ℝ) m} :=
  exists_ganeaFibIterIncl_homotopicRel_comp_proj hasGaneaSection_real_zero m n (by omega)

/-- Positive `[Nontrivial]` witness of `ganeaSection_diamond` on `(Circle, 1)` with `k = 1`:
for all `m, n : ℕ` with `1 + m ≤ n`, `j_m^n : E_m Circle → E_n Circle` factors up to pointed
homotopy through `p_m`. -/
theorem ganeaSection_diamond_circle (m n : ℕ) (h : 1 + m ≤ n) :
    ∃ φ : BasedMap Circle (ganeaFibTotal Circle (1 : Circle) n) (1 : Circle)
        (ganeaFibBasepoint Circle (1 : Circle) n),
      (ganeaFibIterIncl Circle (1 : Circle) m n (by omega)).HomotopicRel
        (φ.1.comp (ganeaFibProj Circle (1 : Circle) m))
        {ganeaFibBasepoint Circle (1 : Circle) m} :=
  exists_ganeaFibIterIncl_homotopicRel_comp_proj hasGaneaSection_circle_one m n h

/-- Sharpness witness on `(Circle, 1)`: unlike the `k = 0` case (where `E_m X` is
pointed-contractible for every `m`), at stage `m = 1` (where `k + m = 2 > 1 = n`) the identity
`j_1^1 = id_{E_1 Circle}` is not pointed-nullhomotopic. -/
theorem not_id_homotopicRel_const_ganeaFibTotal_circle_one :
    ¬ (ContinuousMap.id (ganeaFibTotal Circle (1 : Circle) 1)).HomotopicRel
        (ContinuousMap.const (ganeaFibTotal Circle (1 : Circle) 1)
          (ganeaFibBasepoint Circle (1 : Circle) 1))
        {ganeaFibBasepoint Circle (1 : Circle) 1} := by
  intro hnull
  obtain ⟨s, hs⟩ := hasGaneaSection_circle_one
  rw [isGaneaSection_iff] at hs
  have h1 : ((ganeaFibProj Circle (1 : Circle) 1).comp s.1).HomotopicRel
      (ContinuousMap.const Circle (1 : Circle)) {1} := by
    have hcomp := ((hnull.comp_continuousMap (ganeaFibProj Circle (1 : Circle) 1)).precomp
      s.1).mono (T := {(1 : Circle)}) fun z hz ↦ by
        rw [mem_singleton_iff.mp hz]; exact s.2
    have hl : ((ganeaFibProj Circle (1 : Circle) 1).comp (ContinuousMap.id _)).comp s.1 =
        (ganeaFibProj Circle (1 : Circle) 1).comp s.1 := by ext z; rfl
    have hr : ((ganeaFibProj Circle (1 : Circle) 1).comp
        (ContinuousMap.const _ (ganeaFibBasepoint Circle (1 : Circle) 1))).comp s.1 =
        ContinuousMap.const Circle (1 : Circle) := by
      ext z; simp
    rwa [hl, hr] at hcomp
  exact not_hasGaneaSection_circle_zero
    ((hasGaneaSection_zero_iff_id_homotopicRel_const Circle (1 : Circle)).mpr (hs.symm.trans h1))

end Witnesses

end TauCeti

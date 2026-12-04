module

public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.PuncturedSphereGen
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.PuncturedSphereNull

import PaperLib.Topology.Homeomorph.Homogeneous
import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-!
# Pointed Braid-Twist Generation on the Punctured Sphere

Proves `TopologicalSpace.exists_product_braidTwists_isotopic_rel_centers` for all `N : ℕ`:
every orientation-preserving self-homeomorphism `g : OnePoint ℂ ≃ₜ OnePoint ℂ` fixing
`OnePoint.infty` and every `puncturedSphereDisk k.1` (`k : Fin N`) pointwise factors as
`g = W * Φ.finalHomeomorph` (equivalently `Φ.finalHomeomorph = W⁻¹ * g`) where `W` is a product
of braid Dehn twists `braidTwistHomeomorph` and `Φ` fixes `OnePoint.infty` and all centers
`puncturedSphereCenter k.1` pointwise throughout `I`.

## Main declarations

- `TopologicalSpace.mem_braidTwistSubgroup_fixes_infty_and_disks`
- `TopologicalSpace.exists_product_braidTwists_isotopic_rel_centers`
-/

public section

noncomputable section

open Metric Set Topology Complex Function
open scoped OnePoint unitInterval

namespace TopologicalSpace

/-- Every element of the braid-twist subgroup of `OnePoint ℂ` fixes `OnePoint.infty` and
fixes every `puncturedSphereDisk k.1` pointwise. -/
theorem mem_braidTwistSubgroup_fixes_infty_and_disks (N : ℕ)
    {W : OnePoint ℂ ≃ₜ OnePoint ℂ}
    (hW : W ∈ Subgroup.closure
      {h : OnePoint ℂ ≃ₜ OnePoint ℂ | ∃ (j n : Fin N) (hjn : j < n),
        h = braidTwistHomeomorph N j n hjn}) :
    W OnePoint.infty = OnePoint.infty ∧
      ∀ (k : Fin N) (x : OnePoint ℂ), x ∈ puncturedSphereDisk k.1 → W x = x := by
  induction hW using Subgroup.closure_induction with
  | mem h hh =>
    rcases hh with ⟨j, n, hjn, rfl⟩
    have hfix := braidTwistHomeomorph_fixes_disks N j n hjn
    exact ⟨hfix.2, fun k x hx => hfix.1 x (Set.mem_iUnion.mpr ⟨k, hx⟩)⟩
  | one => exact ⟨rfl, fun _ _ _ => rfl⟩
  | mul g₁ g₂ _ _ ih₁ ih₂ =>
    refine ⟨?_, fun k x hx => ?_⟩
    · rw [Homeomorph.mul_apply, ih₂.1, ih₁.1]
    · rw [Homeomorph.mul_apply, ih₂.2 k x hx, ih₁.2 k x hx]
  | inv g _ ih =>
    refine ⟨g.injective ?_, fun k x hx => g.injective ?_⟩
    · change g (g.symm OnePoint.infty) = g OnePoint.infty
      rw [g.apply_symm_apply, ih.1]
    · change g (g.symm x) = g x
      rw [g.apply_symm_apply, ih.2 k x hx]

private lemma trace_trans_isotopy_homotopic_noInfty {X : Type*} [TopologicalSpace X]
    {S : Set X} {x₀ : ↥S} (Φ Ψ : TauCeti.AmbientIsotopy X)
    (hΦ_mem : ∀ t : I, Φ.toContinuousMap (t, x₀.1) ∈ S)
    (hΨ_mem : ∀ (t : I) {y : X}, y ∈ S → Ψ.toContinuousMap (t, y) ∈ S)
    (hΦ_fin : Φ.finalHomeomorph x₀.1 = x₀.1)
    (hΨ_fin : Ψ.finalHomeomorph x₀.1 = x₀.1) :
    Path.Homotopic
      ({ toFun := fun t => ⟨(Φ.trans Ψ).toContinuousMap (t, x₀.1),
           (TauCeti.AmbientIsotopy.trans_apply Φ Ψ (t, x₀.1)).symm ▸ hΨ_mem t (hΦ_mem t)⟩
         continuous_toFun :=
           ((Φ.trans Ψ).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
         source' := Subtype.ext (by simp)
         target' := Subtype.ext (by
           dsimp only
           rw [TauCeti.AmbientIsotopy.trans_apply,
             show Φ.toContinuousMap (1, x₀.1) = x₀.1 by
               rw [← TauCeti.AmbientIsotopy.final_apply,
                 ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hΦ_fin],
             ← TauCeti.AmbientIsotopy.final_apply,
             ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hΨ_fin]) } : Path x₀ x₀)
      (({ toFun := fun t => ⟨Φ.toContinuousMap (t, x₀.1), hΦ_mem t⟩
          continuous_toFun :=
            (Φ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
          source' := Subtype.ext (Φ.map_zero_left x₀.1)
          target' := Subtype.ext (by
            dsimp only
            rw [← TauCeti.AmbientIsotopy.final_apply,
              ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hΦ_fin]) } : Path x₀ x₀).trans
        { toFun := fun t => ⟨Ψ.toContinuousMap (t, x₀.1), hΨ_mem t x₀.2⟩
          continuous_toFun :=
            (Ψ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
          source' := Subtype.ext (Ψ.map_zero_left x₀.1)
          target' := Subtype.ext (by
            dsimp only
            rw [← TauCeti.AmbientIsotopy.final_apply,
              ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hΨ_fin]) }) := by
  let sFun : I × I → I := fun q =>
    ⟨(1 - (q.1 : ℝ)) * (q.2 : ℝ) + (q.1 : ℝ) * max 0 (2 * (q.2 : ℝ) - 1),
      by nlinarith [q.1.2.1, q.1.2.2, q.2.2.1, q.2.2.2, le_max_left (0 : ℝ) (2 * (q.2 : ℝ) - 1)],
      by
        have hm : max (0 : ℝ) (2 * (q.2 : ℝ) - 1) ≤ 1 := max_le zero_le_one (by linarith [q.2.2.2])
        nlinarith [q.1.2.1, q.1.2.2, q.2.2.1, q.2.2.2]⟩
  let tFun : I × I → I := fun q =>
    ⟨(1 - (q.1 : ℝ)) * (q.2 : ℝ) + (q.1 : ℝ) * min 1 (2 * (q.2 : ℝ)),
      by
        have hm : 0 ≤ min (1 : ℝ) (2 * (q.2 : ℝ)) := le_min zero_le_one (by linarith [q.2.2.1])
        nlinarith [q.1.2.1, q.1.2.2, q.2.2.1, q.2.2.2],
      by nlinarith [q.1.2.1, q.1.2.2, q.2.2.1, q.2.2.2, min_le_left (1 : ℝ) (2 * (q.2 : ℝ))]⟩
  have hs_cont : Continuous sFun := Continuous.subtype_mk (by fun_prop) _
  have ht_cont : Continuous tFun := Continuous.subtype_mk (by fun_prop) _
  let pΦ : Path x₀ x₀ :=
    { toFun := fun t => ⟨Φ.toContinuousMap (t, x₀.1), hΦ_mem t⟩
      continuous_toFun :=
        (Φ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
      source' := Subtype.ext (Φ.map_zero_left x₀.1)
      target' := Subtype.ext (by
        dsimp only
        rw [← TauCeti.AmbientIsotopy.final_apply,
          ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hΦ_fin]) }
  let pΨ : Path x₀ x₀ :=
    { toFun := fun t => ⟨Ψ.toContinuousMap (t, x₀.1), hΨ_mem t x₀.2⟩
      continuous_toFun :=
        (Ψ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
      source' := Subtype.ext (Ψ.map_zero_left x₀.1)
      target' := Subtype.ext (by
        dsimp only
        rw [← TauCeti.AmbientIsotopy.final_apply,
          ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hΨ_fin]) }
  refine ⟨{
    toFun := fun q => ⟨Ψ.toContinuousMap (sFun q, Φ.toContinuousMap (tFun q, x₀.1)),
      hΨ_mem (sFun q) (hΦ_mem (tFun q))⟩
    continuous_toFun :=
      (Ψ.continuous.comp (hs_cont.prodMk (Φ.continuous.comp
        (ht_cont.prodMk continuous_const)))).subtype_mk _
    map_zero_left := fun u => Subtype.ext <| by
      have hs0 : sFun (0, u) = u := Subtype.ext (by simp [sFun])
      have ht0 : tFun (0, u) = u := Subtype.ext (by simp [tFun])
      change Ψ.toContinuousMap (sFun (0, u), Φ.toContinuousMap (tFun (0, u), x₀.1)) =
        (Φ.trans Ψ).toContinuousMap (u, x₀.1)
      rw [hs0, ht0, TauCeti.AmbientIsotopy.trans_apply]
    map_one_left := fun u => Subtype.ext <| by
      change Ψ.toContinuousMap (sFun (1, u), Φ.toContinuousMap (tFun (1, u), x₀.1)) =
        ((pΦ.trans pΨ : Path x₀ x₀) u : X)
      rw [Path.trans_apply]
      split_ifs with hu
      · have hs1 : sFun (1, u) = 0 := Subtype.ext (by
          simp [sFun, max_eq_left (by linarith : 2 * (u : ℝ) - 1 ≤ 0)])
        have ht1 : (tFun (1, u) : ℝ) = 2 * (u : ℝ) := by
          simp [tFun, min_eq_right (by linarith : 2 * (u : ℝ) ≤ 1)]
        rw [hs1, Ψ.map_zero_left]
        change Φ.toContinuousMap (tFun (1, u), x₀.1) = Φ.toContinuousMap (⟨2 * (u : ℝ), _⟩, x₀.1)
        congr 1; exact Prod.ext (Subtype.ext ht1) rfl
      · have ht1 : tFun (1, u) = 1 := Subtype.ext (by
          simp [tFun, min_eq_left (by linarith : 1 ≤ 2 * (u : ℝ))])
        have hs1 : (sFun (1, u) : ℝ) = 2 * (u : ℝ) - 1 := by
          simp [sFun, max_eq_right (by linarith : 0 ≤ 2 * (u : ℝ) - 1)]
        rw [ht1, ← TauCeti.AmbientIsotopy.final_apply,
          ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hΦ_fin]
        change Ψ.toContinuousMap (sFun (1, u), x₀.1) =
          Ψ.toContinuousMap (⟨2 * (u : ℝ) - 1, _⟩, x₀.1)
        congr 1; exact Prod.ext (Subtype.ext hs1) rfl
    prop' := fun s u hu => by
      rcases hu with rfl | rfl
      · apply Subtype.ext
        have hs0 : sFun (s, 0) = 0 := Subtype.ext (by simp [sFun])
        have ht0 : tFun (s, 0) = 0 := Subtype.ext (by simp [tFun])
        change Ψ.toContinuousMap (sFun (s, 0), Φ.toContinuousMap (tFun (s, 0), x₀.1)) =
          (Φ.trans Ψ).toContinuousMap (0, x₀.1)
        rw [hs0, ht0, TauCeti.AmbientIsotopy.trans_apply]
      · apply Subtype.ext
        have hs1 : sFun (s, 1) = 1 := Subtype.ext (by simp [sFun]; ring)
        have ht1 : tFun (s, 1) = 1 := Subtype.ext (by simp [tFun])
        change Ψ.toContinuousMap (sFun (s, 1), Φ.toContinuousMap (tFun (s, 1), x₀.1)) =
          (Φ.trans Ψ).toContinuousMap (1, x₀.1)
        rw [hs1, ht1, TauCeti.AmbientIsotopy.trans_apply] }⟩

private lemma center_mem_sphereComplNoInfty (m : ℕ) :
    puncturedSphereCenter m ∈ sphereComplNoInfty m := by
  rw [mem_sphereComplNoInfty_iff]
  exact ⟨puncturedSphereCenter_ne_infty m,
    fun k hk => k.2.ne (puncturedSphereCenter_injective hk).symm⟩

private lemma braidTrace_mem_sphereComplNoInfty {N m : ℕ} (hm : m < N) (j : Fin m) (t : I) :
    braidTraceSphereLoop N ⟨j.1, j.2.trans hm⟩ ⟨m, hm⟩ (Fin.mk_lt_mk.mpr j.2) t ∈
      sphereComplNoInfty m := by
  rw [braidTraceSphereLoop_apply, mem_sphereComplNoInfty_iff]
  let Ψ := braidTwistIsotopy N ⟨j.1, j.2.trans hm⟩ ⟨m, hm⟩ (Fin.mk_lt_mk.mpr j.2)
  refine ⟨fun hinf => puncturedSphereCenter_ne_infty m
    ((Ψ.isHomeomorph_apply t).injective
      (hinf.trans (braidTwistIsotopy_fixes_infty _ _ _ _ t).symm)),
    fun k hk => ?_⟩
  have hkm : (⟨k.1, k.2.trans hm⟩ : Fin N) ≠ ⟨m, hm⟩ := fun h => k.2.ne (congrArg Fin.val h)
  have hfix := braidTwistIsotopy_fixes_center N ⟨j.1, j.2.trans hm⟩ ⟨m, hm⟩
    ⟨k.1, k.2.trans hm⟩ (Fin.mk_lt_mk.mpr j.2) hkm t
  exact k.2.ne (puncturedSphereCenter_injective
    ((Ψ.isHomeomorph_apply t).injective (hk.trans hfix.symm))).symm

private lemma exists_braidTwist_isotopy_with_pi1_class_noInfty {N m : ℕ} (hm : m < N)
    (g : FundamentalGroup ↥(sphereComplNoInfty m)
      ⟨puncturedSphereCenter m, center_mem_sphereComplNoInfty m⟩) :
    ∃ (W : OnePoint ℂ ≃ₜ OnePoint ℂ) (Ψ : TauCeti.AmbientIsotopy (OnePoint ℂ)),
      W ∈ Subgroup.closure {f : OnePoint ℂ ≃ₜ OnePoint ℂ |
        ∃ (j n : Fin N) (hjn : j < n), f = braidTwistHomeomorph N j n hjn} ∧
      Ψ.finalHomeomorph = W ∧
      (∀ t : I, Ψ.toContinuousMap (t, OnePoint.infty) = OnePoint.infty) ∧
      (∀ (t : I) (k : Fin N), k.1 < m →
        Ψ.toContinuousMap (t, puncturedSphereCenter k.1) = puncturedSphereCenter k.1) ∧
      ∃ (hmem : ∀ t : I, Ψ.toContinuousMap (t, puncturedSphereCenter m) ∈ sphereComplNoInfty m)
        (hfin_p : Ψ.finalHomeomorph (puncturedSphereCenter m) = puncturedSphereCenter m),
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ({ toFun := fun t => ⟨Ψ.toContinuousMap (t, puncturedSphereCenter m), hmem t⟩
             continuous_toFun :=
               (Ψ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
             source' := Subtype.ext (Ψ.map_zero_left _)
             target' := Subtype.ext (by
               dsimp only
               rw [← TauCeti.AmbientIsotopy.final_apply,
                 ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hfin_p]) } :
            Path ⟨puncturedSphereCenter m, center_mem_sphereComplNoInfty m⟩ _)) = g := by
  let pm : ↥(sphereComplNoInfty m) := ⟨puncturedSphereCenter m, center_mem_sphereComplNoInfty m⟩
  let S_tw : Set (OnePoint ℂ ≃ₜ OnePoint ℂ) := {f : OnePoint ℂ ≃ₜ OnePoint ℂ |
    ∃ (j n : Fin N) (hjn : j < n), f = braidTwistHomeomorph N j n hjn}
  have hgen := pi1_compl_insert_infty_fin_centers_generated (N := N) hm
  have hg_mem : g ∈ Subgroup.closure (Set.range fun j : Fin m =>
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((braidTraceSphereLoop N ⟨j.1, j.2.trans hm⟩ ⟨m, hm⟩ (Fin.mk_lt_mk.mpr j.2)).codRestrict
          (braidTrace_mem_sphereComplNoInfty hm j) : Path pm pm))) := by
    rw [hgen]; trivial
  clear hgen
  induction hg_mem using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    let Ψ := braidTwistIsotopy N ⟨j.1, j.2.trans hm⟩ ⟨m, hm⟩ (Fin.mk_lt_mk.mpr j.2)
    have hfinΨ : Ψ.finalHomeomorph (puncturedSphereCenter m) = puncturedSphereCenter m := by
      rw [braidTwistIsotopy_finalHomeomorph]
      exact (braidTwistHomeomorph_fixes_disks N ⟨j.1, j.2.trans hm⟩ ⟨m, hm⟩
        (Fin.mk_lt_mk.mpr j.2)).1 _
        (Set.mem_iUnion.mpr ⟨⟨m, hm⟩, mem_puncturedSphereDisk_center m⟩)
    refine ⟨braidTwistHomeomorph N ⟨j.1, j.2.trans hm⟩ ⟨m, hm⟩ (Fin.mk_lt_mk.mpr j.2), Ψ,
      Subgroup.subset_closure ⟨⟨j.1, j.2.trans hm⟩, ⟨m, hm⟩, Fin.mk_lt_mk.mpr j.2, rfl⟩,
      braidTwistIsotopy_finalHomeomorph _ _ _ _,
      fun t => braidTwistIsotopy_fixes_infty _ _ _ _ t, fun t k hk => ?_,
      fun t => (braidTraceSphereLoop_apply _ _ _ _ _).symm ▸
        braidTrace_mem_sphereComplNoInfty hm j t,
      hfinΨ, ?_⟩
    · have hkm : k ≠ ⟨m, hm⟩ := fun h => hk.ne (congrArg Fin.val h)
      exact braidTwistIsotopy_fixes_center _ _ _ k _ hkm t
    · refine congrArg FundamentalGroup.fromPath (congrArg Path.Homotopic.Quotient.mk ?_)
      ext t
      change Ψ.toContinuousMap (t, puncturedSphereCenter m) =
        ((braidTraceSphereLoop N ⟨j.1, j.2.trans hm⟩ ⟨m, hm⟩
          (Fin.mk_lt_mk.mpr j.2)).codRestrict (x := pm) (y := pm)
          (braidTrace_mem_sphereComplNoInfty hm j) t : OnePoint ℂ)
      rw [Path.codRestrict_coe, braidTraceSphereLoop_apply]
  | one =>
    refine ⟨1, TauCeti.AmbientIsotopy.refl _, (Subgroup.closure S_tw).one_mem,
      TauCeti.AmbientIsotopy.finalHomeomorph_refl,
      fun t => TauCeti.AmbientIsotopy.refl_apply (t, OnePoint.infty),
      fun t k _ => TauCeti.AmbientIsotopy.refl_apply (t, puncturedSphereCenter k.1),
      fun t => by rw [TauCeti.AmbientIsotopy.refl_apply (t, pm.1)]; exact pm.2,
      by rw [TauCeti.AmbientIsotopy.finalHomeomorph_refl]; rfl, ?_⟩
    exact congrArg FundamentalGroup.fromPath (congrArg Path.Homotopic.Quotient.mk
      (by ext t; exact TauCeti.AmbientIsotopy.refl_apply (t, pm.1)))
  | mul x y _ _ ihx ihy =>
    obtain ⟨dx, Ψx, hdx, hfinx, hinfx, hfixx, hmemx, hfinpx, hpx⟩ := ihx
    obtain ⟨dy, Ψy, hdy, hfiny, hinfy, hfixy, hmemy, hfinpy, hpy⟩ := ihy
    have hfin_comp : (Ψy.trans Ψx).finalHomeomorph (puncturedSphereCenter m) =
        puncturedSphereCenter m := by
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans, Homeomorph.trans_apply,
        hfinpy, hfinpx]
    have hΨx_mem : ∀ (t : I) {z : OnePoint ℂ}, z ∈ sphereComplNoInfty m →
        Ψx.toContinuousMap (t, z) ∈ sphereComplNoInfty m := fun t z hz => by
      rw [mem_sphereComplNoInfty_iff] at hz ⊢
      refine ⟨fun hinf => hz.1 ((Ψx.isHomeomorph_apply t).injective (hinf.trans (hinfx t).symm)),
        fun k hk => ?_⟩
      have hfix := hfixx t ⟨k.1, k.2.trans hm⟩ k.2
      exact hz.2 k ((Ψx.isHomeomorph_apply t).injective (hk.trans hfix.symm))
    refine ⟨dx * dy, Ψy.trans Ψx,
      @Subgroup.mul_mem _ _ (Subgroup.closure _) _ _ hdx hdy, ?_,
      fun t => by rw [TauCeti.AmbientIsotopy.trans_apply, hinfy t, hinfx t],
      fun t k hk => by rw [TauCeti.AmbientIsotopy.trans_apply, hfixy t k hk, hfixx t k hk],
      fun t => (TauCeti.AmbientIsotopy.trans_apply Ψy Ψx (t, pm.1)).symm ▸
        hΨx_mem t (hmemy t),
      hfin_comp, ?_⟩
    · rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans, hfinx, hfiny]; rfl
    · have hhom := trace_trans_isotopy_homotopic_noInfty (x₀ := pm) Ψy Ψx hmemy hΨx_mem
        hfinpy hfinpx
      rw [← hpx, ← hpy, FundamentalGroup.mul_def]
      refine congrArg FundamentalGroup.fromPath ?_
      exact (Path.Homotopic.Quotient.eq.mpr hhom).trans (Path.Homotopic.Quotient.mk_trans _ _)
  | inv x _ ihx =>
    obtain ⟨dx, Ψx, hdx, hfinx, hinfx, hfixx, hmemx, hfinpx, hpx⟩ := ihx
    have hinv_inf : ∀ t : I, Ψx.symm.toContinuousMap (t, OnePoint.infty) = OnePoint.infty :=
      fun t => (Ψx.isHomeomorph_apply t).injective <| by
        rw [TauCeti.AmbientIsotopy.apply_symm_apply_slice, hinfx t]
    have hΨx_inv_mem : ∀ (t : I) {z : OnePoint ℂ}, z ∈ sphereComplNoInfty m →
        Ψx.symm.toContinuousMap (t, z) ∈ sphereComplNoInfty m := fun t z hz => by
      rw [mem_sphereComplNoInfty_iff] at hz ⊢
      refine ⟨fun hinf => hz.1 (by
        have h2 := congrArg (fun u => Ψx.toContinuousMap (t, u)) hinf
        rwa [TauCeti.AmbientIsotopy.apply_symm_apply_slice, hinfx t] at h2), fun k hk => ?_⟩
      have hfix := hfixx t ⟨k.1, k.2.trans hm⟩ k.2
      have h2 := congrArg (fun u => Ψx.toContinuousMap (t, u)) hk
      rw [TauCeti.AmbientIsotopy.apply_symm_apply_slice, hfix] at h2
      exact hz.2 k h2
    have hfin_symm : Ψx.symm.finalHomeomorph (puncturedSphereCenter m) =
        puncturedSphereCenter m := by
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_symm]
      exact Ψx.finalHomeomorph.symm_apply_eq.mpr hfinpx.symm
    refine ⟨dx⁻¹, Ψx.symm, @Subgroup.inv_mem _ _ (Subgroup.closure _) _ hdx,
      ?_, hinv_inf, fun t k hk => ?_,
      fun t => hΨx_inv_mem t pm.2, hfin_symm, ?_⟩
    · rw [TauCeti.AmbientIsotopy.finalHomeomorph_symm, hfinx]; rfl
    · exact (Ψx.isHomeomorph_apply t).injective <| by
        rw [TauCeti.AmbientIsotopy.apply_symm_apply_slice, hfixx t k hk]
    · have hΨx_mem : ∀ (t : I) {z : OnePoint ℂ}, z ∈ sphereComplNoInfty m →
          Ψx.toContinuousMap (t, z) ∈ sphereComplNoInfty m := fun t z hz => by
        rw [mem_sphereComplNoInfty_iff] at hz ⊢
        refine ⟨fun hinf => hz.1 ((Ψx.isHomeomorph_apply t).injective (hinf.trans (hinfx t).symm)),
          fun k hk => ?_⟩
        have hfix := hfixx t ⟨k.1, k.2.trans hm⟩ k.2
        exact hz.2 k ((Ψx.isHomeomorph_apply t).injective (hk.trans hfix.symm))
      have hhom := trace_trans_isotopy_homotopic_noInfty (x₀ := pm) Ψx.symm Ψx
        (fun t => hΨx_inv_mem t pm.2) hΨx_mem hfin_symm hfinpx
      have hrefl : ({
          toFun := fun t => ⟨(Ψx.symm.trans Ψx).toContinuousMap (t, pm.1),
            (TauCeti.AmbientIsotopy.trans_apply Ψx.symm Ψx (t, pm.1)).symm ▸
              hΨx_mem t (hΨx_inv_mem t pm.2)⟩
          continuous_toFun :=
            ((Ψx.symm.trans Ψx).continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk
              _
          source' := Subtype.ext (by simp)
          target' := Subtype.ext (by
            dsimp only
            rw [TauCeti.AmbientIsotopy.trans_apply,
              TauCeti.AmbientIsotopy.apply_symm_apply_slice]) } :
          Path pm pm) = Path.refl pm := by
        ext t
        change (Ψx.symm.trans Ψx).toContinuousMap (t, pm.1) = pm.1
        rw [TauCeti.AmbientIsotopy.trans_apply, TauCeti.AmbientIsotopy.apply_symm_apply_slice]
      have hmul_eq : x * FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ({ toFun := fun t => ⟨Ψx.symm.toContinuousMap (t, pm.1), hΨx_inv_mem t pm.2⟩
             continuous_toFun :=
               (Ψx.symm.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
             source' := Subtype.ext (Ψx.symm.map_zero_left pm.1)
             target' := Subtype.ext (by
               dsimp only
               rw [← TauCeti.AmbientIsotopy.final_apply,
                 ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hfin_symm]) } :
            Path pm pm)) = 1 := by
        rw [← hpx, FundamentalGroup.mul_def, FundamentalGroup.one_def]
        refine congrArg FundamentalGroup.fromPath ?_
        rw [← Path.Homotopic.Quotient.mk_trans]
        exact (Path.Homotopic.Quotient.eq.mpr hhom).symm.trans
          (congrArg Path.Homotopic.Quotient.mk hrefl)
      exact eq_inv_of_mul_eq_one_right hmul_eq

/-- Every orientation-preserving self-homeomorphism `g` of `OnePoint ℂ` fixing `OnePoint.infty`
and every disjoint standard disk `puncturedSphereDisk k.1` (`k : Fin N`) pointwise factors as
`Φ.finalHomeomorph = W⁻¹ * g`, where `W` lies in the subgroup generated by the braid Dehn twists
`braidTwistHomeomorph` and `Φ : TauCeti.AmbientIsotopy (OnePoint ℂ)` fixes `OnePoint.infty` and
every center `puncturedSphereCenter k.1` (`k : Fin N`) pointwise for all `t ∈ I`. -/
theorem exists_product_braidTwists_isotopic_rel_centers (N : ℕ)
    (g : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hg_orient : g ∈ Homeomorph.isotopyIdentitySubgroup (OnePoint ℂ))
    (hg_inf : g OnePoint.infty = OnePoint.infty)
    (hg_disks : ∀ (k : Fin N) (x : OnePoint ℂ), x ∈ puncturedSphereDisk k.1 → g x = x) :
    ∃ (W : OnePoint ℂ ≃ₜ OnePoint ℂ) (Φ : TauCeti.AmbientIsotopy (OnePoint ℂ)),
      W ∈ Subgroup.closure
        {h : OnePoint ℂ ≃ₜ OnePoint ℂ | ∃ (j n : Fin N) (hjn : j < n),
          h = braidTwistHomeomorph N j n hjn} ∧
      Φ.finalHomeomorph = W⁻¹ * g ∧
      (∀ t : I, Φ.toContinuousMap (t, OnePoint.infty) = OnePoint.infty) ∧
      (∀ (k : Fin N) (t : I),
        Φ.toContinuousMap (t, puncturedSphereCenter k.1) = puncturedSphereCenter k.1) := by
  classical
  let S_tw : Set (OnePoint ℂ ≃ₜ OnePoint ℂ) := {h : OnePoint ℂ ≃ₜ OnePoint ℂ |
    ∃ (j n : Fin N) (hjn : j < n), h = braidTwistHomeomorph N j n hjn}
  have hstep : ∀ m : ℕ, m ≤ N →
      ∃ (W : OnePoint ℂ ≃ₜ OnePoint ℂ) (Φ : TauCeti.AmbientIsotopy (OnePoint ℂ)),
        W ∈ Subgroup.closure S_tw ∧
        Φ.finalHomeomorph = W⁻¹ * g ∧
        (∀ t : I, Φ.toContinuousMap (t, OnePoint.infty) = OnePoint.infty) ∧
        (∀ (k : Fin N) (t : I), k.1 < m →
          Φ.toContinuousMap (t, puncturedSphereCenter k.1) = puncturedSphereCenter k.1) := by
    intro m hmN
    induction m with
    | zero =>
      obtain ⟨Φ₀, hΦ₀_fin, hΦ₀_inf⟩ :=
        mem_isotopyFixInfty_of_fix_infty_orient_one g hg_inf hg_orient
      refine ⟨1, Φ₀, (Subgroup.closure S_tw).one_mem, ?_, hΦ₀_inf,
        fun _ _ hk => absurd hk (by omega)⟩
      rw [hΦ₀_fin, inv_one, one_mul]
    | succ m ih =>
      obtain ⟨W₀, Φ₀, hW₀, heq₀, hinf₀, hfix₀⟩ := ih (Nat.le_of_succ_le hmN)
      have hm_lt : m < N := hmN
      let pm : ↥(sphereComplNoInfty m) :=
        ⟨puncturedSphereCenter m, center_mem_sphereComplNoInfty m⟩
      have hΦ₀_mem : ∀ t : I, Φ₀.toContinuousMap (t, pm.1) ∈ sphereComplNoInfty m := fun t => by
        rw [mem_sphereComplNoInfty_iff]
        refine ⟨fun hinf => puncturedSphereCenter_ne_infty m
          ((Φ₀.isHomeomorph_apply t).injective (hinf.trans (hinf₀ t).symm)), fun k hk => ?_⟩
        have hfixk := hfix₀ ⟨k.1, k.2.trans hm_lt⟩ t k.2
        exact k.2.ne (puncturedSphereCenter_injective
          ((Φ₀.isHomeomorph_apply t).injective (hk.trans hfixk.symm))).symm
      have hW₀_disks := (mem_braidTwistSubgroup_fixes_infty_and_disks N hW₀).2
      have hΦ₀_fin_pm : Φ₀.finalHomeomorph pm.1 = pm.1 := by
        rw [heq₀, Homeomorph.mul_apply,
          hg_disks ⟨m, hm_lt⟩ pm.1 (mem_puncturedSphereDisk_center m)]
        exact (Homeomorph.symm_apply_eq W₀).mpr
          (hW₀_disks ⟨m, hm_lt⟩ pm.1 (mem_puncturedSphereDisk_center m)).symm
      let γ₀ : Path pm pm :=
        { toFun := fun t => ⟨Φ₀.toContinuousMap (t, pm.1), hΦ₀_mem t⟩
          continuous_toFun :=
            (Φ₀.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
          source' := Subtype.ext (Φ₀.map_zero_left pm.1)
          target' := Subtype.ext (by
            dsimp only
            rw [← TauCeti.AmbientIsotopy.final_apply,
              ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hΦ₀_fin_pm]) }
      let c : FundamentalGroup ↥(sphereComplNoInfty m) pm :=
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₀))⁻¹
      obtain ⟨W₁, Ψ₁, hW₁, hW₁_fin, hΨ₁_inf, hΨ₁_fix, hΨ₁_mem, hΨ₁_fin_pm, hΨ₁_pi1⟩ :=
        exists_braidTwist_isotopy_with_pi1_class_noInfty (N := N) hm_lt c
      change W₁ ∈ Subgroup.closure S_tw at hW₁
      have hΨ₁_compl : ∀ (t : I) {z : OnePoint ℂ}, z ∈ sphereComplNoInfty m →
          Ψ₁.toContinuousMap (t, z) ∈ sphereComplNoInfty m := fun t z hz => by
        rw [mem_sphereComplNoInfty_iff] at hz ⊢
        refine ⟨fun hinf =>
          hz.1 ((Ψ₁.isHomeomorph_apply t).injective (hinf.trans (hΨ₁_inf t).symm)),
          fun k hk => ?_⟩
        have hfixk := hΨ₁_fix t ⟨k.1, k.2.trans hm_lt⟩ k.2
        exact hz.2 k ((Ψ₁.isHomeomorph_apply t).injective (hk.trans hfixk.symm))
      let Φ₁ := Φ₀.trans Ψ₁
      have hΦ₁_mem : ∀ t : I, Φ₁.toContinuousMap (t, pm.1) ∈ sphereComplNoInfty m :=
        fun t => (TauCeti.AmbientIsotopy.trans_apply Φ₀ Ψ₁ (t, pm.1)).symm ▸
          hΨ₁_compl t (hΦ₀_mem t)
      have hΦ₁_fin_pm : Φ₁.finalHomeomorph pm.1 = pm.1 := by
        rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans, Homeomorph.trans_apply,
          hΦ₀_fin_pm, hΨ₁_fin_pm]
      let γ₁ : Path pm pm :=
        { toFun := fun t => ⟨Φ₁.toContinuousMap (t, pm.1), hΦ₁_mem t⟩
          continuous_toFun :=
            (Φ₁.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
          source' := Subtype.ext (Φ₁.map_zero_left pm.1)
          target' := Subtype.ext (by
            dsimp only
            rw [← TauCeti.AmbientIsotopy.final_apply,
              ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hΦ₁_fin_pm]) }
      have hγ₁_hom : Path.Homotopic γ₁ (Path.refl pm) := by
        have hhom := trace_trans_isotopy_homotopic_noInfty Φ₀ Ψ₁ hΦ₀_mem hΨ₁_compl hΦ₀_fin_pm
          hΨ₁_fin_pm
        have hq : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁) = 1 := by
          let γΨ : Path pm pm :=
            { toFun := fun t => ⟨Ψ₁.toContinuousMap (t, pm.1), hΨ₁_mem t⟩
              continuous_toFun :=
                (Ψ₁.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
              source' := Subtype.ext (Ψ₁.map_zero_left pm.1)
              target' := Subtype.ext (by
                dsimp only
                rw [← TauCeti.AmbientIsotopy.final_apply,
                  ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hΨ₁_fin_pm]) }
          have hq' : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₁) =
              FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γΨ) *
                FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ₀) := by
            rw [FundamentalGroup.mul_def]
            refine congrArg FundamentalGroup.fromPath ?_
            exact (Path.Homotopic.Quotient.eq.mpr hhom).trans
              (Path.Homotopic.Quotient.mk_trans _ _)
          rw [hq', hΨ₁_pi1]; dsimp [c]; group
        exact Path.Homotopic.Quotient.exact (by
          simpa [FundamentalGroup.one_def] using congrArg FundamentalGroup.toPath hq)
      let F : Finset (OnePoint ℂ) :=
        insert OnePoint.infty (Finset.univ.image fun k : Fin m => puncturedSphereCenter k.1)
      have hpm_F : pm.1 ∉ F := by
        intro hmem
        rcases Finset.mem_insert.mp hmem with hinf | himg
        · exact puncturedSphereCenter_ne_infty m hinf
        · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp himg
          exact k.2.ne (puncturedSphereCenter_injective hk)
      have hΦ₁_F : ∀ (t : I) (x : OnePoint ℂ), x ∈ F → Φ₁.toContinuousMap (t, x) = x := by
        intro t x hx
        rcases Finset.mem_insert.mp hx with rfl | himg
        · rw [TauCeti.AmbientIsotopy.trans_apply, hinf₀ t, hΨ₁_inf t]
        · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp himg
          rw [TauCeti.AmbientIsotopy.trans_apply, hfix₀ ⟨k.1, k.2.trans hm_lt⟩ t k.2,
            hΨ₁_fix t ⟨k.1, k.2.trans hm_lt⟩ k.2]
      let eFC : ↥(sphereComplNoInfty m) ≃ₜ ↥((F : Set (OnePoint ℂ))ᶜ) :=
        Homeomorph.setCongr (by
          ext x
          rw [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_insert, mem_sphereComplNoInfty_iff,
            Finset.mem_image]
          simp [eq_comm])
      have hnull_F : Path.Homotopic
          ({ toFun := fun t => ⟨Φ₁.toContinuousMap (t, pm.1), fun hx => by
                have heq : Φ₁.toContinuousMap (t, pm.1) = pm.1 :=
                  (Φ₁.isHomeomorph_apply t).injective (hΦ₁_F t _ (Finset.mem_coe.mp hx))
                exact hpm_F (heq ▸ Finset.mem_coe.mp hx)⟩
             continuous_toFun :=
               (Φ₁.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
             source' := Subtype.ext (Φ₁.map_zero_left pm.1)
             target' := Subtype.ext (by
               dsimp only
               rw [← TauCeti.AmbientIsotopy.final_apply,
                 ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hΦ₁_fin_pm]) } :
            Path (⟨pm.1, Finset.mem_coe.not.mpr hpm_F⟩ : ↥((F : Set (OnePoint ℂ))ᶜ))
              ⟨pm.1, Finset.mem_coe.not.mpr hpm_F⟩)
          (Path.refl (⟨pm.1, Finset.mem_coe.not.mpr hpm_F⟩ : ↥((F : Set (OnePoint ℂ))ᶜ))) := by
        have he_p : eFC pm = ⟨pm.1, Finset.mem_coe.not.mpr hpm_F⟩ := Subtype.ext rfl
        have hmap :=
          (hγ₁_hom.map (eFC : C(↥(sphereComplNoInfty m), ↥((F : Set (OnePoint ℂ))ᶜ)))).pathCast
            he_p he_p
        have hrefl : ((Path.refl pm).map eFC.continuous).cast he_p he_p =
            Path.refl (⟨pm.1, Finset.mem_coe.not.mpr hpm_F⟩ : ↥((F : Set (OnePoint ℂ))ᶜ)) := by
          ext t; rfl
        have hLHS : ((γ₁.map eFC.continuous).cast he_p he_p) =
            ({ toFun := fun t => ⟨Φ₁.toContinuousMap (t, pm.1), fun hx => by
                  have heq : Φ₁.toContinuousMap (t, pm.1) = pm.1 :=
                    (Φ₁.isHomeomorph_apply t).injective (hΦ₁_F t _ (Finset.mem_coe.mp hx))
                  exact hpm_F (heq ▸ Finset.mem_coe.mp hx)⟩
               continuous_toFun :=
                 (Φ₁.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _
               source' := Subtype.ext (Φ₁.map_zero_left pm.1)
               target' := Subtype.ext (by
                 dsimp only
                 rw [← TauCeti.AmbientIsotopy.final_apply,
                   ← TauCeti.AmbientIsotopy.finalHomeomorph_apply, hΦ₁_fin_pm]) } :
              Path (⟨pm.1, Finset.mem_coe.not.mpr hpm_F⟩ : ↥((F : Set (OnePoint ℂ))ᶜ))
                ⟨pm.1, Finset.mem_coe.not.mpr hpm_F⟩) := by
          ext t; rfl
        rwa [hrefl, hLHS] at hmap
      obtain ⟨Φ₂, hΦ₂_fin, hΦ₂_fix⟩ :=
        exists_ambientIsotopy_fix_point_of_nullhomotopic_trace F hpm_F Φ₁ hΦ₁_F hΦ₁_fin_pm hnull_F
      refine ⟨W₀ * W₁⁻¹, Φ₂,
        @Subgroup.mul_mem _ _ (Subgroup.closure _) _ _ hW₀
          (@Subgroup.inv_mem _ _ (Subgroup.closure _) _ hW₁),
        ?_, fun t => ?_, fun k t hk => ?_⟩
      · rw [hΦ₂_fin, TauCeti.AmbientIsotopy.finalHomeomorph_trans, hW₁_fin, heq₀]
        ext x
        simp only [Homeomorph.trans_apply, Homeomorph.mul_apply, Homeomorph.inv_apply, mul_inv_rev,
          inv_inv]
      · exact hΦ₂_fix t OnePoint.infty (Or.inr (Finset.mem_insert_self _ _))
      · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | heq
        · exact hΦ₂_fix t (puncturedSphereCenter k.1)
            (Or.inr (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _,
              rfl⟩)))
        · have hk_eq : puncturedSphereCenter k.1 = pm.1 := congrArg puncturedSphereCenter heq
          rw [hk_eq]
          exact hΦ₂_fix t pm.1 (Or.inl rfl)
  obtain ⟨W, Φ, hW, heq, hinf, hfix_all⟩ := hstep N le_rfl
  exact ⟨W, Φ, hW, heq, hinf, fun k t => hfix_all k t k.2⟩

end TopologicalSpace

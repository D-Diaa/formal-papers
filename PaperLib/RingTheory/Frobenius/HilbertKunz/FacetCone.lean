module

public import PaperLib.Algebra.AffineMonoid.HilbertBasis
public import PaperLib.RingTheory.Frobenius.HilbertKunz.LatticeCount
public import Mathlib.Geometry.Convex.Cone.Pointed

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.Convex.Measure
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Real Cones, Hilbert–Kunz Polytopes, and Primitive Facet Presentations

This module develops the polyhedral and convex-geometric infrastructure underlying Eto's
Hilbert–Kunz cone-complement volume theorem and von Korff's $F$-signature polytope volume theorem
for finitely generated lattice submonoids `S : AddSubmonoid (Fin d → ℤ)`.

For a lattice submonoid `S : AddSubmonoid (Fin d → ℤ)`, let `PaperLib.AddMonoidAlgebra.realCone S`
denote the real pointed cone
`PointedCone.hull ℝ ((fun u i ↦ (u i : ℝ)) '' (S : Set (Fin d → ℤ)))` in `Fin d → ℝ`. We define
and analyze:
* `PaperLib.AddMonoidAlgebra.hilbertKunzPolytope S`: the cone-complement region
  `{x ∈ realCone S | ∀ s ∈ S, s ≠ 0 → x - s ∉ realCone S}`;
* `PaperLib.AddMonoidAlgebra.fSignaturePolytope S`: the $F$-signature polytope
  `{x ∈ realCone S | ∀ w : Fin d → ℤ, x + w ∈ realCone S → w ∈ S}`.

When `S.FG` holds, `hilbertKunzPolytope S` is bounded and expresses as a finite difference of
translates of `realCone S`, hence its frontier has Lebesgue measure zero. When `S` is pointed
(`Subsingleton (AddUnits S)`), `fSignaturePolytope S ⊆ hilbertKunzPolytope S`, hence
`fSignaturePolytope S` is also bounded. Under `S.FG`, saturation
(`∀ u : Fin d → ℤ, (fun i ↦ (u i : ℝ)) ∈ realCone S → u ∈ S`), and full rank
(`∀ w : Fin d → ℤ, ∃ s ∈ S, w + s ∈ S`, equivalent to `AddSubgroup.closure (S : Set _) = ⊤`),
Minkowski–Weyl duality over `ℚ` together with rational density and Bézout primitivity yields a
finite irredundant set `M : Finset (Fin d → ℤ)` of primitive integral facet normals such that
`fSignaturePolytope S = {x | ∀ a ∈ M, 0 ≤ ∑ i, a i * x i < 1}`. Consequently
`fSignaturePolytope S` is convex and has Lebesgue measure-zero frontier.

## Main declarations

* Full-rank characterization: `PaperLib.AddSubmonoid.closure_addSubgroup_eq_top_iff`.
* Real cone API: `PaperLib.AddMonoidAlgebra.realCone`,
  `PaperLib.AddMonoidAlgebra.realCone_def`, `PaperLib.AddMonoidAlgebra.intCast_mem_realCone`,
  `PaperLib.AddMonoidAlgebra.smul_mem_realCone_iff`,
  `PaperLib.AddMonoidAlgebra.realCone_eq_hull_of_closure_eq`,
  `PaperLib.AddMonoidAlgebra.fg_realCone_of_fg`,
  `PaperLib.AddMonoidAlgebra.isClosed_realCone_of_fg`.
* Hilbert–Kunz polytope: `PaperLib.AddMonoidAlgebra.hilbertKunzPolytope`,
  `PaperLib.AddMonoidAlgebra.hilbertKunzPolytope_def`,
  `PaperLib.AddMonoidAlgebra.mem_hilbertKunzPolytope_iff`,
  `PaperLib.AddMonoidAlgebra.hilbertKunzPolytope_eq_sdiff_biUnion`,
  `PaperLib.AddMonoidAlgebra.isBounded_hilbertKunzPolytope`,
  `PaperLib.AddMonoidAlgebra.volume_frontier_hilbertKunzPolytope_eq_zero`.
* $F$-signature polytope & facet presentation:
  `PaperLib.AddMonoidAlgebra.fSignaturePolytope`,
  `PaperLib.AddMonoidAlgebra.fSignaturePolytope_def`,
  `PaperLib.AddMonoidAlgebra.mem_fSignaturePolytope_iff`,
  `PaperLib.AddMonoidAlgebra.fSignaturePolytope_subset_hilbertKunzPolytope`,
  `PaperLib.AddMonoidAlgebra.isBounded_fSignaturePolytope`,
  `PaperLib.AddMonoidAlgebra.exists_primitive_facets_realCone`,
  `PaperLib.AddMonoidAlgebra.convex_fSignaturePolytope`,
  `PaperLib.AddMonoidAlgebra.volume_frontier_fSignaturePolytope_eq_zero`.
-/

public section

open MeasureTheory Topology

namespace PaperLib

/-! ### Full-rank lattice submonoid characterization -/

namespace AddSubmonoid

/-- A submonoid `S` of an abelian group `G` generates `G` as a subgroup (`S - S = G`) if and only
if every `w : G` can be shifted into `S` by some `s ∈ S`. -/
theorem closure_addSubgroup_eq_top_iff {G : Type*} [AddCommGroup G] (S : AddSubmonoid G) :
    AddSubgroup.closure (S : Set G) = ⊤ ↔ ∀ w : G, ∃ s ∈ S, w + s ∈ S := by
  constructor
  · intro htop w
    let H : AddSubgroup G :=
      { carrier := {x : G | ∃ s ∈ S, x + s ∈ S}
        zero_mem' := ⟨0, S.zero_mem, by simp [S.zero_mem]⟩
        add_mem' := fun {x y} ⟨sx, hsx, hxs⟩ ⟨sy, hsy, hys⟩ ↦
          ⟨sx + sy, S.add_mem hsx hsy, by
            simpa only [add_add_add_comm] using S.add_mem hxs hys⟩
        neg_mem' := fun {x} ⟨s, hs, hxs⟩ ↦ ⟨x + s, hxs, by simp [hs]⟩ }
    have hle : AddSubgroup.closure (S : Set G) ≤ H :=
      (AddSubgroup.closure_le H).mpr fun s hs ↦ ⟨0, S.zero_mem, by simpa using hs⟩
    exact hle (htop ▸ AddSubgroup.mem_top w)
  · intro h
    rw [eq_top_iff]
    intro w _
    obtain ⟨s, hs, hws⟩ := h w
    have hw : w = (w + s) - s := by abel
    rw [hw]
    exact sub_mem (AddSubgroup.subset_closure hws) (AddSubgroup.subset_closure hs)

end AddSubmonoid

namespace AddMonoidAlgebra

/-! ### Real cones, Hilbert–Kunz polytopes, and $F$-signature polytopes -/

section ConesAndPolytopes

variable {d : ℕ}

private def intToReal (u : Fin d → ℤ) : Fin d → ℝ := fun i ↦ (u i : ℝ)

private def intToRat (u : Fin d → ℤ) : Fin d → ℚ := fun i ↦ (u i : ℚ)

private def ratToReal (r : Fin d → ℚ) : Fin d → ℝ := fun i ↦ (r i : ℝ)

private lemma intToReal_zero : intToReal (0 : Fin d → ℤ) = 0 := by ext i; simp [intToReal]

private lemma intToReal_add (u v : Fin d → ℤ) :
    intToReal (u + v) = intToReal u + intToReal v := by ext i; simp [intToReal]

/-- The real pointed cone `realCone S` generated by a lattice submonoid
`S : AddSubmonoid (Fin d → ℤ)` inside `Fin d → ℝ`. -/
@[expose] noncomputable def realCone (S : AddSubmonoid (Fin d → ℤ)) :
    PointedCone ℝ (Fin d → ℝ) :=
  PointedCone.hull ℝ ((fun u : Fin d → ℤ ↦ fun i : Fin d ↦ (u i : ℝ)) '' (S : Set (Fin d → ℤ)))

/-- Definitional expansion of `PaperLib.AddMonoidAlgebra.realCone`. -/
theorem realCone_def (S : AddSubmonoid (Fin d → ℤ)) :
    realCone S =
      PointedCone.hull ℝ
        ((fun u : Fin d → ℤ ↦ fun i : Fin d ↦ (u i : ℝ)) '' (S : Set (Fin d → ℤ))) := rfl

/-- Casting any element of `S` into `Fin d → ℝ` lies in `realCone S`. -/
theorem intCast_mem_realCone {S : AddSubmonoid (Fin d → ℤ)} {u : Fin d → ℤ} (hu : u ∈ S) :
    (fun i ↦ (u i : ℝ)) ∈ realCone S :=
  PointedCone.subset_hull ⟨u, hu, rfl⟩

/-- Scaling by a strictly positive real preserves membership in `realCone S`. -/
theorem smul_mem_realCone_iff {S : AddSubmonoid (Fin d → ℤ)} {c : ℝ} (hc : 0 < c)
    {x : Fin d → ℝ} : c • x ∈ realCone S ↔ x ∈ realCone S := by
  refine ⟨fun h ↦ ?_, fun h ↦ Submodule.smul_mem (realCone S) ⟨c, hc.le⟩ h⟩
  have h1 : (⟨c⁻¹, (inv_pos.mpr hc).le⟩ : {r : ℝ // 0 ≤ r}) • (c • x) ∈ realCone S :=
    Submodule.smul_mem (realCone S) ⟨c⁻¹, (inv_pos.mpr hc).le⟩ h
  simpa [smul_smul, inv_mul_cancel₀ hc.ne'] using h1

/-- If `T : Set (Fin d → ℤ)` generates `S`, then `realCone S` is the conical hull of `T`. -/
theorem realCone_eq_hull_of_closure_eq {S : AddSubmonoid (Fin d → ℤ)} {T : Set (Fin d → ℤ)}
    (hT : AddSubmonoid.closure T = S) :
    realCone S =
      PointedCone.hull ℝ ((fun u : Fin d → ℤ ↦ fun i : Fin d ↦ (u i : ℝ)) '' T) := by
  refine le_antisymm ?_ (Submodule.span_mono (Set.image_mono (hT ▸ AddSubmonoid.subset_closure)))
  rw [realCone_def, Submodule.span_le]
  rintro _ ⟨u, hu, rfl⟩
  rw [← hT] at hu
  refine AddSubmonoid.closure_induction
    (motive := fun v _ ↦ intToReal v ∈ PointedCone.hull ℝ (intToReal '' T))
    (fun t ht ↦ PointedCone.subset_hull ⟨t, ht, rfl⟩)
    (by simp [intToReal_zero])
    (fun a b _ _ ha hb ↦ by
      rw [intToReal_add]
      exact (PointedCone.hull ℝ (intToReal '' T)).add_mem ha hb)
    hu

/-- When `S` is finitely generated, `realCone S` is a finitely generated `PointedCone`. -/
theorem fg_realCone_of_fg {S : AddSubmonoid (Fin d → ℤ)} (hFG : S.FG) :
    (realCone S).FG := by
  classical
  obtain ⟨T, hT⟩ := AddSubmonoid.isAddFG_iff.mp hFG
  refine ⟨T.image (fun u : Fin d → ℤ ↦ fun i : Fin d ↦ (u i : ℝ)), ?_⟩
  rw [Finset.coe_image]
  exact (realCone_eq_hull_of_closure_eq hT).symm

/-- For any finitely generated `S : AddSubmonoid (Fin d → ℤ)`, `realCone S` is closed in
`Fin d → ℝ`. -/
theorem isClosed_realCone_of_fg {S : AddSubmonoid (Fin d → ℤ)} (hFG : S.FG) :
    IsClosed (realCone S : Set (Fin d → ℝ)) := by
  obtain ⟨F, hF⟩ := (fg_realCone_of_fg hFG).cone_dualFG
  have hset : (realCone S : Set (Fin d → ℝ)) =
      ⋂ φ ∈ F, {x : Fin d → ℝ | 0 ≤ φ x} := by
    ext x
    change x ∈ realCone S ↔ _
    rw [← hF, PointedCone.mem_dual]
    simp [LinearMap.id_apply]
  rw [hset]
  exact isClosed_biInter fun φ _ ↦ isClosed_le continuous_const φ.continuous_of_finiteDimensional

/-- The **Hilbert–Kunz polytope** (cone-complement region) of `S : AddSubmonoid (Fin d → ℤ)`:
`{x ∈ realCone S | ∀ s ∈ S, s ≠ 0 → x - s ∉ realCone S}`. -/
@[expose] def hilbertKunzPolytope (S : AddSubmonoid (Fin d → ℤ)) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ |
    x ∈ (realCone S : Set (Fin d → ℝ)) ∧
      ∀ s ∈ (S : Set (Fin d → ℤ)), s ≠ 0 →
        (x - fun i ↦ (s i : ℝ)) ∉ (realCone S : Set (Fin d → ℝ))}

/-- Definitional expansion of `PaperLib.AddMonoidAlgebra.hilbertKunzPolytope`. -/
theorem hilbertKunzPolytope_def (S : AddSubmonoid (Fin d → ℤ)) :
    hilbertKunzPolytope S =
      {x : Fin d → ℝ |
        x ∈ (realCone S : Set (Fin d → ℝ)) ∧
          ∀ s ∈ (S : Set (Fin d → ℤ)), s ≠ 0 →
            (x - fun i ↦ (s i : ℝ)) ∉ (realCone S : Set (Fin d → ℝ))} := rfl

@[grind =]
theorem mem_hilbertKunzPolytope_iff {S : AddSubmonoid (Fin d → ℤ)} {x : Fin d → ℝ} :
    x ∈ hilbertKunzPolytope S ↔
      x ∈ realCone S ∧ ∀ s ∈ S, s ≠ 0 → (x - fun i ↦ (s i : ℝ)) ∉ realCone S := Iff.rfl

/-- If `T : Set (Fin d → ℤ)` generates `S` with `0 ∉ T`, then `hilbertKunzPolytope S` is the
difference `realCone S \ ⋃ t ∈ T, (intCast t + ·) '' realCone S`. -/
theorem hilbertKunzPolytope_eq_sdiff_biUnion {S : AddSubmonoid (Fin d → ℤ)} {T : Set (Fin d → ℤ)}
    (hT : AddSubmonoid.closure T = S) (h0 : (0 : Fin d → ℤ) ∉ T) :
    hilbertKunzPolytope S =
      (realCone S : Set (Fin d → ℝ)) \
        ⋃ t ∈ T, (fun y ↦ (fun i ↦ (t i : ℝ)) + y) '' (realCone S : Set (Fin d → ℝ)) := by
  ext x
  simp only [mem_hilbertKunzPolytope_iff, Set.mem_sdiff, SetLike.mem_coe, Set.mem_iUnion,
    Set.mem_image, not_exists, not_and]
  refine and_congr_right fun _ ↦ ⟨fun h t ht y hy hyx ↦ ?_, fun h s hs hs0 hxs ↦ ?_⟩
  · have htS : t ∈ S := hT ▸ AddSubmonoid.subset_closure ht
    have ht0 : t ≠ 0 := fun h' ↦ h0 (h' ▸ ht)
    have : x - (fun i ↦ (t i : ℝ)) = y := by rw [← hyx, add_sub_cancel_left]
    exact h t htS ht0 (this ▸ hy)
  · have hstep : ∀ u ∈ AddSubmonoid.closure T, u ≠ 0 → ∃ t ∈ T, ∃ s' ∈ S, u = t + s' := fun u hu ↦
      AddSubmonoid.closure_induction
        (motive := fun v _ ↦ v ≠ 0 → ∃ t ∈ T, ∃ s' ∈ S, v = t + s')
        (fun t ht _ ↦ ⟨t, ht, 0, S.zero_mem, (add_zero t).symm⟩)
        (fun h' ↦ (h' rfl).elim)
        (fun a b ha hb iha ihb hab ↦ by
          by_cases ha0 : a = 0
          · subst ha0; simpa using ihb (by simpa using hab)
          · obtain ⟨t, ht, s', hs', rfl⟩ := iha ha0
            exact ⟨t, ht, s' + b, S.add_mem hs' (hT ▸ hb), by abel⟩)
        hu
    obtain ⟨t, ht, s', hs', rfl⟩ := hstep s (hT.symm ▸ hs) hs0
    have hy : x - intToReal t ∈ realCone S := by
      have heq : x - intToReal t = (x - intToReal (t + s')) + intToReal s' := by
        rw [intToReal_add]; abel
      rw [heq]
      exact (realCone S).add_mem hxs (intCast_mem_realCone hs')
    exact h t ht (x - intToReal t) hy (add_sub_cancel _ _)

private lemma closure_erase_zero {S : AddSubmonoid (Fin d → ℤ)} {T₀ : Finset (Fin d → ℤ)}
    (hT₀ : AddSubmonoid.closure (T₀ : Set (Fin d → ℤ)) = S) :
    AddSubmonoid.closure ((T₀.erase 0 : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) = S := by
  classical
  rw [Finset.coe_erase, ← hT₀]
  refine le_antisymm (AddSubmonoid.closure_mono Set.sdiff_subset) ?_
  rw [AddSubmonoid.closure_le]
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0; exact zero_mem _
  · exact AddSubmonoid.subset_closure ⟨hx, hx0⟩

/-- For any finitely generated lattice submonoid `S : AddSubmonoid (Fin d → ℤ)`,
`hilbertKunzPolytope S` is bounded in `Fin d → ℝ`. -/
theorem isBounded_hilbertKunzPolytope {S : AddSubmonoid (Fin d → ℤ)} (hFG : S.FG) :
    Bornology.IsBounded (hilbertKunzPolytope S) := by
  classical
  obtain ⟨T₀, hT₀⟩ := AddSubmonoid.isAddFG_iff.mp hFG
  let T : Finset (Fin d → ℤ) := T₀.erase 0
  have hTgen : AddSubmonoid.closure (T : Set (Fin d → ℤ)) = S := closure_erase_zero hT₀
  refine Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ) |>.mpr
    ⟨∑ v ∈ T.image intToReal, ‖v‖, fun x hx ↦ ?_⟩
  have hxC :
      x ∈ PointedCone.hull ℝ ((T.image intToReal : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
    rw [Finset.coe_image]
    have heq := realCone_eq_hull_of_closure_eq hTgen
    exact heq ▸ hx.1
  obtain ⟨c, hcsupp, hc0, hcsum⟩ := PointedCone.mem_hull_set.mp hxC
  have hclt : ∀ v ∈ c.support, c v < 1 := by
    intro v hv
    by_contra hge; push Not at hge
    obtain ⟨t, htT, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hcsupp hv))
    have htS : t ∈ S := hTgen ▸ AddSubmonoid.subset_closure htT
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp htT).1
    have hdiff : x - intToReal t ∈ realCone S := by
      have hterm : x - intToReal t =
          (c (intToReal t) - 1) • intToReal t +
            ∑ w ∈ c.support.erase (intToReal t), c w • w := by
        rw [← hcsum, Finsupp.sum, ← Finset.add_sum_erase _ _ hv, sub_smul, one_smul]; abel
      rw [hterm]
      refine (realCone S).add_mem
        (Submodule.smul_mem (realCone S) ⟨c (intToReal t) - 1, sub_nonneg.mpr hge⟩
          (intCast_mem_realCone htS))
        (Submodule.sum_mem _ fun w hw ↦ ?_)
      obtain ⟨s, hsT, rfl⟩ :=
        Finset.mem_image.mp (Finset.mem_coe.mp (hcsupp (Finset.mem_of_mem_erase hw)))
      exact Submodule.smul_mem (realCone S) ⟨c (intToReal s), hc0 _⟩
        (intCast_mem_realCone (hTgen ▸ AddSubmonoid.subset_closure hsT))
    exact hx.2 t htS ht0 hdiff
  rw [Metric.mem_closedBall, dist_zero_right, ← hcsum, Finsupp.sum]
  calc
    ‖∑ v ∈ c.support, c v • v‖
      ≤ ∑ v ∈ c.support, ‖c v • v‖ := norm_sum_le _ _
    _ = ∑ v ∈ c.support, c v * ‖v‖ := Finset.sum_congr rfl fun v _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc0 v)]
    _ ≤ ∑ v ∈ c.support, ‖v‖ := Finset.sum_le_sum fun v hv ↦
        mul_le_of_le_one_left (norm_nonneg v) (hclt v hv).le
    _ ≤ ∑ v ∈ T.image intToReal, ‖v‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun v hv ↦ Finset.mem_coe.mp (hcsupp hv))
          (fun _ _ _ ↦ norm_nonneg _)

/-- For any finitely generated lattice submonoid `S : AddSubmonoid (Fin d → ℤ)`, the frontier of
`hilbertKunzPolytope S` has Lebesgue measure zero. -/
theorem volume_frontier_hilbertKunzPolytope_eq_zero {S : AddSubmonoid (Fin d → ℤ)} (hFG : S.FG) :
    volume (frontier (hilbertKunzPolytope S)) = 0 := by
  classical
  obtain ⟨T₀, hT₀⟩ := AddSubmonoid.isAddFG_iff.mp hFG
  let T : Finset (Fin d → ℤ) := T₀.erase 0
  have hTgen : AddSubmonoid.closure (T : Set (Fin d → ℤ)) = S := closure_erase_zero hT₀
  rw [hilbertKunzPolytope_eq_sdiff_biUnion hTgen
    (Finset.mem_coe.not.mpr (Finset.notMem_erase 0 T₀))]
  have hC : volume (frontier (realCone S : Set (Fin d → ℝ))) = 0 :=
    (realCone S).convex.addHaar_frontier volume
  refine PaperLib.MeasureTheory.volume_frontier_sdiff_eq_zero hC ?_
  exact PaperLib.MeasureTheory.volume_frontier_biUnion_eq_zero T.finite_toSet fun t _ ↦
    PaperLib.MeasureTheory.volume_frontier_translate_eq_zero (intToReal t) hC

/-- The **$F$-signature polytope** of `S : AddSubmonoid (Fin d → ℤ)`:
`{x ∈ realCone S | ∀ w : Fin d → ℤ, x + w ∈ realCone S → w ∈ S}`. -/
@[expose] def fSignaturePolytope (S : AddSubmonoid (Fin d → ℤ)) : Set (Fin d → ℝ) :=
  {x : Fin d → ℝ |
    x ∈ (realCone S : Set (Fin d → ℝ)) ∧
      ∀ w : Fin d → ℤ, (x + fun i ↦ (w i : ℝ)) ∈ (realCone S : Set (Fin d → ℝ)) → w ∈ S}

/-- Definitional expansion of `PaperLib.AddMonoidAlgebra.fSignaturePolytope`. -/
theorem fSignaturePolytope_def (S : AddSubmonoid (Fin d → ℤ)) :
    fSignaturePolytope S =
      {x : Fin d → ℝ |
        x ∈ (realCone S : Set (Fin d → ℝ)) ∧
          ∀ w : Fin d → ℤ,
            (x + fun i ↦ (w i : ℝ)) ∈ (realCone S : Set (Fin d → ℝ)) → w ∈ S} := rfl

@[grind =]
theorem mem_fSignaturePolytope_iff {S : AddSubmonoid (Fin d → ℤ)} {x : Fin d → ℝ} :
    x ∈ fSignaturePolytope S ↔
      x ∈ realCone S ∧ ∀ w : Fin d → ℤ, (x + fun i ↦ (w i : ℝ)) ∈ realCone S → w ∈ S := Iff.rfl

/-- For any pointed lattice submonoid `S`, `fSignaturePolytope S ⊆ hilbertKunzPolytope S`. -/
theorem fSignaturePolytope_subset_hilbertKunzPolytope {S : AddSubmonoid (Fin d → ℤ)}
    [Subsingleton (AddUnits S)] :
    fSignaturePolytope S ⊆ hilbertKunzPolytope S := by
  rintro x ⟨hxC, hxW⟩
  refine ⟨hxC, fun s hs hs0 hxs ↦ ?_⟩
  have hneg : -s ∈ S := hxW (-s) <| by
    have heq : x + (fun i ↦ ((-s) i : ℝ)) = x - (fun i ↦ (s i : ℝ)) := by
      ext i; simp [sub_eq_add_neg]
    rwa [heq]
  have hsum : (⟨s, hs⟩ : S) + ⟨-s, hneg⟩ = 0 := Subtype.ext (add_neg_cancel s)
  have heq : (⟨s, hs⟩ : S) = 0 :=
    (AddCommMonoid.subsingleton_addUnits_iff S).mp inferInstance _ _ hsum
  exact hs0 (congrArg Subtype.val heq)

/-- For any pointed finitely generated lattice submonoid `S`, `fSignaturePolytope S` is bounded. -/
theorem isBounded_fSignaturePolytope {S : AddSubmonoid (Fin d → ℤ)} (hFG : S.FG)
    [Subsingleton (AddUnits S)] :
    Bornology.IsBounded (fSignaturePolytope S) :=
  (isBounded_hilbertKunzPolytope hFG).subset fSignaturePolytope_subset_hilbertKunzPolytope

end ConesAndPolytopes

/-! ### Primitive facet presentation and convexity of `fSignaturePolytope` -/

section PrimitiveFacets

variable {d : ℕ}

private def dotInt (a w : Fin d → ℤ) : ℤ := ∑ i : Fin d, a i * w i

private def dotRat (a : Fin d → ℤ) (r : Fin d → ℚ) : ℚ := ∑ i : Fin d, (a i : ℚ) * r i

private def dotReal (a : Fin d → ℤ) (x : Fin d → ℝ) : ℝ := ∑ i : Fin d, (a i : ℝ) * x i

private lemma dotReal_add (a : Fin d → ℤ) (x y : Fin d → ℝ) :
    dotReal a (x + y) = dotReal a x + dotReal a y := by
  simp only [dotReal, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma dotReal_smul (a : Fin d → ℤ) (c : ℝ) (x : Fin d → ℝ) :
    dotReal a (c • x) = c * dotReal a x := by
  simp only [dotReal, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma dotReal_intToReal (a w : Fin d → ℤ) :
    dotReal a (intToReal w) = (dotInt a w : ℝ) := by
  simp [dotReal, dotInt, intToReal]

private lemma dotReal_ratToReal (a : Fin d → ℤ) (r : Fin d → ℚ) :
    dotReal a (ratToReal r) = (dotRat a r : ℝ) := by
  simp [dotReal, dotRat, ratToReal]

private lemma dotInt_add_smul (a w₀ v : Fin d → ℤ) (k : ℤ) :
    dotInt a (w₀ + k • v) = dotInt a w₀ + k * dotInt a v := by
  simp only [dotInt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma dotInt_smul_add_smul (a u v : Fin d → ℤ) (c₁ c₂ : ℤ) :
    dotInt a (c₁ • u + c₂ • v) = c₁ * dotInt a u + c₂ * dotInt a v := by
  simp only [dotInt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma continuous_dotReal (a : Fin d → ℤ) : Continuous (dotReal a) := by
  unfold dotReal; fun_prop

private lemma exists_ratToReal_mem_open {U : Set (Fin d → ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ r : Fin d → ℚ, ratToReal r ∈ U := by
  obtain ⟨y, hy⟩ := hUne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU y hy
  have hex : ∀ i : Fin d, ∃ q : ℚ, |((q : ℝ) - y i)| < ε := fun i ↦ by
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (y i) hε)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose r hr using hex
  refine ⟨r, hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  exact fun i ↦ by rw [Real.dist_eq]; exact hr i

private lemma exists_common_den_int (r : Fin d → ℚ) :
    ∃ (D : ℕ) (u : Fin d → ℤ), 0 < D ∧ ∀ i : Fin d, (D : ℚ) * r i = (u i : ℚ) := by
  let D : ℕ := ∏ i : Fin d, (r i).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ ↦ (r i).den_pos
  have hDr : ∀ i : Fin d, ∃ z : ℤ, (D : ℚ) * r i = z := fun i ↦ by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun j ↦ (r j).den) (Finset.mem_univ i)
    refine ⟨(r i).num * m, ?_⟩
    dsimp only [D]; rw [hm]; push_cast
    rw [mul_right_comm, mul_comm ((r i).den : ℚ) (r i), Rat.mul_den_eq_num]
  choose u hu using hDr
  exact ⟨D, u, hDpos, hu⟩

private lemma exists_bezout_finset {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    ∃ c : ι → ℤ, ∑ i ∈ s, f i * c i = ((s.gcd fun i ↦ (f i).natAbs : ℕ) : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨c, hc⟩ := ih
    let g : ℕ := s.gcd fun i ↦ (f i).natAbs
    have hg : (Int.gcd (f j) (g : ℤ) : ℤ) =
        f j * Int.gcdA (f j) (g : ℤ) + (g : ℤ) * Int.gcdB (f j) (g : ℤ) :=
      Int.gcd_eq_gcd_ab (f j) (g : ℤ)
    let u := Int.gcdA (f j) (g : ℤ)
    let v := Int.gcdB (f j) (g : ℤ)
    refine ⟨fun i ↦ if i = j then u else v * c i, ?_⟩
    rw [Finset.sum_insert hj]
    simp only [↓reduceIte]
    have hrest : ∑ i ∈ s, f i * (if i = j then u else v * c i) = v * (g : ℤ) := by
      calc
        ∑ i ∈ s, f i * (if i = j then u else v * c i)
          = ∑ i ∈ s, v * (f i * c i) := Finset.sum_congr rfl fun i hi ↦ by
              have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
              simp only [hij, ↓reduceIte]; ring
        _ = v * ∑ i ∈ s, f i * c i := (Finset.mul_sum ..).symm
        _ = v * (g : ℤ) := by rw [hc]
    rw [hrest, Finset.gcd_insert]
    have hgcd : Nat.gcd (f j).natAbs g = Int.gcd (f j) (g : ℤ) := by
      simp [Int.gcd_def]
    change f j * u + v * (g : ℤ) = ((Nat.gcd (f j).natAbs g : ℕ) : ℤ)
    rw [hgcd, hg, mul_comm v (g : ℤ)]

private lemma exists_primitive_rescale {a : Fin d → ℤ} (ha : a ≠ 0) :
    ∃ (g : ℕ) (a' : Fin d → ℤ), 0 < g ∧ (∀ i, a i = (g : ℤ) * a' i) ∧
      ∃ w₀ : Fin d → ℤ, dotInt a' w₀ = -1 := by
  let g : ℕ := Finset.univ.gcd fun i : Fin d ↦ (a i).natAbs
  have hgpos : 0 < g := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ha (funext fun i ↦ ?_)
    exact Int.natAbs_eq_zero.mp (Finset.gcd_eq_zero_iff.mp h0 i (Finset.mem_univ i))
  have hdvd : ∀ i : Fin d, (g : ℤ) ∣ a i := fun i ↦
    Int.natCast_dvd.mpr (Finset.gcd_dvd (Finset.mem_univ i))
  let a' : Fin d → ℤ := fun i ↦ a i / (g : ℤ)
  have hmul : ∀ i, a i = (g : ℤ) * a' i := fun i ↦ (Int.mul_ediv_cancel' (hdvd i)).symm
  obtain ⟨c, hc⟩ := exists_bezout_finset Finset.univ a
  have h1 : dotInt a' c = 1 := by
    have hgc : (g : ℤ) * dotInt a' c = (g : ℤ) * 1 := by
      rw [mul_one, dotInt, Finset.mul_sum]
      calc
        ∑ i : Fin d, (g : ℤ) * (a' i * c i) = ∑ i : Fin d, a i * c i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ← hmul i]
        _ = (g : ℤ) := hc
    exact Int.eq_of_mul_eq_mul_left (by omega : (g : ℤ) ≠ 0) hgc
  exact ⟨g, a', hgpos, hmul, -c, by
    simpa [dotInt, mul_neg, Finset.sum_neg_distrib] using congrArg Neg.neg h1⟩

private lemma exists_pos_dotInt_of_full {S : AddSubmonoid (Fin d → ℤ)}
    (hFull : ∀ w : Fin d → ℤ, ∃ s ∈ S, w + s ∈ S) {a : Fin d → ℤ} (ha0 : a ≠ 0)
    (hnn : ∀ s ∈ S, 0 ≤ dotInt a s) : ∃ s ∈ S, 0 < dotInt a s := by
  by_contra hall; push Not at hall
  have hzs : ∀ s ∈ S, dotInt a s = 0 := fun s hs ↦ le_antisymm (hall s hs) (hnn s hs)
  apply ha0; ext i
  obtain ⟨s, hs, hws⟩ := hFull (Pi.single i 1)
  have h1 := hzs (Pi.single i 1 + s) hws
  have h2 := hzs s hs
  have hadd : dotInt a (Pi.single i 1 + s) = a i + dotInt a s := by
    simp [dotInt, mul_add, Finset.sum_add_distrib, Pi.single_apply]
  change a i = 0; omega

private lemma exists_strict_interior_point {S : AddSubmonoid (Fin d → ℤ)}
    (hFull : ∀ w : Fin d → ℤ, ∃ s ∈ S, w + s ∈ S) (A : Finset (Fin d → ℤ))
    (hnn : ∀ a ∈ A, ∀ s ∈ S, 0 ≤ dotInt a s) (hnz : ∀ a ∈ A, a ≠ 0) :
    ∃ q₀ ∈ S, ∀ a ∈ A, 0 < dotInt a q₀ := by
  have hpos : ∀ a ∈ A, ∃ s ∈ S, 0 < dotInt a s := fun a ha ↦
    exists_pos_dotInt_of_full hFull (hnz a ha) (hnn a ha)
  choose sOf hsOf hposOf using hpos
  refine ⟨∑ a ∈ A.attach, sOf a.1 a.2, S.sum_mem fun a _ ↦ hsOf a.1 a.2, fun a ha ↦ ?_⟩
  have hsum : dotInt a (∑ b ∈ A.attach, sOf b.1 b.2) =
      ∑ b ∈ A.attach, dotInt a (sOf b.1 b.2) := by
    simp only [dotInt, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm
  rw [hsum]
  exact Finset.sum_pos' (fun b _ ↦ hnn a ha _ (hsOf b.1 b.2))
    ⟨⟨a, ha⟩, Finset.mem_attach _ _, hposOf a ha⟩

private lemma exists_finset_int_halfspaces {S : AddSubmonoid (Fin d → ℤ)} (hFG : S.FG)
    (hFull : ∀ w : Fin d → ℤ, ∃ s ∈ S, w + s ∈ S) :
    ∃ A : Finset (Fin d → ℤ),
      ∀ x : Fin d → ℝ, x ∈ realCone S ↔ ∀ a ∈ A, 0 ≤ dotReal a x := by
  classical
  obtain ⟨T, hT⟩ := AddSubmonoid.isAddFG_iff.mp hFG
  let Cq : PointedCone ℚ (Fin d → ℚ) := PointedCone.hull ℚ (intToRat '' (T : Set (Fin d → ℤ)))
  have hCq_fg : Cq.FG := ⟨T.image intToRat, by rw [Finset.coe_image]⟩
  obtain ⟨F, hF⟩ := hCq_fg.cone_dualFG
  have hRatClear : ∀ φ : Module.Dual ℚ (Fin d → ℚ),
      ∃ a : Fin d → ℤ, ∀ r : Fin d → ℚ, 0 ≤ φ r ↔ 0 ≤ dotRat a r := fun φ ↦ by
    obtain ⟨D, a, hDpos, ha⟩ := exists_common_den_int (fun i : Fin d ↦ φ (Pi.single i 1))
    refine ⟨a, fun r ↦ ?_⟩
    have hφr : (D : ℚ) * φ r = dotRat a r := by
      have hdecomp : r = ∑ i : Fin d, r i • Pi.single i (1 : ℚ) := by
        ext j; simp [Pi.single_apply]
      conv_lhs => rw [hdecomp, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, ← mul_assoc, mul_comm (D : ℚ) (r i), mul_assoc, ha i]
      ring
    rw [← mul_nonneg_iff_of_pos_left (Nat.cast_pos.mpr hDpos), hφr]
  choose aOf haOf using hRatClear
  let A : Finset (Fin d → ℤ) := (F.image aOf).erase 0
  have hCq_eq : ∀ r : Fin d → ℚ, r ∈ Cq ↔ ∀ a ∈ A, 0 ≤ dotRat a r := fun r ↦ by
    rw [← hF, PointedCone.mem_dual]
    simp only [Finset.mem_coe, LinearMap.id_apply, A, Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro h a ⟨_, φ, hφ, rfl⟩
      exact (haOf φ r).mp (h hφ)
    · intro h φ hφ
      refine (haOf φ r).mpr ?_
      by_cases h0 : aOf φ = 0
      · simp [h0, dotRat]
      · exact h (aOf φ) ⟨h0, φ, hφ, rfl⟩
  have hRatCast : ∀ r : Fin d → ℚ, r ∈ Cq → ratToReal r ∈ realCone S := fun r hr ↦ by
    obtain ⟨c, hcsupp, hc0, hcsum⟩ := PointedCone.mem_hull_set.mp hr
    have heq : ratToReal r = ∑ v ∈ c.support, (c v : ℝ) • ratToReal v := by
      ext i
      have hri := congr_fun hcsum i
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hri ⊢
      rw [ratToReal, ← hri]; push_cast; rfl
    rw [heq]
    refine Submodule.sum_mem _ fun v hv ↦ ?_
    obtain ⟨t, htT, rfl⟩ := hcsupp hv
    have htS : t ∈ S := hT ▸ AddSubmonoid.subset_closure htT
    have hcast : ratToReal (intToRat t) = fun i ↦ (t i : ℝ) := by
      ext i; simp [ratToReal, intToRat]
    rw [hcast]
    exact Submodule.smul_mem (realCone S) ⟨(c (intToRat t) : ℝ), Rat.cast_nonneg.mpr (hc0 _)⟩
      (intCast_mem_realCone htS)
  have hS_in_Cq : ∀ s ∈ S, intToRat s ∈ Cq := fun s hs ↦ by
    rw [← hT] at hs
    refine AddSubmonoid.closure_induction
      (motive := fun v _ ↦ intToRat v ∈ Cq)
      (fun t ht ↦ PointedCone.subset_hull ⟨t, ht, rfl⟩)
      (by
        have h0 : intToRat (0 : Fin d → ℤ) = 0 := by ext i; simp [intToRat]
        rw [h0]; exact Cq.zero_mem)
      (fun u v _ _ hu hv ↦ by
        have : intToRat (u + v) = intToRat u + intToRat v := by ext i; simp [intToRat]
        rw [this]; exact Cq.add_mem hu hv) hs
  have hnn : ∀ a ∈ A, ∀ s ∈ S, 0 ≤ dotInt a s := fun a ha s hs ↦ by
    have hq := (hCq_eq (intToRat s)).mp (hS_in_Cq s hs) a ha
    have : dotRat a (intToRat s) = (dotInt a s : ℚ) := by simp [dotRat, dotInt, intToRat]
    exact_mod_cast this ▸ hq
  obtain ⟨q₀, _, hq₀pos⟩ := exists_strict_interior_point hFull A hnn
    (fun a ha ↦ (Finset.mem_erase.mp ha).1)
  refine ⟨A, fun x ↦ ⟨fun hx a ha ↦ ?_, fun hx ↦ ?_⟩⟩
  · have hcone : realCone S ≤
        { carrier := {y | 0 ≤ dotReal a y}
          add_mem' := fun hy hz ↦ by
            change 0 ≤ dotReal a (_ + _)
            rw [dotReal_add]; exact add_nonneg hy hz
          zero_mem' := by change 0 ≤ dotReal a 0; simp [dotReal]
          smul_mem' := fun c _ hy ↦ by
            change 0 ≤ dotReal a ((c : ℝ) • _)
            rw [dotReal_smul]; exact mul_nonneg c.2 hy } := by
      rw [realCone_eq_hull_of_closure_eq hT, Submodule.span_le]
      rintro _ ⟨t, ht, rfl⟩
      change 0 ≤ dotReal a (intToReal t)
      rw [dotReal_intToReal]
      exact_mod_cast hnn a ha t (hT ▸ AddSubmonoid.subset_closure ht)
    exact hcone hx
  · change x ∈ (realCone S : Set (Fin d → ℝ))
    rw [← (isClosed_realCone_of_fg hFG).closure_eq, Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := ε / (2 * (‖intToReal q₀‖ + 1))
    have hδ : 0 < δ := by positivity
    let y : Fin d → ℝ := x + δ • intToReal q₀
    have hyOpen : IsOpen (⋂ a ∈ A, {z : Fin d → ℝ | 0 < dotReal a z}) :=
      isOpen_biInter_finset fun a _ ↦ isOpen_lt continuous_const (continuous_dotReal a)
    have hyMem : y ∈ ⋂ a ∈ A, {z : Fin d → ℝ | 0 < dotReal a z} := by
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      intro a ha
      rw [dotReal_add, dotReal_smul, dotReal_intToReal]
      exact add_pos_of_nonneg_of_pos (hx a ha) (mul_pos hδ (by exact_mod_cast hq₀pos a ha))
    have hdist_xy : dist x y < ε / 2 := by
      rw [dist_eq_norm, show x - y = -(δ • intToReal q₀) by simp [y], norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos hδ]
      have hpos : 0 < ‖intToReal q₀‖ + 1 := by positivity
      calc δ * ‖intToReal q₀‖
        _ < δ * (‖intToReal q₀‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
        _ = ε / 2 := by dsimp only [δ]; field_simp
    obtain ⟨r, hr⟩ := exists_ratToReal_mem_open
      (hyOpen.inter Metric.isOpen_ball) ⟨y, hyMem, Metric.mem_ball_self (half_pos hε)⟩
    have hrCq : r ∈ Cq := (hCq_eq r).mpr fun a ha ↦ by
      have hpos : 0 < dotReal a (ratToReal r) := Set.mem_iInter₂.mp hr.1 a ha
      rw [dotReal_ratToReal] at hpos
      exact ((Rat.cast_pos (K := ℝ)).mp hpos).le
    refine ⟨ratToReal r, hRatCast r hrCq, ?_⟩
    calc dist x (ratToReal r)
      _ ≤ dist x y + dist y (ratToReal r) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdist_xy (by simpa [dist_comm] using hr.2)
      _ = ε := add_halves ε

private lemma exists_irredundant_halfspaces {P : Set (Fin d → ℝ)} (A₀ : Finset (Fin d → ℤ))
    (hA₀ : ∀ x : Fin d → ℝ, x ∈ P ↔ ∀ a ∈ A₀, 0 ≤ dotReal a x) :
    ∃ M₀ : Finset (Fin d → ℤ),
      (∀ x : Fin d → ℝ, x ∈ P ↔ ∀ a ∈ M₀, 0 ≤ dotReal a x) ∧
      ∀ a ∈ M₀, ∃ xa : Fin d → ℝ, dotReal a xa < 0 ∧ ∀ b ∈ M₀, b ≠ a → 0 ≤ dotReal b xa := by
  classical
  suffices ∀ n (B : Finset (Fin d → ℤ)), B.card ≤ n →
      (∀ x, x ∈ P ↔ ∀ a ∈ B, 0 ≤ dotReal a x) →
      ∃ M₀ : Finset (Fin d → ℤ),
        (∀ x, x ∈ P ↔ ∀ a ∈ M₀, 0 ≤ dotReal a x) ∧
        ∀ a ∈ M₀, ∃ xa, dotReal a xa < 0 ∧ ∀ b ∈ M₀, b ≠ a → 0 ≤ dotReal b xa from
    this A₀.card A₀ le_rfl hA₀
  intro n
  induction n with
  | zero =>
    intro B hcard hB
    have hBe : B = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact ⟨B, hB, fun a ha ↦ by simp [hBe] at ha⟩
  | succ k ih =>
    intro B hcard hB
    by_cases hred : ∀ a ∈ B, ∃ xa : Fin d → ℝ,
        dotReal a xa < 0 ∧ ∀ b ∈ B, b ≠ a → 0 ≤ dotReal b xa
    · exact ⟨B, hB, hred⟩
    · push Not at hred
      obtain ⟨a, haB, ha⟩ := hred
      have hBerase : ∀ x, x ∈ P ↔ ∀ b ∈ B.erase a, 0 ≤ dotReal b x := fun x ↦ by
        rw [hB x]
        refine ⟨fun h b hb ↦ h b (Finset.mem_of_mem_erase hb), fun h b hb ↦ ?_⟩
        by_cases hba : b = a
        · subst hba
          by_contra hlt; push Not at hlt
          obtain ⟨b', hb', hne, hlt'⟩ := ha x hlt
          exact not_lt.mpr (h b' (Finset.mem_erase.mpr ⟨hne, hb'⟩)) hlt'
        · exact h b (Finset.mem_erase.mpr ⟨hba, hb⟩)
      exact ih (B.erase a) (by have := Finset.card_erase_of_mem haB; omega) hBerase

private lemma exists_separating_lattice_step {M : Finset (Fin d → ℤ)} {c q₀ : Fin d → ℤ}
    (hc : c ∈ M) {xa : Fin d → ℝ}
    (hq₀pos : ∀ b ∈ M, 0 < dotInt b q₀)
    (hxa_lt : dotReal c xa < 0)
    (hxa_ge : ∀ b ∈ M, b ≠ c → 0 ≤ dotReal b xa)
    {w₀ : Fin d → ℤ} (hw₀ : dotInt c w₀ = -1) :
    ∃ w : Fin d → ℤ, dotInt c w = -1 ∧ ∀ b ∈ M, b ≠ c → 0 ≤ dotInt b w := by
  classical
  have hq_pos_r : 0 < dotReal c (intToReal q₀) := by
    rw [dotReal_intToReal]; exact_mod_cast hq₀pos c hc
  have hxa_neg : 0 < -dotReal c xa := neg_pos.mpr hxa_lt
  let ε : ℝ := (-dotReal c xa) / (2 * dotReal c (intToReal q₀))
  have hε : 0 < ε := div_pos hxa_neg (mul_pos two_pos hq_pos_r)
  let y : Fin d → ℝ := xa + ε • intToReal q₀
  have hy_lt : dotReal c y < 0 := by
    rw [dotReal_add, dotReal_smul]
    have hmul : ε * dotReal c (intToReal q₀) = (-dotReal c xa) / 2 := by
      dsimp only [ε]; field_simp
    rw [hmul]; linarith
  have hy_pos : ∀ b ∈ M, b ≠ c → 0 < dotReal b y := fun b hb hne ↦ by
    rw [dotReal_add, dotReal_smul, dotReal_intToReal]
    exact add_pos_of_nonneg_of_pos (hxa_ge b hb hne) (mul_pos hε (by exact_mod_cast hq₀pos b hb))
  let U : Set (Fin d → ℝ) := {z | dotReal c z < 0} ∩
    ⋂ b ∈ M.erase c, {z | 0 < dotReal b z}
  have hUopen : IsOpen U :=
    (isOpen_lt (continuous_dotReal c) continuous_const).inter
      (isOpen_biInter_finset fun b _ ↦ isOpen_lt continuous_const (continuous_dotReal b))
  have hyU : y ∈ U := ⟨hy_lt, by
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro b hb; exact hy_pos b (Finset.mem_of_mem_erase hb) (Finset.mem_erase.mp hb).1⟩
  obtain ⟨r, hr⟩ := exists_ratToReal_mem_open hUopen ⟨y, hyU⟩
  obtain ⟨D, u, hDpos, hu⟩ := exists_common_den_int r
  have hdu : ∀ b : Fin d → ℤ, (dotInt b u : ℝ) = (D : ℝ) * dotReal b (ratToReal r) := fun b ↦ by
    have hq : (dotInt b u : ℚ) = (D : ℚ) * dotRat b r := by
      simp only [dotInt, dotRat, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← hu i]; ring
    rw [dotReal_ratToReal, show (dotInt b u : ℝ) = ((dotInt b u : ℚ) : ℝ) by norm_cast, hq]
    push_cast; rfl
  have hu_lt : dotInt c u < 0 := by
    have : (dotInt c u : ℝ) < 0 := by
      rw [hdu]; exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hDpos) hr.1
    exact_mod_cast this
  have hu_pos : ∀ b ∈ M, b ≠ c → 0 < dotInt b u := fun b hb hne ↦ by
    have hpos : 0 < dotReal b (ratToReal r) :=
      Set.mem_iInter₂.mp hr.2 b (Finset.mem_erase.mpr ⟨hne, hb⟩)
    have : (0 : ℝ) < (dotInt b u : ℝ) := by
      rw [hdu]; exact mul_pos (Nat.cast_pos.mpr hDpos) hpos
    exact_mod_cast this
  let v : Fin d → ℤ := (dotInt c q₀) • u + (-dotInt c u) • q₀
  have hv_zero : dotInt c v = 0 := by rw [dotInt_smul_add_smul]; ring
  have hv_pos : ∀ b ∈ M, b ≠ c → 1 ≤ dotInt b v := fun b hb hne ↦ by
    rw [dotInt_smul_add_smul]
    have h1 := hq₀pos c hc
    have h2 := hu_pos b hb hne
    have h3 := hq₀pos b hb
    nlinarith
  let N : ℕ := M.sup fun b ↦ (-dotInt b w₀).toNat
  refine ⟨w₀ + (N : ℤ) • v, ?_, fun b hb hne ↦ ?_⟩
  · rw [dotInt_add_smul, hw₀, hv_zero, mul_zero, add_zero]
  · rw [dotInt_add_smul]
    have hle : (-dotInt b w₀).toNat ≤ N :=
      Finset.le_sup (f := fun b' ↦ (-dotInt b' w₀).toNat) hb
    have hle' : -dotInt b w₀ ≤ (N : ℤ) := by omega
    have hv1 : 1 ≤ dotInt b v := hv_pos b hb hne
    nlinarith

/-- **Primitive facet description of the real cone and $F$-signature polytope**:
for any finitely generated, saturated, full-rank lattice submonoid `S : AddSubmonoid (Fin d → ℤ)`,
there exists a finite set `M : Finset (Fin d → ℤ)` of primitive integral facet normals cutting out
`realCone S` and presenting `fSignaturePolytope S` as `{x | ∀ a ∈ M, 0 ≤ ∑ i, a i * x i < 1}`. -/
theorem exists_primitive_facets_realCone {S : AddSubmonoid (Fin d → ℤ)}
    (hFG : S.FG)
    (hSat : ∀ u : Fin d → ℤ, (fun i ↦ (u i : ℝ)) ∈ realCone S → u ∈ S)
    (hFull : ∀ w : Fin d → ℤ, ∃ s ∈ S, w + s ∈ S) :
    ∃ M : Finset (Fin d → ℤ),
      (∀ a ∈ M, ∃ w₀ : Fin d → ℤ, ∑ i : Fin d, a i * w₀ i = -1) ∧
      (∀ x : Fin d → ℝ, x ∈ realCone S ↔ ∀ a ∈ M, 0 ≤ ∑ i : Fin d, (a i : ℝ) * x i) ∧
      (∀ x : Fin d → ℝ, x ∈ fSignaturePolytope S ↔
        ∀ a ∈ M, 0 ≤ ∑ i : Fin d, (a i : ℝ) * x i ∧ ∑ i : Fin d, (a i : ℝ) * x i < 1) := by
  classical
  obtain ⟨A₀, hA₀⟩ := exists_finset_int_halfspaces hFG hFull
  obtain ⟨M₀, hM₀, hIrr⟩ :=
    exists_irredundant_halfspaces (P := (realCone S : Set (Fin d → ℝ))) A₀ hA₀
  have hnz : ∀ a ∈ M₀, a ≠ 0 := fun a ha h0 ↦ by
    obtain ⟨xa, hxa, _⟩ := hIrr a ha; simp [h0, dotReal] at hxa
  have hprim : ∀ a ∈ M₀, ∃ (g : ℕ) (a' : Fin d → ℤ), 0 < g ∧ (∀ i, a i = (g : ℤ) * a' i) ∧
      ∃ w₀ : Fin d → ℤ, dotInt a' w₀ = -1 := fun a ha ↦ exists_primitive_rescale (hnz a ha)
  choose gOf pOf hgOf hmulOf hbezOf using hprim
  have hscale : ∀ a (ha : a ∈ M₀) (x : Fin d → ℝ),
      dotReal a x = (gOf a ha : ℝ) * dotReal (pOf a ha) x := fun a ha x ↦ by
    simp only [dotReal, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hmulOf a ha i]; push_cast; ring
  have hscale_nn : ∀ a (ha : a ∈ M₀) (x : Fin d → ℝ),
      0 ≤ dotReal a x ↔ 0 ≤ dotReal (pOf a ha) x := fun a ha x ↦ by
    rw [hscale a ha x, mul_nonneg_iff_of_pos_left (Nat.cast_pos.mpr (hgOf a ha))]
  have hscale_neg : ∀ a (ha : a ∈ M₀) (x : Fin d → ℝ),
      dotReal a x < 0 ↔ dotReal (pOf a ha) x < 0 := fun a ha x ↦ by
    have hg : (0 : ℝ) < (gOf a ha : ℝ) := Nat.cast_pos.mpr (hgOf a ha)
    rw [hscale a ha x, mul_neg_iff]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ by linarith), fun h ↦ Or.inl ⟨hg, h⟩⟩
  let M : Finset (Fin d → ℤ) := M₀.attach.image fun a ↦ pOf a.1 a.2
  have hM_cone : ∀ x : Fin d → ℝ, x ∈ realCone S ↔ ∀ c ∈ M, 0 ≤ dotReal c x := fun x ↦ by
    rw [show (x ∈ realCone S) ↔ x ∈ (realCone S : Set (Fin d → ℝ)) from Iff.rfl, hM₀ x]
    simp only [M, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro h c ⟨a, ha, rfl⟩
      exact (hscale_nn a ha x).mp (h a ha)
    · intro h a ha
      exact (hscale_nn a ha x).mpr (h (pOf a ha) ⟨a, ha, rfl⟩)
  have hM_bez : ∀ c ∈ M, ∃ w₀ : Fin d → ℤ, dotInt c w₀ = -1 := by
    rintro c hc; obtain ⟨⟨a, ha⟩, -, rfl⟩ := Finset.mem_image.mp hc; exact hbezOf a ha
  have hM_nz : ∀ c ∈ M, c ≠ 0 := fun c hc h0 ↦ by
    obtain ⟨w₀, hw₀⟩ := hM_bez c hc; simp [h0, dotInt] at hw₀
  have hM_nn : ∀ c ∈ M, ∀ s ∈ S, 0 ≤ dotInt c s := fun c hc s hs ↦ by
    have := (hM_cone (intToReal s)).mp (intCast_mem_realCone hs) c hc
    rw [dotReal_intToReal] at this; exact_mod_cast this
  obtain ⟨q₀, _, hq₀pos⟩ := exists_strict_interior_point hFull M hM_nn hM_nz
  refine ⟨M, hM_bez, hM_cone, fun x ↦ ⟨fun hx c hc ↦ ?_, fun hx ↦ ?_⟩⟩
  · refine ⟨(hM_cone x).mp hx.1 c hc, ?_⟩
    by_contra hge; push Not at hge
    have hge' : 1 ≤ dotReal c x := hge
    obtain ⟨⟨a, ha⟩, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨xa, hxa, hrest⟩ := hIrr a ha
    obtain ⟨w₀, hw₀⟩ := hbezOf a ha
    obtain ⟨w, hwc, hwb⟩ := exists_separating_lattice_step hc hq₀pos
      ((hscale_neg a ha xa).mp hxa)
      (fun b hb hne ↦ by
        obtain ⟨⟨b₀, hb₀⟩, -, rfl⟩ := Finset.mem_image.mp hb
        have hba : b₀ ≠ a := fun h ↦ hne (by subst h; rfl)
        exact (hscale_nn b₀ hb₀ xa).mp (hrest b₀ hb₀ hba))
      hw₀
    have hxwC : x + intToReal w ∈ realCone S := (hM_cone _).mpr fun b hb ↦ by
      rw [dotReal_add, dotReal_intToReal]
      by_cases hbc : b = pOf a ha
      · subst hbc; rw [hwc]; push_cast; linarith
      · have hbn : (0 : ℝ) ≤ (dotInt b w : ℝ) := by exact_mod_cast hwb b hb hbc
        linarith [(hM_cone x).mp hx.1 b hb]
    have hwnn : 0 ≤ dotReal (pOf a ha) (intToReal w) :=
      (hM_cone _).mp (intCast_mem_realCone (hx.2 w hxwC)) (pOf a ha) hc
    rw [dotReal_intToReal, hwc] at hwnn; norm_num at hwnn
  · refine ⟨(hM_cone x).mpr fun c hc ↦ (hx c hc).1,
      fun w hxw ↦ hSat w ((hM_cone _).mpr fun c hc ↦ ?_)⟩
    have h1 := (hM_cone _).mp hxw c hc
    change 0 ≤ dotReal c (x + intToReal w) at h1
    rw [dotReal_add, dotReal_intToReal] at h1
    have hxc : dotReal c x < 1 := (hx c hc).2
    have hlt : (-1 : ℤ) < dotInt c w := by
      exact_mod_cast show (-1 : ℝ) < (dotInt c w : ℝ) by linarith
    change 0 ≤ dotReal c (intToReal w)
    rw [dotReal_intToReal]; exact_mod_cast (show (0 : ℤ) ≤ dotInt c w by omega)

/-- For any finitely generated, saturated, full-rank lattice submonoid `S`, `fSignaturePolytope S`
is convex. -/
theorem convex_fSignaturePolytope {S : AddSubmonoid (Fin d → ℤ)} (hFG : S.FG)
    (hSat : ∀ u : Fin d → ℤ, (fun i ↦ (u i : ℝ)) ∈ realCone S → u ∈ S)
    (hFull : ∀ w : Fin d → ℤ, ∃ s ∈ S, w + s ∈ S) :
    Convex ℝ (fSignaturePolytope S) := by
  obtain ⟨M, -, -, hM⟩ := exists_primitive_facets_realCone hFG hSat hFull
  intro x hx y hy a b ha hb hab
  rw [hM] at hx hy ⊢
  intro c hc
  have hlin : ∑ i : Fin d, (c i : ℝ) * (a • x + b • y) i =
      a * (∑ i : Fin d, (c i : ℝ) * x i) + b * (∑ i : Fin d, (c i : ℝ) * y i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hlin]
  refine ⟨add_nonneg (mul_nonneg ha (hx c hc).1) (mul_nonneg hb (hy c hc).1), ?_⟩
  rcases eq_or_lt_of_le ha with rfl | hapos
  · rw [zero_add] at hab; subst hab; simpa using (hy c hc).2
  · calc a * (∑ i : Fin d, (c i : ℝ) * x i) + b * (∑ i : Fin d, (c i : ℝ) * y i)
      _ < a * 1 + b * 1 := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx c hc).2 hapos)
          (mul_le_mul_of_nonneg_left (hy c hc).2.le hb)
      _ = 1 := by linarith

/-- For any finitely generated, saturated, full-rank lattice submonoid `S`, the frontier of
`fSignaturePolytope S` has Lebesgue measure zero. -/
theorem volume_frontier_fSignaturePolytope_eq_zero {S : AddSubmonoid (Fin d → ℤ)} (hFG : S.FG)
    (hSat : ∀ u : Fin d → ℤ, (fun i ↦ (u i : ℝ)) ∈ realCone S → u ∈ S)
    (hFull : ∀ w : Fin d → ℤ, ∃ s ∈ S, w + s ∈ S) :
    volume (frontier (fSignaturePolytope S)) = 0 :=
  (convex_fSignaturePolytope hFG hSat hFull).addHaar_frontier volume

end PrimitiveFacets

end AddMonoidAlgebra

end PaperLib

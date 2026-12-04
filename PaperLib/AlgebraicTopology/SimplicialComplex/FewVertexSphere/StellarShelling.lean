module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.GenCollar
public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarComm

import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure

/-!
# Simplex Shelling Step on Combinatorial Balls

The simplex shelling permanence theorem
`PreAbstractSimplicialComplex.IsCombinatorialBall.sup_simplex_of_inter_eq_biUnion_erase`
(`ShellStep(k)`): gluing a `k`-simplex `simplex W` (`1 ≤ k`, `W.card = k + 1`, `W ∉ B`) onto a
combinatorial `k`-ball `B` along a nonempty proper union of facets `⨆ x ∈ R, simplex (W.erase x)`
contained in `B.pseudomanifoldBoundary k` produces a combinatorial `k`-ball `B ⊔ simplex W`.

This module also publicly re-imports
`PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarComm` and
`PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.GenCollar` so downstream modules
have unified access to `boundaryCone`, Zeeman subface commutation, `disjJoin`, `ballBoundary`,
`genCollar_stellarEquivalent`, and `sup_simplex_of_inter_eq_biUnion_erase`.

## Main declarations

- `PreAbstractSimplicialComplex.simplex_inf_simplex`:
  the lattice infimum of two simplices is the simplex on the intersection of their vertex sets.
- `PreAbstractSimplicialComplex.IsCombinatorialBall.sup_simplex_of_inter_eq_biUnion_erase`:
  simplex shelling step on combinatorial $k$-balls ($1 \le k$).
- `PreAbstractSimplicialComplex.stellarShelling_fin_four_witness`:
  concrete `Fin 4` witness gluing two $2$-simplices along a shared boundary edge and coning off the
  resulting boundary into a combinatorial $2$-sphere.
-/

@[expose] public section

open Finset
open PaperLib.PreAbstractSimplicialComplex
  (isCombinatorialBall_map_iff link_pseudomanifoldBoundary_eq map_pseudomanifoldBoundary)
open PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall
  (isCombinatorialManifold isCombinatorialSphere_pseudomanifoldBoundary)
open PaperLib.PreAbstractSimplicialComplex.IsCombinatorialManifold
  (mem_pseudomanifoldBoundary_iff_isCombinatorialBall_link)

namespace PreAbstractSimplicialComplex

/-! ### Simplex intersection, boundary shelling step, and concrete `Fin 4` witness -/

section SimplexShelling

/-- The lattice infimum of two simplices is the simplex on the intersection of their vertex sets. -/
@[simp]
theorem simplex_inf_simplex {ι : Type*} [DecidableEq ι] (U V : Finset ι) :
    simplex U ⊓ simplex V = simplex (U ∩ V) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_inf, mem_simplex, mem_simplex, mem_simplex, subset_inter_iff]
  tauto

private lemma mem_iSup_precomplex {ι : Type*} {α : Sort*} (P : α → PreAbstractSimplicialComplex ι)
    {σ : Finset ι} :
    σ ∈ ⨆ i, P i ↔ ∃ i, σ ∈ P i := by
  change σ ∈ ⋃ K ∈ Set.range P, K.faces ↔ ∃ i, σ ∈ P i
  rw [Set.mem_iUnion₂]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨P i, ⟨i, rfl⟩, hi⟩⟩

private lemma mem_biSup_precomplex {ι α : Type*} (S : Finset α)
    (P : α → PreAbstractSimplicialComplex ι) {σ : Finset ι} :
    σ ∈ ⨆ x ∈ S, P x ↔ ∃ x ∈ S, σ ∈ P x := by
  simp only [mem_iSup_precomplex, exists_prop]

private lemma map_sup_shelling {α β : Type*} [DecidableEq β]
    (K L : PreAbstractSimplicialComplex α) (f : α → β) :
    (K ⊔ L).map f = K.map f ⊔ L.map f := by
  refine SetLike.ext fun τ ↦ ?_
  simp only [mem_sup, mem_map_iff]
  exact ⟨fun ⟨σ, hσ, hEq⟩ ↦ hσ.elim (fun h ↦ Or.inl ⟨σ, h, hEq⟩) (fun h ↦ Or.inr ⟨σ, h, hEq⟩),
    fun h ↦ h.elim (fun ⟨σ, h, hEq⟩ ↦ ⟨σ, Or.inl h, hEq⟩) (fun ⟨σ, h, hEq⟩ ↦ ⟨σ, Or.inr h, hEq⟩)⟩

private lemma stellarEquivalent_sup_simplex_infinite {κ : Type*} [DecidableEq κ] [Infinite κ]
    {B : PreAbstractSimplicialComplex κ} {W R : Finset κ} {k : ℕ}
    (hB : IsCombinatorialBall B k) (hk : 1 ≤ k) (hW : W.card = k + 1)
    (hRW : R ⊆ W) (hR1 : 1 ≤ R.card) (hRk : R.card ≤ k)
    (hinter : B ⊓ simplex W = ⨆ x ∈ R, simplex (W.erase x))
    (hbdry : B ⊓ simplex W ≤ B.pseudomanifoldBoundary k) :
    StellarEquivalent B (B ⊔ simplex W) := by
  have hB_sup_fin : (B ⊔ simplex W).faces.Finite :=
    (hB.finite_faces.union (finite_faces_simplex W)).subset fun _ h ↦ mem_sup.mp h
  have hR_not_B : R ∉ B := by
    intro hRB
    have hRW_mem : R ∈ B ⊓ simplex W :=
      mem_inf.mpr ⟨hRB, mem_simplex.mpr ⟨card_pos.mp (by omega), hRW⟩⟩
    rw [hinter, mem_biSup_precomplex] at hRW_mem
    obtain ⟨x, hxR, hx_er⟩ := hRW_mem
    exact notMem_erase x W ((mem_simplex.mp hx_er).2 hxR)
  rcases eq_or_lt_of_le hR1 with hR_one | hR_two
  · -- Case `R.card = 1`: single-ridge boundary attachment.
    obtain ⟨r, rfl⟩ := card_eq_one.mp hR_one.symm
    have hrW : r ∈ W := hRW (mem_singleton_self r)
    have hr_not_B : ({r} : Finset κ) ∉ B := hR_not_B
    let ρ := W.erase r
    have hρc : ρ.card = k := by
      rw [card_erase_of_mem hrW, hW]
      omega
    have hρne : ρ.Nonempty := card_pos.mp (by omega)
    have hrρ : r ∉ ρ := notMem_erase r W
    have hW_eq : insert r ρ = W := insert_erase hrW
    have hρ_inter : ρ ∈ B ⊓ simplex W := by
      rw [hinter, mem_biSup_precomplex]
      exact ⟨r, mem_singleton_self r, self_mem_simplex.mpr hρne⟩
    have hρ_B : ρ ∈ B := (mem_inf.mp hρ_inter).1
    have hρ_bdry : ρ ∈ B.pseudomanifoldBoundary k := hbdry hρ_inter
    have hρ_br : B.IsBoundaryRidge k ρ := by
      obtain ⟨-, ρ', hρ', hsub⟩ := mem_pseudomanifoldBoundary_iff.mp hρ_bdry
      have hρ'c : ρ'.card = k := (isRidge_iff.mp (isBoundaryRidge_iff.mp hρ').1).2
      exact eq_of_subset_of_card_le hsub (by rw [hρc, hρ'c]) ▸ hρ'
    obtain ⟨-, φ, hφ_inc, hφ_uniq⟩ := isBoundaryRidge_iff_existsUnique.mp hρ_br
    obtain ⟨hφB, hρφ, hφc⟩ := mem_incidentFacets_iff.mp hφ_inc
    have hφρ_card : (φ \ ρ).card = 1 := by
      rw [card_sdiff_of_subset hρφ, hφc, hρc]
      omega
    obtain ⟨z, hz_sdiff⟩ := card_eq_one.mp hφρ_card
    have hz_mem : z ∈ φ \ ρ := hz_sdiff ▸ mem_singleton_self z
    have hzρ : z ∉ ρ := (mem_sdiff.mp hz_mem).2
    have hφ_eq : φ = insert z ρ := by
      rw [← sdiff_union_of_subset hρφ, hz_sdiff, singleton_union]
    have hzr : z ≠ r := fun e ↦ hr_not_B (e ▸ singleton_mem_of_mem hφB (mem_sdiff.mp hz_mem).1)
    have hlink_ρ : link B ρ = point z := by
      refine SetLike.ext fun ω ↦ ?_
      rw [mem_link_nonempty, mem_point]
      constructor
      · rintro ⟨hωne, hdis, hωρB⟩
        obtain ⟨η, hηB, hsub, hηc⟩ := hB.isPure.exists_coface hωρB
        have hηφ : η = φ :=
          hφ_uniq η (mem_incidentFacets_iff.mpr ⟨hηB, subset_union_right.trans hsub, hηc⟩)
        have hω_sub_z : ω ⊆ {z} := fun x hx ↦ by
          have hx_in : x ∈ insert z ρ := hφ_eq ▸ hηφ ▸ hsub (mem_union_left ρ hx)
          exact mem_singleton.mpr ((mem_insert.mp hx_in).resolve_right (disjoint_left.mp hdis hx))
        exact hωne.subset_singleton_iff.mp hω_sub_z
      · rintro rfl
        exact ⟨singleton_nonempty z, disjoint_singleton_left.mpr hzρ,
          by rwa [singleton_union, ← hφ_eq]⟩
    obtain ⟨w, hw_avoid, hw_not⟩ := exists_fresh_vertex hB_sup_fin {r, z}
    have hwr : w ≠ r := fun e ↦ hw_avoid (by simp [e])
    have hwz : w ≠ z := fun e ↦ hw_avoid (by simp [e])
    have hwB : ({w} : Finset κ) ∉ B := fun h ↦ hw_not (Or.inl h)
    have hwBW : ({w} : Finset κ) ∉ B ⊔ simplex W := hw_not
    have hw_not_ρ : w ∉ ρ := fun h ↦ hwB (singleton_mem_of_mem hρ_B h)
    have hrz_mem : ({r, z} : Finset κ) ∈ stellarSubdivision B ρ r := by
      rw [insert_mem_stellarSubdivision_iff (by simpa [eq_comm] using hzr)]
      refine ⟨fun hs ↦ ?_, by rwa [singleton_union, ← hφ_eq]⟩
      obtain ⟨x, hx⟩ := hρne
      exact hzρ (mem_singleton.mp (hs hx) ▸ hx)
    have hw_not_sdBr : ({w} : Finset κ) ∉ stellarSubdivision B ρ r := by
      rw [mem_stellarSubdivision_iff_of_notMem (by simpa using hwr.symm)]
      exact fun h ↦ hwB h.1
    have hrz_not_del : ({r, z} : Finset κ) ∉ deletion B ρ :=
      fun h ↦ hr_not_B (singleton_mem_of_mem (deletion_le h) (mem_insert_self r {z}))
    have hw_not_del : ({w} : Finset κ) ∉ deletion B ρ := fun h ↦ hwB (deletion_le h)
    have hsb_rz : simplexBoundary ρ ⊓ simplex ({r, z} : Finset κ) = ⊥ :=
      inf_eq_bot_iff_forall_singleton.mpr fun x hxsb hxrz ↦ by
        have hxρ : x ∈ ρ := (mem_simplexBoundary.mp hxsb).2.subset (mem_singleton_self x)
        exact (mem_insert.mp (singleton_mem_simplex.mp hxrz)).elim
          (fun e ↦ hrρ (e ▸ hxρ)) (fun e ↦ hzρ (mem_singleton.mp e ▸ hxρ))
    have hrz_sb : simplex ({r, z} : Finset κ) ⊓ simplexBoundary ρ = ⊥ :=
      (inf_comm _ _).trans hsb_rz
    have hw_not_sb : ({w} : Finset κ) ∉ simplexBoundary ρ :=
      fun h ↦ hw_not_ρ ((mem_simplexBoundary.mp h).2.subset (mem_singleton_self w))
    have hρ_pr : simplex ρ ⊓ point r = ⊥ :=
      (inf_comm _ _).trans (point_inf_eq_bot_iff.mpr fun h ↦ hrρ (singleton_mem_simplex.mp h))
    have hEq_r1 : stellarSubdivision (stellarSubdivision B ρ r) {r, z} w =
        stellarSubdivision (B ⊔ simplex W) ρ w := by
      have hW_join : simplex W = disjJoin (simplex ρ) (point r) := by
        rw [disjJoin_comm, disjJoin_point_simplex, hW_eq]
      rw [stellarSubdivision_eq_deletion_sup_disjJoin hρ_B hr_not_B,
        closedStar_inf_deletion_eq_disjJoin hρ_B, hlink_ρ,
        disjJoin_comm (simplexBoundary ρ) (point z),
        ← disjJoin_assoc (point r) (point z), disjJoin_point_point r z,
        disjJoin_comm (simplex {r, z}) (simplexBoundary ρ),
        stellarSubdivision_sup,
        stellarSubdivision_eq_self_of_notMem hw_not_del (insert_nonempty r {z}) hrz_not_del,
        stellarSubdivision_disjJoin_right hsb_rz (insert_nonempty r {z}) hrz_sb hw_not_sb,
        stellarSubdivision_simplex_self (insert_nonempty r {z}) (by simp [hwr, hwz]),
        simplexBoundary_pair_eq_sup_point hzr.symm,
        stellarSubdivision_sup, hW_join,
        stellarSubdivision_eq_deletion_sup_disjJoin hρ_B hwB,
        closedStar_inf_deletion_eq_disjJoin hρ_B, hlink_ρ,
        stellarSubdivision_disjJoin_left hρ_pr hρne hρ_pr
          (fun h ↦ hwr (singleton_inj.mp (mem_point.mp h))),
        stellarSubdivision_simplex_self hρne hw_not_ρ]
      simp only [disjJoin_sup_left, disjJoin_sup_right, disjJoin_assoc,
        disjJoin_comm (point w)]
      ac_rfl
    exact (stellarEquivalent_stellarSubdivision hρ_B hr_not_B).trans
      ((stellarEquivalent_stellarSubdivision hrz_mem hw_not_sdBr).trans
        (hEq_r1 ▸ (stellarEquivalent_stellarSubdivision (Or.inl hρ_B) hwBW).symm))
  · -- Case `2 ≤ R.card`: collar shelling along `σ = W \ R` and `D = link B σ`.
    let σ := W \ R
    have hσ_sub_W : σ ⊆ W := sdiff_subset
    have hdis_σR : Disjoint σ R := sdiff_disjoint
    have hW_union : σ ∪ R = W := sdiff_union_of_subset hRW
    have hσc : σ.card = k + 1 - R.card := by
      rw [card_sdiff_of_subset hRW, hW]
    have hσne : σ.Nonempty := card_pos.mp (by omega)
    obtain ⟨x₀, hx₀R⟩ := card_pos.mp (by omega : 0 < R.card)
    have hσ_sub_er : σ ⊆ W.erase x₀ :=
      subset_erase.mpr ⟨hσ_sub_W, fun h ↦ disjoint_left.mp hdis_σR h hx₀R⟩
    have hσ_inter : σ ∈ B ⊓ simplex W := by
      rw [hinter, mem_biSup_precomplex]
      exact ⟨x₀, hx₀R, mem_simplex.mpr ⟨hσne, hσ_sub_er⟩⟩
    have hσ_B : σ ∈ B := (mem_inf.mp hσ_inter).1
    have hσ_bdry : σ ∈ B.pseudomanifoldBoundary k := hbdry hσ_inter
    let m := R.card - 1
    have hm1 : 1 ≤ m := by omega
    have hdim_eq : k - σ.card = m := by omega
    let D := link B σ
    have hD_ball : IsCombinatorialBall D m := by
      rw [← hdim_eq]
      exact (mem_pseudomanifoldBoundary_iff_isCombinatorialBall_link
        (isCombinatorialManifold hB) hk hσ_B (by omega)).mp hσ_bdry
    have hsbR_le : simplexBoundary R ≤ D.pseudomanifoldBoundary m := by
      rw [show m = k - σ.card by omega, ← link_pseudomanifoldBoundary_eq B (by omega)]
      intro α hα
      obtain ⟨hαne, hαR⟩ := mem_simplexBoundary.mp hα
      obtain ⟨y, hyR⟩ := sdiff_nonempty.mpr (fun hsub ↦ hαR.ne (Subset.antisymm hαR.subset hsub))
      have hy_in_R : y ∈ R := (mem_sdiff.mp hyR).1
      have hy_not_α : y ∉ α := (mem_sdiff.mp hyR).2
      have hα_er : α ∪ σ ⊆ W.erase y := subset_erase.mpr
        ⟨union_subset (hαR.subset.trans hRW) hσ_sub_W,
          fun h ↦ (mem_union.mp h).elim hy_not_α
            (fun hσ ↦ disjoint_left.mp hdis_σR hσ hy_in_R)⟩
      have hασ_inter : α ∪ σ ∈ B ⊓ simplex W := by
        rw [hinter, mem_biSup_precomplex]
        exact ⟨y, hy_in_R, mem_simplex.mpr ⟨hαne.mono subset_union_left, hα_er⟩⟩
      exact mem_link_nonempty.mpr ⟨hαne, hdis_σR.symm.mono_left hαR.subset, hbdry hασ_inter⟩
    have hbdryD_eq : ballBoundary D m = simplexBoundary R := by
      rw [ballBoundary_of_ne_zero D (by omega)]
      exact (eq_of_le_of_isCombinatorialSphere hsbR_le
        (isCombinatorialSphere_simplexBoundary (n := m - 1) (by omega))
        (isCombinatorialSphere_pseudomanifoldBoundary hD_ball hm1)).symm
    obtain ⟨v, _, hv_not⟩ := exists_fresh_vertex hB_sup_fin ∅
    obtain ⟨u, huv_s, hu_not⟩ := exists_fresh_vertex hB_sup_fin {v}
    have hvu : v ≠ u := fun e ↦ huv_s (mem_singleton.mpr e.symm)
    have hvB : ({v} : Finset κ) ∉ B := fun h ↦ hv_not (Or.inl h)
    have huB : ({u} : Finset κ) ∉ B := fun h ↦ hu_not (Or.inl h)
    have hvW : v ∉ W := fun h ↦ hv_not (Or.inr (singleton_mem_simplex.mpr h))
    have huW : u ∉ W := fun h ↦ hu_not (Or.inr (singleton_mem_simplex.mpr h))
    have hvσ : v ∉ σ := fun h ↦ hvW (hσ_sub_W h)
    have huσ : u ∉ σ := fun h ↦ huW (hσ_sub_W h)
    have hvR : v ∉ R := fun h ↦ hvW (hRW h)
    have huR : u ∉ R := fun h ↦ huW (hRW h)
    have hsbσ_D : simplexBoundary σ ⊓ D = ⊥ :=
      inf_eq_bot_iff_forall_singleton.mpr fun x hxsb hxD ↦
        disjoint_left.mp (mem_link.mp hxD).2.1 (mem_singleton_self x)
          ((mem_simplexBoundary.mp hxsb).2.subset (mem_singleton_self x))
    have hsub_collar : disjJoin (simplexBoundary σ) D ⊔ disjJoin ⊥ (ballBoundary D m) ≤
        deletion B σ := by
      rw [← closedStar_inf_deletion_eq_disjJoin hσ_B, disjJoin_bot_left]
      exact sup_le inf_le_right ((ballBoundary_le D m).trans (link_le_deletion_of_nonempty hσne))
    have hv_collar : ({v} : Finset κ) ∉ deletion B σ ⊔ simplexBoundary σ ⊔ ⊥ := by
      rintro ((hdel | hsb) | h0)
      · exact hvB (deletion_le hdel)
      · exact hvσ ((mem_simplexBoundary.mp hsb).2.subset (mem_singleton_self v))
      · exact h0
    have hu_collar : ({u} : Finset κ) ∉ deletion B σ ⊔ simplexBoundary σ ⊔ ⊥ := by
      rintro ((hdel | hsb) | h0)
      · exact huB (deletion_le hdel)
      · exact huσ ((mem_simplexBoundary.mp hsb).2.subset (mem_singleton_self u))
      · exact h0
    have hse_collar := genCollar_stellarEquivalent hD_ball
      (hB.finite_faces.subset deletion_le) (finite_faces_simplexBoundary σ) Set.finite_empty
      hsub_collar hsbσ_D (bot_inf_eq D) hv_collar hu_collar hvu
    have hLHS_eq : deletion B σ ⊔ disjJoin (simplexBoundary σ) (disjJoin (point v) D) ⊔
          disjJoin ⊥ (disjJoin (point v) (ballBoundary D m)) =
        stellarSubdivision B σ v := by
      rw [disjJoin_bot_left, stellarSubdivision_eq_deletion_sup_disjJoin hσ_B hvB,
        closedStar_inf_deletion_eq_disjJoin hσ_B,
        disjJoin_comm (point v) (disjJoin (simplexBoundary σ) D),
        disjJoin_assoc (simplexBoundary σ) D (point v), disjJoin_comm D (point v),
        sup_assoc, sup_eq_left.mpr ((disjJoin_mono le_rfl (ballBoundary_le D m)).trans
          (right_le_disjJoin (simplexBoundary σ) _))]
    have hRne : R.Nonempty := card_pos.mp (by omega)
    have hR_not_sdBu : R ∉ stellarSubdivision B σ u := by
      rw [mem_stellarSubdivision_iff_of_notMem huR]
      exact fun h ↦ hR_not_B h.1
    have hv_not_sdBu : ({v} : Finset κ) ∉ stellarSubdivision B σ u := by
      rw [mem_stellarSubdivision_iff_of_notMem (by simpa using hvu.symm)]
      exact fun h ↦ hvB h.1
    have hσ_R_dis : simplex σ ⊓ simplex R = ⊥ :=
      inf_eq_bot_iff_forall_singleton.mpr fun x hxσ hxR ↦
        disjoint_left.mp hdis_σR (singleton_mem_simplex.mp hxσ) (singleton_mem_simplex.mp hxR)
    have hR_sbσu : simplex R ⊓ disjJoin (simplexBoundary σ) (point u) = ⊥ := by
      rw [inf_comm, disjJoin_inf_eq_bot_iff]
      exact ⟨eq_bot_iff.mpr ((inf_le_inf_right _ simplexBoundary_le_simplex).trans hσ_R_dis.le),
        point_inf_eq_bot_iff.mpr fun h ↦ huR (singleton_mem_simplex.mp h)⟩
    have hRHS_eq : deletion B σ ⊔
          disjJoin (simplexBoundary σ)
            (disjJoin (point u) D ⊔ disjJoin (simplex {u, v}) (ballBoundary D m)) ⊔
          disjJoin ⊥ (disjJoin (point v) (ballBoundary D m)) =
        stellarSubdivision (stellarSubdivision (B ⊔ simplex W) σ u) R v := by
      have habsorb : disjJoin (point v) (simplexBoundary R) ≤
          disjJoin (simplexBoundary σ)
            (disjJoin (point u) D ⊔ disjJoin (simplex {u, v}) (simplexBoundary R)) :=
        ((disjJoin_mono (simplex_singleton v ▸ simplex_mono (by simp)) le_rfl).trans
          le_sup_right).trans (right_le_disjJoin (simplexBoundary σ) _)
      have hW_join : simplex W = disjJoin (simplex σ) (simplex R) := by
        rw [disjJoin_simplex, hW_union]
      rw [disjJoin_bot_left, hbdryD_eq, sup_assoc, sup_eq_left.mpr habsorb,
        stellarSubdivision_sup, hW_join,
        stellarSubdivision_disjJoin_left hσ_R_dis hσne hσ_R_dis
          (fun h ↦ huR (singleton_mem_simplex.mp h)),
        stellarSubdivision_simplex_self hσne huσ,
        stellarSubdivision_sup,
        stellarSubdivision_eq_self_of_notMem hv_not_sdBu hRne hR_not_sdBu,
        stellarSubdivision_eq_deletion_sup_disjJoin hσ_B huB,
        closedStar_inf_deletion_eq_disjJoin hσ_B,
        ← disjJoin_assoc (point u) (simplexBoundary σ) D,
        disjJoin_comm (point u) (simplexBoundary σ),
        disjJoin_assoc (simplexBoundary σ) (point u) D,
        stellarSubdivision_disjJoin_right ((inf_comm _ _).trans hR_sbσu) hRne hR_sbσu
          (by rw [singleton_mem_disjJoin_iff, mem_point, singleton_inj]
              exact fun h ↦ h.elim
                (fun hsb ↦ hvσ ((mem_simplexBoundary.mp hsb).2.subset (mem_singleton_self v))) hvu),
        stellarSubdivision_simplex_self hRne hvR]
      simp only [disjJoin_sup_right, disjJoin_assoc,
        disjJoin_comm (simplexBoundary R) (point v),
        ← disjJoin_assoc (point u) (point v), disjJoin_point_point u v]
      ac_rfl
    have hR_mem_sdBWu : R ∈ stellarSubdivision (B ⊔ simplex W) σ u := by
      refine (mem_stellarSubdivision_iff_of_notMem huR).mpr
        ⟨Or.inr (mem_simplex.mpr ⟨hRne, hRW⟩), fun hsub ↦ ?_⟩
      obtain ⟨x, hx⟩ := hσne
      exact disjoint_left.mp hdis_σR hx (hsub hx)
    have hv_not_sdBWu : ({v} : Finset κ) ∉ stellarSubdivision (B ⊔ simplex W) σ u := by
      rw [mem_stellarSubdivision_iff_of_notMem (by simpa using hvu.symm)]
      exact fun h ↦ hv_not h.1
    exact (stellarEquivalent_stellarSubdivision hσ_B hvB).trans
      ((hLHS_eq ▸ hRHS_eq ▸ hse_collar).trans
        ((stellarEquivalent_stellarSubdivision hR_mem_sdBWu hv_not_sdBWu).symm.trans
          (stellarEquivalent_stellarSubdivision (Or.inl hσ_B) hu_not).symm))

/-- **Simplex Shelling Step**: gluing a `k`-simplex `simplex W` (`1 ≤ k`, `W.card = k + 1`,
`W ∉ B`) onto a combinatorial `k`-ball `B` along a nonempty proper union of facets
`⨆ x ∈ R, simplex (W.erase x)` (`R ⊆ W`, `1 ≤ R.card`, `R.card ≤ k`) contained in
`B.pseudomanifoldBoundary k` yields a combinatorial `k`-ball `B ⊔ simplex W`. -/
theorem IsCombinatorialBall.sup_simplex_of_inter_eq_biUnion_erase {ι : Type*} [DecidableEq ι]
    {B : PreAbstractSimplicialComplex ι} {W R : Finset ι} {k : ℕ}
    (hB : IsCombinatorialBall B k) (hk : 1 ≤ k) (hW : W.card = k + 1) (hWnot : W ∉ B)
    (hRW : R ⊆ W) (hR1 : 1 ≤ R.card) (hRk : R.card ≤ k)
    (hinter : B ⊓ simplex W = ⨆ x ∈ R, simplex (W.erase x))
    (hbdry : B ⊓ simplex W ≤ B.pseudomanifoldBoundary k) :
    IsCombinatorialBall (B ⊔ simplex W) k := by
  by_cases hWB : W ∈ B
  · exact (hWnot hWB).elim
  · let f : ι → ℕ ⊕ ι := Sum.inr
    have hf : Function.Injective f := Sum.inr_injective
    have hB' : IsCombinatorialBall (B.map f) k := hB.map f hf
    have hW' : (W.image f).card = k + 1 := by rw [card_image_of_injective W hf, hW]
    have hR'W' : R.image f ⊆ W.image f := image_subset_image hRW
    have hR'1 : 1 ≤ (R.image f).card := by rwa [card_image_of_injective R hf]
    have hR'k : (R.image f).card ≤ k := by rwa [card_image_of_injective R hf]
    have hinter' : B.map f ⊓ simplex (W.image f) =
        ⨆ y ∈ R.image f, simplex ((W.image f).erase y) := by
      refine SetLike.ext fun ω ↦ ?_
      rw [mem_inf, ← map_simplex, mem_biSup_precomplex]
      constructor
      · rintro ⟨⟨σ₁, hσ₁B, rfl⟩, ⟨σ₂, hσ₂W, hEq⟩⟩
        have h12 : σ₁ = σ₂ := image_injective hf hEq.symm
        have hmem : σ₁ ∈ B ⊓ simplex W := mem_inf.mpr ⟨hσ₁B, h12 ▸ hσ₂W⟩
        rw [hinter, mem_biSup_precomplex] at hmem
        obtain ⟨x, hxR, hx_er⟩ := hmem
        refine ⟨f x, mem_image_of_mem f hxR, ?_⟩
        rw [← image_erase hf, ← map_simplex]
        exact mem_map_iff.mpr ⟨σ₁, hx_er, rfl⟩
      · rintro ⟨_, hyR', hω⟩
        obtain ⟨x, hxR, rfl⟩ := mem_image.mp hyR'
        rw [← image_erase hf, ← map_simplex] at hω
        obtain ⟨σ, hσ_er, rfl⟩ := mem_map_iff.mp hω
        have hmem : σ ∈ B ⊓ simplex W := by
          rw [hinter, mem_biSup_precomplex]
          exact ⟨x, hxR, hσ_er⟩
        exact ⟨mem_map_iff.mpr ⟨σ, (mem_inf.mp hmem).1, rfl⟩,
          mem_map_iff.mpr ⟨σ, (mem_inf.mp hmem).2, rfl⟩⟩
    have hbdry' : B.map f ⊓ simplex (W.image f) ≤ (B.map f).pseudomanifoldBoundary k := by
      rw [← map_pseudomanifoldBoundary B k hf]
      intro ω hω
      obtain ⟨hωB, hωW⟩ := mem_inf.mp hω
      obtain ⟨σ₁, hσ₁B, rfl⟩ := mem_map_iff.mp hωB
      obtain ⟨σ₂, hσ₂W, hEq⟩ := mem_map_iff.mp ((map_simplex (V := W) (f := f)).symm ▸ hωW)
      have h12 : σ₁ = σ₂ := image_injective hf hEq.symm
      exact mem_map_iff.mpr ⟨σ₁, hbdry (mem_inf.mpr ⟨hσ₁B, h12 ▸ hσ₂W⟩), rfl⟩
    have hse := stellarEquivalent_sup_simplex_infinite hB' hk hW' hR'W' hR'1 hR'k hinter' hbdry'
    have hmap_sup : ((B ⊔ simplex W).map f) = B.map f ⊔ simplex (W.image f) := by
      rw [map_sup_shelling, map_simplex]
    refine (isCombinatorialBall_map_iff hf).mp ?_
    rw [hmap_sup]
    exact hB'.of_stellarEquivalentUpToRelabeling hse.symm.stellarEquivalentUpToRelabeling

/-- Concrete `[Nontrivial]` witness on `Fin 4`: shelling `simplex {1, 2, 3}` onto the `2`-ball
`simplex {0, 1, 2}` along their shared boundary ridge `{1, 2}` yields a combinatorial `2`-ball, and
its `boundaryCone` is a combinatorial `2`-sphere. -/
theorem stellarShelling_fin_four_witness :
    IsCombinatorialBall
        (simplex ({0, 1, 2} : Finset (Fin 4)) ⊔ simplex {1, 2, 3}) 2 ∧
      IsCombinatorialSphere
        (boundaryCone (simplex ({0, 1, 2} : Finset (Fin 4)) ⊔ simplex {1, 2, 3}) 2) 2 := by
  let V₀ : Finset (Fin 4) := {0, 1, 2}
  let W₀ : Finset (Fin 4) := {1, 2, 3}
  let R₀ : Finset (Fin 4) := {3}
  have hB₀ : IsCombinatorialBall (simplex V₀) 2 := isCombinatorialBall_simplex (by decide)
  have hinter : simplex V₀ ⊓ simplex W₀ = ⨆ x ∈ R₀, simplex (W₀.erase x) := by
    rw [simplex_inf_simplex]
    refine SetLike.ext fun σ ↦ ?_
    rw [mem_biSup_precomplex]
    have her : W₀.erase 3 = V₀ ∩ W₀ := by decide
    exact ⟨fun hσ ↦ ⟨3, by decide, her.symm ▸ hσ⟩, fun ⟨x, hxR, hσ⟩ ↦ by
      have hx3 : x = 3 := by simpa [R₀] using hxR
      exact her ▸ hx3 ▸ hσ⟩
  have hbdry : simplex V₀ ⊓ simplex W₀ ≤ (simplex V₀).pseudomanifoldBoundary 2 := by
    rw [simplex_inf_simplex, pseudomanifoldBoundary_simplex (by decide) (by decide)]
    intro σ hσ
    obtain ⟨hne, hsub⟩ := mem_simplex.mp hσ
    refine mem_simplexBoundary.mpr
      ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨hsub.trans inter_subset_left, fun hEq ↦ ?_⟩⟩
    have h0 : (0 : Fin 4) ∈ V₀ ∩ W₀ := hsub (hEq ▸ by decide)
    exact absurd h0 (by decide)
  have hBall : IsCombinatorialBall (simplex V₀ ⊔ simplex W₀) 2 :=
    hB₀.sup_simplex_of_inter_eq_biUnion_erase (by decide) (by decide)
      (fun h ↦ absurd ((mem_simplex.mp h).2 (by decide : (3 : Fin 4) ∈ W₀)) (by decide))
      (by decide) (by decide) (by decide) hinter hbdry
  exact ⟨hBall, hBall.isCombinatorialSphere_boundaryCone (by decide)⟩

end SimplexShelling

end PreAbstractSimplicialComplex

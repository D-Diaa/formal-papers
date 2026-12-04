module

public import PaperLib.AlgebraicTopology.SimplicialComplex.HomologySphere
public import PaperLib.AlgebraicTopology.SimplicialComplex.Orientability

import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.AcyclicSevenCollapsible
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.BarycentricNhds
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.ComplementAcyclic
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.DerivedBall
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.NonEvasive
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarGluing
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.SubdivisionBetti
import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.LinkCycle
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.ZeroDimensional

/-!
# Bagchi--Datta Homology-Sphere Recognition and Dimension-One Unconditional Sphereness

This module proves the Bagchi--Datta combinatorial triangulation theorem for homology spheres of
Picard number at most seven under standard Lean axioms, derives its ergonomic recognition
interfaces and inductive PL-sphereness corollaries, and establishes both the unconditional
dimension-`1` manifold-to-sphere recognition theorem (for arbitrary Picard number) and sharp
counterexamples showing that neither the $\mathbb{Z}_2$-homology-sphere hypothesis nor the
combinatorial-manifold hypothesis can be omitted.

## Main definitions

- `AbstractSimplicialComplex.triangleWithPendant`:
  sharpness witness on `Fin 4` (a hollow triangle with a pendant edge) showing that dropping
  `IsCombinatorialManifold` fails even at Picard number `2`.

## Main results

- `AbstractSimplicialComplex.bagchi_datta_isCombinatorialSphere_of_picard_le_seven`:
  Bagchi--Datta's recognition theorem proving that every finite combinatorial `k`-manifold of
  Picard number `|V| - (k + 1) ≤ 7` that is a $\mathbb{Z}_2$-homology `k`-sphere is a
  combinatorial `k`-sphere.
- `AbstractSimplicialComplex`
  `.isCombinatorialSphere_of_forall_link_isZMod2HomologySphere_picard_le_seven`,
  `AbstractSimplicialComplex`
  `.isCombinatorialSphere_iff_forall_link_isZMod2HomologySphere_picard_le_seven`,
  `AbstractSimplicialComplex`
  `.isCombinatorialSphere_of_forall_vertex_link_isCombinatorialSphere_of_picard_le_seven`:
  inductive face-link and vertex-link PL-sphereness criteria for Picard number at most `7`.
- `AbstractSimplicialComplex.isCombinatorialSphere_of_isCombinatorialManifold_one`:
  unconditional theorem proving that every finite combinatorial `1`-manifold that is a
  $\mathbb{Z}_2$-homology `1`-sphere is a combinatorial `1`-sphere, with no Picard-number
  restriction.
- `AbstractSimplicialComplex.picard_rp2Six_le_seven`,
  `AbstractSimplicialComplex.isCombinatorialManifold_rp2Six`,
  `AbstractSimplicialComplex.not_isZMod2HomologySphere_rp2Six`,
  `AbstractSimplicialComplex.not_isCombinatorialSphere_rp2Six`:
  sharpness witness on $\mathbb{RP}^2_6$ (`rp2Six`) showing that dropping `IsZMod2HomologySphere`
  fails even at Picard number `3`.
- `AbstractSimplicialComplex.picard_triangleWithPendant_le_seven`,
  `AbstractSimplicialComplex.isZMod2HomologySphere_triangleWithPendant`,
  `AbstractSimplicialComplex.not_isCombinatorialManifold_triangleWithPendant`,
  `AbstractSimplicialComplex.not_isCombinatorialSphere_triangleWithPendant`:
  sharpness results for `triangleWithPendant`.

## References

* B. Bagchi and B. Datta, *Combinatorial triangulations of homology spheres* (2005), Discrete
  Mathematics, doi:10.1016/j.disc.2005.06.026.
* B. Bagchi and B. Datta, *On stellated spheres and a tightness criterion for combinatorial
  manifolds* (2013), European Journal of Combinatorics, doi:10.1016/j.ejc.2013.07.018.
* D. W. Walkup, *The lower bound conjecture for 3- and 4-manifolds* (1970), Acta Mathematica,
  doi:10.1007/bf02392331.
* C. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology* (1972),
  Springer-Verlag, doi:10.1007/978-3-642-81735-9.

## Tags

simplicial complex, combinatorial sphere, homology sphere, Bagchi--Datta theorem
-/

public section

open Finset

universe u

namespace AbstractSimplicialComplex

/-! ### 1. Unconditional dimension-`1` recognition for arbitrary Picard number -/

section DimOne

private def cyclePrecomplex (m : ℕ) (hm : 0 < m) : PreAbstractSimplicialComplex (Fin m) :=
  PreAbstractSimplicialComplex.ofFacetFinset
    (Finset.univ.image fun i : Fin m ↦ {i, PreAbstractSimplicialComplex.cycNext hm i})

private lemma mem_cyclePrecomplex_iff {m : ℕ} {hm : 0 < m} {σ : Finset (Fin m)} :
    σ ∈ cyclePrecomplex m hm ↔
      (∃ a : Fin m, σ = {a}) ∨
        ∃ a b : Fin m, a ≠ b ∧ PreAbstractSimplicialComplex.cycAdj m a b ∧ σ = {a, b} := by
  rw [cyclePrecomplex, PreAbstractSimplicialComplex.mem_ofFacetFinset_iff]
  constructor
  · rintro ⟨hσne, φ, hφ, hσφ⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hφ
    let j := PreAbstractSimplicialComplex.cycNext hm i
    change σ ⊆ {i, j} at hσφ
    have hc : σ.card = 1 ∨ σ.card = 2 := by
      have hpos := Finset.card_pos.mpr hσne
      have hle : σ.card ≤ 2 := (Finset.card_le_card hσφ).trans (Finset.card_insert_le i {j})
      omega
    rcases hc with hc1 | hc2
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
      exact Or.inl ⟨a, rfl⟩
    · have hij : i ≠ j := fun h ↦ by
        have := Finset.card_le_card hσφ
        rw [h, Finset.insert_eq_of_mem (Finset.mem_singleton_self j), Finset.card_singleton, hc2]
          at this
        omega
      have hσeq : σ = {i, j} :=
        Finset.eq_of_subset_of_card_le hσφ (by rw [hc2, Finset.card_pair hij])
      exact Or.inr ⟨i, j, hij,
        (PreAbstractSimplicialComplex.cycAdj_iff_eq_next_or_prev hm i j).mpr (Or.inl rfl), hσeq⟩
  · rintro (⟨a, rfl⟩ | ⟨a, b, -, hadj, rfl⟩)
    · exact ⟨by simp, _, Finset.mem_image_of_mem _ (Finset.mem_univ a),
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a _)⟩
    · rcases (PreAbstractSimplicialComplex.cycAdj_iff_eq_next_or_prev hm a b).mp hadj with
        rfl | rfl
      · exact ⟨by simp, _, Finset.mem_image_of_mem _ (Finset.mem_univ a), Finset.Subset.rfl⟩
      · refine ⟨by simp, _,
          Finset.mem_image_of_mem _ (Finset.mem_univ (PreAbstractSimplicialComplex.cycPrev hm a)),
          ?_⟩
        rw [PreAbstractSimplicialComplex.cycNext_cycPrev hm a, Finset.pair_comm]

private lemma cyclePrecomplex_three_eq_simplexBoundary :
    cyclePrecomplex 3 (by omega) =
      PreAbstractSimplicialComplex.simplexBoundary (Finset.univ : Finset (Fin 3)) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_cyclePrecomplex_iff, PreAbstractSimplicialComplex.mem_simplexBoundary]
  constructor
  · rintro (⟨a, rfl⟩ | ⟨a, b, hab, -, rfl⟩)
    · exact ⟨by simp, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ by
        have hc := congrArg Finset.card h; simp at hc⟩⟩
    · refine ⟨by simp, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ ?_⟩⟩
      have hc := congrArg Finset.card h
      rw [Finset.card_pair hab, Finset.card_univ, Fintype.card_fin] at hc; omega
  · rintro ⟨hσne, hσss⟩
    have hlt := Finset.card_lt_card hσss
    rw [Finset.card_univ, Fintype.card_fin] at hlt
    have hpos := Finset.card_pos.mpr hσne
    have h12 : σ.card = 1 ∨ σ.card = 2 := by omega
    rcases h12 with hc1 | hc2
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc1
      exact Or.inl ⟨a, rfl⟩
    · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc2
      refine Or.inr ⟨a, b, hab, PreAbstractSimplicialComplex.cycAdj_iff.mpr ?_, rfl⟩
      fin_cases a <;> fin_cases b <;> simp at hab ⊢

private lemma isCombinatorialSphere_cyclePrecomplex :
    ∀ {m : ℕ} (hm : 3 ≤ m), (cyclePrecomplex m (by omega)).IsCombinatorialSphere 1 := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    rw [cyclePrecomplex_three_eq_simplexBoundary]
    exact PreAbstractSimplicialComplex.isCombinatorialSphere_simplexBoundary (by decide)
  | succ m hm ih =>
    have hm0 : 0 < m := by omega
    have hm1 : 0 < m + 1 := by omega
    let f : Fin m → Fin (m + 1) := Fin.castSucc
    have hf : Function.Injective f := Fin.castSucc_injective m
    let uLast : Fin (m + 1) := ⟨m - 1, by omega⟩
    let uZero : Fin (m + 1) := ⟨0, hm1⟩
    let eStar : Finset (Fin (m + 1)) := {uLast, uZero}
    let vNew : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have heStar_card : eStar.card = 2 :=
      Finset.card_pair (Fin.ne_of_val_ne (by dsimp [uLast, uZero]; omega))
    have hmap_iff : ∀ τ : Finset (Fin (m + 1)),
        τ ∈ (cyclePrecomplex m hm0).map f ↔
          vNew ∉ τ ∧
            ((∃ a : Fin (m + 1), a ≠ vNew ∧ τ = {a}) ∨
              ∃ a b : Fin (m + 1), a ≠ vNew ∧ b ≠ vNew ∧ a ≠ b ∧
                (b.val = (a.val + 1) % m ∨ a.val = (b.val + 1) % m) ∧ τ = {a, b}) := by
      intro τ
      rw [PreAbstractSimplicialComplex.mem_map_iff]
      constructor
      · rintro ⟨σ, hσ, rfl⟩
        have hvnot : vNew ∉ σ.image f := by
          intro hmem
          obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hmem
          have hxv := congrArg Fin.val hx
          simp only [f, vNew, Fin.val_castSucc] at hxv
          exact absurd x.isLt (by omega)
        refine ⟨hvnot, ?_⟩
        rcases mem_cyclePrecomplex_iff.mp hσ with ⟨a, rfl⟩ | ⟨a, b, hab, hadj, rfl⟩
        · exact Or.inl ⟨f a, fun h ↦ hvnot (h ▸ by simp), by simp⟩
        · refine Or.inr ⟨f a, f b,
            fun h ↦ hvnot (h ▸ by simp), fun h ↦ hvnot (h ▸ by simp), hf.ne hab, ?_, by simp⟩
          simpa [f, PreAbstractSimplicialComplex.cycAdj_iff] using hadj
      · rintro ⟨-, ⟨a, hav, rfl⟩ | ⟨a, b, hav, hbv, hab, hadj, rfl⟩⟩
        · have ha_lt : a.val < m := by
            have := a.isLt; have : a.val ≠ m := fun h ↦ hav (Fin.ext h); omega
          refine ⟨{⟨a.val, ha_lt⟩}, mem_cyclePrecomplex_iff.mpr (Or.inl ⟨_, rfl⟩), ?_⟩
          simp [f]
        · have ha_lt : a.val < m := by
            have := a.isLt; have : a.val ≠ m := fun h ↦ hav (Fin.ext h); omega
          have hb_lt : b.val < m := by
            have := b.isLt; have : b.val ≠ m := fun h ↦ hbv (Fin.ext h); omega
          let a' : Fin m := ⟨a.val, ha_lt⟩
          let b' : Fin m := ⟨b.val, hb_lt⟩
          have hab' : a' ≠ b' := fun h ↦ hab (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
          have hadj' : PreAbstractSimplicialComplex.cycAdj m a' b' :=
            PreAbstractSimplicialComplex.cycAdj_iff.mpr hadj
          refine ⟨{a', b'}, mem_cyclePrecomplex_iff.mpr (Or.inr ⟨a', b', hab', hadj', rfl⟩), ?_⟩
          ext z; simp [a', b', f]
    have heStar : eStar ∈ (cyclePrecomplex m hm0).map f := by
      rw [hmap_iff]
      refine ⟨?_, Or.inr ⟨uLast, uZero, ?_, ?_, ?_, Or.inl ?_, rfl⟩⟩
      · simp only [eStar, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨Fin.ne_of_val_ne (by dsimp [vNew, uLast]; omega),
          Fin.ne_of_val_ne (by dsimp [vNew, uZero]; omega)⟩
      · exact Fin.ne_of_val_ne (by dsimp [uLast, vNew]; omega)
      · exact Fin.ne_of_val_ne (by dsimp [uZero, vNew]; omega)
      · exact Fin.ne_of_val_ne (by dsimp [uLast, uZero]; omega)
      · dsimp [uLast, uZero]
        rw [show m - 1 + 1 = m by omega, Nat.mod_self]
    have hvFresh : ({vNew} : Finset (Fin (m + 1))) ∉ (cyclePrecomplex m hm0).map f :=
      fun h ↦ (hmap_iff {vNew}).mp h |>.1 (Finset.mem_singleton_self vNew)
    have hmap_sph : ((cyclePrecomplex m hm0).map f).IsCombinatorialSphere 1 :=
      (PreAbstractSimplicialComplex.isCombinatorialSphere_map_iff hf).mpr ih
    have hsub_sph : (PreAbstractSimplicialComplex.stellarSubdivision
        ((cyclePrecomplex m hm0).map f) eStar vNew).IsCombinatorialSphere 1 :=
      hmap_sph.stellarSubdivision heStar hvFresh
    suffices hEq : cyclePrecomplex (m + 1) hm1 =
        PreAbstractSimplicialComplex.stellarSubdivision
          ((cyclePrecomplex m hm0).map f) eStar vNew by
      rwa [hEq]
    refine SetLike.ext fun ω ↦ ?_
    by_cases hv : vNew ∈ ω
    · rw [← Finset.insert_erase hv,
        PreAbstractSimplicialComplex.insert_mem_stellarSubdivision_iff (Finset.notMem_erase _ _),
        Finset.insert_erase hv, mem_cyclePrecomplex_iff]
      constructor
      · rintro (⟨a, hωa⟩ | ⟨a, b, hab, hadj, hωab⟩)
        · subst hωa
          have hav : vNew = a := Finset.mem_singleton.mp hv
          subst hav
          rw [Finset.erase_singleton, Finset.empty_union]
          exact ⟨fun h ↦ by have := Finset.card_le_card h; rw [heStar_card] at this; simp at this,
            heStar⟩
        · subst hωab
          have hv_cases : a = vNew ∨ b = vNew := by
            rcases Finset.mem_insert.mp hv with rfl | hb_mem
            · exact Or.inl rfl
            · exact Or.inr (Finset.mem_singleton.mp hb_mem).symm
          have hadj_or := PreAbstractSimplicialComplex.cycAdj_iff.mp hadj
          have hother_mem : ({a, b} : Finset (Fin (m + 1))).erase vNew ⊆ eStar := by
            rcases hv_cases with ha_eq | hb_eq
            · rw [ha_eq, Finset.erase_insert (Finset.notMem_singleton.mpr (ha_eq ▸ hab))]
              have hb_cases : b = uZero ∨ b = uLast := by
                rcases hadj_or with h1 | h2
                · left; apply Fin.ext; dsimp [uZero]
                  rw [h1, ha_eq]; dsimp [vNew]; exact Nat.mod_self (m + 1)
                · right; apply Fin.ext; dsimp [uLast]
                  have hlt : b.val < m := by
                    have := b.isLt; have : b.val ≠ m := fun h ↦ hab (ha_eq.trans (Fin.ext h).symm)
                    omega
                  rw [ha_eq, Nat.mod_eq_of_lt (by omega : b.val + 1 < m + 1)] at h2
                  dsimp [vNew] at h2; omega
              rcases hb_cases with rfl | rfl <;>
                simp [eStar, Finset.singleton_subset_iff]
            · rw [Finset.pair_comm, hb_eq,
                Finset.erase_insert (Finset.notMem_singleton.mpr (hb_eq ▸ hab.symm))]
              have ha_cases : a = uZero ∨ a = uLast := by
                rcases hadj_or with h1 | h2
                · right; apply Fin.ext; dsimp [uLast]
                  have hlt : a.val < m := by
                    have := a.isLt; have : a.val ≠ m := fun h ↦ hab ((Fin.ext h).trans hb_eq.symm)
                    omega
                  rw [hb_eq, Nat.mod_eq_of_lt (by omega : a.val + 1 < m + 1)] at h1
                  dsimp [vNew] at h1; omega
                · left; apply Fin.ext; dsimp [uZero]
                  rw [h2, hb_eq]; dsimp [vNew]; exact Nat.mod_self (m + 1)
              rcases ha_cases with rfl | rfl <;>
                simp [eStar, Finset.singleton_subset_iff]
          refine ⟨fun hsub ↦ ?_, ?_⟩
          · have hc1 := Finset.card_le_card hsub
            have hc2 : (({a, b} : Finset (Fin (m + 1))).erase vNew).card = 1 := by
              rw [Finset.card_erase_of_mem hv, Finset.card_pair hab]
            rw [heStar_card] at hc1; omega
          · rw [Finset.union_eq_right.mpr hother_mem]
            exact heStar
      · rintro ⟨hnot_sub, hunion⟩
        have hsub_eStar : ω.erase vNew ⊆ eStar := by
          rcases (hmap_iff _).mp hunion with
              ⟨-, ⟨c, -, hceq⟩ | ⟨c, d, -, -, hcd, -, hceq⟩⟩
          · exfalso
            have hc1 : eStar.card ≤ ({c} : Finset (Fin (m + 1))).card :=
              hceq ▸ Finset.card_le_card Finset.subset_union_right
            rw [heStar_card, Finset.card_singleton] at hc1; omega
          · have heq : eStar = {c, d} :=
              Finset.eq_of_subset_of_card_le (hceq ▸ Finset.subset_union_right)
                (by rw [Finset.card_pair hcd, heStar_card])
            rw [heq]; exact hceq ▸ Finset.subset_union_left
        have hle1 : (ω.erase vNew).card ≤ 1 := by
          by_contra hgt
          have heq2 : (ω.erase vNew).card = 2 := by
            have := Finset.card_le_card hsub_eStar; rw [heStar_card] at this; omega
          exact hnot_sub (Finset.eq_of_subset_of_card_le hsub_eStar
            (by rw [heStar_card, heq2])).symm.subset
        rcases Nat.eq_zero_or_pos (ω.erase vNew).card with hc0 | hcpos
        · have hemp : ω.erase vNew = ∅ := Finset.card_eq_zero.mp hc0
          left; refine ⟨vNew, ?_⟩
          rw [← Finset.insert_erase hv, hemp]; rfl
        · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (by omega : (ω.erase vNew).card = 1)
          have hxe : x ∈ eStar := hsub_eStar (hx ▸ Finset.mem_singleton_self x)
          right
          have hωeq : ω = {vNew, x} := by rw [← Finset.insert_erase hv, hx]
          simp only [eStar, Finset.mem_insert, Finset.mem_singleton] at hxe
          rcases hxe with rfl | rfl
          · refine ⟨vNew, uLast, Fin.ne_of_val_ne (by dsimp [vNew, uLast]; omega),
              PreAbstractSimplicialComplex.cycAdj_iff.mpr (Or.inr ?_), hωeq⟩
            dsimp [vNew, uLast]
            rw [show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt (Nat.lt_succ_self m)]
          · refine ⟨vNew, uZero, Fin.ne_of_val_ne (by dsimp [vNew, uZero]; omega),
              PreAbstractSimplicialComplex.cycAdj_iff.mpr (Or.inl ?_), hωeq⟩
            dsimp [vNew, uZero]
            exact (Nat.mod_self (m + 1)).symm
    · rw [PreAbstractSimplicialComplex.mem_stellarSubdivision_iff_of_notMem hv,
        mem_cyclePrecomplex_iff, hmap_iff]
      constructor
      · rintro (⟨a, rfl⟩ | ⟨a, b, hab, hadj, rfl⟩)
        · have hav : a ≠ vNew := fun h ↦ hv (h ▸ Finset.mem_singleton_self a)
          refine ⟨⟨hv, Or.inl ⟨a, hav, rfl⟩⟩, fun hsub ↦ ?_⟩
          have hc := Finset.card_le_card hsub
          rw [heStar_card, Finset.card_singleton] at hc; omega
        · have hav : a ≠ vNew := fun h ↦ hv (h ▸ by simp)
          have hbv : b ≠ vNew := fun h ↦ hv (h ▸ by simp)
          have ha_lt : a.val < m := by
            have := a.isLt; have : a.val ≠ m := fun h ↦ hav (Fin.ext h); omega
          have hb_lt : b.val < m := by
            have := b.isLt; have : b.val ≠ m := fun h ↦ hbv (Fin.ext h); omega
          have hadj_or := PreAbstractSimplicialComplex.cycAdj_iff.mp hadj
          have hadj_m : b.val = (a.val + 1) % m ∨ a.val = (b.val + 1) % m := by
            rcases hadj_or with h1 | h2
            · have ha_not_last : a.val + 1 < m := by
                by_contra hge
                have ham : a.val + 1 = m := by omega
                rw [ham, Nat.mod_eq_of_lt (Nat.lt_succ_self m)] at h1
                exact hbv (Fin.ext h1)
              exact Or.inl (by
                rw [Nat.mod_eq_of_lt (by omega : a.val + 1 < m + 1)] at h1
                rw [Nat.mod_eq_of_lt ha_not_last, h1])
            · have hb_not_last : b.val + 1 < m := by
                by_contra hge
                have hbm : b.val + 1 = m := by omega
                rw [hbm, Nat.mod_eq_of_lt (Nat.lt_succ_self m)] at h2
                exact hav (Fin.ext h2)
              exact Or.inr (by
                rw [Nat.mod_eq_of_lt (by omega : b.val + 1 < m + 1)] at h2
                rw [Nat.mod_eq_of_lt hb_not_last, h2])
          have hnot_eStar : ¬ eStar ⊆ {a, b} := by
            intro hsub
            have heq : eStar = {a, b} :=
              Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab, heStar_card])
            have huL : uLast ∈ ({a, b} : Finset _) := heq ▸ Finset.mem_insert_self uLast _
            have huZ : uZero ∈ ({a, b} : Finset _) :=
              heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self uZero)
            simp only [Finset.mem_insert, Finset.mem_singleton] at huL huZ
            rcases huL with rfl | rfl <;> rcases huZ with hZ | hZ
            · exact absurd (congrArg Fin.val hZ) (by dsimp [uZero, uLast]; omega)
            · subst hZ
              rcases hadj_or with h1 | h2
              · dsimp [uZero, uLast] at h1
                rw [show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt (Nat.lt_succ_self m)] at h1
                omega
              · dsimp [uZero, uLast] at h2
                rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1)] at h2
                omega
            · subst hZ
              rcases hadj_or with h1 | h2
              · dsimp [uZero, uLast] at h1
                rw [Nat.mod_eq_of_lt (by omega : 1 < m + 1)] at h1
                omega
              · dsimp [uZero, uLast] at h2
                rw [show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt (Nat.lt_succ_self m)] at h2
                omega
            · exact absurd (congrArg Fin.val hZ) (by dsimp [uZero, uLast]; omega)
          exact ⟨⟨hv, Or.inr ⟨a, b, hav, hbv, hab, hadj_m, rfl⟩⟩, hnot_eStar⟩
      · rintro ⟨⟨-, ⟨a, -, rfl⟩ | ⟨a, b, hav, hbv, hab, hadj_m, rfl⟩⟩, hnot_eStar⟩
        · exact Or.inl ⟨a, rfl⟩
        · have ha_lt : a.val < m := by
            have := a.isLt; have : a.val ≠ m := fun h ↦ hav (Fin.ext h); omega
          have hb_lt : b.val < m := by
            have := b.isLt; have : b.val ≠ m := fun h ↦ hbv (Fin.ext h); omega
          refine Or.inr ⟨a, b, hab, PreAbstractSimplicialComplex.cycAdj_iff.mpr ?_, rfl⟩
          rcases hadj_m with h1 | h2
          · by_cases ham : a.val + 1 = m
            · exfalso
              rw [ham, Nat.mod_self] at h1
              have ha_eq : a = uLast := Fin.ext (by dsimp [uLast]; omega)
              have hb_eq : b = uZero := Fin.ext h1
              exact hnot_eStar (by rw [ha_eq, hb_eq])
            · exact Or.inl (by
                rw [Nat.mod_eq_of_lt (by omega : a.val + 1 < m)] at h1
                rw [Nat.mod_eq_of_lt (by omega : a.val + 1 < m + 1), h1])
          · by_cases hbm : b.val + 1 = m
            · exfalso
              rw [hbm, Nat.mod_self] at h2
              have hb_eq : b = uLast := Fin.ext (by dsimp [uLast]; omega)
              have ha_eq : a = uZero := Fin.ext h2
              exact hnot_eStar (by rw [ha_eq, hb_eq]; intro x hx; simpa [eStar, or_comm] using hx)
            · exact Or.inr (by
                rw [Nat.mod_eq_of_lt (by omega : b.val + 1 < m)] at h2
                rw [Nat.mod_eq_of_lt (by omega : b.val + 1 < m + 1), h2])

private lemma isCombinatorialSphere_of_isLinkCycle {ι : Type*} [DecidableEq ι]
    {M : PreAbstractSimplicialComplex ι} (hM : M.IsLinkCycle) :
    M.IsCombinatorialSphere 1 := by
  obtain ⟨c, hc_inj, hverts, hadj⟩ := hM.exists_cyclic_enum
  have hm3 : 3 ≤ M.vertices.ncard := hM.three_le_ncard_vertices
  have hm0 : 0 < M.vertices.ncard := by omega
  have hpure : M.IsPure 1 := (PreAbstractSimplicialComplex.isLinkCycle_iff.mp hM).2.1
  suffices hEq : (cyclePrecomplex M.vertices.ncard hm0).map c = M by
    rw [← hEq, PreAbstractSimplicialComplex.isCombinatorialSphere_map_iff hc_inj]
    exact isCombinatorialSphere_cyclePrecomplex hm3
  refine SetLike.ext fun τ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rcases mem_cyclePrecomplex_iff.mp hσ with ⟨a, rfl⟩ | ⟨a, b, -, hcadj, rfl⟩
    · simp only [Finset.image_singleton]
      exact PreAbstractSimplicialComplex.mem_vertices.mp (hverts ▸ Set.mem_range_self a)
    · simp only [Finset.image_insert, Finset.image_singleton]
      exact (M.oneSkeleton_adj.mp ((hadj a b).mpr hcadj)).2
  · intro hτ
    have hcard : τ.card = 1 ∨ τ.card = 2 := by
      have hpos := Finset.card_pos.mpr (M.isRelLowerSet_faces hτ).1
      have hle := hpure.card_le hτ
      omega
    rcases hcard with hc1 | hc2
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
      have hv : v ∈ M.vertices := PreAbstractSimplicialComplex.mem_vertices.mpr hτ
      obtain ⟨i, rfl⟩ := hverts ▸ hv
      exact ⟨{i}, mem_cyclePrecomplex_iff.mpr (Or.inl ⟨i, rfl⟩), by simp⟩
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hc2
      have hu : u ∈ M.vertices :=
        PreAbstractSimplicialComplex.mem_vertices_of_mem hτ (Finset.mem_insert_self u {v})
      have hv : v ∈ M.vertices :=
        PreAbstractSimplicialComplex.mem_vertices_of_mem hτ
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      obtain ⟨i, rfl⟩ := hverts ▸ hu
      obtain ⟨j, rfl⟩ := hverts ▸ hv
      have hij : i ≠ j := fun h ↦ huv (congrArg c h)
      have hcadj : PreAbstractSimplicialComplex.cycAdj M.vertices.ncard i j :=
        (hadj i j).mp (M.oneSkeleton_adj.mpr ⟨huv, hτ⟩)
      exact ⟨{i, j}, mem_cyclePrecomplex_iff.mpr (Or.inr ⟨i, j, hij, hcadj, rfl⟩), by simp⟩

private lemma exists_edge_cell_of_adj {α : Type u} [LinearOrder α]
    {L : AbstractSimplicialComplex α} {u v : α} (h : L.oneSkeleton.Adj u v) :
    ∃ e : RealizationCell L 1, e.1.1 = {u, v} := by
  obtain ⟨huv, hmem⟩ := L.oneSkeleton_adj.mp h
  exact ⟨⟨⟨{u, v}, hmem⟩, Finset.card_pair huv⟩, rfl⟩

private lemma boundary_edge_apply_eq_one {α : Type u} [LinearOrder α]
    {L : AbstractSimplicialComplex α} (e : RealizationCell L 1) {v : α} (hv : v ∈ e.1.1) :
    TauCeti.OrderedSimplicialChain.boundaryCell (ZMod 2) e (RealizationCell.vertex L v) = 1 := by
  obtain ⟨j, hj⟩ := (e.exists_face_eq_iff_subset (RealizationCell.vertex L v)).mpr
    (by rw [RealizationCell.vertex_val, Finset.singleton_subset_iff]; exact hv)
  rw [← hj, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face]
  have hneg : (-1 : ZMod 2) = 1 := by decide
  rw [hneg, one_pow]

private lemma chain_mem_ker_of_component {α : Type u} [LinearOrder α] [Finite α]
    {L : AbstractSimplicialComplex α}
    (hdeg2 : ∀ v : α, ({w : α | L.oneSkeleton.Adj v w}).ncard = 2)
    (v₀ : α) :
    ∃ z : TauCeti.OrderedSimplicialChain L (ZMod 2) 1,
      z ∈ LinearMap.ker (L.orderedOutBoundary (ZMod 2) 1) ∧ z ≠ 0 ∧
      ∀ e ∈ z.support, ∀ x ∈ e.1.1, L.oneSkeleton.Reachable v₀ x := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype (RealizationCell L 1) := Fintype.ofFinite _
  let E : Finset (RealizationCell L 1) :=
    Finset.univ.filter fun e ↦ ∀ x ∈ e.1.1, L.oneSkeleton.Reachable v₀ x
  let z : TauCeti.OrderedSimplicialChain L (ZMod 2) 1 :=
    ∑ e ∈ E, Finsupp.single e (1 : ZMod 2)
  have hz_apply : ∀ e : RealizationCell L 1, z e = if e ∈ E then 1 else 0 := fun e ↦ by
    simp only [z, Finsupp.finsetSum_apply]
    by_cases he : e ∈ E
    · rw [ite_eq_left he, Finset.sum_eq_single e
        (fun e' _ hne ↦ by simp [hne]) (fun h ↦ absurd he h), Finsupp.single_eq_same]
    · rw [ite_eq_right he]
      exact Finset.sum_eq_zero fun e' he' ↦ by
        have hne : e' ≠ e := fun h ↦ he (h ▸ he')
        simp [hne]
  obtain ⟨w₀, hw₀⟩ := Set.nonempty_of_ncard_ne_zero
    (by rw [hdeg2 v₀]; decide : ({w : α | L.oneSkeleton.Adj v₀ w}).ncard ≠ 0)
  obtain ⟨e₀, he₀_val⟩ := exists_edge_cell_of_adj (L := L) hw₀
  have he₀_E : e₀ ∈ E := by
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, he₀_val,
      Finset.mem_insert, Finset.mem_singleton]
    rintro x (hx | hx)
    · rw [hx]
    · rw [hx]; exact hw₀.reachable
  have hz_ne : z ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun f ↦ f e₀) h0
    rw [hz_apply e₀, ite_eq_left he₀_E, Finsupp.zero_apply] at h1
    exact one_ne_zero h1
  have hz_supp : ∀ e ∈ z.support, ∀ x ∈ e.1.1, L.oneSkeleton.Reachable v₀ x := by
    intro e he
    have heE : e ∈ E := by
      by_contra hnot
      exact (Finsupp.mem_support_iff.mp he) (by rw [hz_apply e, ite_eq_right hnot])
    exact (Finset.mem_filter.mp heE).2
  refine ⟨z, LinearMap.mem_ker.mpr ?_, hz_ne, hz_supp⟩
  change TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0 z = 0
  ext c₀
  rw [Finsupp.zero_apply]
  let v := c₀.vertexEmbedding 0
  have hc₀ : c₀ = RealizationCell.vertex L v := c₀.eq_vertex
  rw [hc₀]
  change (TauCeti.OrderedSimplicialChain.boundary (ZMod 2) 0
    (∑ e ∈ E, Finsupp.single e (1 : ZMod 2))) (RealizationCell.vertex L v) = 0
  rw [map_sum, Finsupp.finsetSum_apply]
  simp_rw [TauCeti.OrderedSimplicialChain.boundary_single_one]
  by_cases hreach : L.oneSkeleton.Reachable v₀ v
  · obtain ⟨w₁, w₂, hwne, hset⟩ := Set.ncard_eq_two.mp (hdeg2 v)
    have hw₁_adj : L.oneSkeleton.Adj v w₁ := by
      change w₁ ∈ {w : α | L.oneSkeleton.Adj v w}
      rw [hset]; exact Set.mem_insert w₁ {w₂}
    have hw₂_adj : L.oneSkeleton.Adj v w₂ := by
      change w₂ ∈ {w : α | L.oneSkeleton.Adj v w}
      rw [hset]; exact Set.mem_insert_of_mem w₁ (Set.mem_singleton w₂)
    obtain ⟨e₁, he₁⟩ := exists_edge_cell_of_adj hw₁_adj
    obtain ⟨e₂, he₂⟩ := exists_edge_cell_of_adj hw₂_adj
    have he₁₂_ne : e₁ ≠ e₂ := fun h ↦ by
      have hval : ({v, w₁} : Finset α) = {v, w₂} := he₁.symm.trans ((congrArg (·.1.1) h).trans he₂)
      have hm : w₁ ∈ ({v, w₂} : Finset α) := hval ▸ Finset.mem_insert_of_mem (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact hw₁_adj.ne rfl
      · exact hwne rfl
    have he₁_E : e₁ ∈ E := by
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, he₁,
        Finset.mem_insert, Finset.mem_singleton]
      rintro x (hx | hx)
      · rw [hx]; exact hreach
      · rw [hx]; exact hreach.trans hw₁_adj.reachable
    have he₂_E : e₂ ∈ E := by
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, he₂,
        Finset.mem_insert, Finset.mem_singleton]
      rintro x (hx | hx)
      · rw [hx]; exact hreach
      · rw [hx]; exact hreach.trans hw₂_adj.reachable
    have hother_zero : ∀ e ∈ E, e ≠ e₁ ∧ e ≠ e₂ →
        TauCeti.OrderedSimplicialChain.boundaryCell (ZMod 2) e (RealizationCell.vertex L v) = 0 :=
      fun e _ ⟨hne1, hne2⟩ ↦ by
        apply TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset
        rw [RealizationCell.vertex_val, Finset.singleton_subset_iff]
        intro hve
        obtain ⟨a, b, hab, heab⟩ := Finset.card_eq_two.mp e.2
        have hvw : ∃ w, v ≠ w ∧ e.1.1 = {v, w} := by
          have hvab : v ∈ ({a, b} : Finset α) := heab ▸ hve
          rcases Finset.mem_insert.mp hvab with rfl | hvb
          · exact ⟨b, hab, heab⟩
          · rw [Finset.mem_singleton] at hvb; subst hvb
            exact ⟨a, hab.symm, heab.trans (Finset.pair_comm a v)⟩
        obtain ⟨w, hvw_ne, hevw⟩ := hvw
        have hwadj : L.oneSkeleton.Adj v w := L.oneSkeleton_adj.mpr ⟨hvw_ne, hevw ▸ e.1.2⟩
        have hw12 : w ∈ ({w₁, w₂} : Set α) := hset ▸ hwadj
        rcases hw12 with rfl | hww₂
        · exact hne1 (RealizationCell.ext (hevw.trans he₁.symm))
        · rw [Set.mem_singleton_iff] at hww₂; subst hww₂
          exact hne2 (RealizationCell.ext (hevw.trans he₂.symm))
    rw [Finset.sum_eq_add e₁ e₂ he₁₂_ne hother_zero
      (fun h ↦ absurd he₁_E h) (fun h ↦ absurd he₂_E h),
      boundary_edge_apply_eq_one e₁ (he₁ ▸ Finset.mem_insert_self v {w₁}),
      boundary_edge_apply_eq_one e₂ (he₂ ▸ Finset.mem_insert_self v {w₂})]
    decide
  · refine Finset.sum_eq_zero fun e he ↦ ?_
    apply TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset
    rw [RealizationCell.vertex_val, Finset.singleton_subset_iff]
    exact fun hve ↦ hreach ((Finset.mem_filter.mp he).2 v hve)

/-- **Unconditional dimension-`1` recognition** (under standard Lean axioms, arbitrary Picard
number): every finite combinatorial `1`-manifold that is a $\mathbb{Z}_2$-homology `1`-sphere is a
combinatorial `1`-sphere. -/
theorem isCombinatorialSphere_of_isCombinatorialManifold_one {α : Type u}
    [LinearOrder α] [Finite α] {L : AbstractSimplicialComplex α}
    (hLman : L.toPreAbstractSimplicialComplex.IsCombinatorialManifold 1)
    (hLhom : PaperLib.AbstractSimplicialComplex.IsZMod2HomologySphere L 1) :
    L.toPreAbstractSimplicialComplex.IsCombinatorialSphere 1 := by
  let _ : Fintype α := Fintype.ofFinite α
  have hpure : L.toPreAbstractSimplicialComplex.IsPure 1 := hLman.isPure
  have hdim : ∀ σ ∈ L, σ.card ≤ 2 := fun σ hσ ↦ hpure.card_le hσ
  have _ : Finite (TauCeti.SetLike.Face L) := Subtype.finite
  have hfin_faces : L.faces.Finite := Set.toFinite _
  have hnonempty : Nonempty α := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have : IsEmpty (RealizationCell L 0) :=
      ⟨fun c ↦ let ⟨x, _⟩ := (L.isRelLowerSet_faces c.1.2).1; hemp.false x⟩
    have : Subsingleton (TauCeti.OrderedSimplicialChain L (ZMod 2) 0) := inferInstance
    have : Subsingleton (L.SimplicialHomology (ZMod 2) 0) := inferInstance
    have hb0 := hLhom 0
    rw [bettiNumber_def, Module.finrank_zero_of_subsingleton] at hb0
    simp at hb0
  have hdeg_bounds : ∀ v : α,
      ({w : α | L.oneSkeleton.Adj v w}).ncard = 1 ∨
        ({w : α | L.oneSkeleton.Adj v w}).ncard = 2 := by
    intro v
    have hlink_adj : ∀ w : α,
        L.oneSkeleton.Adj v w ↔ ({w} : Finset α) ∈ L.toPreAbstractSimplicialComplex.link {v} := by
      intro w
      rw [L.oneSkeleton_adj, PreAbstractSimplicialComplex.mem_link_nonempty,
        Finset.disjoint_singleton_right, Finset.mem_singleton, Finset.union_singleton,
        Finset.pair_comm]
      simp only [Finset.singleton_nonempty, true_and, mem_toPreAbstractSimplicialComplex, ne_eq]
    rcases PreAbstractSimplicialComplex.isCombinatorialManifold_succ_iff.mp hLman
        (L.singleton_mem v) with hsph | hball
    · obtain ⟨a, b, hab, heq⟩ := PreAbstractSimplicialComplex.isCombinatorialSphere_zero_iff.mp hsph
      right
      have hset : {w : α | L.oneSkeleton.Adj v w} = {a, b} := by
        ext w; simp only [Set.mem_ofPred_eq, hlink_adj, heq,
          PreAbstractSimplicialComplex.mem_simplexBoundary, Finset.singleton_nonempty, true_and,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hss
          have hmem := Finset.singleton_subset_iff.mp hss.subset
          simpa using hmem
        · intro hw
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr (by simpa), ?_⟩
          intro hh
          have hc := congrArg Finset.card hh
          rw [Finset.card_singleton, Finset.card_pair hab] at hc; omega
      rw [hset, Set.ncard_pair hab]
    · obtain ⟨a, heq⟩ := PreAbstractSimplicialComplex.isCombinatorialBall_zero_iff.mp hball
      left
      have hset : {w : α | L.oneSkeleton.Adj v w} = {a} := by
        ext w; simp only [Set.mem_ofPred_eq, hlink_adj, heq,
          PreAbstractSimplicialComplex.mem_simplex, Finset.singleton_nonempty, true_and,
          Finset.singleton_subset_iff, Finset.mem_singleton, Set.mem_singleton_iff]
      rw [hset, Set.ncard_singleton]
  have hchi0 : L.eulerChar = 0 := by
    have he1 := L.eulerChar_eq_sum_bettiNumber (ZMod 2) hdim
    rw [Finset.sum_range_succ, Finset.sum_range_one, hLhom 0, hLhom 1] at he1
    norm_num at he1
    exact he1
  have hf0 : L.faceCount 0 = Fintype.card α := by
    rw [faceCount_zero_eq_natCard, Nat.card_eq_fintype_card]
  have hf1_eq : L.faceCount 1 = Fintype.card α := by
    have he2 := L.eulerChar_eq_sum_faceCount hfin_faces hdim
    rw [hchi0, Finset.sum_range_succ, Finset.sum_range_one, hf0] at he2
    norm_num at he2
    omega
  have hhand : ∑ v : α, ({w : α | L.oneSkeleton.Adj v w}).ncard = 2 * L.faceCount 1 := by
    classical
    let edges : Finset (Finset α) :=
      Finset.univ.filter fun σ : Finset α ↦ σ ∈ L ∧ σ.card = 2
    have hedges_card : edges.card = L.faceCount 1 := by
      have heq : {σ : Finset α | σ ∈ L.toPreAbstractSimplicialComplex ∧ σ.card = 2} = ↑edges := by
        ext σ; simp [edges]
      rw [faceCount_def, PreAbstractSimplicialComplex.faceCount_def, heq, Set.ncard_coe_finset]
    have hdeg_eq : ∀ v : α, ({w : α | L.oneSkeleton.Adj v w}).ncard =
        (edges.filter (v ∈ ·)).card := by
      intro v
      have hset : {w : α | L.oneSkeleton.Adj v w} =
          ↑(Finset.univ.filter (L.oneSkeleton.Adj v)) := by ext w; simp
      rw [hset, Set.ncard_coe_finset]
      refine Finset.card_bij (fun w _ ↦ ({v, w} : Finset α))
        (fun w hw ↦ ?_) (fun w₁ hw₁ _ _ heq ↦ ?_) (fun σ hσ ↦ ?_)
      · obtain ⟨hvw, hmem⟩ := L.oneSkeleton_adj.mp (Finset.mem_filter.mp hw).2
        simp [edges, hmem, Finset.card_pair hvw]
      · have hvw₁ : v ≠ w₁ := (L.oneSkeleton_adj.mp (Finset.mem_filter.mp hw₁).2).1
        have hm : w₁ ∈ ({v, _} : Finset α) := heq ▸ Finset.mem_insert_of_mem (by simp)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        exact hm.resolve_left hvw₁.symm
      · obtain ⟨hσe, hvσ⟩ := Finset.mem_filter.mp hσ
        obtain ⟨-, hσL, hσ2⟩ := Finset.mem_filter.mp hσe
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by
          rw [Finset.card_erase_of_mem hvσ, hσ2] : (σ.erase v).card = 1)
        have hvw : w ≠ v := Finset.ne_of_mem_erase (hw ▸ Finset.mem_singleton_self w)
        have hσeq : {v, w} = σ := by
          rw [← Finset.insert_erase hvσ, hw]
        refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w,
          L.oneSkeleton_adj.mpr ⟨hvw.symm, hσeq ▸ hσL⟩⟩, hσeq⟩
    simp_rw [hdeg_eq, Finset.card_filter]
    rw [Finset.sum_comm]
    have hsum_two : ∀ σ ∈ edges, (∑ v : α, if v ∈ σ then 1 else 0) = 2 := by
      intro σ hσ
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one,
        (Finset.mem_filter.mp hσ).2.2]
    rw [Finset.sum_congr rfl hsum_two, Finset.sum_const, smul_eq_mul, mul_comm, hedges_card]
  have hdeg2 : ∀ v : α, ({w : α | L.oneSkeleton.Adj v w}).ncard = 2 := by
    intro v
    by_contra hne2
    have hv1 : ({w : α | L.oneSkeleton.Adj v w}).ncard = 1 :=
      (hdeg_bounds v).resolve_right hne2
    have hle2 : ∀ u : α, ({w : α | L.oneSkeleton.Adj u w}).ncard ≤ 2 := fun u ↦ by
      rcases hdeg_bounds u with h1 | h2 <;> omega
    have hlt : ∑ u : α, ({w : α | L.oneSkeleton.Adj u w}).ncard < ∑ _ : α, 2 :=
      Finset.sum_lt_sum (fun u _ ↦ hle2 u) ⟨v, Finset.mem_univ v, by omega⟩
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, hhand, hf1_eq] at hlt
    omega
  have hker_finrank : Module.finrank (ZMod 2)
      (LinearMap.ker (L.orderedOutBoundary (ZMod 2) 1)) = 1 := by
    have : IsEmpty (RealizationCell L 2) :=
      ⟨fun c ↦ by have := hdim c.1.1 c.1.2; have := c.2; omega⟩
    have : Subsingleton (TauCeti.OrderedSimplicialChain L (ZMod 2) 2) := inferInstance
    have hrange0 : LinearMap.range
        (TauCeti.OrderedSimplicialChain.boundary (K := L) (ZMod 2) 1) = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨y, rfl⟩
      rw [Subsingleton.elim y 0, map_zero]
      exact Submodule.zero_mem _
    let Bsub : Submodule (ZMod 2) (LinearMap.ker (L.orderedOutBoundary (ZMod 2) 1)) :=
      (LinearMap.range (TauCeti.OrderedSimplicialChain.boundary (K := L) (ZMod 2) 1)).comap
        (LinearMap.ker (L.orderedOutBoundary (ZMod 2) 1)).subtype
    have hB0 : Bsub = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_comap, hrange0, Submodule.mem_bot] at hx
      rw [Submodule.mem_bot]
      exact Subtype.ext hx
    have hq := Submodule.finrank_quotient_add_finrank Bsub
    have hfinB : Module.finrank (ZMod 2) Bsub = 0 := by rw [hB0, finrank_bot]
    have hb1 : L.bettiNumber (ZMod 2) 1 = 1 := by simpa using hLhom 1
    change Module.finrank (ZMod 2)
      (LinearMap.ker (L.orderedOutBoundary (ZMod 2) 1) ⧸ Bsub) = 1 at hb1
    omega
  have hconn : ∀ u v : α, L.oneSkeleton.Reachable u v := by
    intro u v
    by_contra hnot
    obtain ⟨z₁, hz₁_ker, hz₁_ne, hz₁_supp⟩ := chain_mem_ker_of_component hdeg2 u
    obtain ⟨z₂, hz₂_ker, hz₂_ne, hz₂_supp⟩ := chain_mem_ker_of_component hdeg2 v
    have hdisj : Disjoint z₁.support z₂.support := by
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      obtain ⟨x, hx⟩ := (L.isRelLowerSet_faces e.1.2).1
      exact hnot ((hz₁_supp e he₁ x hx).trans (hz₂_supp e he₂ x hx).symm)
    let a₁ : LinearMap.ker (L.orderedOutBoundary (ZMod 2) 1) := ⟨z₁, hz₁_ker⟩
    let a₂ : LinearMap.ker (L.orderedOutBoundary (ZMod 2) 1) := ⟨z₂, hz₂_ker⟩
    have hli : LinearIndependent (ZMod 2) ![a₁, a₂] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hval : g 0 • z₁ + g 1 • z₂ = 0 := by
        rw [Fin.sum_univ_two] at hg
        exact congrArg Subtype.val hg
      obtain ⟨e₁, he₁⟩ := Finsupp.support_nonempty_iff.mpr hz₁_ne
      obtain ⟨e₂, he₂⟩ := Finsupp.support_nonempty_iff.mpr hz₂_ne
      have he₁_not : e₁ ∉ z₂.support := Finset.disjoint_left.mp hdisj he₁
      have he₂_not : e₂ ∉ z₁.support := Finset.disjoint_right.mp hdisj he₂
      fin_cases i
      · have h1 := congrArg (fun f ↦ f e₁) hval
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply,
          Finsupp.notMem_support_iff.mp he₁_not, mul_zero, add_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_right (Finsupp.mem_support_iff.mp he₁)
      · have h2 := congrArg (fun f ↦ f e₂) hval
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.zero_apply,
          Finsupp.notMem_support_iff.mp he₂_not, mul_zero, zero_add] at h2
        exact (mul_eq_zero.mp h2).resolve_right (Finsupp.mem_support_iff.mp he₂)
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, hker_finrank] at hle
    omega
  have hverts_univ : L.toPreAbstractSimplicialComplex.vertices = Set.univ :=
    Set.eq_univ_of_forall fun v ↦ PreAbstractSimplicialComplex.mem_vertices.mpr (L.singleton_mem v)
  have hcyc : L.toPreAbstractSimplicialComplex.IsLinkCycle := by
    refine PreAbstractSimplicialComplex.isLinkCycle_iff.mpr
      ⟨PreAbstractSimplicialComplex.isFinite_of_finite _, hpure, ?_, ?_, ?_⟩
    · obtain ⟨v₀⟩ := hnonempty
      exact PreAbstractSimplicialComplex.vertices_nonempty_iff.mp
        ⟨v₀, hverts_univ ▸ Set.mem_univ v₀⟩
    · intro u _ v _
      exact hconn u v
    · intro v _
      exact hdeg2 v
  exact isCombinatorialSphere_of_isLinkCycle hcyc

end DimOne

/-! ### 2. Bagchi--Datta homology-sphere recognition theorem (`p ≤ 7`) -/

/-- **Bagchi--Datta combinatorial sphere recognition theorem** (Bhaskar Bagchi and Basudeb Datta,
*Combinatorial triangulations of homology spheres*, Discrete Math. **305** (2005), no. 1–3, 1–17):
every finite combinatorial `k`-manifold `L` on a linearly ordered vertex set `α` of Picard number
`Fintype.card α - (k + 1) ≤ 7` (i.e., at most `k + 8` vertices) that is a $\mathbb{Z}_2$-homology
`k`-sphere is a combinatorial `k`-sphere. -/
theorem bagchi_datta_isCombinatorialSphere_of_picard_le_seven {α : Type u}
    [LinearOrder α] [Fintype α] (L : AbstractSimplicialComplex α) (k : ℕ)
    (hpic : Fintype.card α - (k + 1) ≤ 7)
    (hLman : L.toPreAbstractSimplicialComplex.IsCombinatorialManifold k)
    (hLhom : PaperLib.AbstractSimplicialComplex.IsZMod2HomologySphere L k) :
    L.toPreAbstractSimplicialComplex.IsCombinatorialSphere k := by
  rcases k with _ | _ | k'
  · exact PaperLib.AbstractSimplicialComplex.isCombinatorialSphere_of_isCombinatorialManifold_zero
      hLman hLhom
  · exact isCombinatorialSphere_of_isCombinatorialManifold_one hLman hLhom
  · let k := k' + 2
    change L.toPreAbstractSimplicialComplex.IsCombinatorialSphere k
    have hk2 : 2 ≤ k := by omega
    have hk1 : 1 ≤ k := by omega
    let L₀ := L.toPreAbstractSimplicialComplex
    have hL₀_fin : L₀.faces.Finite := Set.toFinite _
    obtain ⟨σ₀, hσ₀, hσ₀_card, hcompl_ncard, hcompl_ne_bot⟩ :=
      exists_facet_and_complement_restrict_ne_bot hk2 hpic hLman hLhom
    let S₀ : Set α := (σ₀ : Set α)
    have hσ₀_ne : σ₀.Nonempty := Finset.card_pos.mp (by omega)
    have hrest_S₀ : L₀.induceOn S₀ = PreAbstractSimplicialComplex.simplex σ₀ := by
      refine SetLike.ext fun τ ↦ ?_
      rw [PreAbstractSimplicialComplex.mem_induceOn_iff,
        PreAbstractSimplicialComplex.mem_simplex, Finset.coe_subset]
      exact ⟨fun h ↦ ⟨(L.isRelLowerSet_faces h.1).1, h.2⟩,
        fun ⟨hne, hsub⟩ ↦ ⟨(L.isRelLowerSet_faces hσ₀).2 hsub hne, hsub⟩⟩
    have hNE_S₀ : (L₀.induceOn S₀).NonEvasive := by
      rw [hrest_S₀]
      exact PreAbstractSimplicialComplex.nonEvasive_simplex hσ₀_ne
    let A := PreAbstractSimplicialComplex.barycentricNhds L₀ S₀
    let B := PreAbstractSimplicialComplex.barycentricNhds L₀ S₀ᶜ
    have hA_ball : A.IsCombinatorialBall k :=
      PaperLib.PreAbstractSimplicialComplex.isCombinatorialBall_barycentricNhds_of_nonEvasive
        k hL₀_fin hLman hNE_S₀
    let X := (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      L₀).toPreAbstractSimplicialComplex
    have hX_fin : X.faces.Finite :=
      PreAbstractSimplicialComplex.finite_faces_barycentricSubdivision_of_finite hL₀_fin
    have hX_man : X.IsCombinatorialManifold k :=
      PreAbstractSimplicialComplex.IsCombinatorialManifold.barycentricSubdivision hL₀_fin hLman
    have hL₀_closed : L₀.IsClosedWeakPseudomanifold k :=
      isClosedWeakPseudomanifold_of_isCombinatorialManifold_of_isZMod2HomologySphere
        hk2 hLman hLhom
    have hX_closed : X.IsClosedWeakPseudomanifold k :=
      hL₀_closed.barycentricSubdivision_of_one_le hk1
    have hAB_bdry : A ⊓ B = A.pseudomanifoldBoundary k :=
      PreAbstractSimplicialComplex.barycentricNhds_inf_compl_eq_pseudomanifoldBoundary_left
        hk1 hX_closed S₀
    have hAB_sphere : (A ⊓ B).IsCombinatorialSphere (k - 1) := by
      rw [hAB_bdry]
      open PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall
        (isCombinatorialSphere_pseudomanifoldBoundary) in
      exact isCombinatorialSphere_pseudomanifoldBoundary hA_ball hk1
    have hA_ne_ev : A.NonEvasive :=
      PreAbstractSimplicialComplex.nonEvasive_barycentricNhds_coe_of_mem hL₀_fin hσ₀
    have hA_ne : A ≠ ⊥ := hA_ne_ev.ne_bot
    have hB_ne : B ≠ ⊥ :=
      (PreAbstractSimplicialComplex.barycentricNhds_eq_bot_iff.not).mpr hcompl_ne_bot
    have hA_acyc :
        PaperLib.PreAbstractSimplicialComplex.orderFreeTotalReducedBetti A (ZMod 2) = 0 := by
      have hdimA : ∀ ρ ∈ A, ρ.card ≤ k + 1 := fun ρ hρ ↦ hA_ball.isPure.card_le hρ
      rw [PaperLib.PreAbstractSimplicialComplex.orderFreeTotalReducedBetti_eq_add_sum
          (K := A) (ZMod 2) hdimA,
        PreAbstractSimplicialComplex.reducedBettiMinusOne_of_ne_bot hA_ne, zero_add]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [PaperLib.PreAbstractSimplicialComplex.orderFreeReducedBetti_def]
      exact hA_ne_ev.orderFreeReducedBetti_eq_zero (ZMod 2) q
    have hL_betti : ∀ q : ℕ,
        PaperLib.PreAbstractSimplicialComplex.orderFreeReducedBetti L₀ (ZMod 2) q =
          if q = k then 1 else 0 := by
      intro q
      have : Nonempty α :=
        let ⟨x, _⟩ := hσ₀_ne
        ⟨x⟩
      rw [
        PaperLib.PreAbstractSimplicialComplex.orderFreeReducedBetti_toPreAbstractSimplicialComplex,
        PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti_eq_reducedBettiNumber]
      cases q with
      | zero =>
        have h0 := PaperLib.AbstractSimplicialComplex.reducedBettiNumber_zero_add_one L (ZMod 2)
        have hb0 :=
          (PaperLib.AbstractSimplicialComplex.isZMod2HomologySphere_iff_bettiNumber.mp hLhom) 0
        have hk0 : (0 : ℕ) ≠ k := by omega
        have hk0' : (0 : ℕ) ≠ k' + 1 + 1 := by omega
        simp only [hk0, hk0', ↓reduceIte] at hb0 ⊢
        omega
      | succ m =>
        rw [PaperLib.AbstractSimplicialComplex.reducedBettiNumber_succ L (ZMod 2) m]
        have hbm :=
          (PaperLib.AbstractSimplicialComplex.isZMod2HomologySphere_iff_bettiNumber.mp hLhom)
            (m + 1)
        have hne0 : m + 1 ≠ 0 := by omega
        simp only [hne0, ↓reduceIte, zero_add] at hbm
        exact hbm
    have hX_betti : ∀ q : ℕ,
        PaperLib.PreAbstractSimplicialComplex.orderFreeReducedBetti X (ZMod 2) q =
          if q = k then 1 else 0 := by
      intro q
      rw [
        PaperLib.PreAbstractSimplicialComplex.orderFreeReducedBetti_toPreAbstractSimplicialComplex,
        PaperLib.PreAbstractSimplicialComplex.orderFreeReducedBetti_barycentricSubdivision hL₀_fin]
      exact hL_betti q
    have hB_tot :
        PaperLib.PreAbstractSimplicialComplex.orderFreeTotalReducedBetti B (ZMod 2) = 0 := by
      open PreAbstractSimplicialComplex in
      exact orderFreeTotalReducedBetti_right_eq_zero_of_union_zmod2HomologySphere
        hk2 hX_fin hX_man (barycentricNhds_sup_compl L₀ S₀).symm
        hA_ne hB_ne (by simpa using hX_betti k)
        (fun q hqk ↦ by simpa [hqk] using hX_betti q)
        hA_acyc hAB_sphere
    have hcompl_acyc : ∀ d : ℕ,
        PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
          (L₀.induceOn S₀ᶜ).toActiveComplex (ZMod 2) d = 0 := by
      intro d
      have hBd :
          PaperLib.AbstractSimplicialComplex.orderFreeReducedBetti
            B.toActiveComplex (ZMod 2) d = 0 := by
        rw [← PaperLib.PreAbstractSimplicialComplex.orderFreeReducedBetti_def]
        have hdimB : ∀ ρ ∈ B, ρ.card ≤ k + 1 := fun ρ hρ ↦
          hX_man.isPure.card_le (PreAbstractSimplicialComplex.barycentricNhds_le L₀ S₀ᶜ hρ)
        by_cases hd : d < k + 1
        · have hsum :=
            PaperLib.PreAbstractSimplicialComplex.orderFreeTotalReducedBetti_eq_add_sum
              (K := B) (ZMod 2) hdimB
          rw [hB_tot, PreAbstractSimplicialComplex.reducedBettiMinusOne_of_ne_bot hB_ne,
            zero_add] at hsum
          exact (Finset.sum_eq_zero_iff.mp hsum.symm) d (Finset.mem_range.mpr hd)
        · exact PaperLib.PreAbstractSimplicialComplex.orderFreeReducedBetti_eq_zero_of_bound
            (K := B) (ZMod 2) hdimB (Nat.le_of_not_lt hd)
      rw [PreAbstractSimplicialComplex.orderFreeReducedBetti_barycentricNhds_eq
          hL₀_fin (ZMod 2) d,
        PaperLib.PreAbstractSimplicialComplex.orderFreeReducedBetti_barycentricSubdivision
          (hL₀_fin.subset (PreAbstractSimplicialComplex.induceOn_le L₀ S₀ᶜ)),
        PaperLib.PreAbstractSimplicialComplex.orderFreeReducedBetti_def] at hBd
      exact hBd
    have h_coll : (L₀.induceOn S₀ᶜ).Collapsible := by
      open PreAbstractSimplicialComplex in
      exact collapsible_restrict_of_orderFreeReducedBetti_zmod2_eq_zero_of_ncard_le_seven
        (Set.toFinite _) hcompl_ncard hcompl_ne_bot hcompl_acyc
    let T₁ : Set (TauCeti.SetLike.Face L₀) := {σ | ((σ.1 : Set α) ∩ S₀).Nonempty}
    have hXT₁_eq : X.induceOn T₁ = A :=
      (PreAbstractSimplicialComplex.barycentricNhds_def L₀ S₀).symm
    have hNE_XT₁ : (X.induceOn T₁).NonEvasive := hXT₁_eq ▸ hA_ne_ev
    let emb : TauCeti.SetLike.Face (L₀.induceOn S₀ᶜ) → TauCeti.SetLike.Face L₀ :=
      fun σ ↦ ⟨σ.1, PreAbstractSimplicialComplex.induceOn_le L₀ S₀ᶜ σ.2⟩
    have hemb_inj : Function.Injective emb := fun _ _ hab ↦
      Subtype.ext (congrArg (Subtype.val : TauCeti.SetLike.Face L₀ → Finset α) hab)
    have hXT₁c_eq : X.induceOn T₁ᶜ =
        ((TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          (L₀.induceOn S₀ᶜ)).toPreAbstractSimplicialComplex).map emb := by
      refine SetLike.ext fun ρ ↦ ?_
      rw [PreAbstractSimplicialComplex.mem_induceOn_iff,
        PreAbstractSimplicialComplex.mem_map_iff]
      constructor
      · rintro ⟨hρX, hρT⟩
        have hmem_compl : ∀ σ ∈ ρ, σ.1 ∈ L₀.induceOn S₀ᶜ := fun σ hσ ↦ by
          rw [PreAbstractSimplicialComplex.mem_induceOn_iff]
          refine ⟨σ.2, fun x hx hxS₀ ↦ ?_⟩
          have hn : ¬ ((σ.1 : Set α) ∩ S₀).Nonempty := hρT (Finset.mem_coe.mpr hσ)
          exact hn ⟨x, hx, hxS₀⟩
        let ρ' : Finset (TauCeti.SetLike.Face (L₀.induceOn S₀ᶜ)) :=
          ρ.attach.image (fun σ ↦ ⟨σ.1.1, hmem_compl σ.1 σ.2⟩)
        have himg : ρ'.image emb = ρ := by
          rw [Finset.image_image]
          ext σ
          simp only [emb, Function.comp_apply, Finset.mem_image, Finset.mem_attach, true_and]
          exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.2, fun hσ ↦ ⟨⟨σ, hσ⟩, rfl⟩⟩
        refine ⟨ρ', ?_, himg⟩
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff]
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff] at hρX
        refine ⟨Finset.image_nonempty.mpr (Finset.attach_nonempty_iff.mpr hρX.1),
          fun u hu v hv huv ↦ ?_⟩
        obtain ⟨u₀, -, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨v₀, -, rfl⟩ := Finset.mem_image.mp hv
        exact hρX.2 u₀.2 v₀.2 (fun e ↦
          huv (Subtype.ext (congrArg (fun x : TauCeti.SetLike.Face L₀ ↦ x.1) e)))
      · rintro ⟨ρ', hρ', rfl⟩
        rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
          TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff] at hρ' ⊢
        refine ⟨⟨Finset.image_nonempty.mpr hρ'.1, fun u hu v hv huv ↦ ?_⟩, fun u hu ↦ ?_⟩
        · obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
          exact hρ'.2 hu₀ hv₀ (fun e ↦ huv (congrArg emb e))
        · obtain ⟨u₀, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
          change ¬ ((u₀.1 : Set α) ∩ S₀).Nonempty
          rintro ⟨x, hxu, hxS₀⟩
          exact ((PreAbstractSimplicialComplex.mem_induceOn_iff.mp u₀.2).2 hxu) hxS₀
    have hNE_XT₁c : (X.induceOn T₁ᶜ).NonEvasive := by
      rw [hXT₁c_eq]
      exact h_coll.nonEvasive_barycentricSubdivision.map hemb_inj
    let D₁ := PreAbstractSimplicialComplex.barycentricNhds X T₁
    let D₂ := PreAbstractSimplicialComplex.barycentricNhds X T₁ᶜ
    have hD₁_ball : D₁.IsCombinatorialBall k :=
      PaperLib.PreAbstractSimplicialComplex.isCombinatorialBall_barycentricNhds_of_nonEvasive
        k hX_fin hX_man hNE_XT₁
    have hD₂_ball : D₂.IsCombinatorialBall k :=
      PaperLib.PreAbstractSimplicialComplex.isCombinatorialBall_barycentricNhds_of_nonEvasive
        k hX_fin hX_man hNE_XT₁c
    have hsdX_closed :
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          X).toPreAbstractSimplicialComplex.IsClosedWeakPseudomanifold k :=
      hX_closed.barycentricSubdivision_of_one_le hk1
    obtain ⟨hD_inf, hD_bdry_eq⟩ :=
      PreAbstractSimplicialComplex.barycentricNhds_inf_compl_eq_pseudomanifoldBoundary
        hk1 hsdX_closed T₁
    have hsdX_sphere :
        (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
          X).toPreAbstractSimplicialComplex.IsCombinatorialSphere k := by
      rw [← PreAbstractSimplicialComplex.barycentricNhds_sup_compl X T₁]
      exact PreAbstractSimplicialComplex.IsCombinatorialSphere.of_sup_isCombinatorialBall
        hk1 hD₁_ball hD₂_ball hD_inf (hD_inf.trans hD_bdry_eq)
    have hX_sphere : X.IsCombinatorialSphere k :=
      PaperLib.PreAbstractSimplicialComplex.IsCombinatorialSphere.of_barycentricSubdivision
        hX_fin hsdX_sphere
    exact PaperLib.PreAbstractSimplicialComplex.isCombinatorialSphere_of_barycentricSubdivision
      hL₀_fin hX_sphere

/-! ### 3. Inductive PL-sphereness criteria (`p ≤ 7`) -/

/-- **Inductive PL-sphereness criterion for Picard number `≤ 7` (sufficient direction)**: a finite
closed weak `(n - 1)`-pseudomanifold `K` (`2 ≤ n`) with `Fintype.card ι - n ≤ 7` is a combinatorial
`(n - 1)`-sphere whenever `K` and the active-vertex links of all faces `σ ∈ K` with
`σ.card ≤ n - 2` are $\mathbb{Z}_2$-homology spheres. -/
theorem isCombinatorialSphere_of_forall_link_isZMod2HomologySphere_picard_le_seven {ι : Type u}
    [LinearOrder ι] [Fintype ι] {K : AbstractSimplicialComplex ι} {n : ℕ} (hn : 2 ≤ n)
    (hK : K.toPreAbstractSimplicialComplex.IsClosedWeakPseudomanifold (n - 1))
    (hpic : Fintype.card ι - n ≤ 7)
    (hKhom : PaperLib.AbstractSimplicialComplex.IsZMod2HomologySphere K (n - 1))
    (hlinks : ∀ ⦃σ : Finset ι⦄, σ ∈ K → σ.card ≤ n - 2 →
      PaperLib.AbstractSimplicialComplex.IsZMod2HomologySphere
        (PaperLib.PreAbstractSimplicialComplex.activeComplex
          (K.toPreAbstractSimplicialComplex.link σ))
        (n - 1 - σ.card)) :
    K.toPreAbstractSimplicialComplex.IsCombinatorialSphere (n - 1) :=
  PaperLib.AbstractSimplicialComplex.isCombinatorialSphere_of_forall_link_isZMod2HomologySphere
    hn hK hpic hKhom hlinks
    fun L k hle hLman hLhom ↦
      bagchi_datta_isCombinatorialSphere_of_picard_le_seven L k hle hLman hLhom

/-- **Inductive PL-sphereness characterization for Picard number `≤ 7`**: a finite closed weak
`(n - 1)`-pseudomanifold `K` (`2 ≤ n`) with `Fintype.card ι - n ≤ 7` is a combinatorial
`(n - 1)`-sphere if and only if `K` and the active-vertex links of all faces `σ ∈ K` with
`σ.card ≤ n - 1` are $\mathbb{Z}_2$-homology spheres. -/
theorem isCombinatorialSphere_iff_forall_link_isZMod2HomologySphere_picard_le_seven {ι : Type u}
    [LinearOrder ι] [Fintype ι] {K : AbstractSimplicialComplex ι} {n : ℕ} (hn : 2 ≤ n)
    (hK : K.toPreAbstractSimplicialComplex.IsClosedWeakPseudomanifold (n - 1))
    (hpic : Fintype.card ι - n ≤ 7) :
    K.toPreAbstractSimplicialComplex.IsCombinatorialSphere (n - 1) ↔
      PaperLib.AbstractSimplicialComplex.IsZMod2HomologySphere K (n - 1) ∧
        ∀ ⦃σ : Finset ι⦄, σ ∈ K → σ.card ≤ n - 1 →
          PaperLib.AbstractSimplicialComplex.IsZMod2HomologySphere
            (PaperLib.PreAbstractSimplicialComplex.activeComplex
              (K.toPreAbstractSimplicialComplex.link σ))
            (n - 1 - σ.card) :=
  PaperLib.AbstractSimplicialComplex.isCombinatorialSphere_iff_forall_link_isZMod2HomologySphere
    hn hK hpic
    fun L k hle hLman hLhom ↦
      bagchi_datta_isCombinatorialSphere_of_picard_le_seven L k hle hLman hLhom

/-- **Vertex-link combinatorial-sphere recognition for Picard number `≤ 7`**: if `2 ≤ n`, `K` is a
$\mathbb{Z}_2$-homology `(n - 1)`-sphere with `Fintype.card α - n ≤ 7`, and every vertex link in
`K` is a combinatorial `(n - 2)`-sphere, then `K` is a combinatorial `(n - 1)`-sphere. -/
theorem isCombinatorialSphere_of_forall_vertex_link_isCombinatorialSphere_of_picard_le_seven
    {α : Type u} [LinearOrder α] [Fintype α] {K : AbstractSimplicialComplex α} {n : ℕ}
    (hn : 2 ≤ n) (hpic : Fintype.card α - n ≤ 7)
    (hKhom : PaperLib.AbstractSimplicialComplex.IsZMod2HomologySphere K (n - 1))
    (hlinks : ∀ v : α,
      (K.toPreAbstractSimplicialComplex.link {v}).IsCombinatorialSphere (n - 2)) :
    K.toPreAbstractSimplicialComplex.IsCombinatorialSphere (n - 1) := by
  have hman : K.toPreAbstractSimplicialComplex.IsCombinatorialManifold (n - 1) := by
    rw [show n - 1 = (n - 2) + 1 by omega,
      PreAbstractSimplicialComplex.isCombinatorialManifold_succ_iff]
    exact fun v _ ↦ Or.inl (hlinks v)
  exact bagchi_datta_isCombinatorialSphere_of_picard_le_seven K (n - 1)
    (by rwa [show n - 1 + 1 = n by omega]) hman hKhom

/-! ### 4. Hypothesis-sharpness counterexamples under standard Lean axioms -/

section Sharpness

/-- $\mathbb{RP}^2_6$ on `Fin 6` has Picard number `6 - (2 + 1) = 3 ≤ 7`. -/
theorem picard_rp2Six_le_seven : Fintype.card (Fin 6) - (2 + 1) ≤ 7 := by decide

/-- $\mathbb{RP}^2_6$ is a combinatorial `2`-manifold: every vertex link is a `5`-cycle and hence a
combinatorial `1`-sphere. -/
theorem isCombinatorialManifold_rp2Six :
    rp2Six.toPreAbstractSimplicialComplex.IsCombinatorialManifold 2 := by
  obtain ⟨e⟩ := nonempty_simplicialEquiv_projectivePlaneP1_rp2Six
  have hclosed_p1 : projectivePlaneP1.IsClosedSurfaceTriangulation :=
    (isProjectivePlaneTriangulation_iff.mp isProjectivePlaneTriangulation_projectivePlaneP1).1
  refine PreAbstractSimplicialComplex.isCombinatorialManifold_succ_iff.mpr fun v _ ↦ Or.inl ?_
  rw [← vertexLink_eq_link]
  have hcyc_p1 : (projectivePlaneP1.vertexLink (e.symm v)).IsLinkCycle :=
    isInteriorVertex_iff.mp (hclosed_p1.isInteriorVertex (e.symm v))
  have hcyc_rp2 : (rp2Six.vertexLink v).IsLinkCycle := by
    have hev : e (e.symm v) = v := e.apply_symm_apply v
    have heqv := vertexLinkEquiv e (e.symm v)
    rw [hev] at heqv
    exact (heqv.isLinkCycle_iff).mpr hcyc_p1
  exact isCombinatorialSphere_of_isLinkCycle hcyc_rp2

/-- $\mathbb{RP}^2_6$ is not a $\mathbb{Z}_2$-homology `2`-sphere (its Euler characteristic is `1`,
whereas every $\mathbb{Z}_2$-homology `2`-sphere of dimension `≤ 2` has Euler characteristic
`2`). -/
theorem not_isZMod2HomologySphere_rp2Six :
    ¬ PaperLib.AbstractSimplicialComplex.IsZMod2HomologySphere rp2Six 2 := by
  intro hhom
  have hdim : ∀ σ ∈ rp2Six, σ.card ≤ 3 := fun σ hσ ↦
    (isPseudomanifold_iff.mp isPseudomanifold_rp2Six).isWeakPseudomanifold.isPure.card_le hσ
  have _ : Finite (TauCeti.SetLike.Face rp2Six) := Subtype.finite
  have hep := rp2Six.eulerChar_eq_sum_bettiNumber (ZMod 2) hdim
  rw [eulerChar_rp2Six, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    hhom 0, hhom 1, hhom 2] at hep
  norm_num at hep

/-- $\mathbb{RP}^2_6$ is not a combinatorial `2`-sphere, showing that `IsZMod2HomologySphere` cannot
be omitted from `bagchi_datta_isCombinatorialSphere_of_picard_le_seven`. -/
theorem not_isCombinatorialSphere_rp2Six :
    ¬ rp2Six.toPreAbstractSimplicialComplex.IsCombinatorialSphere 2 :=
  fun hsph ↦ not_isZMod2HomologySphere_rp2Six
    (PaperLib.AbstractSimplicialComplex.isZMod2HomologySphere_of_isCombinatorialSphere hsph)

/-- The `1`-dimensional abstract simplicial complex on `Fin 4` consisting of the hollow triangle
`{0, 1}, {1, 2}, {0, 2}` together with the pendant edge `{2, 3}`. -/
def triangleWithPendant : AbstractSimplicialComplex (Fin 4) where
  faces := {σ | σ.Nonempty ∧
    ∃ e ∈ ({{0, 1}, {1, 2}, {0, 2}, {2, 3}} : Finset (Finset (Fin 4))), σ ⊆ e}
  isRelLowerSet_faces := fun {_} ⟨hne, e, he, hsub⟩ ↦
    ⟨hne, fun _ hτσ hτ ↦ ⟨hτ, e, he, hτσ.trans hsub⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, by
    simpa only [Finset.singleton_subset_iff] using
      (by decide : ∀ v : Fin 4,
        ∃ e ∈ ({{0, 1}, {1, 2}, {0, 2}, {2, 3}} : Finset (Finset (Fin 4))), v ∈ e) v⟩

/-- Definitional equation for the face set of `triangleWithPendant`. -/
theorem triangleWithPendant_def :
    triangleWithPendant.faces = {σ : Finset (Fin 4) | σ.Nonempty ∧
      ∃ e ∈ ({{0, 1}, {1, 2}, {0, 2}, {2, 3}} : Finset (Finset (Fin 4))), σ ⊆ e} := by rfl

/-- Face membership characterization for `triangleWithPendant`. -/
@[simp, grind =]
theorem mem_triangleWithPendant_iff {σ : Finset (Fin 4)} :
    σ ∈ triangleWithPendant ↔ σ.Nonempty ∧
      ∃ e ∈ ({{0, 1}, {1, 2}, {0, 2}, {2, 3}} : Finset (Finset (Fin 4))), σ ⊆ e := by rfl

/-- `triangleWithPendant` on `Fin 4` has Picard number `4 - (1 + 1) = 2 ≤ 7`. -/
theorem picard_triangleWithPendant_le_seven : Fintype.card (Fin 4) - (1 + 1) ≤ 7 := by decide

/-- `triangleWithPendant` is not a combinatorial `1`-manifold (vertex `2` has link `{0, 1, 3}` of
cardinality `3`, which is neither a combinatorial `0`-sphere nor a combinatorial `0`-ball). -/
theorem not_isCombinatorialManifold_triangleWithPendant :
    ¬ triangleWithPendant.toPreAbstractSimplicialComplex.IsCombinatorialManifold 1 := by
  intro hman
  have h2 :
      ({(2 : Fin 4)} : Finset (Fin 4)) ∈ triangleWithPendant.toPreAbstractSimplicialComplex :=
    triangleWithPendant.singleton_mem 2
  have hmem_link : ∀ x : Fin 4, x ∈ ({0, 1, 3} : Finset (Fin 4)) →
      ({x} : Finset (Fin 4)) ∈ triangleWithPendant.toPreAbstractSimplicialComplex.link {2} := by
    intro x hx
    rw [PreAbstractSimplicialComplex.mem_link_nonempty, mem_toPreAbstractSimplicialComplex,
      mem_triangleWithPendant_iff]
    revert x hx; decide
  rcases PreAbstractSimplicialComplex.isCombinatorialManifold_succ_iff.mp hman h2 with hsph | hball
  · obtain ⟨a, b, hab, heq⟩ := PreAbstractSimplicialComplex.isCombinatorialSphere_zero_iff.mp hsph
    have hsub : ({0, 1, 3} : Finset (Fin 4)) ⊆ {a, b} := fun x hx ↦ by
      have hm := hmem_link x hx
      rw [heq, PreAbstractSimplicialComplex.mem_simplexBoundary] at hm
      exact Finset.singleton_subset_iff.mp hm.2.subset
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair hab] at hc
    have hc3 : ({0, 1, 3} : Finset (Fin 4)).card = 3 := by decide
    omega
  · obtain ⟨a, heq⟩ := PreAbstractSimplicialComplex.isCombinatorialBall_zero_iff.mp hball
    have hsub : ({0, 1, 3} : Finset (Fin 4)) ⊆ {a} := fun x hx ↦ by
      have hm := hmem_link x hx
      rw [heq, PreAbstractSimplicialComplex.mem_simplex] at hm
      exact Finset.singleton_subset_iff.mp hm.2
    have hc := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hc
    have hc3 : ({0, 1, 3} : Finset (Fin 4)).card = 3 := by decide
    omega

/-- `triangleWithPendant` is not a combinatorial `1`-sphere, showing that `IsCombinatorialManifold`
cannot be omitted from `bagchi_datta_isCombinatorialSphere_of_picard_le_seven`. -/
theorem not_isCombinatorialSphere_triangleWithPendant :
    ¬ triangleWithPendant.toPreAbstractSimplicialComplex.IsCombinatorialSphere 1 :=
  fun hsph ↦ not_isCombinatorialManifold_triangleWithPendant hsph.isCombinatorialManifold

/-- `triangleWithPendant` is a $\mathbb{Z}_2$-homology `1`-sphere (it elementary-collapses onto the
hollow triangle `{0, 1}, {1, 2}, {0, 2}`). -/
theorem isZMod2HomologySphere_triangleWithPendant :
    PaperLib.AbstractSimplicialComplex.IsZMod2HomologySphere triangleWithPendant 1 := by
  have hdim : ∀ σ ∈ triangleWithPendant, σ.card ≤ 2 := by
    intro σ hσ
    obtain ⟨-, e, he, hsub⟩ := mem_triangleWithPendant_iff.mp hσ
    have he2 :
        ∀ f ∈ ({{0, 1}, {1, 2}, {0, 2}, {2, 3}} : Finset (Finset (Fin 4))), f.card = 2 := by
      decide
    exact (Finset.card_le_card hsub).trans (he2 e he).le
  have _ : Finite (TauCeti.SetLike.Face triangleWithPendant) := Subtype.finite
  have hfin : triangleWithPendant.faces.Finite := Set.toFinite _
  have hf0 : triangleWithPendant.faceCount 0 = 4 := by
    rw [faceCount_zero_eq_natCard, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hf1 : triangleWithPendant.faceCount 1 = 4 := by
    rw [faceCount_eq_card_filter hfin]
    have hflt : (hfin.toFinset.filter fun σ ↦ σ.card = 2) =
        ({{0, 1}, {1, 2}, {0, 2}, {2, 3}} : Finset (Finset (Fin 4))) := by
      ext σ
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset]
      change (σ ∈ triangleWithPendant ∧ σ.card = 2) ↔ _
      rw [mem_triangleWithPendant_iff]
      revert σ; decide
    rw [hflt]; decide
  have hchi : triangleWithPendant.eulerChar = 0 := by
    rw [triangleWithPendant.eulerChar_eq_sum_faceCount hfin hdim,
      Finset.sum_range_succ, Finset.sum_range_one, hf0, hf1]
    norm_num
  have hb0 : triangleWithPendant.bettiNumber (ZMod 2) 0 = 1 := by
    let ε : TauCeti.OrderedSimplicialChain triangleWithPendant (ZMod 2) 0 →ₗ[ZMod 2] ZMod 2 :=
      Finsupp.linearCombination (ZMod 2) (fun _ ↦ (1 : ZMod 2))
    have hker_out : LinearMap.ker (triangleWithPendant.orderedOutBoundary (ZMod 2) 0) = ⊤ := by
      ext x; simp
    have hedge_diff : ∀ {a b : Fin 4}, a < b → ({a, b} : Finset (Fin 4)) ∈ triangleWithPendant →
        Finsupp.single (RealizationCell.vertex triangleWithPendant b) (1 : ZMod 2) -
          Finsupp.single (RealizationCell.vertex triangleWithPendant a) 1 ∈
          LinearMap.range
            (TauCeti.OrderedSimplicialChain.boundary (K := triangleWithPendant) (ZMod 2) 0) := by
      intro a b hab hmem
      have hlt : ∀ u ∈ (RealizationCell.vertex triangleWithPendant a).1.1, u < b := by
        intro u hu
        rw [RealizationCell.vertex_val, Finset.mem_singleton] at hu
        exact hu ▸ hab
      have hins : insert b (RealizationCell.vertex triangleWithPendant a).1.1 ∈
          triangleWithPendant := by
        simpa [Finset.pair_comm] using hmem
      let e : RealizationCell triangleWithPendant 1 :=
        (RealizationCell.vertex triangleWithPendant a).cone b hlt hins
      refine ⟨Finsupp.single e 1, ?_⟩
      have hf0_e : e.face 0 = RealizationCell.vertex triangleWithPendant b :=
        RealizationCell.face_cone_zero _ b hlt hins
      have hf1_e : e.face 1 = RealizationCell.vertex triangleWithPendant a :=
        RealizationCell.face_cone_last _ b hlt hins
      rw [TauCeti.OrderedSimplicialChain.boundary_single, Fin.sum_univ_two, hf0_e, hf1_e]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul]
      abel
    have hstar2 : ∀ w : Fin 4,
        Finsupp.single (RealizationCell.vertex triangleWithPendant w) (1 : ZMod 2) -
          Finsupp.single (RealizationCell.vertex triangleWithPendant 2) 1 ∈
          LinearMap.range
            (TauCeti.OrderedSimplicialChain.boundary (K := triangleWithPendant) (ZMod 2) 0) := by
      intro w
      fin_cases w
      · have h02 := hedge_diff (a := 0) (b := 2) (by decide)
          (mem_triangleWithPendant_iff.mpr (by decide))
        have hneg := Submodule.neg_mem _ h02
        simpa [neg_sub] using hneg
      · have h12 := hedge_diff (a := 1) (b := 2) (by decide)
          (mem_triangleWithPendant_iff.mpr (by decide))
        have hneg := Submodule.neg_mem _ h12
        simpa [neg_sub] using hneg
      · simp
      · exact hedge_diff (a := 2) (b := 3) (by decide)
          (mem_triangleWithPendant_iff.mpr (by decide))
    have hrange : LinearMap.range
        (TauCeti.OrderedSimplicialChain.boundary (K := triangleWithPendant) (ZMod 2) 0) =
        LinearMap.ker ε := by
      apply le_antisymm
      · rw [LinearMap.range_le_ker_iff]
        exact TauCeti.OrderedSimplicialChain.augmentation_comp_boundary (ZMod 2)
      · intro z hz
        rw [LinearMap.mem_ker] at hz
        have hdecomp : z = ε z • Finsupp.single (RealizationCell.vertex triangleWithPendant 2) 1 +
            ∑ c ∈ z.support, z c •
              (Finsupp.single c 1 -
                Finsupp.single (RealizationCell.vertex triangleWithPendant 2) 1) := by
          classical
          have hε : ε z = ∑ c ∈ z.support, z c := by
            simp [ε, Finsupp.linearCombination_apply, Finsupp.sum]
          rw [hε, Finset.sum_smul]
          conv_lhs => rw [← z.sum_single]
          simp only [Finsupp.sum, smul_sub, Finset.sum_sub_distrib, Finsupp.smul_single,
            smul_eq_mul, mul_one]
          abel
        rw [hz, zero_smul, zero_add] at hdecomp
        rw [hdecomp]
        refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ ?_
        rw [c.eq_vertex]
        exact hstar2 (c.vertexEmbedding 0)
    have hsurj : Function.Surjective ε := fun a ↦
      ⟨Finsupp.single (RealizationCell.vertex triangleWithPendant 2) a, by simp [ε]⟩
    let eTop :
        (LinearMap.ker (triangleWithPendant.orderedOutBoundary (ZMod 2) 0) : Type) ≃ₗ[ZMod 2]
        TauCeti.OrderedSimplicialChain triangleWithPendant (ZMod 2) 0 :=
      { toFun := Subtype.val
        invFun := fun z ↦ ⟨z, hker_out ▸ Submodule.mem_top⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let eHom : triangleWithPendant.SimplicialHomology (ZMod 2) 0 ≃ₗ[ZMod 2] ZMod 2 :=
      (Submodule.Quotient.equiv _ (LinearMap.ker ε) eTop (by
        ext x
        rw [Submodule.mem_map, LinearMap.mem_ker]
        refine ⟨?_, ?_⟩
        · rintro ⟨y, hy, rfl⟩
          rw [Submodule.mem_comap, Submodule.coe_subtype, hrange, LinearMap.mem_ker] at hy
          exact hy
        · intro hx
          refine ⟨⟨x, hker_out ▸ Submodule.mem_top⟩, ?_, rfl⟩
          rw [Submodule.mem_comap, Submodule.coe_subtype, hrange, LinearMap.mem_ker]
          exact hx)).trans
        (ε.quotKerEquivOfSurjective hsurj)
    rw [bettiNumber_def, eHom.finrank_eq, Module.finrank_self]
  have hb1 : triangleWithPendant.bettiNumber (ZMod 2) 1 = 1 := by
    have hep := triangleWithPendant.eulerChar_eq_sum_bettiNumber (ZMod 2) hdim
    rw [hchi, Finset.sum_range_succ, Finset.sum_range_one, hb0] at hep
    norm_num at hep
    omega
  rw [PaperLib.AbstractSimplicialComplex.isZMod2HomologySphere_iff_bettiNumber]
  intro k
  rcases k with _ | _ | k
  · simp [hb0]
  · simp [hb1]
  · rw [triangleWithPendant.bettiNumber_eq_zero_of_bound (ZMod 2) hdim (by omega)]
    simp

end Sharpness

end AbstractSimplicialComplex

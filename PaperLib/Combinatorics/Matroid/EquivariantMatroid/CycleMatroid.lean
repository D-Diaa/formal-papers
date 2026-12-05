/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Matroid.EquivariantMatroid.KazhdanLusztig
public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.SymmetricFunction.StablePieri
public import PaperLib.RepresentationTheory.Symmetric.OuterInduction

import PaperLib.Combinatorics.Matroid.OrlikSolomon.Brieskorn
import PaperLib.RepresentationTheory.RepresentationRing.Augmentation
import TauCeti.RepresentationTheory.RepresentationRing.Injective
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# Equivariant Kazhdan–Lusztig and $Z$-Polynomials of Cycle Graphic Matroids

Constructs `PaperLib.Graph.cycleGraph n hn` (`2 ≤ n`), identifies
`(PaperLib.Graph.cycleGraph n hn).cycleMatroid` with `_root_.Matroid.unif (n - 1) n`, classifies
the $\mathfrak{S}_n$-orbits and stabilizers of its flats, and proves the Proudfoot–Wakefield–Young
Frobenius-characteristic formulas identifying `PaperLib.Matroid.equivariantKLPoly` and
`PaperLib.Matroid.equivariantZPoly` with `TauCeti.SymmetricFunction.cycleKLSym ℂ n` and
`TauCeti.SymmetricFunction.cycleZSym ℂ n`.

## Main definitions
- `PaperLib.Graph.cycleGraph`, `PaperLib.Matroid.equivariant_unif_perm`,
  `PaperLib.Matroid.cycleMatroid_cycleGraph_equivariant`,
  `PaperLib.Matroid.cycleFlatRep`, `PaperLib.Matroid.cycleFlatRepStabEquiv`,
  `PaperLib.Matroid.cycleContractFlatIso`, `PaperLib.repRingClassFun`, `PaperLib.repRingFrobChar`.

## Main results
- `PaperLib.Graph.cycleGraph_connected`, `PaperLib.Graph.cycleGraph_cycleMatroid`,
  `PaperLib.Matroid.unif_isFlat_iff`, `PaperLib.repRingFrobChar_injective`,
  `PaperLib.repRingFrobChar_one`.
- `PaperLib.Matroid.equivariantZPoly_unif_frobChar`,
  `PaperLib.Matroid.equivariantKLPoly_cycleGraph_frobChar`,
  `PaperLib.Matroid.equivariantZPoly_cycleGraph_frobChar`,
  `PaperLib.Matroid.isPalindromicOfDeg_equivariantZPoly_cycleGraph_frobChar`,
  `PaperLib.Matroid.coeff_one_equivariantKLPoly_cycleGraph_four_ne_zero`.

## References
- N. Proudfoot, M. Wakefield, and B. Young, *Intersection cohomology of the symmetric reciprocal
  plane*, J. Algebraic Combin. **43** (2016), 129–138, doi:10.1007/s10801-015-0628-8.
- K. Gedeon, N. Proudfoot, and B. Young, *The equivariant Kazhdan–Lusztig polynomial of a
  matroid*, J. Combin. Theory Ser. A **150** (2017), 267–294,
  doi:10.1016/j.jcta.2017.03.007.
- J. Oxley, *Matroid Theory*, 2nd ed., Oxford Univ. Press, 2011,
  doi:10.1093/acprof:oso/9780198566946.001.0001.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford Univ. Press, 1995,
  doi:10.1093/oso/9780198534891.001.0001.
-/

public section

open Set Polynomial TauCeti
open scoped Graph Matroid Pointwise

namespace PaperLib

/-! ### 1. The Cycle Graph and Identification with `_root_.Matroid.unif (n - 1) n` -/

namespace Graph

/-- The cycle multigraph $C_n$ on `Fin n` vertices and `Fin n` edges (`2 ≤ n`). -/
@[expose] def cycleGraph (n : ℕ) (hn : 2 ≤ n) : _root_.Graph (Fin n) (Fin n) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v :=
    let nxt : Fin n := ⟨(e.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
    (u = e ∧ v = nxt) ∨ (v = e ∧ u = nxt)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink e := ⟨fun _ ↦ ⟨e, ⟨(e.1 + 1) % n, Nat.mod_lt _ (by omega)⟩,
    Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ Set.mem_univ _⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp] lemma cycleGraph_vertexSet (n : ℕ) (hn : 2 ≤ n) : V(cycleGraph n hn) = Set.univ := rfl

@[simp] lemma cycleGraph_edgeSet (n : ℕ) (hn : 2 ≤ n) : E(cycleGraph n hn) = Set.univ := rfl

lemma cycleGraph_isLink {n : ℕ} (hn : 2 ≤ n) (e u v : Fin n) :
    (cycleGraph n hn).IsLink e u v ↔
      let nxt : Fin n := ⟨(e.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
      (u = e ∧ v = nxt) ∨ (v = e ∧ u = nxt) := Iff.rfl

/-- Deleting any single edge from `cycleGraph n hn` leaves a connected spanning path graph. -/
theorem cycleGraph_deleteEdges_connected (n : ℕ) (hn : 2 ≤ n) (e₀ : Fin n) :
    ((cycleGraph n hn).deleteEdges {e₀}).Connected := by
  have hreach : ∀ k : ℕ, k < n → ((cycleGraph n hn).deleteEdges {e₀}).Reachable
      ⟨(e₀.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
      ⟨(e₀.1 + 1 + k) % n, Nat.mod_lt _ (by omega)⟩ := by
    intro k hk; induction k with
    | zero => exact _root_.Graph.Reachable.refl (by simp)
    | succ k ih =>
      let u : Fin n := ⟨(e₀.1 + 1 + k) % n, Nat.mod_lt _ (by omega)⟩
      let v : Fin n := ⟨(e₀.1 + 1 + (k + 1)) % n, Nat.mod_lt _ (by omega)⟩
      have hne : u ≠ e₀ := fun heq ↦ by
        have hm : e₀.1 + (1 + k) ≡ e₀.1 [MOD n] := by
          rw [Nat.ModEq, ← add_assoc,
            show (e₀.1 + 1 + k) % n = e₀.1 from congrArg Fin.val heq,
            Nat.mod_eq_of_lt e₀.isLt]
        have hdiv : n ∣ (1 + k) := by
          simpa [Nat.add_sub_cancel_left] using
            (Nat.modEq_iff_dvd' (Nat.le_add_right e₀.1 (1 + k))).mp hm.symm
        exact absurd (Nat.le_of_dvd (by omega) hdiv) (by omega)
      have hv : v = ⟨(u.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext <| by
        dsimp only [u, v]; rw [Nat.mod_add_mod, add_assoc (e₀.1 + 1) k 1]
      have hlink : ((cycleGraph n hn).deleteEdges {e₀}).IsLink u u v := by
        rw [_root_.Graph.deleteEdges_isLink]
        exact ⟨(cycleGraph_isLink hn u u v).mpr (Or.inl ⟨rfl, hv⟩), by simpa [u] using hne⟩
      exact (ih (by omega)).trans hlink.reachable
  rw [_root_.Graph.connected_iff_forall_reachable]
  refine ⟨⟨⟨0, by omega⟩, by simp⟩, fun x y _ _ ↦ ?_⟩
  let a : ℕ := (e₀.1 + 1) % n; have ha : a < n := Nat.mod_lt _ (by omega)
  have hx_eq : ∀ z : Fin n, ∃ k < n, z = ⟨(e₀.1 + 1 + k) % n, Nat.mod_lt _ (by omega)⟩ := fun z ↦
    ⟨(z.1 + n - a) % n, Nat.mod_lt _ (by omega), Fin.ext <| by
      dsimp only
      rw [Nat.add_mod (e₀.1 + 1), Nat.mod_mod, ← show a = (e₀.1 + 1) % n from rfl]
      conv_rhs => lhs; lhs; rw [← Nat.mod_eq_of_lt ha]
      rw [← Nat.add_mod, Nat.add_sub_of_le (by omega : a ≤ z.1 + n),
        Nat.add_mod_right, Nat.mod_eq_of_lt z.isLt]⟩
  obtain ⟨kx, hkx, rfl⟩ := hx_eq x; obtain ⟨ky, hky, rfl⟩ := hx_eq y
  exact (hreach kx hkx).symm.trans (hreach ky hky)

/-- `cycleGraph n hn` is connected. -/
theorem cycleGraph_connected (n : ℕ) (hn : 2 ≤ n) : (cycleGraph n hn).Connected := by
  have h := _root_.Graph.connected_iff_forall_reachable.mp
    (cycleGraph_deleteEdges_connected n hn ⟨0, by omega⟩)
  exact _root_.Graph.connected_iff_forall_reachable.mpr
    ⟨h.1, fun _ _ hx hy ↦ (h.2 hx hy).mono _root_.Graph.deleteEdges_le⟩

/-- The cycle matroid of `cycleGraph n hn` is `_root_.Matroid.unif (n - 1) n`. -/
theorem cycleGraph_cycleMatroid (n : ℕ) (hn : 2 ≤ n) :
    (cycleGraph n hn).cycleMatroid = _root_.Matroid.unif (n - 1) n := by
  refine _root_.Matroid.ext_indep
    (by rw [_root_.Graph.cycleMatroid_ground, cycleGraph_edgeSet, _root_.Matroid.unif_ground])
    fun I _ ↦ ?_
  rw [_root_.Graph.cycleMatroid_indep_iff, cycleGraph_edgeSet, and_iff_right (Set.subset_univ _),
    _root_.Matroid.unif_indep_iff]
  refine ⟨fun hF ↦ ?_, fun hle ↦ ?_⟩
  · have : Finite V(cycleGraph n hn) := by rw [cycleGraph_vertexSet]; exact Set.finite_univ
    have hrank : (cycleGraph n hn).cycleMatroid.eRank = ((n - 1 : ℕ) : ℕ∞) := by
      rw [_root_.Graph.cycleMatroid_eRank_eq,
        _root_.Graph.componentCount_eq_one_iff.mpr (cycleGraph_connected n hn),
        cycleGraph_vertexSet, Set.ncard_univ, Nat.card_fin]
    have hInd : (cycleGraph n hn).cycleMatroid.Indep I :=
      _root_.Graph.cycleMatroid_indep_iff.mpr ⟨Set.subset_univ _, hF⟩
    rw [← hInd.eRk_eq_encard, ← hrank]; exact (cycleGraph n hn).cycleMatroid.eRk_le_eRank I
  · have hlt : I.ncard < n := by
      have := Nat.cast_le.mp ((Set.toFinite I).cast_ncard_eq ▸ hle); omega
    have ⟨e₀, he₀⟩ : ∃ e₀ : Fin n, e₀ ∉ I := by
      by_contra! hall
      have heq : I = Set.univ := Set.eq_univ_iff_forall.mpr hall
      rw [heq, Set.ncard_univ, Nat.card_fin] at hlt; omega
    let G' := (cycleGraph n hn).deleteEdges {e₀}
    have : Finite V(G') := Subtype.finite
    have : Finite E(G') := Subtype.finite
    have hcardV : V(G').ncard = n := by
      rw [_root_.Graph.vertexSet_deleteEdges, cycleGraph_vertexSet, Set.ncard_univ, Nat.card_fin]
    have hcardE : E(G').ncard = n - 1 := by
      rw [_root_.Graph.edgeSet_deleteEdges, cycleGraph_edgeSet]
      have h1 := Set.ncard_sdiff_singleton_add_one (Set.mem_univ e₀) Set.finite_univ
      rw [Set.ncard_univ, Nat.card_fin] at h1; omega
    have hTree : G'.IsTree := _root_.Graph.isTree_iff_connected_and_ncard_vertexSet_eq.mpr
      ⟨cycleGraph_deleteEdges_connected n hn e₀, by omega⟩
    exact hTree.isForest.anti (by
      dsimp only [G']
      rw [← _root_.Graph.restrict_edgeSet_sdiff_eq_deleteEdges, cycleGraph_edgeSet]
      exact (cycleGraph n hn).restrict_mono_right
        (Set.subset_sdiff_singleton (Set.subset_univ _) he₀))

end Graph

/-! ### 2. Flats, Orbits, Stabilizers, and Contractions of `_root_.Matroid.unif (n - 1) n` -/

namespace Matroid
open scoped PaperLib.Matroid PaperLib.Matroid.Flat

/-- Every uniform matroid `_root_.Matroid.unif k n` is equivariant under `Equiv.Perm (Fin n)`. -/
instance equivariant_unif_perm (k n : ℕ) :
    Equivariant (Equiv.Perm (Fin n)) (_root_.Matroid.unif k n) where
  smul_mem_ground _ _ _ := Set.mem_univ _
  smul_indep w I hI := by
    rw [_root_.Matroid.unif_indep_iff] at hI ⊢
    rwa [← Set.image_smul, (MulAction.injective w).encard_image]

/-- Every uniform matroid `_root_.Matroid.unif r n` with `[NeZero r]` is loopless. -/
scoped instance instLooplessUnif (r n : ℕ) [NeZero r] : (_root_.Matroid.unif r n).Loopless := by
  rw [_root_.Matroid.loopless_iff_forall_not_isLoop]; intro e _ he
  exact he.not_indep_of_mem (Set.mem_singleton e) (by
    rw [_root_.Matroid.unif_indep_iff, Set.encard_singleton]
    exact Nat.cast_le.mpr (NeZero.pos r))

lemma loopless_unif_pred {n : ℕ} (hn : 2 ≤ n) : (_root_.Matroid.unif (n - 1) n).Loopless :=
  @instLooplessUnif (n - 1) n ⟨by omega⟩

/-- For `r ≤ n`, `F : Set (Fin n)` is a flat of `_root_.Matroid.unif r n` iff `F.ncard < r` or
`F = Set.univ`. -/
theorem unif_isFlat_iff {r n : ℕ} (hr : r ≤ n) {F : Set (Fin n)} :
    (_root_.Matroid.unif r n).IsFlat F ↔ F.ncard < r ∨ F = Set.univ := by
  refine ⟨fun hF ↦ ?_, fun h ↦ ?_⟩
  · by_cases hlt : F.ncard < r
    · exact Or.inl hlt
    · right
      have hge : (r : ℕ∞) ≤ F.encard := by
        rw [← (Set.toFinite F).cast_ncard_eq]; exact Nat.cast_le.mpr (not_lt.mp hlt)
      obtain ⟨B, hBF, hBc⟩ := Set.exists_subset_encard_eq hge
      exact Set.Subset.antisymm (Set.subset_univ _) <| by
        rw [← _root_.Matroid.unif_ground r n,
          ← ((_root_.Matroid.unif_isBase_iff hr).mpr hBc).closure_eq, ← hF.closure]
        exact _root_.Matroid.closure_subset_closure _ hBF
  · rcases h with hlt | rfl
    · have hIF : (_root_.Matroid.unif r n).Indep F := by
        rw [_root_.Matroid.unif_indep_iff, ← (Set.toFinite F).cast_ncard_eq]
        exact Nat.cast_le.mpr hlt.le
      rw [_root_.Matroid.isFlat_iff_closure_eq]
      refine Set.Subset.antisymm (fun e he ↦ by_contra fun heF ↦ ?_)
        (_root_.Matroid.subset_closure _ _ (Set.subset_univ _))
      have hIns : (_root_.Matroid.unif r n).Indep (insert e F) := by
        rw [_root_.Matroid.unif_indep_iff, Set.encard_insert_of_notMem heF,
          ← (Set.toFinite F).cast_ncard_eq]
        exact_mod_cast Nat.succ_le_of_lt hlt
      exact heF (((hIF.mem_closure_iff').mp he).2 hIns)
    · exact _root_.Matroid.ground_isFlat _

/-- Canonical flat representative `{i : Fin n | i.1 < k}` of size `k < n - 1`. -/
@[expose] def cycleFlatRep (n k : ℕ) (hk : k < n - 1) : (_root_.Matroid.unif (n - 1) n).Flat :=
  ⟨{i : Fin n | i.1 < k}, (unif_isFlat_iff (Nat.sub_le n 1)).mpr (Or.inl <| by
    have hsub : ({i : Fin n | i.1 < k} : Set (Fin n)) =
        (Fin.castLE (by omega : k ≤ n)) '' Set.univ := by
      ext i; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hsub, Set.ncard_image_of_injective _ (Fin.castLE_injective (by omega : k ≤ n)),
      Set.ncard_univ, Nat.card_fin]
    exact hk)⟩

lemma mem_cycleFlatRep {n k : ℕ} (hk : k < n - 1) (i : Fin n) :
    i ∈ (cycleFlatRep n k hk : Set (Fin n)) ↔ i.1 < k := Iff.rfl

lemma ncard_cycleFlatRep {n k : ℕ} (hk : k < n - 1) :
    (cycleFlatRep n k hk : Set (Fin n)).ncard = k := by
  have hsub : (cycleFlatRep n k hk : Set (Fin n)) =
      (Fin.castLE (by omega : k ≤ n)) '' Set.univ := by
    ext i; simp only [mem_cycleFlatRep, Set.mem_image, Set.mem_univ, true_and]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hsub, Set.ncard_image_of_injective _ (Fin.castLE_injective (by omega : k ≤ n)),
    Set.ncard_univ, Nat.card_fin]

lemma rk_cycleFlatRep {n k : ℕ} (hk : k < n - 1) :
    (_root_.Matroid.unif (n - 1) n).rk (cycleFlatRep n k hk : Set (Fin n)) = k := by
  rw [_root_.Matroid.unif_rk_eq, ncard_cycleFlatRep hk]; exact min_eq_left (by omega)

/-- Equivalence `Fin (k + (n - k)) ≃ Fin n` used for the block stabilizer of `cycleFlatRep`. -/
@[expose] def cycleFlatRepEquiv (n k : ℕ) (hk : k ≤ n) : Fin (k + (n - k)) ≃ Fin n :=
  finCongr (Nat.add_sub_cancel' hk)

@[simp] lemma val_cycleFlatRepEquiv {n k : ℕ} (hk : k ≤ n) (x : Fin (k + (n - k))) :
    (cycleFlatRepEquiv n k hk x).1 = x.1 := rfl

@[simp] lemma val_cycleFlatRepEquiv_symm {n k : ℕ} (hk : k ≤ n) (x : Fin n) :
    ((cycleFlatRepEquiv n k hk).symm x).1 = x.1 := rfl

lemma permCongr_mem_stabilizer_cycleFlatRep_iff {n k : ℕ} (hk : k < n - 1)
    (π : Equiv.Perm (Fin (k + (n - k)))) :
    (cycleFlatRepEquiv n k (by omega)).permCongrHom π ∈
        MulAction.stabilizer (Equiv.Perm (Fin n)) (cycleFlatRep n k hk) ↔
      π ∈ Equiv.Perm.finBlockSubgroup k (n - k) := by
  let e := cycleFlatRepEquiv n k (by omega)
  rw [MulAction.mem_stabilizer_iff, ← SetLike.coe_set_eq, coe_smul_flat, Set.ext_iff]
  have heq : (∀ x : Fin n, x ∈ (e.permCongrHom π) • (cycleFlatRep n k hk : Set (Fin n)) ↔
      x ∈ (cycleFlatRep n k hk : Set (Fin n))) ↔
      ∀ y : Fin (k + (n - k)), (π y).1 < k ↔ y.1 < k := by
    refine ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
    · have hx := h (e (π y))
      rwa [Set.mem_smul_set_iff_inv_smul_mem, Equiv.Perm.smul_def, ← map_inv,
        Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply, mem_cycleFlatRep,
        mem_cycleFlatRep, val_cycleFlatRepEquiv, val_cycleFlatRepEquiv, iff_comm] at hx
    · rw [Set.mem_smul_set_iff_inv_smul_mem, Equiv.Perm.smul_def, ← map_inv,
        Equiv.permCongrHom_coe, Equiv.permCongr_apply, mem_cycleFlatRep, mem_cycleFlatRep,
        val_cycleFlatRepEquiv]
      simpa [e] using (h (π⁻¹ (e.symm x))).symm
  rw [heq, Equiv.Perm.mem_finBlockSubgroup_iff]; constructor
  · intro h
    let fL : Fin k → Fin k := fun i ↦ ⟨(π (Fin.castAdd (n - k) i)).1, (h _).mpr i.isLt⟩
    let fR : Fin (n - k) → Fin (n - k) := fun j ↦
      ⟨(π (Fin.natAdd k j)).1 - k, by have := (π (Fin.natAdd k j)).isLt; omega⟩
    have hfL : Function.Injective fL := fun _ _ hEq ↦
      Fin.castAdd_injective k (n - k) (π.injective (Fin.ext (by
        have := congrArg Fin.val hEq; dsimp only [fL] at this; exact this)))
    have hfR : Function.Injective fR := fun j₁ j₂ hEq ↦
      Fin.natAdd_injective (n - k) k (π.injective (Fin.ext <| by
        have h1 : ¬ (π (Fin.natAdd k j₁)).1 < k := mt (h _).mp (by simp)
        have h2 : ¬ (π (Fin.natAdd k j₂)).1 < k := mt (h _).mp (by simp)
        have := congrArg Fin.val hEq; dsimp only [fR] at this; omega))
    refine ⟨(Equiv.ofBijective fL (Finite.injective_iff_bijective.mp hfL),
      Equiv.ofBijective fR (Finite.injective_iff_bijective.mp hfR)), Equiv.ext fun y ↦ ?_⟩
    rw [Equiv.Perm.finSumPerm_apply]; rcases lt_or_ge y.1 k with hy | hy
    · conv_lhs => rw [show y = Fin.castAdd (n - k) ⟨y.1, hy⟩ from Fin.ext rfl]
      rw [finSumFinEquiv_symm_apply_castAdd]; exact Fin.ext rfl
    · have hy' : y = Fin.natAdd k ⟨y.1 - k, by omega⟩ := Fin.ext (by simp [hy])
      have hnk : ¬ (π (Fin.natAdd k ⟨y.1 - k, by omega⟩)).1 < k := mt (h _).mp (by simp)
      rw [hy', finSumFinEquiv_symm_apply_natAdd]; exact Fin.ext (by
        simp only [Sum.map_inr, finSumFinEquiv_apply_right, Equiv.ofBijective_apply, fR,
          Fin.val_natAdd]
        omega)
  · rintro ⟨⟨σ, τ⟩, rfl⟩ y; rcases lt_or_ge y.1 k with hy | hy
    · rw [show y = Fin.castAdd (n - k) ⟨y.1, hy⟩ from Fin.ext rfl,
        Equiv.Perm.finSumPerm_apply_castAdd]; simp [hy]
    · rw [show y = Fin.natAdd k ⟨y.1 - k, by omega⟩ from Fin.ext (by simp [hy]),
        Equiv.Perm.finSumPerm_apply_natAdd]; simp

/-- Group isomorphism `S_k × S_{n-k} ≃* stabilizer S_n (cycleFlatRep n k hk)`. -/
noncomputable def cycleFlatRepStabEquiv {n k : ℕ} (hk : k < n - 1) :
    Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k)) ≃*
      MulAction.stabilizer (Equiv.Perm (Fin n)) (cycleFlatRep n k hk) :=
  (Equiv.Perm.finSumPermRangeEquiv k (n - k)).trans
    { toFun := fun u ↦ ⟨(cycleFlatRepEquiv n k (by omega)).permCongrHom u.1,
        (permCongr_mem_stabilizer_cycleFlatRep_iff hk u.1).mpr u.2⟩
      invFun := fun v ↦ ⟨(cycleFlatRepEquiv n k (by omega)).permCongrHom.symm v.1,
        (permCongr_mem_stabilizer_cycleFlatRep_iff hk _).mp
          (by rw [MulEquiv.apply_symm_apply]; exact v.2)⟩
      left_inv := fun _ ↦ Subtype.ext (MulEquiv.symm_apply_apply _ _)
      right_inv := fun _ ↦ Subtype.ext (MulEquiv.apply_symm_apply _ _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }

/-- Contraction order isomorphism `(unif (n - 1) n ／ cycleFlatRep n k hk).Flat ≃o
(unif (n - k - 1) (n - k)).Flat`. -/
def cycleContractFlatIso {n k : ℕ} (hk : k < n - 1) :
    ((_root_.Matroid.unif (n - 1) n) ／ (cycleFlatRep n k hk : Set (Fin n))).Flat ≃o
      (_root_.Matroid.unif (n - k - 1) (n - k)).Flat :=
  let e := cycleFlatRepEquiv n k (by omega)
  let emb : Fin (n - k) → Fin n := fun j ↦ e (Fin.natAdd k j)
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ Fin.natAdd_injective _ _ (e.injective h)
  have hemb_range : Set.range emb =
      (Set.univ : Set (Fin n)) \ (cycleFlatRep n k hk : Set (Fin n)) := by
    ext x; simp only [Set.mem_range, Set.mem_sdiff, Set.mem_univ, true_and,
      mem_cycleFlatRep, not_lt]
    exact ⟨fun ⟨j, hj⟩ ↦ by
        have := congrArg Fin.val hj
        simp only [emb, e, val_cycleFlatRepEquiv, Fin.val_natAdd] at this
        omega,
      fun hx ↦ ⟨⟨x.1 - k, by omega⟩, Fin.ext (by
        simp only [emb, e, val_cycleFlatRepEquiv, Fin.val_natAdd]
        omega)⟩⟩
  have hdisj (S : Set (Fin (n - k))) : Disjoint (emb '' S) (cycleFlatRep n k hk : Set (Fin n)) :=
    Set.disjoint_left.mpr fun _ ⟨j, _, hj⟩ ↦ by
      have hm : emb j ∈ Set.range emb := ⟨j, rfl⟩
      rw [hj, hemb_range] at hm; exact hm.2
  have hnc (S : Set (Fin (n - k))) :
      ((cycleFlatRep n k hk : Set (Fin n)) ∪ emb '' S).ncard = k + S.ncard := by
    rw [Set.ncard_union_eq (hdisj S).symm (Set.toFinite _) (Set.toFinite _),
      ncard_cycleFlatRep hk, Set.ncard_image_of_injective _ hemb_inj]
  have huniv (S : Set (Fin (n - k))) :
      (cycleFlatRep n k hk : Set (Fin n)) ∪ emb '' S = Set.univ ↔ S = Set.univ := by
    refine ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun j ↦ ?_, fun h ↦ by
      rw [h, Set.image_univ, hemb_range, Set.union_sdiff_self, Set.union_univ]⟩
    rcases (h ▸ Set.mem_univ (emb j)) with hm | ⟨_, hj', heq⟩
    · exfalso; exact (hemb_range ▸ Set.mem_range_self j).2 hm
    · exact (hemb_inj heq) ▸ hj'
  have hrec (G : Set.Ici (cycleFlatRep n k hk)) :
      (cycleFlatRep n k hk : Set (Fin n)) ∪ emb '' (emb ⁻¹' (G.1 : Set (Fin n))) = G.1 := by
    rw [Set.image_preimage_eq_inter_range, hemb_range]
    ext x; have hx := G.2
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ, true_and]
    refine ⟨fun h ↦ h.elim (fun hf ↦ hx hf) fun h' ↦ h'.1, fun h ↦ ?_⟩
    by_cases hf : x ∈ (cycleFlatRep n k hk : Set (Fin n))
    · exact Or.inl hf
    · exact Or.inr ⟨h, hf⟩
  let isoIci : Set.Ici (cycleFlatRep n k hk) ≃o (_root_.Matroid.unif (n - k - 1) (n - k)).Flat :=
    { toFun := fun G ↦ ⟨emb ⁻¹' (G.1 : Set (Fin n)), by
        have hG := (unif_isFlat_iff (Nat.sub_le n 1)).mp G.1.coe_isFlat
        rw [← hrec G, hnc, huniv] at hG; rw [unif_isFlat_iff (Nat.sub_le _ 1)]
        rcases hG with hlt | heq
        · exact Or.inl (by omega)
        · exact Or.inr heq⟩
      invFun := fun H ↦ ⟨⟨(cycleFlatRep n k hk : Set (Fin n)) ∪ emb '' (H : Set (Fin (n - k))), by
        rw [unif_isFlat_iff (Nat.sub_le n 1), hnc, huniv]
        rcases (unif_isFlat_iff (Nat.sub_le _ 1)).mp H.coe_isFlat with hlt | heq
        · exact Or.inl (by omega)
        · exact Or.inr heq⟩, Set.subset_union_left⟩
      left_inv := fun G ↦ Subtype.ext <| SetLike.coe_injective (hrec G)
      right_inv := fun H ↦ SetLike.coe_injective <| by
        ext j; simp only [_root_.Matroid.Flat.coe_mk, Set.mem_preimage, Set.mem_union,
          Set.mem_image]
        exact ⟨fun h ↦ h.elim (fun hm ↦ absurd hm (hemb_range ▸ Set.mem_range_self j).2)
          fun ⟨j', hj', heq⟩ ↦ (hemb_inj heq) ▸ hj', fun hj ↦ Or.inr ⟨j, hj, rfl⟩⟩
      map_rel_iff' := fun {G₁ G₂} ↦ ⟨fun h x hx ↦ by
        by_cases hxF : x ∈ (cycleFlatRep n k hk : Set (Fin n))
        · exact G₂.2 hxF
        · obtain ⟨j, rfl⟩ : x ∈ Set.range emb := by rw [hemb_range]; exact ⟨Set.mem_univ _, hxF⟩
          exact h hx, fun h _ hx ↦ h hx⟩ }
  (flatContractOrderIsoIci (_root_.Matroid.unif (n - 1) n) (cycleFlatRep n k hk)).trans isoIci

lemma mem_cycleContractFlatIso {n k : ℕ} (hk : k < n - 1)
    (G : ((_root_.Matroid.unif (n - 1) n) ／ (cycleFlatRep n k hk : Set (Fin n))).Flat)
    (j : Fin (n - k)) :
    j ∈ (cycleContractFlatIso hk G : Set (Fin (n - k))) ↔
      cycleFlatRepEquiv n k (by omega) (Fin.natAdd k j) ∈ (G : Set (Fin n)) := by
  have hej : cycleFlatRepEquiv n k (by omega) (Fin.natAdd k j) ∉
      (cycleFlatRep n k hk : Set (Fin n)) := by
    rw [mem_cycleFlatRep, val_cycleFlatRepEquiv, Fin.val_natAdd]; omega
  change cycleFlatRepEquiv n k (by omega) (Fin.natAdd k j) ∈
      ((G : Set (Fin n)) ∪ (cycleFlatRep n k hk : Set (Fin n))) ↔ _
  simp [hej]

lemma cycleContractFlatIso_equiv {n k : ℕ} (hk : k < n - 1)
    (u : MulAction.stabilizer (Equiv.Perm (Fin n)) (cycleFlatRep n k hk))
    (G : ((_root_.Matroid.unif (n - 1) n) ／ (cycleFlatRep n k hk : Set (Fin n))).Flat) :
    cycleContractFlatIso hk (u • G) =
      ((cycleFlatRepStabEquiv hk).symm u).2 • cycleContractFlatIso hk G := by
  let e := cycleFlatRepEquiv n k (by omega)
  let p := (cycleFlatRepStabEquiv hk).symm u
  have hu : (u : Equiv.Perm (Fin n)) = e.permCongrHom (Equiv.Perm.finSumPerm p.1 p.2) := by
    have h := congrArg (fun v : MulAction.stabilizer (Equiv.Perm (Fin n)) (cycleFlatRep n k hk) ↦
      (v : Equiv.Perm (Fin n))) ((cycleFlatRepStabEquiv hk).apply_symm_apply u)
    simpa [p, cycleFlatRepStabEquiv] using h.symm
  refine SetLike.coe_injective <| Set.ext fun j ↦ ?_
  rw [mem_cycleContractFlatIso, coe_smul_flat, Set.mem_smul_set_iff_inv_smul_mem,
    coe_smul_flat, Set.mem_smul_set_iff_inv_smul_mem]
  change (u : Equiv.Perm (Fin n))⁻¹ (e (Fin.natAdd k j)) ∈ (G : Set (Fin n)) ↔
    p.2⁻¹ j ∈ (cycleContractFlatIso hk G : Set (Fin (n - k)))
  rw [mem_cycleContractFlatIso, hu, ← map_inv, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
    Equiv.symm_apply_apply, Equiv.Perm.finSumPerm_inv, Equiv.Perm.finSumPerm_apply_natAdd]

/-- Orbit transversal of `(_root_.Matroid.unif (n - 1) n).Flat` under `Equiv.Perm (Fin n)`. -/
lemma cycleMatroid_flat_orbit_reps {n : ℕ} (hn : 2 ≤ n) :
    let s : Finset (_root_.Matroid.unif (n - 1) n).Flat :=
      let _ := Classical.decEq (_root_.Matroid.unif (n - 1) n).Flat
      insert ⊤ ((Finset.range (n - 1)).attach.image fun k ↦
        cycleFlatRep n k.1 (Finset.mem_range.mp k.2))
    ∀ q : MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (_root_.Matroid.unif (n - 1) n).Flat,
      ∃! F, F ∈ s ∧ Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin n)) _) F = q := by
  classical
  intro s q; obtain ⟨F, rfl⟩ := Quotient.mk_surjective q
  rcases (unif_isFlat_iff (Nat.sub_le n 1)).mp F.coe_isFlat with hlt | huniv
  · let k := (F : Set (Fin n)).ncard
    have hk : k < n - 1 := hlt
    have hk_in : cycleFlatRep n k hk ∈ s := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨⟨k, Finset.mem_range.mpr hk⟩, Finset.mem_attach _ _, rfl⟩)
    have hcard_eq : Fintype.card {x : Fin n // x ∈ (cycleFlatRep n k hk : Set (Fin n))} =
        Fintype.card {x : Fin n // x ∈ (F : Set (Fin n))} := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      change Nat.card (cycleFlatRep n k hk : Set (Fin n)) = Nat.card (F : Set (Fin n))
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ncard_cycleFlatRep hk]
    have hcard_compl : Fintype.card {x : Fin n // x ∉ (cycleFlatRep n k hk : Set (Fin n))} =
        Fintype.card {x : Fin n // x ∉ (F : Set (Fin n))} := by
      have h1 := Fintype.card_subtype_compl (· ∈ (cycleFlatRep n k hk : Set (Fin n)))
      have h2 := Fintype.card_subtype_compl (· ∈ (F : Set (Fin n)))
      omega
    let e₁ := Fintype.equivOfCardEq hcard_eq; let e₂ := Fintype.equivOfCardEq hcard_compl
    let σ : Equiv.Perm (Fin n) :=
      (Equiv.sumCompl (· ∈ (cycleFlatRep n k hk : Set (Fin n)))).symm.trans
        ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ (F : Set (Fin n)))))
    have hσ : σ • cycleFlatRep n k hk = F := SetLike.coe_injective <| by
      rw [coe_smul_flat, ← Set.image_smul]; ext x; simp only [Set.mem_image, Equiv.Perm.smul_def]
      refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ?_, fun hx ↦ ?_⟩
      · have he1 : (Equiv.sumCompl (· ∈ (cycleFlatRep n k hk : Set (Fin n)))).symm y =
            Sum.inl ⟨y, hy⟩ := (Equiv.sumCompl _).symm_apply_eq.mpr rfl
        have hσy : σ y = (e₁ ⟨y, hy⟩).1 := by
          dsimp only [σ, Equiv.trans_apply, Equiv.sumCongr_apply]
          rw [he1]; rfl
        rw [hσy]; exact (e₁ ⟨y, hy⟩).2
      · refine ⟨(e₁.symm ⟨x, hx⟩).1, (e₁.symm ⟨x, hx⟩).2, ?_⟩
        have he1 : (Equiv.sumCompl (· ∈ (cycleFlatRep n k hk : Set (Fin n)))).symm
            (e₁.symm ⟨x, hx⟩).1 = Sum.inl (e₁.symm ⟨x, hx⟩) :=
          (Equiv.sumCompl _).symm_apply_eq.mpr rfl
        dsimp only [σ, Equiv.trans_apply, Equiv.sumCongr_apply]
        rw [he1]; simp
    refine ⟨cycleFlatRep n k hk, ⟨hk_in, Quotient.sound ⟨σ⁻¹, inv_smul_eq_iff.mpr hσ.symm⟩⟩,
      fun F' ⟨hF's, hF'q⟩ ↦ ?_⟩
    obtain ⟨w, hw⟩ := Quotient.exact hF'q
    have hnc : (F' : Set (Fin n)).ncard = k := by
      dsimp only at hw
      rw [← hw, coe_smul_flat, ← Set.image_smul,
        Set.ncard_image_of_injective _ (MulAction.injective w)]
    rcases Finset.mem_insert.mp hF's with rfl | hmem
    · simp only [_root_.Matroid.Flat.coe_top, _root_.Matroid.unif_ground, Set.ncard_univ,
        Nat.card_fin] at hnc
      omega
    · obtain ⟨⟨k', hk'⟩, _, rfl⟩ := Finset.mem_image.mp hmem
      rw [ncard_cycleFlatRep] at hnc; subst hnc; rfl
  · have hFtop : F = ⊤ := SetLike.coe_injective huniv; subst hFtop
    refine ⟨⊤, ⟨Finset.mem_insert_self _ _, rfl⟩, fun F' ⟨_, hF'q⟩ ↦ ?_⟩
    obtain ⟨w, hw⟩ := Quotient.exact hF'q; dsimp only at hw; rw [Flat.smul_top] at hw; exact hw.symm

end Matroid

/-! ### 3. Frobenius Characteristic of Representation Rings and Cycle Matroid Theorems -/

/-- Canonical additive homomorphism from `repRing k G` to `ClassFunction k G`. -/
@[expose] noncomputable def repRingClassFun (k G : Type*) [Field k] [Group G] :
    repRing k G →+ ClassFunction k G where
  toFun x := ⟨repRingCharacter k G x, repRingCharacter_mem_classFunction x⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x y)

@[simp] lemma coe_repRingClassFun (k G : Type*) [Field k] [Group G] (x : repRing k G) :
    (repRingClassFun k G x : G → k) = repRingCharacter k G x := rfl

/-- The stable Frobenius characteristic on `repRing ℂ (Equiv.Perm (Fin n))`. -/
@[expose] noncomputable def repRingFrobChar (n : ℕ) :
    repRing ℂ (Equiv.Perm (Fin n)) →+ SymmetricFunction ℂ :=
  (stableFrobeniusCharacteristic n).toAddMonoidHom.comp (repRingClassFun ℂ (Equiv.Perm (Fin n)))

theorem repRingFrobChar_def (n : ℕ) (x : repRing ℂ (Equiv.Perm (Fin n))) :
    repRingFrobChar n x = stableFrobeniusCharacteristic n (repRingClassFun ℂ _ x) := rfl

/-- Injectivity of `repRingFrobChar n` for every `n : ℕ`. -/
theorem repRingFrobChar_injective (n : ℕ) : Function.Injective (repRingFrobChar n) := by
  intro x y hxy; apply TauCeti.repRingCharacter_injective
  have h0 := congrArg (fun z : SymmetricFunction ℂ ↦ z n) hxy
  simp only [repRingFrobChar_def, stableFrobeniusCharacteristic_apply, DirectSum.of_eq_same] at h0
  exact congrArg Subtype.val ((stableFrobeniusCharacteristicHomogeneous n).injective h0)

/-- `repRingFrobChar n 1` equals the complete homogeneous symmetric function $h_n$. -/
@[simp] theorem repRingFrobChar_one (n : ℕ) :
    repRingFrobChar n 1 = DirectSum.of _ n (stableHsymm ℂ n) := by
  have hcl : repRingClassFun ℂ (Equiv.Perm (Fin n)) 1 =
      ClassFunction.ofCharacter (spechtModuleℂ (Nat.Partition.indiscrete n)).ρ := by
    ext σ; rw [coe_repRingClassFun, map_one, Pi.one_apply, ClassFunction.ofCharacter_apply,
      FDRep.character_ρ, character_spechtModuleℂ_intCast, spechtChar_indiscrete, Int.cast_one]
  rw [repRingFrobChar_def, hcl, stableFrobeniusCharacteristic_spechtCharacter]
  exact congrArg (DirectSum.of _ n) (stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp))

lemma stableFrobeniusCharacteristic_comap_permCongr {m n : ℕ} (e : Fin m ≃ Fin n)
    (f : ClassFunction ℂ (Equiv.Perm (Fin n))) :
    stableFrobeniusCharacteristic m (ClassFunction.comap e.permCongrHom.toMonoidHom f) =
      stableFrobeniusCharacteristic n f := by
  have hmn : m = n := by simpa using Fintype.card_eq.mpr ⟨e⟩
  subst hmn; refine SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [specialization_stableFrobeniusCharacteristic, specialization_stableFrobeniusCharacteristic,
    frobeniusCharacteristicPoly_apply, frobeniusCharacteristicPoly_apply]
  congr 1; refine Fintype.sum_equiv e.permCongr _ _ fun π ↦ ?_
  have hp : (e.permCongr π).partition = π.partition :=
    Nat.Partition.ext (Equiv.Perm.parts_partition_permCongr e π)
  rw [hp, ClassFunction.comap_apply]; rfl

namespace Matroid
open scoped PaperLib.Matroid PaperLib.Matroid.Flat

lemma repRingFrobChar_ind_cycleFlatRep {n k : ℕ} (hk : k < n - 1)
    (x : repRing ℂ (Equiv.Perm (Fin (n - k)))) :
    repRingFrobChar n
        (repRingInd ℂ (MulAction.stabilizer (Equiv.Perm (Fin n)) (cycleFlatRep n k hk))
          (repRingRes ℂ ((MonoidHom.snd (Equiv.Perm (Fin k)) _).comp
            (cycleFlatRepStabEquiv hk).symm.toMonoidHom) x)) =
      DirectSum.of _ k (stableHsymm ℂ k) * repRingFrobChar (n - k) x := by
  classical
  let e := cycleFlatRepEquiv n k (by omega)
  let S := MulAction.stabilizer (Equiv.Perm (Fin n)) (cycleFlatRep n k hk)
  let B := Equiv.Perm.finBlockSubgroup k (n - k)
  let y := repRingRes ℂ ((MonoidHom.snd (Equiv.Perm (Fin k)) _).comp
    (cycleFlatRepStabEquiv hk).symm.toMonoidHom) x
  have hcard : Nat.card S = Nat.card B := Nat.card_congr
    { toFun := fun v ↦ ⟨e.permCongrHom.symm v.1,
        (permCongr_mem_stabilizer_cycleFlatRep_iff hk _).mp
          (by rw [MulEquiv.apply_symm_apply]; exact v.2)⟩
      invFun := fun b ↦ ⟨e.permCongrHom b.1,
        (permCongr_mem_stabilizer_cycleFlatRep_iff hk b.1).mpr b.2⟩
      left_inv := fun _ ↦ Subtype.ext (MulEquiv.apply_symm_apply _ _)
      right_inv := fun _ ↦ Subtype.ext (MulEquiv.symm_apply_apply _ _) }
  have hS_unit : IsUnit (Nat.card S : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by
    rw [hcard, Equiv.Perm.natCard_finBlockSubgroup]
    exact mul_ne_zero k.factorial_ne_zero (n - k).factorial_ne_zero))
  have hB_unit : IsUnit (Nat.card B : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by
    rw [Equiv.Perm.natCard_finBlockSubgroup]
    exact mul_ne_zero k.factorial_ne_zero (n - k).factorial_ne_zero))
  have hcl : ClassFunction.comap e.permCongrHom.toMonoidHom
      (repRingClassFun ℂ (Equiv.Perm (Fin n)) (repRingInd ℂ S y)) =
      ClassFunction.outerIndProd (repRingClassFun ℂ (Equiv.Perm (Fin k)) 1)
        (repRingClassFun ℂ (Equiv.Perm (Fin (n - k))) x) := by
    ext π
    rw [ClassFunction.comap_apply, coe_repRingClassFun, repRingCharacter_repRingInd,
      ClassFunction.outerIndProd_apply,
      Subgroup.indClassFun_eq_natCard_inv_mul_sum S hS_unit (repRingCharacter_mem_classFunction y),
      Subgroup.indClassFun_eq_natCard_inv_mul_sum B hB_unit
        (ClassFunction.mem_iff.mpr fun _ _ ↦ by simp), hcard]
    congr 1; refine (Fintype.sum_equiv e.permCongrHom.toEquiv _ _ fun g ↦ ?_).symm
    change (if h : g⁻¹ * π * g ∈ B then _ else 0) =
      if h : (e.permCongrHom g)⁻¹ * (e.permCongrHom π) * (e.permCongrHom g) ∈ S then _ else 0
    have hmem : (e.permCongrHom g)⁻¹ * (e.permCongrHom π) * (e.permCongrHom g) ∈ S ↔
        g⁻¹ * π * g ∈ B := by
      have heq : (e.permCongrHom g)⁻¹ * (e.permCongrHom π) * (e.permCongrHom g) =
          e.permCongrHom (g⁻¹ * π * g) := by rw [← map_inv, ← map_mul, ← map_mul]
      rw [heq]; exact permCongr_mem_stabilizer_cycleFlatRep_iff hk _
    by_cases hb : g⁻¹ * π * g ∈ B
    · have hs := hmem.mpr hb
      rw [dite_eq_left hb, dite_eq_left hs, ClassFunction.comap_apply,
        ClassFunction.externalProd_apply, coe_repRingClassFun, map_one, Pi.one_apply, one_mul,
        coe_repRingClassFun, show y = repRingRes ℂ ((MonoidHom.snd _ _).comp
          (cycleFlatRepStabEquiv hk).symm.toMonoidHom) x from rfl,
        repRingCharacter_repRingRes_apply]
      congr 1
    · rw [dite_eq_right hb, dite_eq_right (mt hmem.mp hb)]
  calc repRingFrobChar n (repRingInd ℂ S y)
      = stableFrobeniusCharacteristic (k + (n - k))
          (ClassFunction.comap e.permCongrHom.toMonoidHom
            (repRingClassFun ℂ (Equiv.Perm (Fin n)) (repRingInd ℂ S y))) :=
        (stableFrobeniusCharacteristic_comap_permCongr e _).symm
    _ = stableFrobeniusCharacteristic (k + (n - k))
          (ClassFunction.outerIndProd (repRingClassFun ℂ (Equiv.Perm (Fin k)) 1)
            (repRingClassFun ℂ (Equiv.Perm (Fin (n - k))) x)) := by rw [hcl]
    _ = DirectSum.of _ k (stableHsymm ℂ k) * repRingFrobChar (n - k) x := by
        rw [stableFrobeniusCharacteristic_outerIndProd, ← repRingFrobChar_def, repRingFrobChar_one]
        rfl

/-- Recursive Frobenius-characteristic decomposition of `equivariantZPoly` on
`_root_.Matroid.unif (n - 1) n`. -/
theorem equivariantZPoly_unif_frobChar {n : ℕ} (hn : 2 ≤ n) :
    polyMapAddHom (repRingFrobChar n)
        (equivariantZPoly (Equiv.Perm (Fin n)) (_root_.Matroid.unif (n - 1) n)) =
      Polynomial.monomial (n - 1) (DirectSum.of _ n (stableHsymm ℂ n)) +
        ∑ k ∈ (Finset.range (n - 1)).attach,
          Polynomial.monomial k.1 (DirectSum.of _ k.1 (stableHsymm ℂ k.1)) *
            polyMapAddHom (repRingFrobChar (n - k.1))
              (@equivariantKLPoly (Equiv.Perm (Fin (n - k.1))) _ _ _
                (_root_.Matroid.unif (n - k.1 - 1) (n - k.1)) _ _ (loopless_unif_pred (by
                  have := Finset.mem_range.mp k.2; omega)) _) := by
  classical
  let s : Finset (_root_.Matroid.unif (n - 1) n).Flat :=
    insert ⊤ ((Finset.range (n - 1)).attach.image fun k ↦
      cycleFlatRep n k.1 (Finset.mem_range.mp k.2))
  let f : (F : (_root_.Matroid.unif (n - 1) n).Flat) →
      Polynomial (repRing ℂ (MulAction.stabilizer (Equiv.Perm (Fin n)) F)) := fun F ↦
    Polynomial.X ^ (_root_.Matroid.unif (n - 1) n).rk (F : Set (Fin n)) *
      equivariantKLPoly (MulAction.stabilizer (Equiv.Perm (Fin n)) F)
        ((_root_.Matroid.unif (n - 1) n) ／ (F : Set (Fin n)))
  have hf : IsPolyConjEquivariant f := fun w F ↦ by
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, rk_smul_flat]; congr 1
    exact equivariantKLPoly_map_of_flatOrderIso (conjStabilizerEquiv w F).toMonoidHom
      (conjContractFlatIso (_root_.Matroid.unif (n - 1) n) w F)
      (conjContractFlatIso_equiv (_root_.Matroid.unif (n - 1) n) w F)
  have hZ : equivariantZPoly (Equiv.Perm (Fin n)) (_root_.Matroid.unif (n - 1) n) =
      ∑ F ∈ s, polyMapAddHom (repRingInd ℂ _) (f F) := by
    rw [equivariantZPoly_def]
    exact polyOrbitIndSum_eq_sum_reps hf s (cycleMatroid_flat_orbit_reps hn)
  have htop_notMem : (⊤ : (_root_.Matroid.unif (n - 1) n).Flat) ∉
      (Finset.range (n - 1)).attach.image (fun k ↦
        cycleFlatRep n k.1 (Finset.mem_range.mp k.2)) := by
    intro hmem; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
    have hnc := congrArg (fun F : (_root_.Matroid.unif (n - 1) n).Flat ↦ (F : Set (Fin n)).ncard) hk
    rw [ncard_cycleFlatRep, _root_.Matroid.Flat.coe_top, _root_.Matroid.unif_ground, Set.ncard_univ,
      Nat.card_fin] at hnc
    have hk_lt := Finset.mem_range.mp k.2; omega
  rw [hZ, Finset.sum_insert htop_notMem, map_add, map_sum]
  have htop_term : polyMapAddHom (repRingFrobChar n) (polyMapAddHom (repRingInd ℂ _) (f ⊤)) =
      Polynomial.monomial (n - 1) (DirectSum.of _ n (stableHsymm ℂ n)) := by
    dsimp only [f]
    have hrk : (_root_.Matroid.unif (n - 1) n).rk
        ((⊤ : (_root_.Matroid.unif (n - 1) n).Flat) : Set (Fin n)) = n - 1 := by
      rw [_root_.Matroid.Flat.coe_top, _root_.Matroid.unif_ground, _root_.Matroid.unif_rk_eq,
        Set.ncard_univ, Nat.card_fin]
      exact min_eq_right (Nat.sub_le n 1)
    have hr0 : ((_root_.Matroid.unif (n - 1) n) ／
        ((⊤ : (_root_.Matroid.unif (n - 1) n).Flat) : Set (Fin n))).rank = 0 := by
      rw [contract_flat_rank, hrk, show (_root_.Matroid.unif (n - 1) n).rank = n - 1
        by simp [Nat.sub_le n 1], Nat.sub_self]
    rw [hrk, equivariantKLPoly_of_rank_eq_zero _ _ hr0, mul_one]
    have hstab : MulAction.stabilizer (Equiv.Perm (Fin n))
        (⊤ : (_root_.Matroid.unif (n - 1) n).Flat) = ⊤ := by ext; simp
    let eTop : MulAction.stabilizer (Equiv.Perm (Fin n))
        (⊤ : (_root_.Matroid.unif (n - 1) n).Flat) ≃* Equiv.Perm (Fin n) :=
      (MulEquiv.subgroupCongr hstab).trans Subgroup.topEquiv
    apply AddMonoidAlgebra.ext; ext1 d
    rw [coeff_polyMapAddHom, coeff_polyMapAddHom, Polynomial.coeff_X_pow,
      Polynomial.coeff_monomial_apply]
    simp only [eq_comm (a := n - 1) (b := d)]
    split_ifs with hd
    · rw [← map_one (repRingRes ℂ eTop.toMonoidHom),
        repRingInd_eq_of_eq_top hstab eTop (fun _ ↦ rfl) 1, repRingFrobChar_one]
    · simp
  rw [htop_term]; congr 1
  rw [Finset.sum_image (fun k₁ _ k₂ _ heq ↦ Subtype.ext <| by
    have := congrArg (fun F : (_root_.Matroid.unif (n - 1) n).Flat ↦ (F : Set (Fin n)).ncard) heq
    rwa [ncard_cycleFlatRep, ncard_cycleFlatRep] at this)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : k.1 < n - 1 := Finset.mem_range.mp k.2
  let _ : (_root_.Matroid.unif (n - k.1 - 1) (n - k.1)).Loopless := loopless_unif_pred (by omega)
  have hKL : equivariantKLPoly (MulAction.stabilizer (Equiv.Perm (Fin n)) (cycleFlatRep n k.1 hk))
      ((_root_.Matroid.unif (n - 1) n) ／ (cycleFlatRep n k.1 hk : Set (Fin n))) =
      Polynomial.map (repRingRes ℂ ((MonoidHom.snd (Equiv.Perm (Fin k.1)) _).comp
        (cycleFlatRepStabEquiv hk).symm.toMonoidHom))
        (equivariantKLPoly (Equiv.Perm (Fin (n - k.1)))
          (_root_.Matroid.unif (n - k.1 - 1) (n - k.1))) :=
    (equivariantKLPoly_map_of_flatOrderIso _ (cycleContractFlatIso hk)
      (cycleContractFlatIso_equiv hk)).symm
  dsimp only [f]; rw [rk_cycleFlatRep hk, hKL]
  apply AddMonoidAlgebra.ext; ext1 d
  rw [coeff_polyMapAddHom, coeff_polyMapAddHom, Polynomial.coeff_X_pow_mul',
    ← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul', Polynomial.coeff_map, coeff_polyMapAddHom]
  split_ifs with hd
  · exact repRingFrobChar_ind_cycleFlatRep hk _
  · simp

/-- **Proudfoot–Wakefield–Young identification** for `_root_.Matroid.unif (n - 1) n`. -/
theorem equivariantKLPoly_and_ZPoly_unif_frobChar :
    ∀ n : ℕ, (hn : 2 ≤ n) → ∀ [_L : (_root_.Matroid.unif (n - 1) n).Loopless],
      polyMapAddHom (repRingFrobChar n)
          (equivariantKLPoly (Equiv.Perm (Fin n)) (_root_.Matroid.unif (n - 1) n)) =
        SymmetricFunction.cycleKLSym ℂ n ∧
      polyMapAddHom (repRingFrobChar n)
          (equivariantZPoly (Equiv.Perm (Fin n)) (_root_.Matroid.unif (n - 1) n)) =
        SymmetricFunction.cycleZSym ℂ n := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn _L
    have hZ_rec := equivariantZPoly_unif_frobChar hn
    have h0_mem : (⟨0, Finset.mem_range.mpr (by omega)⟩ : {x // x ∈ Finset.range (n - 1)}) ∈
        (Finset.range (n - 1)).attach := Finset.mem_attach _ _
    rw [← Finset.add_sum_erase _ _ h0_mem] at hZ_rec
    simp only [Nat.sub_zero, Polynomial.monomial_zero_left] at hZ_rec
    have h1_eq : (DirectSum.of (fun m ↦ stableSymmetricSubmodule ℂ m) 0 (stableHsymm ℂ 0) :
        SymmetricFunction ℂ) = 1 := by
      rw [stableHsymm_zero, SymmetricFunction.of_stableSymmetricOne]
    rw [h1_eq, Polynomial.C_1, one_mul] at hZ_rec
    have htail : (∑ k ∈ (Finset.range (n - 1)).attach.erase ⟨0, Finset.mem_range.mpr (by omega)⟩,
        Polynomial.monomial k.1 (DirectSum.of _ k.1 (stableHsymm ℂ k.1)) *
          polyMapAddHom (repRingFrobChar (n - k.1))
            (@equivariantKLPoly (Equiv.Perm (Fin (n - k.1))) _ _ _
              (_root_.Matroid.unif (n - k.1 - 1) (n - k.1)) _ _
              (loopless_unif_pred (by have := Finset.mem_range.mp k.2; omega)) _)) =
        ∑ k ∈ (Finset.range (n - 1)).erase 0,
          Polynomial.monomial k (DirectSum.of _ k (stableHsymm ℂ k)) *
            SymmetricFunction.cycleKLSym ℂ (n - k) := by
      refine Finset.sum_bij (fun k _ ↦ k.1)
        (fun k hk ↦ Finset.mem_erase.mpr
          ⟨fun h0 ↦ (Finset.mem_erase.mp hk).1 (Subtype.ext h0), k.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun k hk ↦ ⟨⟨k, (Finset.mem_erase.mp hk).2⟩, Finset.mem_erase.mpr
          ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (congrArg Subtype.val h), Finset.mem_attach _ _⟩,
          rfl⟩)
        fun k hk ↦ ?_
      have hk0 : k.1 ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hk).1 (Subtype.ext h0)
      have hkr := Finset.mem_range.mp k.2
      rw [(@ih (n - k.1) (by omega) (by omega) (loopless_unif_pred (by omega))).1]
    rw [htail] at hZ_rec
    have hcsym := SymmetricFunction.cycleZSym_def (R := ℂ) n
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega) : 0 ∈ Finset.range (n - 1)),
      Nat.sub_zero, Polynomial.monomial_zero_left, h1_eq, Polynomial.C_1, one_mul] at hcsym
    have hdiff : polyMapAddHom (repRingFrobChar n)
          (equivariantZPoly (Equiv.Perm (Fin n)) (_root_.Matroid.unif (n - 1) n)) -
        SymmetricFunction.cycleZSym ℂ n =
        polyMapAddHom (repRingFrobChar n)
          (equivariantKLPoly (Equiv.Perm (Fin n)) (_root_.Matroid.unif (n - 1) n)) -
          SymmetricFunction.cycleKLSym ℂ n := by rw [hZ_rec, hcsym]; ring
    have hr : (_root_.Matroid.unif (n - 1) n).rank = n - 1 := by simp [Nat.sub_le n 1]
    have hpalZ : IsPalindromicOfDeg (n - 1)
        (polyMapAddHom (repRingFrobChar n)
          (equivariantZPoly (Equiv.Perm (Fin n)) (_root_.Matroid.unif (n - 1) n))) := by
      have h1 := (isPalindromicOfDeg_equivariantZPoly (Equiv.Perm (Fin n))
        (_root_.Matroid.unif (n - 1) n)).polyMapAddHom (repRingFrobChar n)
      rwa [hr] at h1
    have hpalC : IsPalindromicOfDeg (n - 1) (SymmetricFunction.cycleZSym ℂ n) :=
      ⟨fun _ hd ↦ SymmetricFunction.coeff_cycleZSym_eq_zero_of_lt hd,
       fun d hd ↦ SymmetricFunction.isPalindromic_cycleZSym n d hd⟩
    have hKL_zero : polyMapAddHom (repRingFrobChar n)
          (equivariantKLPoly (Equiv.Perm (Fin n)) (_root_.Matroid.unif (n - 1) n)) -
        SymmetricFunction.cycleKLSym ℂ n = 0 := by
      refine eq_zero_of_isPalindromicOfDeg_of_coeff_eq_zero_of_le
        (hdiff ▸ hpalZ.sub hpalC) fun d hd ↦ ?_
      rw [Polynomial.coeff_sub, coeff_polyMapAddHom,
        coeff_equivariantKLPoly_eq_zero_of_le _ _ (by omega) (by omega),
        map_zero, SymmetricFunction.coeff_cycleKLSym_eq_zero_of_le hn hd, sub_zero]
    exact ⟨sub_eq_zero.mp hKL_zero, sub_eq_zero.mp (hdiff.trans hKL_zero)⟩

/-- Equivariance and looplessness of `(Graph.cycleGraph n hn).cycleMatroid`. -/
instance cycleMatroid_cycleGraph_equivariant (n : ℕ) (hn : 2 ≤ n) :
    Equivariant (Equiv.Perm (Fin n)) (Graph.cycleGraph n hn).cycleMatroid := by
  rw [Graph.cycleGraph_cycleMatroid n hn]; infer_instance

instance instLooplessCycleGraphCycleMatroid (n : ℕ) (hn : 2 ≤ n) :
    (Graph.cycleGraph n hn).cycleMatroid.Loopless := by
  rw [Graph.cycleGraph_cycleMatroid n hn]; exact loopless_unif_pred hn

/-- **Equivariant Kazhdan–Lusztig polynomial of the cycle matroid $C_n$**. -/
theorem equivariantKLPoly_cycleGraph_frobChar (n : ℕ) (hn : 2 ≤ n) :
    polyMapAddHom (repRingFrobChar n)
        (equivariantKLPoly (Equiv.Perm (Fin n)) (Graph.cycleGraph n hn).cycleMatroid) =
      SymmetricFunction.cycleKLSym ℂ n := by
  let _ : (_root_.Matroid.unif (n - 1) n).Loopless := loopless_unif_pred hn
  let hflat :
      (Graph.cycleGraph n hn).cycleMatroid.Flat ≃o (_root_.Matroid.unif (n - 1) n).Flat :=
    { toFun := fun F ↦ ⟨F.1, (Graph.cycleGraph_cycleMatroid n hn) ▸ F.coe_isFlat⟩
      invFun := fun F ↦ ⟨F.1, (Graph.cycleGraph_cycleMatroid n hn).symm ▸ F.coe_isFlat⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  rw [equivariantKLPoly_eq_of_flatOrderIso (Equiv.Perm (Fin n)) hflat
    (fun _ _ ↦ SetLike.coe_injective (by rw [coe_smul_flat]; rfl))]
  exact (equivariantKLPoly_and_ZPoly_unif_frobChar n hn).1

/-- **Equivariant $Z$-polynomial of the cycle matroid $C_n$**. -/
theorem equivariantZPoly_cycleGraph_frobChar (n : ℕ) (hn : 2 ≤ n) :
    polyMapAddHom (repRingFrobChar n)
        (equivariantZPoly (Equiv.Perm (Fin n)) (Graph.cycleGraph n hn).cycleMatroid) =
      SymmetricFunction.cycleZSym ℂ n := by
  let _ : (_root_.Matroid.unif (n - 1) n).Loopless := loopless_unif_pred hn
  let hflat :
      (Graph.cycleGraph n hn).cycleMatroid.Flat ≃o (_root_.Matroid.unif (n - 1) n).Flat :=
    { toFun := fun F ↦ ⟨F.1, (Graph.cycleGraph_cycleMatroid n hn) ▸ F.coe_isFlat⟩
      invFun := fun F ↦ ⟨F.1, (Graph.cycleGraph_cycleMatroid n hn).symm ▸ F.coe_isFlat⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  rw [equivariantZPoly_eq_of_flatOrderIso (Equiv.Perm (Fin n)) hflat
    (fun _ _ ↦ SetLike.coe_injective (by rw [coe_smul_flat]; rfl))]
  exact (equivariantKLPoly_and_ZPoly_unif_frobChar n hn).2

/-- Palindromicity of `polyMapAddHom (repRingFrobChar n) (equivariantZPoly ...)`. -/
theorem isPalindromicOfDeg_equivariantZPoly_cycleGraph_frobChar (n : ℕ) (hn : 2 ≤ n) :
    IsPalindromicOfDeg (n - 1)
      (polyMapAddHom (repRingFrobChar n)
        (equivariantZPoly (Equiv.Perm (Fin n)) (Graph.cycleGraph n hn).cycleMatroid)) := by
  rw [equivariantZPoly_cycleGraph_frobChar n hn]
  exact ⟨fun _ hd ↦ SymmetricFunction.coeff_cycleZSym_eq_zero_of_lt hd,
    fun d hd ↦ SymmetricFunction.isPalindromic_cycleZSym n d hd⟩

/-- Non-vacuity witness at $n = 4$: $[t^1] P_{C_4}^{\mathfrak{S}_4}(t) \ne 0$. -/
theorem coeff_one_equivariantKLPoly_cycleGraph_four_ne_zero :
    (equivariantKLPoly (Equiv.Perm (Fin 4))
      (Graph.cycleGraph 4 (by omega)).cycleMatroid).coeff 1 ≠ 0 := by
  intro h
  have h1 := congrArg (repRingFrobChar 4) h
  rw [← coeff_polyMapAddHom (repRingFrobChar 4),
    equivariantKLPoly_cycleGraph_frobChar 4 (by omega), map_zero] at h1
  exact SymmetricFunction.coeff_one_cycleKLSym_four_ne_zero ℂ h1

end Matroid
end PaperLib

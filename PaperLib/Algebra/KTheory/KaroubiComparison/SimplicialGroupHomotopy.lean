/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.KaroubiVillamayor.SimplicialBarHurewicz

import Mathlib.Tactic.Abel

/-!
# Simplicial Group Homotopies, Twisted Bar Prisms, and Homology Invariance

Following J. P. May (*Simplicial Objects in Algebraic Topology*, Van Nostrand, 1967, §§5, 21) and
M. Karoubi and O. Villamayor (*Math. Z.* **121** (1971), 248–258), this module develops under
standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, `0` megatheorems) the homotopy
invariance of Moore homotopy groups and integral classifying-bar homology for simplicial groups:

## Main definitions

* `PaperLib.Algebra.KTheory.KaroubiComparison.SimplicialGroupHomotopy.SimplicialHomotopy`:
  May simplicial group homotopy between morphisms `f, g : SimplicialGroupHom G H`.
* `PaperLib.Algebra.KTheory.KaroubiComparison.SimplicialGroupHomotopy.reflSimplicialHomotopy`:
  reflexive degeneracy homotopy `id ≃ id` on any simplicial group `G`.
* `PaperLib.Algebra.KTheory.KaroubiComparison.SimplicialGroupHomotopy.barPrismSimplex`,
  `PaperLib.Algebra.KTheory.KaroubiComparison.SimplicialGroupHomotopy.barPrismChain`:
  twisted classifying-bar prism operators on `BarSimplex` and integral bar chains.

## Main results

* `homotopyMap_eq_of_homotopy`: simplicial group homotopies induce identical homomorphisms on
  `mooreHomotopy` in all degrees under `HasFaceLaw H`.
* `barDiff_zero_comp_barPrismChain`, `barDiff_succ_comp_barPrismChain`: explicit chain homotopy
  identities on `(W̄ G)_•` and `(W̄ H)_•`.
* `mapBarHomology_eq_of_homotopy`: simplicial group homotopies induce identical homomorphisms on
  `SimplicialBarHomology` across all degrees `q : ℕ`.
* `mapBarHomology_id`, `mapBarHomology_comp`: covariant functoriality of `mapBarHomology`.

## References

* J. P. May, *Simplicial Objects in Algebraic Topology*, Van Nostrand Mathematical Studies **11**,
  1967.
* M. Karoubi and O. Villamayor, *K-théorie algébrique et K-théorie topologique. I*, Math. Z.
  **121** (1971), 248–258.
-/

public noncomputable section

open PaperLib.Algebra.KTheory.KaroubiVillamayor.MooreHomotopy
open PaperLib.Algebra.KTheory.KaroubiVillamayor.SimplicialBarHurewicz
open scoped BigOperators
open scoped PaperLib.Algebra.KTheory.KaroubiVillamayor.SimplicialBarHurewicz

namespace PaperLib.Algebra.KTheory.KaroubiComparison.SimplicialGroupHomotopy

universe u v w

/-! ### 1. Simplicial Group Homotopies and Moore Homotopy Invariance -/

/-- Simplicial group homotopy between two morphisms `f, g : SimplicialGroupHom G H`
(May 1967, Definition 5.1), consisting of prism group homomorphisms `h_{k, r} : G_k →* H_{k+1}`
(`r : Fin (k + 1)`) intertwining `f` at `d_0 ∘ h_{k, 0}`, `g` at `d_{k+1} ∘ h_{k, k}`, and
satisfying the simplicial prism identities (`\label{def:kc-sgh-homotopy}`). -/
structure SimplicialHomotopy {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (f g : SimplicialGroupHom G H) where
  /-- Degree-`k`, slot-`r` prism group homomorphism `G_k →* H_{k+1}`. -/
  homotopy : ∀ k : ℕ, Fin (k + 1) → (G.obj k →* H.obj (k + 1))
  /-- Bottom prism boundary `d_0(h_{k, 0}(x)) = f_k(x)`. -/
  face_zero :
    ∀ (k : ℕ) (x : G.obj k),
      H.face k 0 (homotopy k 0 x) = f.app k x
  /-- Top prism boundary `d_{k+1}(h_{k, k}(x)) = g_k(x)`. -/
  face_last :
    ∀ (k : ℕ) (x : G.obj k),
      H.face k (Fin.last (k + 1)) (homotopy k (Fin.last k) x) = g.app k x
  /-- Interior prism matching `d_{r+1}(h_{k, r}(x)) = d_{r+1}(h_{k, r+1}(x))`. -/
  face_adj :
    ∀ (k : ℕ) (r : Fin k) (x : G.obj k),
      H.face k r.castSucc.succ (homotopy k r.castSucc x) =
        H.face k r.castSucc.succ (homotopy k r.succ x)
  /-- Below-diagonal prism identity `d_i(h_{k+1, r+1}(x)) = h_{k, r}(d_i(x))` for `i ≤ r`. -/
  face_lt :
    ∀ (k : ℕ) (i : Fin (k + 2)) (r : Fin (k + 1)) (x : G.obj (k + 1)),
      i.val ≤ r.val →
      H.face (k + 1) i.castSucc (homotopy (k + 1) r.succ x) =
        homotopy k r (G.face k i x)
  /-- Above-diagonal prism identity `d_{i+1}(h_{k+1, r}(x)) = h_{k, r}(d_i(x))` for `r < i`. -/
  face_gt :
    ∀ (k : ℕ) (i : Fin (k + 2)) (r : Fin (k + 1)) (x : G.obj (k + 1)),
      r.val < i.val →
      H.face (k + 1) i.succ (homotopy (k + 1) r.castSucc x) =
        homotopy k r (G.face k i x)

/-- Reflexive simplicial group homotopy `id ≃ id` given by the degeneracies of `G`
(`\label{def:kc-sgh-homotopy}`). -/
@[expose] def reflSimplicialHomotopy (G : SimplicialGroup.{u}) :
    SimplicialHomotopy (idSimplicialHom G) (idSimplicialHom G) where
  homotopy k r := G.degen k r
  face_zero k x := by
    have h0 : (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc := Fin.ext rfl
    rw [h0]
    exact G.face_castSucc k 0 x
  face_last k x := by
    have hl : Fin.last (k + 1) = (Fin.last k).succ := Fin.ext rfl
    rw [hl]
    exact G.face_succ k (Fin.last k) x
  face_adj k r x := by
    have heq : r.castSucc.succ = r.succ.castSucc := Fin.ext rfl
    rw [G.face_succ k r.castSucc x, heq, G.face_castSucc k r.succ x]
  face_lt k i r x hir := G.face_lt_degen k i r x hir
  face_gt k i r x hri := G.face_gt_degen k i r x hri

private theorem prism_face_eq_one_of_lt {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g) (n : ℕ)
    (x : mooreCycles G n) (r : Fin (n + 2)) (j : Fin (n + 3)) (hjr : j.val < r.val) :
    H.face (n + 1) j (h.homotopy (n + 1) r x.1) = 1 := by
  let r₀ : Fin (n + 1) := ⟨r.val - 1, by omega⟩
  let i₀ : Fin (n + 2) := ⟨j.val, by omega⟩
  have hr : r = r₀.succ := Fin.ext (show r.val = (r.val - 1) + 1 by omega)
  have hj : j = i₀.castSucc := Fin.ext rfl
  have hir : i₀.val ≤ r₀.val := show j.val ≤ r.val - 1 by omega
  rw [hr, hj, h.face_lt n i₀ r₀ x.1 hir, (mem_mooreCycles G n).mp x.2 i₀, map_one]

private theorem prism_face_eq_one_of_gt {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g) (n : ℕ)
    (x : mooreCycles G n) (r : Fin (n + 2)) (j : Fin (n + 3)) (hjr : r.val + 1 < j.val) :
    H.face (n + 1) j (h.homotopy (n + 1) r x.1) = 1 := by
  let r₀ : Fin (n + 1) := ⟨r.val, by omega⟩
  let i₀ : Fin (n + 2) := ⟨j.val - 1, by omega⟩
  have hr : r = r₀.castSucc := Fin.ext rfl
  have hj : j = i₀.succ := Fin.ext (show j.val = (j.val - 1) + 1 by omega)
  have hri : r₀.val < i₀.val := show r.val < j.val - 1 by omega
  rw [hr, hj, h.face_gt n i₀ r₀ x.1 hri, (mem_mooreCycles G n).mp x.2 i₀, map_one]

private theorem prism_mid_face_mem_mooreCycles {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (hFaceH : HasFaceLaw H) {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g)
    (n : ℕ) (x : mooreCycles G n) (r : Fin (n + 1)) :
    H.face (n + 1) r.castSucc.succ (h.homotopy (n + 1) r.castSucc x.1) ∈ mooreCycles H n := by
  rw [mem_mooreCycles]
  intro i
  by_cases hir : i.val ≤ r.val
  · rw [h.face_adj (n + 1) r x.1, hFaceH n i r.castSucc (h.homotopy (n + 1) r.succ x.1) hir]
    have hlt : i.castSucc.val < r.succ.val := by
      rw [Fin.val_castSucc, Fin.val_succ]
      omega
    rw [prism_face_eq_one_of_lt h n x r.succ i.castSucc hlt, map_one]
  · have hri : r.succ.val ≤ i.val := by
      rw [Fin.val_succ]
      omega
    have hcomm := hFaceH n r.succ i (h.homotopy (n + 1) r.castSucc x.1) hri
    have heq : r.succ.castSucc = r.castSucc.succ := Fin.ext rfl
    rw [heq] at hcomm
    rw [← hcomm]
    have hgt : r.castSucc.val + 1 < i.succ.val := by
      rw [Fin.val_castSucc, Fin.val_succ]
      omega
    rw [prism_face_eq_one_of_gt h n x r.castSucc i.succ hgt, map_one]

private theorem prism_all_faces_mem_mooreCycles {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (hFaceH : HasFaceLaw H) {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g)
    (n : ℕ) (x : mooreCycles G n) (j : Fin (n + 3)) (r : Fin (n + 2)) :
    H.face (n + 1) j (h.homotopy (n + 1) r x.1) ∈ mooreCycles H n := by
  by_cases hjlt : j.val < r.val
  · rw [prism_face_eq_one_of_lt h n x r j hjlt]
    exact (mooreCycles H n).one_mem
  · by_cases hjgt : r.val + 1 < j.val
    · rw [prism_face_eq_one_of_gt h n x r j hjgt]
      exact (mooreCycles H n).one_mem
    · by_cases hjeq : j.val = r.val
      · by_cases hr0 : r = 0
        · have hj0 : j = 0 := Fin.ext (by rw [hjeq, hr0]; rfl)
          rw [hr0, hj0, h.face_zero (n + 1) x.1]
          exact map_mem_mooreCycles f n x.2
        · have hr_pos : 0 < r.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hr0)
          let r₀ : Fin (n + 1) := ⟨r.val - 1, by omega⟩
          have hr_eq : r = r₀.succ := Fin.ext (show r.val = (r.val - 1) + 1 by omega)
          have hj_eq : j = r₀.castSucc.succ := Fin.ext (by
            rw [Fin.val_succ, Fin.val_castSucc]
            change j.val = (r.val - 1) + 1
            omega)
          rw [hr_eq, hj_eq, ← h.face_adj (n + 1) r₀ x.1]
          exact prism_mid_face_mem_mooreCycles hFaceH h n x r₀
      · have hjeq1 : j.val = r.val + 1 := by omega
        by_cases hrl : r = Fin.last (n + 1)
        · have hjl : j = Fin.last (n + 2) := Fin.ext (by
            rw [hjeq1, hrl, Fin.val_last, Fin.val_last])
          rw [hrl, hjl, h.face_last (n + 1) x.1]
          exact map_mem_mooreCycles g n x.2
        · have hrlt : r.val < n + 1 := lt_of_le_of_ne (Fin.is_le r) (Fin.val_ne_of_ne hrl)
          let r₀ : Fin (n + 1) := ⟨r.val, hrlt⟩
          have hr_eq : r = r₀.castSucc := Fin.ext rfl
          have hj_eq : j = r₀.castSucc.succ := Fin.ext (by
            rw [Fin.val_succ, Fin.val_castSucc]
            exact hjeq1)
          rw [hr_eq, hj_eq]
          exact prism_mid_face_mem_mooreCycles hFaceH h n x r₀

private theorem single_face_mem_mooreBdry (H : SimplicialGroup.{v}) (n : ℕ) (c : mooreCycles H n) :
    ∀ (m : ℕ) (hm : m ≤ n + 2) (z : H.obj (n + 2)),
      H.face (n + 1) ⟨m, Nat.lt_succ_of_le hm⟩ z = c.1 →
      (∀ j : Fin (n + 3), j.val ≠ m → H.face (n + 1) j z = 1) →
      c ∈ mooreBdry H n
  | 0, _, z, hz0, hzrest => by
      have hw : z ∈ mooreHorns H n := by
        refine ⟨fun j ↦ hzrest j.succ (Nat.succ_ne_zero j.val), ?_⟩
        change H.face (n + 1) ⟨0, Nat.zero_lt_succ (n + 2)⟩ z ∈ mooreCycles H n
        rw [hz0]
        exact c.2
      exact Subgroup.mem_map.mpr ⟨⟨z, hw⟩, Subgroup.mem_top _, Subtype.ext hz0⟩
  | m + 1, hm, z, hzm, hzrest => by
      let k₀ : Fin (n + 2) := ⟨m, by omega⟩
      let z' : H.obj (n + 2) := H.degen (n + 1) k₀ c.1 * z⁻¹
      apply single_face_mem_mooreBdry H n c m (Nat.le_of_succ_le hm) z'
      · have hidx : (⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ : Fin (n + 3)) = k₀.castSucc :=
          Fin.ext rfl
        have hne_k : k₀.castSucc.val ≠ m + 1 := by
          rw [Fin.val_castSucc]
          change m ≠ m + 1
          omega
        rw [hidx, map_mul, map_inv, H.face_castSucc (n + 1) k₀ c.1, hzrest k₀.castSucc hne_k,
          inv_one, mul_one]
      · intro j hj
        rw [map_mul, map_inv]
        by_cases hj1 : j.val = m + 1
        · have hjk : j = k₀.succ := Fin.ext hj1
          have hjk' : k₀.succ = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := Fin.ext rfl
          rw [hjk, H.face_succ (n + 1) k₀ c.1, hjk', hzm, mul_inv_cancel]
        · rw [hzrest j hj1, inv_one, mul_one]
          by_cases hjlt : j.val < m
          · let k₁ : Fin (n + 1) := ⟨m - 1, by omega⟩
            let i₀ : Fin (n + 2) := ⟨j.val, by omega⟩
            have hk₀ : k₀ = k₁.succ := Fin.ext (show m = (m - 1) + 1 by omega)
            have hj₀ : j = i₀.castSucc := Fin.ext rfl
            rw [hk₀, hj₀, H.face_lt_degen n i₀ k₁ c.1 (show j.val ≤ m - 1 by omega),
              (mem_mooreCycles H n).mp c.2 i₀, map_one]
          · have hjgt : m + 1 < j.val := by omega
            let k₁ : Fin (n + 1) := ⟨m, by omega⟩
            let i₀ : Fin (n + 2) := ⟨j.val - 1, by omega⟩
            have hk₀ : k₀ = k₁.castSucc := Fin.ext rfl
            have hj₀ : j = i₀.succ := Fin.ext (show j.val = (j.val - 1) + 1 by omega)
            rw [hk₀, hj₀, H.face_gt_degen n i₀ k₁ c.1 (show m < j.val - 1 by omega),
              (mem_mooreCycles H n).mp c.2 i₀, map_one]

private theorem prism_step_mk_eq {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (hFaceH : HasFaceLaw H) {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g)
    (n : ℕ) (x : mooreCycles G n) (r : Fin (n + 2)) :
    let u : mooreCycles H n :=
      ⟨H.face (n + 1) r.castSucc (h.homotopy (n + 1) r x.1),
        prism_all_faces_mem_mooreCycles hFaceH h n x r.castSucc r⟩
    let v : mooreCycles H n :=
      ⟨H.face (n + 1) r.succ (h.homotopy (n + 1) r x.1),
        prism_all_faces_mem_mooreCycles hFaceH h n x r.succ r⟩
    (Additive.ofMul (QuotientGroup.mk u) : mooreHomotopy H n) =
      Additive.ofMul (QuotientGroup.mk v) := by
  intro u v
  rw [ofMul_mk_eq_iff]
  let z₁ : H.obj (n + 2) := (H.degen (n + 1) r u.1)⁻¹ * h.homotopy (n + 1) r x.1
  apply single_face_mem_mooreBdry H n (u⁻¹ * v) (r.val + 1) (by omega) z₁
  · have hidx : (⟨r.val + 1, _⟩ : Fin (n + 3)) = r.succ := Fin.ext rfl
    rw [hidx, map_mul, map_inv, H.face_succ (n + 1) r u.1]
    rfl
  · intro j hj
    rw [map_mul, map_inv]
    by_cases hjr : j.val = r.val
    · have hjc : j = r.castSucc := Fin.ext hjr
      rw [hjc, H.face_castSucc (n + 1) r u.1, inv_mul_cancel]
    · by_cases hjlt : j.val < r.val
      · let r₁ : Fin (n + 1) := ⟨r.val - 1, by omega⟩
        let i₀ : Fin (n + 2) := ⟨j.val, by omega⟩
        have hr_eq : r = r₁.succ := Fin.ext (show r.val = (r.val - 1) + 1 by omega)
        have hj_eq : j = i₀.castSucc := Fin.ext rfl
        have hdeg : H.face (n + 1) j (H.degen (n + 1) r u.1) = 1 := by
          rw [hr_eq, hj_eq, H.face_lt_degen n i₀ r₁ u.1 (show j.val ≤ r.val - 1 by omega),
            (mem_mooreCycles H n).mp u.2 i₀, map_one]
        rw [hdeg, prism_face_eq_one_of_lt h n x r j hjlt, inv_one, mul_one]
      · have hjgt : r.val + 1 < j.val := by omega
        let r₁ : Fin (n + 1) := ⟨r.val, by omega⟩
        let i₀ : Fin (n + 2) := ⟨j.val - 1, by omega⟩
        have hr_eq : r = r₁.castSucc := Fin.ext rfl
        have hj_eq : j = i₀.succ := Fin.ext (show j.val = (j.val - 1) + 1 by omega)
        have hdeg : H.face (n + 1) j (H.degen (n + 1) r u.1) = 1 := by
          rw [hr_eq, hj_eq, H.face_gt_degen n i₀ r₁ u.1 (show r.val < j.val - 1 by omega),
            (mem_mooreCycles H n).mp u.2 i₀, map_one]
        rw [hdeg, prism_face_eq_one_of_gt h n x r j hjgt, inv_one, mul_one]

/-- **Moore Homotopy Invariance Theorem**: any `SimplicialHomotopy f g` into a face-coherent
simplicial group `H` induces identical homomorphisms `homotopyMap f n = homotopyMap g n` in all
degrees `n : ℕ` (`\label{thm:kc-sgh-moore-inv}`). -/
theorem homotopyMap_eq_of_homotopy {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    (hFaceH : HasFaceLaw H) {f g : SimplicialGroupHom G H}
    (h : SimplicialHomotopy f g) (n : ℕ) :
    homotopyMap f n = homotopyMap g n := by
  ext a
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
  have ha : a = Additive.ofMul (QuotientGroup.mk x) := by
    rw [← ofMul_toMul a, ← hx]
  rw [ha, homotopyMap_ofMul_mk, homotopyMap_ofMul_mk]
  let cls : Fin (n + 2) → mooreHomotopy H n := fun r ↦
    Additive.ofMul (QuotientGroup.mk
      ⟨H.face (n + 1) r.castSucc (h.homotopy (n + 1) r x.1),
        prism_all_faces_mem_mooreCycles hFaceH h n x r.castSucc r⟩)
  have hchain : ∀ (k : ℕ) (hk : k < n + 2), cls 0 = cls ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      rfl
    | succ k ih =>
      intro hk
      let r₀ : Fin (n + 2) := ⟨k, Nat.lt_of_succ_lt hk⟩
      have hprev : cls 0 = cls r₀ := ih (Nat.lt_of_succ_lt hk)
      have hstep := prism_step_mk_eq hFaceH h n x r₀
      dsimp only at hstep
      have hadj : H.face (n + 1) r₀.succ (h.homotopy (n + 1) r₀ x.1) =
          H.face (n + 1) (⟨k + 1, hk⟩ : Fin (n + 2)).castSucc
            (h.homotopy (n + 1) ⟨k + 1, hk⟩ x.1) := by
        let r₁ : Fin (n + 1) := ⟨k, Nat.succ_lt_succ_iff.mp hk⟩
        have hr₀ : r₀ = r₁.castSucc := Fin.ext rfl
        have hr₁ : (⟨k + 1, hk⟩ : Fin (n + 2)) = r₁.succ := Fin.ext rfl
        have hface_eq : r₁.succ.castSucc = r₁.castSucc.succ := Fin.ext rfl
        rw [hr₀, hr₁, hface_eq]
        exact h.face_adj (n + 1) r₁ x.1
      have hbridge :
          (Additive.ofMul (QuotientGroup.mk
            ⟨H.face (n + 1) r₀.succ (h.homotopy (n + 1) r₀ x.1),
              prism_all_faces_mem_mooreCycles hFaceH h n x r₀.succ r₀⟩) : mooreHomotopy H n) =
          cls ⟨k + 1, hk⟩ :=
        congrArg
          (fun c : mooreCycles H n ↦ (Additive.ofMul (QuotientGroup.mk c) : mooreHomotopy H n))
          (Subtype.ext hadj)
      exact hprev.trans (hstep.trans hbridge)
  have h0_eq : Additive.ofMul (QuotientGroup.mk (cycleMap f n x)) = cls 0 := by
    refine congrArg (fun c : mooreCycles H n ↦
      (Additive.ofMul (QuotientGroup.mk c) : mooreHomotopy H n)) (Subtype.ext ?_)
    have h0c : (0 : Fin (n + 2)).castSucc = (0 : Fin (n + 3)) := Fin.ext rfl
    change f.app (n + 1) x.1 =
      H.face (n + 1) (0 : Fin (n + 2)).castSucc (h.homotopy (n + 1) 0 x.1)
    rw [h0c, h.face_zero (n + 1) x.1]
  have hlast_step := prism_step_mk_eq hFaceH h n x (Fin.last (n + 1))
  dsimp only at hlast_step
  have hlast_eq :
      (Additive.ofMul (QuotientGroup.mk
        ⟨H.face (n + 1) (Fin.last (n + 1)).succ (h.homotopy (n + 1) (Fin.last (n + 1)) x.1),
          prism_all_faces_mem_mooreCycles hFaceH h n x (Fin.last (n + 1)).succ
            (Fin.last (n + 1))⟩) : mooreHomotopy H n) =
      Additive.ofMul (QuotientGroup.mk (cycleMap g n x)) := by
    refine congrArg (fun c : mooreCycles H n ↦
      (Additive.ofMul (QuotientGroup.mk c) : mooreHomotopy H n)) (Subtype.ext ?_)
    have hls : (Fin.last (n + 1)).succ = Fin.last (n + 2) := Fin.ext rfl
    change H.face (n + 1) (Fin.last (n + 1)).succ
      (h.homotopy (n + 1) (Fin.last (n + 1)) x.1) = g.app (n + 1) x.1
    rw [hls, h.face_last (n + 1) x.1]
  exact h0_eq.trans ((hchain (n + 1) (Nat.lt_succ_self (n + 1))).trans
    (hlast_step.trans hlast_eq))

/-! ### 2. Twisted Classifying-Bar Prism Homotopy and `SimplicialBarHomology` Invariance -/

/-- Twisted classifying-bar prism operator `P_{q, r} : (W̄ G)_q → (W̄ H)_{q+1}` (`r : Fin (q + 1)`)
associated to `h : SimplicialHomotopy f g` (May 1967, Proposition 21.3)
(`\label{def:kc-sgh-bar-prism}`). -/
@[expose] def barPrismSimplex {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g) (q : ℕ)
    (r : Fin (q + 1)) (w : BarSimplex G q) : BarSimplex H (q + 1) :=
  Fin.cases (motive := fun j : Fin (q + 1) ↦ H.obj j.val)
    (if hr : r.val < q then f.app 0 (w ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hr⟩) else 1)
    (fun a : Fin q ↦
      if halt : a.val + 1 + r.val < q then
        f.app (a.val + 1) (w ⟨a.val + 1, by omega⟩)
      else if haeq : a.val + 1 + r.val = q then
        1
      else
        h.homotopy a.val ⟨a.val + r.val - q, by omega⟩ (w a))

private theorem barPrismSimplex_zero_of_lt {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g) {q : ℕ}
    {r : Fin (q + 1)} (w : BarSimplex G q) (hr : r.val < q) :
    barPrismSimplex h q r w 0 = f.app 0 (w ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hr⟩) :=
  dite_eq_left_of_eq_true (eq_true hr)

private theorem barPrismSimplex_zero_of_not_lt {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g) {q : ℕ}
    {r : Fin (q + 1)} (w : BarSimplex G q) (hn : ¬ (r.val < q)) :
    barPrismSimplex h q r w 0 = 1 :=
  dite_eq_right_of_eq_false (eq_false hn)

private theorem barPrismSimplex_succ_of_lt {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g) {q : ℕ}
    {r : Fin (q + 1)} (w : BarSimplex G q) {a : Fin q} (hlt : a.val + 1 + r.val < q) :
    barPrismSimplex h q r w a.succ = f.app (a.val + 1) (w ⟨a.val + 1, by omega⟩) := by
  unfold barPrismSimplex
  rw [Fin.cases_succ, dite_eq_left_of_eq_true (eq_true hlt)]

private theorem barPrismSimplex_succ_of_eq {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g) {q : ℕ}
    {r : Fin (q + 1)} (w : BarSimplex G q) {a : Fin q} (heq : a.val + 1 + r.val = q) :
    barPrismSimplex h q r w a.succ = 1 := by
  have hnot : ¬ (a.val + 1 + r.val < q) := by omega
  unfold barPrismSimplex
  rw [Fin.cases_succ, dite_eq_right_of_eq_false (eq_false hnot),
    dite_eq_left_of_eq_true (eq_true heq)]

private theorem barPrismSimplex_succ_of_gt {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g) {q : ℕ}
    {r : Fin (q + 1)} (w : BarSimplex G q) {a : Fin q} (hgt : q < a.val + 1 + r.val) :
    barPrismSimplex h q r w a.succ =
      h.homotopy a.val ⟨a.val + r.val - q, by omega⟩ (w a) := by
  have hnot : ¬ (a.val + 1 + r.val < q) := by omega
  have hne : ¬ (a.val + 1 + r.val = q) := by omega
  unfold barPrismSimplex
  rw [Fin.cases_succ, dite_eq_right_of_eq_false (eq_false hnot),
    dite_eq_right_of_eq_false (eq_false hne)]

private theorem barPrismSimplex_castSucc_of_lt {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g) {q : ℕ}
    {r : Fin (q + 1)} (w : BarSimplex G q) {i : Fin q} (hlt : i.val + r.val < q) :
    barPrismSimplex h q r w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f.app i.val (w i) := by
  cases q with
  | zero => exact Fin.elim0 i
  | succ m =>
    refine Fin.cases (motive := fun i : Fin (m + 1) ↦ ∀ hlt : i.val + r.val < m + 1,
      barPrismSimplex h (m + 1) r w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f.app i.val (w i))
      (fun h0 ↦ ?_) (fun b hb ↦ ?_) i hlt
    · have hr : r.val < m + 1 := by
        rw [Fin.val_zero, zero_add] at h0
        exact h0
      exact barPrismSimplex_zero_of_lt h w hr
    · have hb' : b.castSucc.val + 1 + r.val < m + 1 := by
        rw [Fin.val_castSucc]
        simpa [Fin.val_succ] using hb
      exact barPrismSimplex_succ_of_lt h w hb'

private theorem barPrismSimplex_castSucc_of_eq {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g) {q : ℕ}
    {r : Fin (q + 1)} (w : BarSimplex G q) {i : Fin q} (heq : i.val + r.val = q) :
    barPrismSimplex h q r w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = 1 := by
  cases q with
  | zero => exact Fin.elim0 i
  | succ m =>
    refine Fin.cases (motive := fun i : Fin (m + 1) ↦ ∀ heq : i.val + r.val = m + 1,
      barPrismSimplex h (m + 1) r w ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = 1)
      (fun h0 ↦ ?_) (fun b hb ↦ ?_) i heq
    · have hnot : ¬ (r.val < m + 1) := by
        rw [Fin.val_zero, zero_add] at h0
        omega
      exact barPrismSimplex_zero_of_not_lt h w hnot
    · have hb' : b.castSucc.val + 1 + r.val = m + 1 := by
        rw [Fin.val_castSucc]
        simpa [Fin.val_succ] using hb
      exact barPrismSimplex_succ_of_eq h w hb'

private theorem barFace_apply_eq (H : SimplicialGroup.{v}) {q : ℕ} (k : Fin (q + 2))
    (u : BarSimplex H (q + 1)) (i : Fin q) :
    barFace H q k u i =
      if q + 1 ≤ i.val + k.val then
        H.face i.val ⟨i.val + k.val - q, by omega⟩ (u ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
      else if i.val + k.val = q then
        H.face i.val 0 (u ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) *
          u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      else u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ :=
  rfl

private theorem barFace_of_gt' (H : SimplicialGroup.{v}) {q : ℕ} {k : Fin (q + 2)}
    (u : BarSimplex H (q + 1)) {i : Fin q} (hgt : q + 1 ≤ i.val + k.val) :
    barFace H q k u i = H.face i.val ⟨i.val + k.val - q, by omega⟩ (u i.succ) := by
  rw [barFace_apply_eq]
  simp only [hgt, ite_true]
  rfl

private theorem barFace_of_eq' (H : SimplicialGroup.{v}) {q : ℕ} {k : Fin (q + 2)}
    (u : BarSimplex H (q + 1)) {i : Fin q} (heq : i.val + k.val = q) :
    barFace H q k u i =
      H.face i.val 0 (u i.succ) * u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
  have hnot : ¬ (q + 1 ≤ i.val + k.val) := by omega
  rw [barFace_apply_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
    ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
  rfl

private theorem barFace_of_lt' (H : SimplicialGroup.{v}) {q : ℕ} {k : Fin (q + 2)}
    (u : BarSimplex H (q + 1)) {i : Fin q} (hlt : i.val + k.val < q) :
    barFace H q k u i = u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ := by
  have hnot : ¬ (q + 1 ≤ i.val + k.val) := by omega
  have hne : i.val + k.val ≠ q := by omega
  rw [barFace_apply_eq]
  simp only [hnot, hne, ite_false]

private theorem barFace_zero_barPrism_zero {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g) (q : ℕ)
    (w : BarSimplex G q) :
    barFace H q 0 (barPrismSimplex h q 0 w) = mapBarSimplex f q w := by
  funext i
  have hlt : i.val + (0 : Fin (q + 2)).val < q := by simp
  have hlt' : i.val + (0 : Fin (q + 1)).val < q := by simp
  rw [barFace_of_lt' H _ hlt, barPrismSimplex_castSucc_of_lt h w hlt']
  rfl

private theorem barFace_last_barPrism_last {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g) (q : ℕ)
    (w : BarSimplex G q) :
    barFace H q (Fin.last (q + 1)) (barPrismSimplex h q (Fin.last q) w) =
      mapBarSimplex g q w := by
  funext i
  have hgt : q + 1 ≤ i.val + (Fin.last (q + 1)).val := by
    rw [Fin.val_last]
    omega
  have hgt' : q < i.val + 1 + (Fin.last q).val := by
    rw [Fin.val_last]
    omega
  rw [barFace_of_gt' H _ hgt, barPrismSimplex_succ_of_gt h w hgt']
  have hidx1 : (⟨i.val + (Fin.last (q + 1)).val - q, by omega⟩ : Fin (i.val + 2)) =
      Fin.last (i.val + 1) :=
    Fin.ext (by dsimp only [Fin.val_last]; omega)
  have hidx2 : (⟨i.val + (Fin.last q).val - q, by omega⟩ : Fin (i.val + 1)) = Fin.last i.val :=
    Fin.ext (by dsimp only [Fin.val_last]; omega)
  rw [hidx1, hidx2]
  exact h.face_last i.val (w i)

private theorem barFace_adj_barPrism {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g) (q : ℕ) (r : Fin q)
    (w : BarSimplex G q) :
    barFace H q r.castSucc.succ (barPrismSimplex h q r.castSucc w) =
      barFace H q r.castSucc.succ (barPrismSimplex h q r.succ w) := by
  funext i
  let k : Fin (q + 2) := r.castSucc.succ
  have hk : k.val = r.val + 1 := rfl
  by_cases hlt : i.val + k.val < q
  · have h1 : i.val + r.castSucc.val < q := by
      rw [Fin.val_castSucc]
      omega
    have h2 : i.val + r.succ.val < q := by
      rw [Fin.val_succ]
      omega
    rw [barFace_of_lt' H _ hlt, barFace_of_lt' H _ hlt,
      barPrismSimplex_castSucc_of_lt h w h1, barPrismSimplex_castSucc_of_lt h w h2]
  · by_cases heq : i.val + k.val = q
    · have hl1 : i.val + 1 + r.castSucc.val = q := by
        rw [Fin.val_castSucc]
        omega
      have hl0 : i.val + r.castSucc.val < q := by
        rw [Fin.val_castSucc]
        omega
      have hr1 : q < i.val + 1 + r.succ.val := by
        rw [Fin.val_succ]
        omega
      have hr0 : i.val + r.succ.val = q := by
        rw [Fin.val_succ]
        omega
      rw [barFace_of_eq' H _ heq, barFace_of_eq' H _ heq,
        barPrismSimplex_succ_of_eq h w hl1, barPrismSimplex_castSucc_of_lt h w hl0,
        barPrismSimplex_succ_of_gt h w hr1, barPrismSimplex_castSucc_of_eq h w hr0,
        map_one, one_mul, mul_one]
      have h0fin : (⟨i.val + r.succ.val - q, by omega⟩ : Fin (i.val + 1)) = 0 :=
        Fin.ext (show i.val + (r.val + 1) - q = 0 by omega)
      rw [h0fin, h.face_zero i.val (w i)]
    · have hgt : q + 1 ≤ i.val + k.val := by omega
      have hl1 : q < i.val + 1 + r.castSucc.val := by
        rw [Fin.val_castSucc]
        omega
      have hr1 : q < i.val + 1 + r.succ.val := by
        rw [Fin.val_succ]
        omega
      rw [barFace_of_gt' H _ hgt, barFace_of_gt' H _ hgt,
        barPrismSimplex_succ_of_gt h w hl1, barPrismSimplex_succ_of_gt h w hr1]
      let s : Fin i.val := ⟨i.val + r.val - q, by omega⟩
      have hs1 : (⟨i.val + r.castSucc.val - q, by omega⟩ : Fin (i.val + 1)) = s.castSucc :=
        Fin.ext rfl
      have hs2 : (⟨i.val + r.succ.val - q, by omega⟩ : Fin (i.val + 1)) = s.succ :=
        Fin.ext (show i.val + (r.val + 1) - q = (i.val + r.val - q) + 1 by omega)
      have hkf : (⟨i.val + k.val - q, by omega⟩ : Fin (i.val + 2)) = s.castSucc.succ :=
        Fin.ext (show i.val + (r.val + 1) - q = (i.val + r.val - q) + 1 by omega)
      rw [hs1, hs2, hkf]
      exact h.face_adj i.val s (w i)

private theorem barFace_lt_barPrism {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g) (p : ℕ)
    (k : Fin (p + 2)) (r : Fin (p + 1)) (hkr : k.val ≤ r.val)
    (w : BarSimplex G (p + 1)) :
    barFace H (p + 1) k.castSucc (barPrismSimplex h (p + 1) r.succ w) =
      barPrismSimplex h p r (barFace G p k w) := by
  funext i
  refine Fin.cases (motive := fun i : Fin (p + 1) ↦
    barFace H (p + 1) k.castSucc (barPrismSimplex h (p + 1) r.succ w) i =
      barPrismSimplex h p r (barFace G p k w) i) ?_ (fun a ↦ ?_) i
  · have hlt_ik : (0 : Fin (p + 1)).val + k.castSucc.val < p + 1 := by
      rw [Fin.val_zero, Fin.val_castSucc, zero_add]
      exact Nat.lt_of_le_of_lt hkr r.isLt
    rw [barFace_of_lt' H _ hlt_ik]
    by_cases hrp : r.val < p
    · have hlt_j : (0 : Fin (p + 1)).val + r.succ.val < p + 1 := by
        rw [Fin.val_zero, Fin.val_succ, zero_add]
        omega
      have hlt_0k : (⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hrp⟩ : Fin p).val + k.val < p := by
        dsimp only
        omega
      rw [barPrismSimplex_castSucc_of_lt h w hlt_j, barPrismSimplex_zero_of_lt h _ hrp,
        barFace_of_lt' G w hlt_0k]
      rfl
    · have hreq : r.val = p := by omega
      have heq_j : (0 : Fin (p + 1)).val + r.succ.val = p + 1 := by
        rw [Fin.val_zero, Fin.val_succ, zero_add, hreq]
      rw [barPrismSimplex_castSucc_of_eq h w heq_j, barPrismSimplex_zero_of_not_lt h _ hrp]
  · by_cases hlt_r : a.val + 1 + r.val < p
    · have hlt_ik : a.succ.val + k.castSucc.val < p + 1 := by
        rw [Fin.val_succ, Fin.val_castSucc]
        omega
      have hlt_ir : a.succ.val + r.succ.val < p + 1 := by
        rw [Fin.val_succ, Fin.val_succ]
        omega
      have hlt_bk : (⟨a.val + 1, by omega⟩ : Fin p).val + k.val < p := by
        dsimp only
        omega
      rw [barFace_of_lt' H _ hlt_ik, barPrismSimplex_castSucc_of_lt h w hlt_ir,
        barPrismSimplex_succ_of_lt h _ hlt_r, barFace_of_lt' G w hlt_bk]
      rfl
    · by_cases heq_r : a.val + 1 + r.val = p
      · have hlt_ik : a.succ.val + k.castSucc.val < p + 1 := by
          rw [Fin.val_succ, Fin.val_castSucc]
          omega
        have heq_ir : a.succ.val + r.succ.val = p + 1 := by
          rw [Fin.val_succ, Fin.val_succ]
          omega
        rw [barFace_of_lt' H _ hlt_ik, barPrismSimplex_castSucc_of_eq h w heq_ir,
          barPrismSimplex_succ_of_eq h _ heq_r]
      · have hgt_r : p < a.val + 1 + r.val := by omega
        rw [barPrismSimplex_succ_of_gt h _ hgt_r]
        let s : Fin (a.val + 1) := ⟨a.val + r.val - p, by omega⟩
        let a0 : Fin (p + 1) := ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩
        have ha0 : a0.val = a.val := rfl
        have hgt_a0 : p + 1 < a0.val + 1 + r.succ.val := by
          rw [ha0, Fin.val_succ]
          omega
        have hs0 : (⟨a0.val + r.succ.val - (p + 1), by rw [ha0, Fin.val_succ]; omega⟩ :
            Fin (a.val + 1)) = s :=
          Fin.ext (show a.val + (r.val + 1) - (p + 1) = a.val + r.val - p by omega)
        by_cases hlt_ak : a.val + k.val < p
        · have hlt_ik : a.succ.val + k.castSucc.val < p + 1 := by
            rw [Fin.val_succ, Fin.val_castSucc]
            omega
          rw [barFace_of_lt' H _ hlt_ik, barFace_of_lt' G w hlt_ak]
          change barPrismSimplex h (p + 1) r.succ w a0.succ = h.homotopy a.val s (w a0)
          rw [barPrismSimplex_succ_of_gt h w hgt_a0]
          exact congrArg (fun t ↦ h.homotopy a.val t (w a0)) hs0
        · by_cases heq_ak : a.val + k.val = p
          · have heq_ik : a.succ.val + k.castSucc.val = p + 1 := by
              rw [Fin.val_succ, Fin.val_castSucc]
              omega
            have hgt_a1 : p + 1 < a.succ.val + 1 + r.succ.val := by
              rw [Fin.val_succ, Fin.val_succ]
              omega
            rw [barFace_of_eq' H _ heq_ik, barFace_of_eq' G w heq_ak, map_mul]
            change H.face a0.succ.val 0 (barPrismSimplex h (p + 1) r.succ w a.succ.succ) *
                barPrismSimplex h (p + 1) r.succ w a0.succ =
              h.homotopy a.val s (G.face a.val 0 (w a.succ)) * h.homotopy a.val s (w a0)
            rw [barPrismSimplex_succ_of_gt h w hgt_a1, barPrismSimplex_succ_of_gt h w hgt_a0]
            have hss : (⟨a.succ.val + r.succ.val - (p + 1),
                by rw [Fin.val_succ, Fin.val_succ]; omega⟩ : Fin (a.val + 2)) = s.succ :=
              Fin.ext (show (a.val + 1) + (r.val + 1) - (p + 1) = (a.val + r.val - p) + 1 by omega)
            have h0c : (0 : Fin (a.val + 3)) = (0 : Fin (a.val + 2)).castSucc := Fin.ext rfl
            change H.face (a.val + 1) (0 : Fin (a.val + 3))
                (h.homotopy (a.val + 1) ⟨a.succ.val + r.succ.val - (p + 1), _⟩ (w a.succ)) *
              h.homotopy a.val ⟨a0.val + r.succ.val - (p + 1), _⟩ (w a0) = _
            rw [hss, h0c, h.face_lt a.val 0 s (w a.succ) (Nat.zero_le _), hs0]
          · have hgt_ak : p + 1 ≤ a.val + k.val := by omega
            have hgt_ik : p + 2 ≤ a.succ.val + k.castSucc.val := by
              rw [Fin.val_succ, Fin.val_castSucc]
              omega
            have hgt_a1 : p + 1 < a.succ.val + 1 + r.succ.val := by
              rw [Fin.val_succ, Fin.val_succ]
              omega
            rw [barFace_of_gt' H _ hgt_ik, barPrismSimplex_succ_of_gt h w hgt_a1,
              barFace_of_gt' G w hgt_ak]
            let ik : Fin (a.val + 2) := ⟨a.val + k.val - p, by omega⟩
            have hik : (⟨a.succ.val + k.castSucc.val - (p + 1),
                by rw [Fin.val_succ, Fin.val_castSucc]; omega⟩ : Fin (a.val + 3)) = ik.castSucc :=
              Fin.ext (show (a.val + 1) + k.val - (p + 1) = a.val + k.val - p by omega)
            have hss : (⟨a.succ.val + r.succ.val - (p + 1),
                by rw [Fin.val_succ, Fin.val_succ]; omega⟩ : Fin (a.val + 2)) = s.succ :=
              Fin.ext (show (a.val + 1) + (r.val + 1) - (p + 1) = (a.val + r.val - p) + 1 by omega)
            change H.face (a.val + 1) ⟨a.succ.val + k.castSucc.val - (p + 1), _⟩
              (h.homotopy (a.val + 1) ⟨a.succ.val + r.succ.val - (p + 1), _⟩ (w a.succ)) = _
            rw [hik, hss]
            exact h.face_lt a.val ik s (w a.succ)
              (show a.val + k.val - p ≤ a.val + r.val - p by omega)

private theorem barPrismSimplex_of_lt_uniform {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g) {p : ℕ}
    {r : Fin (p + 1)} (w : BarSimplex G p) {i : Fin (p + 1)} (hlt : i.val + r.val < p) :
    barPrismSimplex h p r w i = f.app i.val (w ⟨i.val, by omega⟩) := by
  refine Fin.cases (motive := fun i : Fin (p + 1) ↦ ∀ hlt : i.val + r.val < p,
    barPrismSimplex h p r w i = f.app i.val (w ⟨i.val, by omega⟩))
    (fun h0 ↦ ?_) (fun a ha ↦ ?_) i hlt
  · have hr : r.val < p := by
      rw [Fin.val_zero, zero_add] at h0
      exact h0
    exact barPrismSimplex_zero_of_lt h w hr
  · have ha' : a.val + 1 + r.val < p := by simpa [Fin.val_succ] using ha
    exact barPrismSimplex_succ_of_lt h w ha'

private theorem barFace_gt_barPrism {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g) (p : ℕ)
    (k : Fin (p + 2)) (r : Fin (p + 1)) (hrk : r.val < k.val)
    (w : BarSimplex G (p + 1)) :
    barFace H (p + 1) k.succ (barPrismSimplex h (p + 1) r.castSucc w) =
      barPrismSimplex h p r (barFace G p k w) := by
  funext i
  by_cases hlt_r : i.val + r.val < p
  · rw [barPrismSimplex_of_lt_uniform h _ hlt_r]
    let i0 : Fin p := ⟨i.val, by omega⟩
    have hi0 : i0.val = i.val := rfl
    change _ = f.app i.val (barFace G p k w i0)
    by_cases hlt_k : i0.val + k.val < p
    · have hlt_ik : i.val + k.succ.val < p + 1 := by
        rw [Fin.val_succ, ← hi0]
        omega
      have hlt_j0 : i.val + r.castSucc.val < p + 1 := by
        rw [Fin.val_castSucc]
        omega
      rw [barFace_of_lt' H _ hlt_ik, barPrismSimplex_castSucc_of_lt h w hlt_j0,
        barFace_of_lt' G w hlt_k]
    · by_cases heq_k : i0.val + k.val = p
      · have heq_ik : i.val + k.succ.val = p + 1 := by
          rw [Fin.val_succ, ← hi0]
          omega
        have hlt_j1 : i.val + 1 + r.castSucc.val < p + 1 := by
          rw [Fin.val_castSucc]
          omega
        have hlt_j0 : i.val + r.castSucc.val < p + 1 := by
          rw [Fin.val_castSucc]
          omega
        rw [barFace_of_eq' H _ heq_ik, barFace_of_eq' G w heq_k,
          barPrismSimplex_succ_of_lt h w hlt_j1, barPrismSimplex_castSucc_of_lt h w hlt_j0,
          map_mul, ← f.comm_face i.val 0 _]
        rfl
      · have hgt_k : p + 1 ≤ i0.val + k.val := by omega
        have hgt_ik : p + 2 ≤ i.val + k.succ.val := by
          rw [Fin.val_succ, ← hi0]
          omega
        have hlt_j1 : i.val + 1 + r.castSucc.val < p + 1 := by
          rw [Fin.val_castSucc]
          omega
        rw [barFace_of_gt' H _ hgt_ik, barFace_of_gt' G w hgt_k,
          barPrismSimplex_succ_of_lt h w hlt_j1, ← f.comm_face i.val _ _]
        have hfin : (⟨i.val + k.succ.val - (p + 1), by rw [Fin.val_succ, ← hi0]; omega⟩ :
            Fin (i.val + 2)) = ⟨i0.val + k.val - p, by rw [hi0]; omega⟩ :=
          Fin.ext (show i.val + (k.val + 1) - (p + 1) = i.val + k.val - p by omega)
        rw [hfin]
        rfl
  · refine Fin.cases (motive := fun i : Fin (p + 1) ↦ ¬ (i.val + r.val < p) →
      barFace H (p + 1) k.succ (barPrismSimplex h (p + 1) r.castSucc w) i =
        barPrismSimplex h p r (barFace G p k w) i)
      (fun hnot0 ↦ ?_) (fun a hnota ↦ ?_) i hlt_r
    · have hreq : r.val = p := by
        rw [Fin.val_zero, zero_add] at hnot0
        omega
      have hgt_ik : p + 2 ≤ (0 : Fin (p + 1)).val + k.succ.val := by
        rw [Fin.val_zero, Fin.val_succ, zero_add]
        omega
      have heq_j1 : (0 : Fin (p + 1)).val + 1 + r.castSucc.val = p + 1 := by
        rw [Fin.val_zero, Fin.val_castSucc, zero_add, hreq]
        omega
      have hnot_rp : ¬ (r.val < p) := by omega
      rw [barFace_of_gt' H _ hgt_ik, barPrismSimplex_succ_of_eq h w heq_j1, map_one,
        barPrismSimplex_zero_of_not_lt h _ hnot_rp]
    · by_cases heq_a : a.val + 1 + r.val = p
      · have hgt_ik : p + 2 ≤ a.succ.val + k.succ.val := by
          rw [Fin.val_succ, Fin.val_succ]
          omega
        have heq_j1 : a.succ.val + 1 + r.castSucc.val = p + 1 := by
          rw [Fin.val_succ, Fin.val_castSucc]
          omega
        rw [barFace_of_gt' H _ hgt_ik, barPrismSimplex_succ_of_eq h w heq_j1, map_one,
          barPrismSimplex_succ_of_eq h _ heq_a]
      · have hgt_a : p < a.val + 1 + r.val := by
          rw [Fin.val_succ] at hnota
          omega
        have hgt_ak : p + 1 ≤ a.val + k.val := by omega
        have hgt_ik : p + 2 ≤ a.succ.val + k.succ.val := by
          rw [Fin.val_succ, Fin.val_succ]
          omega
        have hgt_j1 : p + 1 < a.succ.val + 1 + r.castSucc.val := by
          rw [Fin.val_succ, Fin.val_castSucc]
          omega
        rw [barFace_of_gt' H _ hgt_ik, barPrismSimplex_succ_of_gt h w hgt_j1,
          barPrismSimplex_succ_of_gt h _ hgt_a, barFace_of_gt' G w hgt_ak]
        let s : Fin (a.val + 1) := ⟨a.val + r.val - p, by omega⟩
        let ik : Fin (a.val + 2) := ⟨a.val + k.val - p, by omega⟩
        have hik : (⟨a.succ.val + k.succ.val - (p + 1),
            by rw [Fin.val_succ, Fin.val_succ]; omega⟩ : Fin (a.val + 3)) = ik.succ :=
          Fin.ext (show (a.val + 1) + (k.val + 1) - (p + 1) = (a.val + k.val - p) + 1 by omega)
        have hsc : (⟨a.succ.val + r.castSucc.val - (p + 1),
            by rw [Fin.val_succ, Fin.val_castSucc]; omega⟩ : Fin (a.val + 2)) = s.castSucc :=
          Fin.ext (show (a.val + 1) + r.val - (p + 1) = a.val + r.val - p by omega)
        change H.face (a.val + 1) ⟨a.succ.val + k.succ.val - (p + 1), _⟩
          (h.homotopy (a.val + 1) ⟨a.succ.val + r.castSucc.val - (p + 1), _⟩ (w a.succ)) = _
        rw [hik, hsc]
        exact h.face_gt a.val ik s (w a.succ)
          (show a.val + r.val - p < a.val + k.val - p by omega)

/-- Integral chain homotopy `(BarSimplex G q →₀ ℤ) →ₗ[ℤ] (BarSimplex H (q + 1) →₀ ℤ)` induced by
`h : SimplicialHomotopy f g` (`\label{def:kc-sgh-bar-prism}`). -/
@[expose] def barPrismChain {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g) (q : ℕ) :
    (BarSimplex G q →₀ ℤ) →ₗ[ℤ] (BarSimplex H (q + 1) →₀ ℤ) :=
  Finsupp.lsum ℤ fun w ↦
    ∑ r : Fin (q + 1), (-1 : ℤ) ^ r.val • Finsupp.lsingle (barPrismSimplex h q r w)

private theorem barPrismChain_single {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g) (q : ℕ)
    (w : BarSimplex G q) (c : ℤ) :
    barPrismChain h q (Finsupp.single w c) =
      ∑ r : Fin (q + 1), (-1 : ℤ) ^ r.val • Finsupp.single (barPrismSimplex h q r w) c := by
  unfold barPrismChain
  simp [Finset.sum_apply]

private theorem diag_prism_sum_eq {M : Type*} [AddCommGroup M] (q : ℕ)
    (A : Fin (q + 1) → Fin (q + 2) → M)
    (hadj : ∀ r : Fin q, A r.castSucc r.castSucc.succ = A r.succ r.castSucc.succ) :
    (∑ r : Fin (q + 1), ((-1 : ℤ) ^ (r.val + r.val) • A r r.castSucc +
        (-1 : ℤ) ^ (r.val + (r.val + 1)) • A r r.succ)) =
      A 0 0 - A (Fin.last q) (Fin.last (q + 1)) := by
  have h1 : ∀ n : ℕ, (-1 : ℤ) ^ (n + n) = 1 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show (n + 1) + (n + 1) = (n + n) + 2 by omega, pow_add, ih]
      rfl
  have h2 : ∀ n : ℕ, (-1 : ℤ) ^ (n + (n + 1)) = -1 := fun n ↦ by
    rw [show n + (n + 1) = (n + n) + 1 by omega, pow_succ, h1 n, one_mul]
  have hsimp : (∑ r : Fin (q + 1), ((-1 : ℤ) ^ (r.val + r.val) • A r r.castSucc +
        (-1 : ℤ) ^ (r.val + (r.val + 1)) • A r r.succ)) =
      (∑ r : Fin (q + 1), A r r.castSucc) - ∑ r : Fin (q + 1), A r r.succ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [h1 r.val, h2 r.val, one_smul, neg_one_smul, sub_eq_add_neg]
  rw [hsimp, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0c : (0 : Fin (q + 1)).castSucc = (0 : Fin (q + 2)) := Fin.ext rfl
  have hls : (Fin.last q).succ = Fin.last (q + 1) := Fin.ext rfl
  have hmid : (∑ r : Fin q, A r.succ r.succ.castSucc) =
      ∑ r : Fin q, A r.castSucc r.castSucc.succ := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have heq : r.succ.castSucc = r.castSucc.succ := Fin.ext rfl
    rw [heq, hadj r]
  rw [h0c, hls, hmid]
  abel

/-- Degree-zero chain homotopy relation `barDiff H 0 ∘ barPrismChain h 0 = map_f - map_g`
(`\label{thm:kc-sgh-bar-inv}`). -/
theorem barDiff_zero_comp_barPrismChain {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g) :
    (barDiff H 0).comp (barPrismChain h 0) =
      Finsupp.lmapDomain ℤ ℤ (mapBarSimplex f 0) -
        Finsupp.lmapDomain ℤ ℤ (mapBarSimplex g 0) := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  change barDiff H 0 (barPrismChain h 0 (Finsupp.single w (1 : ℤ))) =
    Finsupp.mapDomain (mapBarSimplex f 0) (Finsupp.single w (1 : ℤ)) -
      Finsupp.mapDomain (mapBarSimplex g 0) (Finsupp.single w (1 : ℤ))
  rw [barPrismChain_single, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  change barDiff H 0 (Finsupp.single (barPrismSimplex h 0 0 w) (1 : ℤ)) = _
  rw [barDiff_single, Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, one_smul, neg_one_smul, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  have h1last : (1 : Fin 2) = Fin.last 1 := Fin.ext rfl
  have h0last : (0 : Fin 1) = Fin.last 0 := Fin.ext rfl
  rw [barFace_zero_barPrism_zero h 0 w, h1last]
  conv_lhs =>
    arg 2
    rw [h0last]
  rw [barFace_last_barPrism_last h 0 w, sub_eq_add_neg]

/-- Positive-degree chain homotopy identity
`barDiff H (p + 1) ∘ barPrismChain h (p + 1) + barPrismChain h p ∘ barDiff G p = map_f - map_g`
(`\label{thm:kc-sgh-bar-inv}`). -/
theorem barDiff_succ_comp_barPrismChain {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g) (p : ℕ) :
    (barDiff H (p + 1)).comp (barPrismChain h (p + 1)) +
        (barPrismChain h p).comp (barDiff G p) =
      Finsupp.lmapDomain ℤ ℤ (mapBarSimplex f (p + 1)) -
        Finsupp.lmapDomain ℤ ℤ (mapBarSimplex g (p + 1)) := by
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  change barDiff H (p + 1) (barPrismChain h (p + 1) (Finsupp.single w (1 : ℤ))) +
      barPrismChain h p (barDiff G p (Finsupp.single w (1 : ℤ))) =
    Finsupp.mapDomain (mapBarSimplex f (p + 1)) (Finsupp.single w (1 : ℤ)) -
      Finsupp.mapDomain (mapBarSimplex g (p + 1)) (Finsupp.single w (1 : ℤ))
  rw [barPrismChain_single, map_sum, barDiff_single, map_sum,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single]
  let T : Fin (p + 2) → Fin (p + 3) → (BarSimplex H (p + 1) →₀ ℤ) := fun r k ↦
    (-1 : ℤ) ^ (r.val + k.val) •
      Finsupp.single (barFace H (p + 1) k (barPrismSimplex h (p + 1) r w)) (1 : ℤ)
  have hL1 : (∑ r : Fin (p + 2),
        barDiff H (p + 1) ((-1 : ℤ) ^ r.val •
          Finsupp.single (barPrismSimplex h (p + 1) r w) (1 : ℤ))) =
      ∑ r : Fin (p + 2), ∑ k : Fin (p + 3), T r k := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_zsmul, barDiff_single, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, ← pow_add]
  let S : Fin (p + 1) → Fin (p + 2) → (BarSimplex H (p + 1) →₀ ℤ) := fun r₀ k₀ ↦
    (-1 : ℤ) ^ (r₀.val + k₀.val) •
      Finsupp.single (barPrismSimplex h p r₀ (barFace G p k₀ w)) (1 : ℤ)
  have hL2 : (∑ k₀ : Fin (p + 2),
        barPrismChain h p ((-1 : ℤ) ^ k₀.val • Finsupp.single (barFace G p k₀ w) (1 : ℤ))) =
      ∑ r₀ : Fin (p + 1), ∑ k₀ : Fin (p + 2), S r₀ k₀ := by
    trans (∑ k₀ : Fin (p + 2), ∑ r₀ : Fin (p + 1), S r₀ k₀)
    · refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
      rw [map_zsmul, barPrismChain_single, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
      rw [smul_smul, ← pow_add, add_comm k₀.val r₀.val]
    · exact Finset.sum_comm
  rw [hL1, hL2]
  have hsplit : (∑ r : Fin (p + 2), ∑ k : Fin (p + 3), T r k) =
      (∑ r : Fin (p + 2), ∑ k : Fin (p + 3),
          if k.val < r.val then T r k else 0) +
        (∑ r : Fin (p + 2), (T r r.castSucc + T r r.succ)) +
        (∑ r : Fin (p + 2), ∑ k : Fin (p + 3),
          if r.val + 1 < k.val then T r k else 0) := by
    rw [add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hdiag : T r r.castSucc + T r r.succ =
        ∑ k : Fin (p + 3), if k.val = r.val ∨ k.val = r.val + 1 then T r k else 0 := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      have hpair : Finset.filter (fun k : Fin (p + 3) ↦ k.val = r.val ∨ k.val = r.val + 1)
          Finset.univ = {r.castSucc, r.succ} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      rw [hpair, Finset.sum_pair (Fin.ne_of_lt Fin.castSucc_lt_succ)]
    rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h1 : k.val < r.val
    · have h2 : ¬ (k.val = r.val ∨ k.val = r.val + 1) := by omega
      have h3 : ¬ (r.val + 1 < k.val) := by omega
      simp only [h1, h2, h3, ite_true, ite_false, add_zero]
    · by_cases h3 : r.val + 1 < k.val
      · have h2 : ¬ (k.val = r.val ∨ k.val = r.val + 1) := by omega
        simp only [h1, h2, h3, ite_true, ite_false, zero_add]
      · have h2 : k.val = r.val ∨ k.val = r.val + 1 := by omega
        simp only [h1, h2, h3, ite_true, ite_false, zero_add, add_zero]
  have hlow : (∑ r : Fin (p + 2), ∑ k : Fin (p + 3), if k.val < r.val then T r k else 0) =
      ∑ r₀ : Fin (p + 1), ∑ k₀ : Fin (p + 2), if k₀.val ≤ r₀.val then -S r₀ k₀ else 0 := by
    rw [Fin.sum_univ_succ]
    have h0 : (∑ k : Fin (p + 3), if k.val < (0 : Fin (p + 2)).val then T 0 k else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
    rw [Fin.sum_univ_castSucc]
    have hlast : ¬ ((Fin.last (p + 2)).val < r₀.succ.val) := by
      rw [Fin.val_last, Fin.val_succ]
      omega
    simp only [hlast, ite_false, add_zero]
    refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
    have hiff : k₀.castSucc.val < r₀.succ.val ↔ k₀.val ≤ r₀.val := by
      rw [Fin.val_castSucc, Fin.val_succ]
      omega
    rw [if_congr hiff rfl rfl]
    by_cases hle : k₀.val ≤ r₀.val
    · simp only [hle, ite_true, T, S, Fin.val_succ, Fin.val_castSucc]
      rw [barFace_lt_barPrism h p k₀ r₀ hle w,
        show r₀.val + 1 + k₀.val = (r₀.val + k₀.val) + 1 by omega, pow_succ, mul_neg, mul_one,
        neg_smul]
    · simp only [hle, ite_false]
  have hhigh : (∑ r : Fin (p + 2), ∑ k : Fin (p + 3), if r.val + 1 < k.val then T r k else 0) =
      ∑ r₀ : Fin (p + 1), ∑ k₀ : Fin (p + 2), if r₀.val < k₀.val then -S r₀ k₀ else 0 := by
    rw [Fin.sum_univ_castSucc]
    have hlast : (∑ k : Fin (p + 3),
        if (Fin.last (p + 1)).val + 1 < k.val then T (Fin.last (p + 1)) k else 0) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        have hn : ¬ ((Fin.last (p + 1)).val + 1 < k.val) := by
          rw [Fin.val_last]
          omega
        simp only [hn, ite_false]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
    rw [Fin.sum_univ_succ]
    have h0 : ¬ (r₀.castSucc.val + 1 < (0 : Fin (p + 3)).val) := by
      rw [Fin.val_zero]
      omega
    simp only [h0, ite_false, zero_add]
    refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
    have hiff : r₀.castSucc.val + 1 < k₀.succ.val ↔ r₀.val < k₀.val := by
      rw [Fin.val_castSucc, Fin.val_succ]
      omega
    rw [if_congr hiff rfl rfl]
    by_cases hlt : r₀.val < k₀.val
    · simp only [hlt, ite_true, T, S, Fin.val_succ, Fin.val_castSucc]
      rw [barFace_gt_barPrism h p k₀ r₀ hlt w,
        show r₀.val + (k₀.val + 1) = (r₀.val + k₀.val) + 1 by omega, pow_succ, mul_neg, mul_one,
        neg_smul]
    · simp only [hlt, ite_false]
  have hoff : (∑ r₀ : Fin (p + 1), ∑ k₀ : Fin (p + 2),
        if k₀.val ≤ r₀.val then -S r₀ k₀ else 0) +
      (∑ r₀ : Fin (p + 1), ∑ k₀ : Fin (p + 2),
        if r₀.val < k₀.val then -S r₀ k₀ else 0) =
      -(∑ r₀ : Fin (p + 1), ∑ k₀ : Fin (p + 2), S r₀ k₀) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r₀ _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
    by_cases hle : k₀.val ≤ r₀.val
    · have hnot : ¬ (r₀.val < k₀.val) := not_lt_of_ge hle
      simp only [hle, hnot, ite_true, ite_false, add_zero]
    · have hlt : r₀.val < k₀.val := lt_of_not_ge hle
      simp only [hle, hlt, ite_true, ite_false, zero_add]
  have hdiag_val : (∑ r : Fin (p + 2), (T r r.castSucc + T r r.succ)) =
      Finsupp.single (mapBarSimplex f (p + 1) w) 1 -
        Finsupp.single (mapBarSimplex g (p + 1) w) 1 := by
    let A : Fin (p + 2) → Fin (p + 3) → (BarSimplex H (p + 1) →₀ ℤ) := fun r k ↦
      Finsupp.single (barFace H (p + 1) k (barPrismSimplex h (p + 1) r w)) (1 : ℤ)
    have hT : ∀ r : Fin (p + 2),
        T r r.castSucc + T r r.succ =
          (-1 : ℤ) ^ (r.val + r.val) • A r r.castSucc +
            (-1 : ℤ) ^ (r.val + (r.val + 1)) • A r r.succ := fun _ ↦ rfl
    simp_rw [hT]
    rw [diag_prism_sum_eq (p + 1) A (fun r ↦ by
      dsimp only [A]
      rw [barFace_adj_barPrism h (p + 1) r w])]
    dsimp only [A]
    rw [barFace_zero_barPrism_zero h (p + 1) w, barFace_last_barPrism_last h (p + 1) w]
  rw [hsplit, hlow, hhigh, hdiag_val]
  have hrearrange :
      (∑ r₀ : Fin (p + 1), ∑ k₀ : Fin (p + 2), if k₀.val ≤ r₀.val then -S r₀ k₀ else 0) +
        (Finsupp.single (mapBarSimplex f (p + 1) w) 1 -
          Finsupp.single (mapBarSimplex g (p + 1) w) 1) +
        (∑ r₀ : Fin (p + 1), ∑ k₀ : Fin (p + 2), if r₀.val < k₀.val then -S r₀ k₀ else 0) +
        (∑ r₀ : Fin (p + 1), ∑ k₀ : Fin (p + 2), S r₀ k₀) =
      ((∑ r₀ : Fin (p + 1), ∑ k₀ : Fin (p + 2), if k₀.val ≤ r₀.val then -S r₀ k₀ else 0) +
        (∑ r₀ : Fin (p + 1), ∑ k₀ : Fin (p + 2), if r₀.val < k₀.val then -S r₀ k₀ else 0) +
        (∑ r₀ : Fin (p + 1), ∑ k₀ : Fin (p + 2), S r₀ k₀)) +
        (Finsupp.single (mapBarSimplex f (p + 1) w) 1 -
          Finsupp.single (mapBarSimplex g (p + 1) w) 1) := by abel
  rw [hrearrange, hoff, neg_add_cancel, zero_add]

/-- **Classifying-Bar Homology Invariance Theorem**: any `SimplicialHomotopy f g` induces
identical homomorphisms `mapBarHomology f q = mapBarHomology g q` on `SimplicialBarHomology G q`
across all degrees `q : ℕ` (`\label{thm:kc-sgh-bar-inv}`). -/
theorem mapBarHomology_eq_of_homotopy {G : SimplicialGroup.{u}} {H : SimplicialGroup.{v}}
    {f g : SimplicialGroupHom G H} (h : SimplicialHomotopy f g) :
    ∀ q : ℕ, mapBarHomology f q = mapBarHomology g q
  | 0 => by
      ext x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk (p := LinearMap.range (barDiff H 0))
          (Finsupp.lmapDomain ℤ ℤ (mapBarSimplex f 0) z) =
        Submodule.Quotient.mk (p := LinearMap.range (barDiff H 0))
          (Finsupp.lmapDomain ℤ ℤ (mapBarSimplex g 0) z)
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
      refine ⟨barPrismChain h 0 z, ?_⟩
      have h0 := LinearMap.congr_fun (barDiff_zero_comp_barPrismChain h) z
      simpa only [LinearMap.comp_apply, LinearMap.sub_apply] using h0
  | p + 1 => by
      ext x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      let relH :=
        (LinearMap.range (barDiff H (p + 1))).comap (LinearMap.ker (barDiff H p)).subtype
      change Submodule.Quotient.mk (p := relH) (mapBarCycles f p z) =
        Submodule.Quotient.mk (p := relH) (mapBarCycles g p z)
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_comap]
      refine ⟨barPrismChain h (p + 1) z.1, ?_⟩
      have hp := LinearMap.congr_fun (barDiff_succ_comp_barPrismChain h p) z.1
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply] at hp
      have hz0 : barDiff G p z.1 = 0 := z.2
      rw [hz0, map_zero, add_zero] at hp
      exact hp

/-- Identity functoriality of `mapBarHomology` (`\label{thm:kc-sgh-bar-inv}`). -/
@[simp]
theorem mapBarHomology_id (G : SimplicialGroup.{u}) :
    ∀ q : ℕ, mapBarHomology (idSimplicialHom G) q = AddMonoidHom.id (SimplicialBarHomology G q)
  | 0 => by
      ext x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk (Finsupp.mapDomain (mapBarSimplex (idSimplicialHom G) 0) z) =
        Submodule.Quotient.mk z
      have hid : mapBarSimplex (idSimplicialHom G) 0 = id := rfl
      rw [hid, Finsupp.mapDomain_id]
  | p + 1 => by
      ext x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk (mapBarCycles (idSimplicialHom G) p z) = Submodule.Quotient.mk z
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      change Finsupp.mapDomain (mapBarSimplex (idSimplicialHom G) (p + 1)) z.1 = z.1
      have hid : mapBarSimplex (idSimplicialHom G) (p + 1) = id := rfl
      rw [hid, Finsupp.mapDomain_id]

/-- Composition functoriality of `mapBarHomology` (`\label{thm:kc-sgh-bar-inv}`). -/
@[simp]
theorem mapBarHomology_comp {G₁ : SimplicialGroup.{u}} {G₂ : SimplicialGroup.{v}}
    {G₃ : SimplicialGroup.{w}} (g : SimplicialGroupHom G₂ G₃) (f : SimplicialGroupHom G₁ G₂) :
    ∀ q : ℕ, mapBarHomology (compSimplicialHom g f) q =
      (mapBarHomology g q).comp (mapBarHomology f q)
  | 0 => by
      ext x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk
          (Finsupp.mapDomain (mapBarSimplex (compSimplicialHom g f) 0) z) =
        Submodule.Quotient.mk
          (Finsupp.mapDomain (mapBarSimplex g 0) (Finsupp.mapDomain (mapBarSimplex f 0) z))
      have hcomp : mapBarSimplex (compSimplicialHom g f) 0 =
          mapBarSimplex g 0 ∘ mapBarSimplex f 0 := rfl
      rw [hcomp, ← Finsupp.mapDomain_comp]
  | p + 1 => by
      ext x
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk (mapBarCycles (compSimplicialHom g f) p z) =
        Submodule.Quotient.mk (mapBarCycles g p (mapBarCycles f p z))
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      change Finsupp.mapDomain (mapBarSimplex (compSimplicialHom g f) (p + 1)) z.1 =
        Finsupp.mapDomain (mapBarSimplex g (p + 1))
          (Finsupp.mapDomain (mapBarSimplex f (p + 1)) z.1)
      have hcomp : mapBarSimplex (compSimplicialHom g f) (p + 1) =
          mapBarSimplex g (p + 1) ∘ mapBarSimplex f (p + 1) := rfl
      rw [hcomp, ← Finsupp.mapDomain_comp]

end PaperLib.Algebra.KTheory.KaroubiComparison.SimplicialGroupHomotopy

module

public import PaperLib.NumberTheory.ReducibleGMARibetExtension.ExtensionCocycleMap
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic

import PaperLib.Combinatorics.Digraph.Acyclic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Instances
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.Tactic.FinCases

/-!
# Multi-Block GMA Partition Theorem, SCC Condensation Ordering, and `3`-Adic Witness

Develops block-partition and acyclic-condensation theory for `multiBlockGMA d Aij hdiag hmul`:

1. **GMA partition theorem and dynamic SCC ordering (`PartitionAndDynamicOrdering`)**: defines
   `nonCompositeEdge` and `multiBlockGMARep`, shows closed-walk products lie in
   `blockReducibilityIdeal`, proves `exists_nonCompositeEdge_of_partition`, and proves acyclicity
   and topological ordering `exists_dynamicSCCOrder` of SCC condensation.
2. **Worked `3`-adic irreducible and multi-SCC witnesses (`ThreeAdicIrredWitness`)**: constructs
   `ThreeAdicDVR := ℤ_{(3)} ⊂ ℚ`, proves irreducibility of `threeAdicSubmodules` with
   `J_{0,2} = A_{0,2}` while `A_{0,1}/J_{0,1}` and `A_{1,2}/J_{1,2}` are nontrivial, builds an
   order-`3` mod-`3` cocycle witness, and instantiates `exists_nonCompositeEdge_of_partition` and
   `exists_dynamicSCCOrder` (both on `threeAdicSubmodules` and `3`-SCC `threeBlockSubmodules`).

## Main declarations

* `GaloisDeformation.nonCompositeEdge`,
  `GaloisDeformation.closedWalk_mul_le_blockReducibilityIdeal`,
  `GaloisDeformation.multiBlockGMARep`, `GaloisDeformation.exists_nonCompositeEdge_of_partition`,
  `GaloisDeformation.exists_topologicalOrder_of_acyclic`, `GaloisDeformation.SameSCC`,
  `GaloisDeformation.sameSCCSetoid`, `GaloisDeformation.CondensationAdj`,
  `GaloisDeformation.sameSCC_condensation_acyclic`, `GaloisDeformation.exists_dynamicSCCOrder`.
* `GaloisDeformation.threePrimeIdeal`, `GaloisDeformation.ThreeAdicDVR`,
  `GaloisDeformation.threeAdic_inj`, `GaloisDeformation.threeAdic_isDVR`,
  `GaloisDeformation.threeAdicSubmodules`, `GaloisDeformation.threeAdic_irred`,
  `GaloisDeformation.threeAdicModSubmodules`, `GaloisDeformation.threeAdicMod_02_order_three`,
  `GaloisDeformation.irredThreeBlockWitness`,
  `GaloisDeformation.threeAdic_partition_nonCompositeEdge`,
  `GaloisDeformation.threeAdic_dynamicSCCOrder`,
  `GaloisDeformation.threeBlock_multiSCC_dynamicOrder`.
-/

public section

open Matrix
open scoped MonoidAlgebra

namespace GaloisDeformation

/-! ### 1. `r`-block GMA partition theorem and directed acyclic condensation -/

section PartitionAndDynamicOrdering

/-- An off-diagonal pair `(i, j)` (`i ≠ j`) carries a non-composite edge when the quotient
`A_{i,j} ⧸ J_{i,j}` is nontrivial. -/
@[expose] def nonCompositeEdge {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] {ι : Type*}
    (Aij : ι → ι → Submodule A K) (i j : ι) : Prop :=
  i ≠ j ∧ Nontrivial (Aij i j ⧸ compositeSubmodule Aij i j)

theorem nonCompositeEdge_iff {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] {ι : Type*}
    (Aij : ι → ι → Submodule A K) (i j : ι) :
    nonCompositeEdge Aij i j ↔ i ≠ j ∧ Nontrivial (Aij i j ⧸ compositeSubmodule Aij i j) :=
  Iff.rfl

private lemma walk_prod_mem {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] {ι : Type*}
    {Aij : ι → ι → Submodule A K} (hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K))
    (hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k) (m : ℕ) (w : Fin (m + 1) → ι)
    (x : Fin m → K) (hx : ∀ t : Fin m, x t ∈ Aij (w t.castSucc) (w t.succ)) :
    (∏ t : Fin m, x t) ∈ Aij (w 0) (w (Fin.last m)) := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Fin.last_zero]; rw [hdiag]; exact ⟨1,
      by simp⟩
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    exact hmul _ _ _ (Submodule.mul_mem_mul
      (ih (fun t ↦ w t.castSucc) (fun t ↦ x t.castSucc) fun t ↦ hx t.castSucc) (hx (Fin.last n)))

/-- Any product along a closed walk `w : Fin (m + 1) → ι` (`1 ≤ m`, `w (Fin.last m) = w 0`,
`∀ t, w t.castSucc ≠ w t.succ`) lies in the image of `blockReducibilityIdeal Aij (w 0)` in `K`. -/
theorem closedWalk_mul_le_blockReducibilityIdeal {A K : Type*} [CommRing A] [CommRing K]
    [Algebra A K] {ι : Type*} {Aij : ι → ι → Submodule A K}
    (hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K))
    (hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k) {m : ℕ} (hm : 1 ≤ m)
    (w : Fin (m + 1) → ι) (hw_closed : w (Fin.last m) = w 0)
    (hw_ne : ∀ t : Fin m, w t.castSucc ≠ w t.succ) (x : Fin m → K)
    (hx : ∀ t : Fin m, x t ∈ Aij (w t.castSucc) (w t.succ)) :
    (∏ t : Fin m, x t) ∈
      Submodule.map (Algebra.linearMap A K) (blockReducibilityIdeal Aij (w 0)) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [Fin.prod_univ_succ]
  have htail : (∏ t : Fin m', x t.succ) ∈ Aij (w (0 : Fin (m' + 1)).succ) (w 0) := by
    rw [← hw_closed]
    exact walk_prod_mem hdiag hmul m' (fun t ↦ w t.succ) (fun t ↦ x t.succ) fun t ↦ hx t.succ
  have hprod_mem : x 0 * ∏ t : Fin m', x t.succ ∈
      Aij (w 0) (w (0 : Fin (m' + 1)).succ) * Aij (w (0 : Fin (m' + 1)).succ) (w 0) :=
    Submodule.mul_mem_mul (hx 0) htail
  have hrange : x 0 * ∏ t : Fin m', x t.succ ∈ LinearMap.range (Algebra.linearMap A K) := by
    rw [← hdiag (w 0)]; exact hmul _ _ _ hprod_mem
  obtain ⟨a, ha⟩ := hrange
  refine ⟨a, (mem_blockReducibilityIdeal_iff (Aij := Aij)).mpr ?_, ha⟩
  rw [← Algebra.linearMap_apply, ha]
  exact Submodule.mem_iSup_of_mem (w (0 : Fin (m' + 1)).succ)
    (Submodule.mem_iSup_of_mem (hw_ne 0).symm hprod_mem)

/-- Natural `K`-representation of `G` on `(Σ i, d i) → K` induced by a homomorphism
`ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ`. -/
@[expose] noncomputable def multiBlockGMARep {A K G : Type*} [CommRing A] [CommRing K] [Algebra A K]
    [Monoid G] {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] {Aij : ι → ι → Submodule A K}
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ) :
    Representation K G ((Σ i, d i) → K) where
  toFun g := Matrix.mulVecLin ((ρ g : multiBlockGMA d Aij hdiag hmul) : Matrix _ _ K)
  map_one' := LinearMap.ext fun v ↦ by simp
  map_mul' g h := LinearMap.ext fun v ↦ by
    simp only [map_mul, Units.val_mul, Subalgebra.coe_mul, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec, Module.End.mul_eq_comp, LinearMap.comp_apply]

@[simp, grind =]
theorem multiBlockGMARep_apply {A K G : Type*} [CommRing A] [CommRing K] [Algebra A K] [Monoid G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] {Aij : ι → ι → Submodule A K}
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ) (g : G) (v : (Σ i, d i) → K) :
    multiBlockGMARep ρ g v = ((ρ g : multiBlockGMA d Aij hdiag hmul) : Matrix _ _ K) *ᵥ v := rfl

private lemma walk_ge_card_mem_smul {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    {ι : Type*} [Fintype ι] {Aij : ι → ι → Submodule A K}
    (hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K))
    (hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k) {I : Ideal A}
    (hI_red : totalReducibilityIdeal Aij ≤ I) (S : Submodule A K) (m : ℕ)
    (hm : Fintype.card ι ≤ m) (w : Fin (m + 1) → ι)
    (hwne : ∀ t : Fin m, w t.castSucc ≠ w t.succ) (x : Fin m → K)
    (hx : ∀ t : Fin m, x t ∈ Aij (w t.castSucc) (w t.succ))
    (hS : Aij (w 0) (w (Fin.last m)) ≤ S) :
    (∏ t : Fin m, x t) ∈ I • S := by
  classical
  obtain ⟨p, q, hpq, hwpq⟩ := Fintype.exists_ne_map_eq_of_card_lt w (by simp; omega)
  have hloop : ∀ {p' q' : Fin (m + 1)}, p' < q' → w p' = w q' → (∏ t : Fin m, x t) ∈ I • S :=
    fun {p' q'} hlt hweq ↦ by
      let a := p'.1; let m₀ := q'.1 - a; let b := m - q'.1
      have hsum : a + m₀ + b = m := by omega
      have hm₀ : 1 ≤ m₀ := Nat.sub_pos_of_lt hlt
      let wP : Fin (a + 1) → ι := fun u ↦ w ⟨u.1, by omega⟩
      let xP : Fin a → K := fun u ↦ x ⟨u.1, by omega⟩
      let wL : Fin (m₀ + 1) → ι := fun u ↦ w ⟨a + u.1, by omega⟩
      let xL : Fin m₀ → K := fun u ↦ x ⟨a + u.1, by omega⟩
      let wR : Fin (b + 1) → ι := fun u ↦ w ⟨q'.1 + u.1, by omega⟩
      let xR : Fin b → K := fun u ↦ x ⟨q'.1 + u.1, by omega⟩
      have hsplit : ∏ t : Fin m, x t = (∏ u, xP u) * (∏ u, xL u) * (∏ u, xR u) := by
        rw [← Fintype.prod_equiv (finCongr hsum) (fun s ↦ x (finCongr hsum s)) x fun _ ↦ rfl,
          Fin.prod_univ_add, Fin.prod_univ_add]
        refine congrArg₂ (· * ·) (congrArg₂ (· * ·)
          (Finset.prod_congr rfl fun u _ ↦ congrArg x (Fin.ext rfl))
          (Finset.prod_congr rfl fun u _ ↦ congrArg x (Fin.ext rfl)))
          (Finset.prod_congr rfl fun u _ ↦ congrArg x (Fin.ext (by simp [m₀]; omega)))
      have hL_closed : wL (Fin.last m₀) = wL 0 := by
        rw [show wL (Fin.last m₀) = w q' from congrArg w (Fin.ext (by simp [m₀]; omega)),
          show wL 0 = w p' from congrArg w (Fin.ext (by simp [a])), hweq]
      obtain ⟨r, hrI, hr_eq⟩ := Submodule.map_mono
        ((blockReducibilityIdeal_le_totalReducibilityIdeal (Aij := Aij) (w p')).trans hI_red)
        (closedWalk_mul_le_blockReducibilityIdeal hdiag hmul hm₀ wL hL_closed
          (fun u ↦ hwne ⟨a + u.1, by omega⟩) xL fun u ↦ hx ⟨a + u.1, by omega⟩)
      have hP_mem : (∏ u, xP u) ∈ Aij (w 0) (w p') := by
        rw [← show wP (Fin.last a) = w p' from congrArg w (Fin.ext rfl)]
        exact walk_prod_mem hdiag hmul a wP xP fun u ↦ hx ⟨u.1, by omega⟩
      have hR_mem : (∏ u, xR u) ∈ Aij (w p') (w (Fin.last m)) := by
        rw [hweq, ← show wR 0 = w q' from congrArg w (Fin.ext (Nat.add_zero _)),
          ← show wR (Fin.last b) = w (Fin.last m) from congrArg w (Fin.ext (by simp [b]; omega))]
        exact walk_prod_mem hdiag hmul b wR xR fun u ↦ hx ⟨q'.1 + u.1, by omega⟩
      rw [hsplit, mul_right_comm, mul_assoc, mul_comm _ (∏ u, xL u), ← hr_eq,
        Algebra.linearMap_apply, ← Algebra.smul_def, mul_smul_comm]
      exact Submodule.smul_mem_smul hrI (hS (hmul _ _ _ (Submodule.mul_mem_mul hP_mem hR_mem)))
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · exact hloop hlt hwpq
  · exact hloop hlt hwpq.symm

/-- **GMA Partition Theorem**: if `ρ` acts irreducibly on `(Σ i, d i) → K` and the total
reducibility ideal lies in an ideal `I ≤ Ideal.jacobson ⊥`, then every proper partition `(I₀, J₀)`
of the block indices admits a non-composite crossing edge `i ∈ I₀`, `j ∈ J₀` with
`Nontrivial (A_{i,j} ⧸ J_{i,j})`. -/
theorem exists_nonCompositeEdge_of_partition {A K G : Type*} [CommRing A] [Field K] [Algebra A K]
    [Group G] {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] {Aij : ι → ι → Submodule A K}
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap A K)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k}
    (hk_ne : ∀ k : ι, Nonempty (d k)) (hfin : ∀ i j, Module.Finite A (Aij i j))
    (I : Ideal A) (hI_red : totalReducibilityIdeal Aij ≤ I) (hI_jac : I ≤ Ideal.jacobson ⊥)
    (ρ : G →* (multiBlockGMA d Aij hdiag hmul)ˣ)
    (hirr : Representation.IsIrreducible (multiBlockGMARep ρ))
    (I₀ J₀ : Finset ι) (hdisj : Disjoint I₀ J₀) (huniv : I₀ ∪ J₀ = Finset.univ)
    (hI₀ : I₀.Nonempty) (hJ₀ : J₀.Nonempty) :
    ∃ i ∈ I₀, ∃ j ∈ J₀, nonCompositeEdge Aij i j := by
  classical
  by_contra hnone; push Not at hnone
  have htop_edge : ∀ i ∈ I₀, ∀ j ∈ J₀, compositeSubmodule Aij i j = ⊤ := fun i hi j hj ↦
    Submodule.Quotient.subsingleton_iff.mp (not_nontrivial_iff_subsingleton.mp fun hnt ↦
      hnone i hi j hj ⟨fun h ↦ Finset.disjoint_left.mp hdisj hi (h ▸ hj), hnt⟩)
  let Scross : Submodule A K := ⨆ (i ∈ I₀) (j ∈ J₀), Aij i j
  let walkSpan : ℕ → Submodule A K := fun n ↦ Submodule.span A {y : K |
    ∃ (w : Fin (n + 2) → ι) (x : Fin (n + 1) → K), w 0 ∈ I₀ ∧ w (Fin.last (n + 1)) ∈ J₀ ∧
      (∀ t : Fin (n + 1), w t.castSucc ≠ w t.succ) ∧
      (∀ t : Fin (n + 1), x t ∈ Aij (w t.castSucc) (w t.succ)) ∧ y = ∏ t : Fin (n + 1), x t}
  have hcross : ∀ {m} (f : Fin (m + 1) → ι), f 0 ∈ I₀ → f (Fin.last m) ∈ J₀ →
      ∃ t : Fin m, f t.castSucc ∈ I₀ ∧ f t.succ ∈ J₀ := by
    intro m f hf0 hfl; induction m with
    | zero => exact absurd hf0 (Finset.disjoint_right.mp hdisj hfl)
    | succ m ih =>
      rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ (f (Fin.last m).castSucc)) with hI | hJ
      · exact ⟨Fin.last m, hI, by simpa using hfl⟩
      · obtain ⟨t, ht1, ht2⟩ := ih (fun u ↦ f u.castSucc) hf0 hJ; exact ⟨t.castSucc, ht1, ht2⟩
  have hwalk_le : ∀ n : ℕ, Scross ≤ walkSpan n := fun n ↦ by
    induction n with
    | zero =>
      refine iSup₂_le fun i hi ↦ iSup₂_le fun j hj ↦ fun y hy ↦ Submodule.subset_span ?_
      refine ⟨![i, j], ![y], hi, hj, fun t ↦ ?_, fun t ↦ ?_, by simp⟩
      · fin_cases t; dsimp; exact fun h ↦ Finset.disjoint_left.mp hdisj hi (h ▸ hj)
      · fin_cases t; exact hy
    | succ n ih =>
      refine ih.trans (Submodule.span_le.mpr ?_)
      rintro _ ⟨w, x, hw0, hwl, hwne, hx, rfl⟩
      obtain ⟨t₀, ht₀I, ht₀J⟩ := hcross w hw0 hwl
      have hc_mem : (⟨x t₀, hx t₀⟩ : Aij (w t₀.castSucc) (w t₀.succ)) ∈
          compositeSubmodule Aij (w t₀.castSucc) (w t₀.succ) := by
        rw [htop_edge _ ht₀I _ ht₀J]; trivial
      rw [mem_compositeSubmodule_iff] at hc_mem
      let Rprod := ∏ j : Fin n, x (t₀.succAbove j)
      have hle_P : (⨆ (k : ι) (_ : k ≠ w t₀.castSucc) (_ : k ≠ w t₀.succ),
          Aij (w t₀.castSucc) k * Aij k (w t₀.succ)) ≤
          Submodule.comap (LinearMap.mul A K Rprod) (walkSpan (n + 1)) := by
        refine iSup_le fun k ↦ iSup_le fun hki ↦ iSup_le fun hkj ↦
          Submodule.mul_le.mpr fun u hu v hv ↦ Submodule.subset_span ?_
        let q : Fin (n + 2) := t₀.succ
        let w' : Fin (n + 3) → ι := fun s ↦ if h₁ : s.1 ≤ t₀.1 then w ⟨s.1, by omega⟩
          else if h₂ : s.1 = t₀.1 + 1 then k else w ⟨s.1 - 1, by omega⟩
        let x' : Fin (n + 2) → K := fun s ↦ if h₁ : s.1 < t₀.1 then x ⟨s.1, by omega⟩
          else if h₂ : s.1 = t₀.1 then u else if h₃ : s.1 = t₀.1 + 1 then v
          else x ⟨s.1 - 1, by omega⟩
        have hw'0 : w' 0 = w 0 := by dsimp [w']
        have hw'l : w' (Fin.last (n + 2)) = w (Fin.last (n + 1)) := by
          dsimp [w']; split_ifs <;> first | omega | rfl
        have hstep : ∀ t : Fin (n + 2),
            w' t.castSucc ≠ w' t.succ ∧ x' t ∈ Aij (w' t.castSucc) (w' t.succ) := fun t ↦ by
          rcases (by omega : t.1 < t₀.1 ∨ t.1 = t₀.1 ∨ t.1 = t₀.1 + 1 ∨ t₀.1 + 1 < t.1) with
            hlt | heq0 | heq1 | hgt
          · let s : Fin (n + 1) := ⟨t.1, by omega⟩
            rw [show w' t.castSucc = w s.castSucc by dsimp [w']; split_ifs <;> first | omega | rfl,
              show w' t.succ = w s.succ by dsimp [w']; split_ifs <;> first | omega | rfl,
              show x' t = x s by dsimp [x']; split_ifs; rfl]
            exact ⟨hwne s, hx s⟩
          · rw [show w' t.castSucc = w t₀.castSucc by
                dsimp [w']; split_ifs <;>
                  first | omega | exact congrArg w (Fin.ext (by simp [heq0])),
              show w' t.succ = k by dsimp [w']; split_ifs <;> first | omega | rfl,
              show x' t = u by dsimp [x']; split_ifs <;> first | omega | rfl]
            exact ⟨hki.symm, hu⟩
          · rw [show w' t.castSucc = k by dsimp [w']; split_ifs <;> first | omega | rfl,
              show w' t.succ = w t₀.succ by
                dsimp [w']; split_ifs <;>
                  first | omega | exact congrArg w (Fin.ext (by simp [heq1])),
              show x' t = v by dsimp [x']; split_ifs <;> first | omega | rfl]
            exact ⟨hkj, hv⟩
          · let s : Fin (n + 1) := ⟨t.1 - 1, by omega⟩
            rw [show w' t.castSucc = w s.castSucc by dsimp [w']; split_ifs <;> first | omega | rfl,
              show w' t.succ = w s.succ by dsimp [w']; split_ifs <;>
                first | omega | exact congrArg w (Fin.ext (by simp [s]; omega)),
              show x' t = x s by dsimp [x']; split_ifs <;> first | omega | rfl]
            exact ⟨hwne s, hx s⟩
        refine ⟨w', x', hw'0 ▸ hw0, hw'l ▸ hwl, fun t ↦ (hstep t).1, fun t ↦ (hstep t).2, ?_⟩
        change Rprod * (u * v) = ∏ t : Fin (n + 2), x' t
        rw [Fin.prod_univ_succAbove x' q]
        have hq_val : x' q = v := by dsimp [x', q]; split_ifs <;> first | omega | rfl
        have hsucc_val : ∀ j : Fin (n + 1),
            x' (q.succAbove j) = if j = t₀ then u else x j := fun j ↦ by
          by_cases hj : j = t₀
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
            have hqa : (q.succAbove j).1 = t₀.1 := by simp [q, hj, Fin.succAbove]
            dsimp only [x']; simp only [hqa]; split_ifs <;> first | omega | rfl
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj]
            rcases lt_or_gt_of_ne hj with hlt | hgt
            · have hqa : (q.succAbove j).1 = j.1 := by
                rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [q, Fin.lt_def]; omega)]; rfl
              dsimp only [x']; simp only [hqa]; split_ifs <;> first | omega | rfl
            · have hqa : (q.succAbove j).1 = j.1 + 1 := by
                rw [Fin.succAbove_of_le_castSucc _ _ (by simp [q, Fin.le_def]; omega)]; rfl
              dsimp only [x']; simp only [hqa]
              split_ifs <;> first | omega | exact congrArg x (Fin.ext (by simp))
        have hprod_j : ∏ j : Fin (n + 1), x' (q.succAbove j) = u * Rprod := by
          simp_rw [hsucc_val]; rw [Fin.prod_univ_succAbove _ t₀,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          congr 1; exact Finset.prod_congr rfl fun j _ ↦
            ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succAbove_ne t₀ j)
        rw [hq_val, hprod_j]; ring
      change ∏ t : Fin (n + 1), x t ∈ walkSpan (n + 1)
      rw [Fin.prod_univ_succAbove x t₀, mul_comm]; exact hle_P hc_mem
  have hS_le_IS : Scross ≤ I • Scross := by
    refine (hwalk_le (Fintype.card ι)).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨w, x, hw0, hwl, hwne, hx, rfl⟩
    exact walk_ge_card_mem_smul hdiag hmul hI_red Scross (Fintype.card ι + 1) (by omega) w hwne x
      hx fun y hy ↦ Submodule.mem_iSup_of_mem (w 0) (Submodule.mem_iSup_of_mem hw0
        (Submodule.mem_iSup_of_mem (w (Fin.last _)) (Submodule.mem_iSup_of_mem hwl hy)))
  have hS_fg : Scross.FG := Submodule.fg_iSup _ fun i ↦ Submodule.fg_iSup _ fun _ ↦
    Submodule.fg_iSup _ fun j ↦ Submodule.fg_iSup _ fun _ ↦ by
      rw [← Submodule.map_subtype_top (Aij i j)]; have := hfin i j
      exact (Module.Finite.fg_top (R := A) (M := Aij i j)).map (Aij i j).subtype
  have hAij_bot : ∀ i ∈ I₀, ∀ j ∈ J₀, Aij i j = ⊥ := fun i hi j hj ↦ eq_bot_iff.mpr fun x hx ↦
    (Submodule.eq_bot_of_le_smul_of_le_jacobson I Scross hS_fg hS_le_IS
      ((Ideal.jacobson_bot (R := A)).symm ▸ hI_jac)).le (Submodule.mem_iSup_of_mem i
      (Submodule.mem_iSup_of_mem hi
        (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj hx))))
  let W : Submodule K ((Σ i, d i) → K) :=
    { carrier := {v | ∀ i ∈ I₀, ∀ p : d i, v ⟨i, p⟩ = 0}
      zero_mem' _ _ _ := rfl, add_mem' ha hb i hi p := by simp [ha i hi p, hb i hi p]
      smul_mem' c _ hv i hi p := by simp [hv i hi p] }
  let W_mod : Submodule K[G] (multiBlockGMARep ρ).asModule :=
    { carrier := (multiBlockGMARep ρ).asModuleEquiv ⁻¹' W
      zero_mem' := W.zero_mem, add_mem' ha hb := W.add_mem ha hb
      smul_mem' r v hv := by
        induction r using MonoidAlgebra.induction_linear with
        | zero => simp
        | add r₁ r₂ hr₁ hr₂ => rw [add_smul]; exact W.add_mem hr₁ hr₂
        | single g c =>
          change (multiBlockGMARep ρ).asModuleEquiv (MonoidAlgebra.single g c • v) ∈ W
          rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
            LinearMap.smul_apply]
          refine W.smul_mem c fun i hi p ↦ ?_
          simp only [multiBlockGMARep_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
          refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
          rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ j) with hj | hj
          · rw [hv j hj q, mul_zero]
          · have hij_m :=
            (mem_multiBlockGMA_iff.mp (ρ g : multiBlockGMA d Aij hdiag hmul).2) i j p q
            rw [hAij_bot i hi j hj, Submodule.mem_bot] at hij_m; rw [hij_m, zero_mul] }
  have hirr' : IsSimpleModule K[G] (multiBlockGMARep ρ).asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule (multiBlockGMARep ρ)).mp hirr
  rcases eq_bot_or_eq_top W_mod with hbot | htop
  · obtain ⟨j₀, hj₀⟩ := hJ₀; obtain ⟨q₀⟩ := hk_ne j₀
    have hv0 : (multiBlockGMARep ρ).asModuleEquiv.symm (Pi.single ⟨j₀, q₀⟩ 1) ∈ W_mod := by
      change (multiBlockGMARep ρ).asModuleEquiv ((multiBlockGMARep ρ).asModuleEquiv.symm _) ∈ W
      rw [LinearEquiv.apply_symm_apply]; intro i hi p
      exact Pi.single_eq_of_ne (fun (h : (⟨i, p⟩ : Σ a, d a) = ⟨j₀, q₀⟩) ↦
        Finset.disjoint_left.mp hdisj hi (by rw [show i = j₀ from congrArg Sigma.fst h]; exact hj₀))
        1
    rw [hbot, Submodule.mem_bot] at hv0
    have h0 := congrArg (fun x ↦ (multiBlockGMARep ρ).asModuleEquiv x ⟨j₀, q₀⟩) hv0; simp at h0
  · obtain ⟨i₀, hi₀⟩ := hI₀; obtain ⟨p₀⟩ := hk_ne i₀
    have huW : (multiBlockGMARep ρ).asModuleEquiv.symm (Pi.single ⟨i₀, p₀⟩ (1 : K)) ∈ W_mod := by
      rw [htop]; trivial
    have h0 := huW i₀ hi₀ p₀; simp at h0

/-- Any acyclic binary relation `E` on a finite type `ι` admits a topological ordering
`σ : Fin (Fintype.card ι) ≃ ι` with `E (σ a) (σ b) → a < b`. -/
theorem exists_topologicalOrder_of_acyclic {ι : Type*} [Fintype ι] (E : ι → ι → Prop)
    (hacyc : ∀ i : ι, ¬ Relation.TransGen E i i) :
    ∃ σ : Fin (Fintype.card ι) ≃ ι, ∀ ⦃a b : Fin (Fintype.card ι)⦄, E (σ a) (σ b) → a < b := by
  obtain ⟨τ, hτ⟩ := (Digraph.isAcyclic_iff_exists_equiv_fin (D := ⟨E⟩)).mp
    (Digraph.isAcyclic_iff.mpr hacyc)
  exact ⟨τ.symm, fun a b hab ↦ by simpa using hτ hab⟩

/-- Mutual reachability under `E : ι → ι → Prop` (strongly connected component equivalence). -/
@[expose] def SameSCC {ι : Type*} (E : ι → ι → Prop) (i j : ι) : Prop :=
  Relation.ReflTransGen E i j ∧ Relation.ReflTransGen E j i

theorem sameSCC_iff {ι : Type*} (E : ι → ι → Prop) (i j : ι) :
    SameSCC E i j ↔ Relation.ReflTransGen E i j ∧ Relation.ReflTransGen E j i :=
  Iff.rfl

/-- Setoid of mutual reachability under `E`. -/
@[expose] def sameSCCSetoid {ι : Type*} (E : ι → ι → Prop) : Setoid ι where
  r := SameSCC E
  iseqv := ⟨fun _ ↦ ⟨.refl, .refl⟩, fun h ↦ ⟨h.2, h.1⟩, fun h₁ h₂ ↦ ⟨h₁.1.trans h₂.1,
    h₂.2.trans h₁.2⟩⟩

/-- Induced edge relation on strongly connected components `Quotient (sameSCCSetoid E)`. -/
@[expose] def CondensationAdj {ι : Type*} (E : ι → ι → Prop)
    (C₁ C₂ : Quotient (sameSCCSetoid E)) : Prop :=
  C₁ ≠ C₂ ∧ ∃ i j : ι, Quotient.mk _ i = C₁ ∧ Quotient.mk _ j = C₂ ∧ E i j

theorem condensationAdj_iff {ι : Type*} (E : ι → ι → Prop)
    (C₁ C₂ : Quotient (sameSCCSetoid E)) :
    CondensationAdj E C₁ C₂ ↔
      C₁ ≠ C₂ ∧ ∃ i j : ι, Quotient.mk _ i = C₁ ∧ Quotient.mk _ j = C₂ ∧ E i j :=
  Iff.rfl

private def sccEquiv {ι : Type*} (E : ι → ι → Prop) :
    Quotient (sameSCCSetoid E) ≃ @Quiver.StronglyConnectedComponent ι ⟨(Digraph.mk E).AdjHom⟩ :=
  { toFun := Quotient.lift (@Quiver.StronglyConnectedComponent.mk ι ⟨(Digraph.mk E).AdjHom⟩)
      fun _ _ h ↦ (Digraph.stronglyConnectedComponent_mk_eq_mk_iff).mpr h
    invFun := Quotient.lift (Quotient.mk (sameSCCSetoid E))
      fun _ _ h ↦ Quotient.sound ((Digraph.stronglyConnectedComponent_mk_eq_mk_iff
        (D := Digraph.mk E)).mp (Quotient.sound h))
    left_inv C := Quotient.inductionOn C fun _ ↦ rfl
    right_inv C := Quotient.inductionOn C fun _ ↦ rfl }

/-- The condensation relation on strongly connected components is acyclic. -/
theorem sameSCC_condensation_acyclic {ι : Type*} (E : ι → ι → Prop)
    (C : Quotient (sameSCCSetoid E)) : ¬ Relation.TransGen (CondensationAdj E) C C := by
  let D : Digraph ι := ⟨E⟩
  have hhom : ∀ {A B}, CondensationAdj E A B →
      D.condensation.Adj (sccEquiv E A) (sccEquiv E B) := fun ⟨hne, i, j, h1, h2, hij⟩ ↦ by
    rw [← h1, ← h2] at hne ⊢
    exact (Digraph.condensation_adj D _ _).mpr
      ⟨fun hq ↦ hne ((sccEquiv E).injective hq), i, j, rfl, rfl, hij⟩
  intro hcycle
  have htr : ∀ {A B}, Relation.TransGen (CondensationAdj E) A B →
      Relation.TransGen D.condensation.Adj (sccEquiv E A) (sccEquiv E B) := by
    intro A B h; induction h with
    | single h1 => exact Relation.TransGen.single (hhom h1)
    | tail _ h2 ih => exact ih.tail (hhom h2)
  exact (Digraph.isAcyclic_condensation D).not_transGen_self (sccEquiv E C) (htr hcycle)

/-- **Dynamic Block Ordering via Condensation**: on finite `ι`, quotienting by `SameSCC E`
yields a finite acyclic condensation admitting a topological ordering of SCCs. -/
theorem exists_dynamicSCCOrder {ι : Type*} [Finite ι] (E : ι → ι → Prop) :
    ∃ σ : Fin (Nat.card (Quotient (sameSCCSetoid E))) ≃ Quotient (sameSCCSetoid E),
      ∀ ⦃a b : Fin (Nat.card (Quotient (sameSCCSetoid E)))⦄,
        CondensationAdj E (σ a) (σ b) → a < b := by
  classical
  have : Finite (Quotient (sameSCCSetoid E)) := Quotient.finite _
  let instF := Fintype.ofFinite (Quotient (sameSCCSetoid E))
  obtain ⟨σ, hσ⟩ := @exists_topologicalOrder_of_acyclic _ instF (CondensationAdj E)
    (sameSCC_condensation_acyclic E)
  exact ⟨(Fin.castOrderIso (@Fintype.card_eq_nat_card _ instF)).toEquiv.symm.trans σ,
    fun a b hab ↦ hσ hab⟩

end PartitionAndDynamicOrdering

/-! ### 2. Worked generically irreducible 3-block witness over `ℤ_{(3)} ⊂ ℚ` -/

section ThreeAdicIrredWitness

/-- Prime ideal `(3) ⊂ ℤ`. -/
@[expose] def threePrimeIdeal : Ideal ℤ := Ideal.span {(3 : ℤ)}

theorem threePrimeIdeal_isPrime : threePrimeIdeal.IsPrime :=
  (Ideal.span_singleton_prime (by decide)).mpr Int.prime_three

scoped instance instThreePrimeIdealIsPrime : threePrimeIdeal.IsPrime := threePrimeIdeal_isPrime

/-- Localization `ℤ_{(3)}` at the prime `(3)`. -/
abbrev ThreeAdicDVR : Type := Localization.AtPrime threePrimeIdeal

/-- Canonical `ℤ_{(3)}`-algebra structure on `ℚ`. -/
noncomputable scoped instance instAlgebraThreeAdicDVRRat : Algebra ThreeAdicDVR ℚ :=
  RingHom.toAlgebra <| IsLocalization.lift (M := threePrimeIdeal.primeCompl) (g := algebraMap ℤ ℚ)
    fun ⟨y, hy⟩ ↦ IsUnit.mk0 (y : ℚ) (Int.cast_ne_zero.mpr fun h0 ↦
      hy (show y ∈ threePrimeIdeal from h0 ▸ threePrimeIdeal.zero_mem))

private lemma algebraMap_threeAdic_int (z : ℤ) :
    algebraMap ThreeAdicDVR ℚ (algebraMap ℤ ThreeAdicDVR z) = (z : ℚ) :=
  IsLocalization.lift_eq _ z

theorem threeAdic_inj : Function.Injective (algebraMap ThreeAdicDVR ℚ) := by
  rw [injective_iff_map_eq_zero]; intro x hx
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (S := ThreeAdicDVR)
    threePrimeIdeal.primeCompl x
  change IsLocalization.lift _ (IsLocalization.mk' ThreeAdicDVR a s) = 0 at hx
  rw [IsLocalization.lift_mk'] at hx
  have ha : a = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp hx).resolve_right (Units.ne_zero _))
  subst ha; simp [IsLocalization.mk'_zero]

theorem threeAdic_isDVR : IsDiscreteValuationRing ThreeAdicDVR := by
  have hP : threePrimeIdeal ≠ ⊥ := by
    intro h; have h3 : (3 : ℤ) ∈ threePrimeIdeal := Ideal.subset_span rfl
    rw [h, Submodule.mem_bot] at h3; revert h3; decide
  have : IsDomain ThreeAdicDVR := IsLocalization.isDomain_of_le_nonZeroDivisors ThreeAdicDVR
    fun x hx ↦ mem_nonZeroDivisors_of_ne_zero fun h0 ↦
      Ideal.mem_primeCompl_iff.mp hx (h0 ▸ threePrimeIdeal.zero_mem)
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ hP ThreeAdicDVR

private lemma threeAdic_span_mul_le (a b c : ℕ) (h : c ≤ a + b) :
    Submodule.span ThreeAdicDVR {(3 : ℚ) ^ a} * Submodule.span ThreeAdicDVR {(3 : ℚ) ^ b} ≤
      Submodule.span ThreeAdicDVR {(3 : ℚ) ^ c} := by
  rw [Submodule.mul_le]; intro u hu v hv
  obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp hv
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
  refine Submodule.mem_span_singleton.mpr ⟨r₁ * r₂ * algebraMap ℤ ThreeAdicDVR (3 ^ m), ?_⟩
  simp only [Algebra.smul_def, map_mul, map_pow, algebraMap_threeAdic_int, Int.cast_ofNat]
  calc (algebraMap ThreeAdicDVR ℚ r₁ * algebraMap ThreeAdicDVR ℚ r₂ * 3 ^ m) * 3 ^ c
      = (algebraMap ThreeAdicDVR ℚ r₁ * algebraMap ThreeAdicDVR ℚ r₂) * (3 ^ m * 3 ^ c) := by ring
    _ = (algebraMap ThreeAdicDVR ℚ r₁ * algebraMap ThreeAdicDVR ℚ r₂) * 3 ^ (a + b) := by
      rw [← pow_add, add_comm m c, ← hm]
    _ = (algebraMap ThreeAdicDVR ℚ r₁ * 3 ^ a) * (algebraMap ThreeAdicDVR ℚ r₂ * 3 ^ b) := by
      rw [pow_add]; ring

private lemma threeAdic_three_mem_maxIdeal :
    algebraMap ℤ ThreeAdicDVR 3 ∈ IsLocalRing.maximalIdeal ThreeAdicDVR := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal threePrimeIdeal ThreeAdicDVR]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)

private lemma threeAdic_span_le_maximalIdeal {Aij : Fin 3 → Fin 3 → Submodule ThreeAdicDVR ℚ}
    (i : Fin 3) (h3 : (⨆ (j : Fin 3) (_ : j ≠ i), Aij i j * Aij j i) ≤
      Submodule.span ThreeAdicDVR {(3 : ℚ)}) :
    blockReducibilityIdeal Aij i ≤ IsLocalRing.maximalIdeal ThreeAdicDVR := fun a ha ↦ by
  rw [mem_blockReducibilityIdeal_iff] at ha
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (h3 ha)
  have har : a = r * algebraMap ℤ ThreeAdicDVR 3 := threeAdic_inj (by
    rw [map_mul, algebraMap_threeAdic_int, Int.cast_ofNat]
    exact hr.symm.trans (Algebra.smul_def r (3 : ℚ)))
  rw [har]; exact Ideal.mul_mem_left _ r threeAdic_three_mem_maxIdeal

private noncomputable def offDiagUnit {Aij : Fin 3 → Fin 3 → Submodule ThreeAdicDVR ℚ}
    {hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap ThreeAdicDVR ℚ)}
    {hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k} {i j : Fin 3} (hij : i ≠ j)
    (b : Aij i j) : (multiBlockGMA threeBlockIdx Aij hdiag hmul)ˣ :=
  let s : multiBlockGMA threeBlockIdx Aij hdiag hmul := multiBlockSingle i j hij default default b
  have hs_sq : s * s = 0 := by
    apply Subtype.ext; ext ⟨u, _⟩ ⟨v, _⟩
    rw [Subalgebra.coe_mul, ZeroMemClass.coe_zero, Matrix.zero_apply, Matrix.mul_apply,
      Fintype.sum_sigma]
    exact Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      by_cases hw : w = j <;> simp [s, coe_multiBlockSingle, hw, hij.symm]
  ⟨1 + s, 1 - s,
    by rw [add_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, ← add_sub_assoc, sub_add_cancel,
      hs_sq, sub_zero],
    by rw [sub_mul, mul_add, mul_add, one_mul, mul_one, one_mul, hs_sq, add_zero,
      add_sub_cancel_right]⟩

/-- `Fin 3` `(1, 1, 1)` submodule matrix `A_{i,j} = 3^{|i - j|} ℤ_{(3)}` in `ℚ`. -/
@[expose] noncomputable def threeAdicSubmodules (i j : Fin 3) : Submodule ThreeAdicDVR ℚ :=
  Submodule.span ThreeAdicDVR {(3 : ℚ) ^ Int.natAbs ((i : ℤ) - j)}

theorem threeAdicSubmodules_diag (i : Fin 3) :
    threeAdicSubmodules i i = LinearMap.range (Algebra.linearMap ThreeAdicDVR ℚ) := by
  simp only [threeAdicSubmodules, sub_self, Int.natAbs_zero, pow_zero]
  ext x; simp only [Submodule.mem_span_singleton, LinearMap.mem_range, Algebra.linearMap_apply,
    Algebra.smul_def, mul_one]

theorem threeAdicSubmodules_mul (i j k : Fin 3) :
    threeAdicSubmodules i j * threeAdicSubmodules j k ≤ threeAdicSubmodules i k :=
  threeAdic_span_mul_le _ _ _
    (by simpa [sub_add_sub_cancel] using Int.natAbs_add_le ((i : ℤ) - j) ((j : ℤ) - k))

theorem threeAdicSubmodules_finite (i j : Fin 3) :
    Module.Finite ThreeAdicDVR (threeAdicSubmodules i j) :=
  Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_singleton _))

theorem threeAdic_totalReducibilityIdeal_le :
    totalReducibilityIdeal threeAdicSubmodules ≤ IsLocalRing.maximalIdeal ThreeAdicDVR := by
  rw [totalReducibilityIdeal_def]; refine iSup_le fun i ↦ threeAdic_span_le_maximalIdeal i ?_
  refine iSup_le fun j ↦ iSup_le fun hji ↦ ?_
  have h1 : 1 ≤ Int.natAbs ((i : ℤ) - j) + Int.natAbs ((j : ℤ) - i) := by
    have : (i : ℤ) ≠ j := fun h ↦ hji (Fin.ext (by omega)).symm; omega
  simpa [threeAdicSubmodules] using threeAdic_span_mul_le _ _ 1 h1

private lemma threeAdic_irred_of_sub {Aij : Fin 3 → Fin 3 → Submodule ThreeAdicDVR ℚ}
    (hdiag : ∀ i, Aij i i = LinearMap.range (Algebra.linearMap ThreeAdicDVR ℚ))
    (hmul : ∀ i j k, Aij i j * Aij j k ≤ Aij i k)
    (hne0 : ∀ i j : Fin 3, i ≠ j → ∃ c ∈ Aij i j, c ≠ 0) :
    let E := multiBlockGMA threeBlockIdx Aij hdiag hmul
    Representation.IsIrreducible (multiBlockGMARep (MonoidHom.id Eˣ)) := by
  intro E; let R := multiBlockGMARep (MonoidHom.id Eˣ)
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  have hnt : Nontrivial R.asModule :=
    ⟨⟨R.asModuleEquiv.symm (Pi.single ⟨0, default⟩ 1), 0, fun h ↦ by
      have h0 := congrArg (fun x ↦ R.asModuleEquiv x ⟨0, default⟩) h; simp at h0⟩⟩
  have hsub_nt : Nontrivial (Submodule ℚ[Eˣ] R.asModule) := inferInstance
  have : IsSimpleOrder (Submodule ℚ[Eˣ] R.asModule) :=
    @IsSimpleOrder.mk _ _ _ hsub_nt fun W ↦ by
      by_cases hbot : W = ⊥
      · exact Or.inl hbot
      · refine Or.inr (eq_top_iff.mpr fun z _ ↦ ?_)
        obtain ⟨w₀, hw₀W, hw₀ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
        let v₀ := R.asModuleEquiv w₀
        obtain ⟨⟨i₀, p₀⟩, hi₀⟩ := Function.ne_iff.mp (fun h ↦ hw₀ne
          (R.asModuleEquiv.injective (h.trans (map_zero _).symm)))
        have hp₀ : p₀ = default := Subsingleton.elim p₀ default; subst hp₀
        have hact1 : ∀ (a : ℚ) (u : R.asModule),
            R.asModuleEquiv (MonoidAlgebra.single (1 : Eˣ) a • u) = a • R.asModuleEquiv u :=
          fun a u ↦ by rw [Representation.asModuleEquiv_map_smul,
            Representation.asAlgebraHom_single,
            map_one, LinearMap.smul_apply, one_apply_eq_self]
        have hsingle_i₀ : R.asModuleEquiv.symm (Pi.single ⟨i₀, default⟩ 1) ∈ W := by
          let e := multiBlockIdem threeBlockIdx hdiag hmul i₀
          let ei : E := 1 - (2 : ThreeAdicDVR) • e
          have hei_sq : ei * ei = 1 := by
            have h2 : (2 : ThreeAdicDVR) • e * ((2 : ThreeAdicDVR) • e) =
              (4 : ThreeAdicDVR) • e := by
              rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← sq]
              dsimp only [e]; rw [multiBlockIdem_sq, smul_smul]; norm_num
            have h4 : (2 : ThreeAdicDVR) • e + (2 : ThreeAdicDVR) • e = (4 : ThreeAdicDVR) • e := by
              rw [← add_smul]; norm_num
            have hsub2 : (1 : E) - (2 : ThreeAdicDVR) • e -
                ((2 : ThreeAdicDVR) • e - (4 : ThreeAdicDVR) • e) =
                1 - ((2 : ThreeAdicDVR) • e + (2 : ThreeAdicDVR) • e) + (4 : ThreeAdicDVR) • e := by
              abel
            dsimp [ei]; rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, h2, hsub2, h4,
              sub_add_cancel]
          let ui : Eˣ := ⟨ei, ei, hei_sq, hei_sq⟩
          have hw1 := W.sub_mem (W.smul_mem (MonoidAlgebra.single (1 : Eˣ) (1 : ℚ)) hw₀W)
            (W.smul_mem (MonoidAlgebra.single ui (1 : ℚ)) hw₀W)
          have hv1 : R.asModuleEquiv (MonoidAlgebra.single (1 : Eˣ) (1 : ℚ) • w₀ -
              MonoidAlgebra.single ui (1 : ℚ) • w₀) =
              (2 * v₀ ⟨i₀, default⟩) • Pi.single ⟨i₀, default⟩ 1 := by
            rw [map_sub, hact1, one_smul, Representation.asModuleEquiv_map_smul,
              Representation.asAlgebraHom_single_one]
            ext ⟨j, q⟩; have hq : q = default := Subsingleton.elim q default; subst hq
            simp only [R, multiBlockGMARep_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              Pi.single_apply, Matrix.mulVec_apply, dotProduct, Fintype.sum_sigma]
            change v₀ ⟨j, default⟩ - ∑ k, ∑ r,
              (ei : Matrix (Σ a, threeBlockIdx a) (Σ a, threeBlockIdx a) ℚ) ⟨j, default⟩ ⟨k, r⟩ *
                v₀ ⟨k, r⟩ = _
            have hcoe : ∀ k r, (ei : Matrix (Σ a, threeBlockIdx a) (Σ a, threeBlockIdx a) ℚ)
                ⟨j, default⟩ ⟨k, r⟩ = if j = k then (if j = i₀ then -1 else 1) else 0 :=
                  fun k r ↦ by
              have hr : r = default := Subsingleton.elim r default; subst hr; dsimp [ei, e]
              simp only [Matrix.one_apply, coe_multiBlockIdem, Algebra.smul_def, map_ofNat]
              by_cases hjk : j = k
              · subst hjk; by_cases hji : j = i₀ <;> simp [hji]; norm_num
              · by_cases hji : j = i₀
                · subst hji; simp [hjk]
                · simp [hjk, hji, Sigma.ext_iff]
            simp_rw [hcoe]; rw [Finset.sum_eq_single j (fun k _ hk ↦ Finset.sum_eq_zero fun r _ ↦ by
                simp [hk.symm]) (by simp), Fintype.sum_unique]
            by_cases hji : j = i₀
            · subst hji; simp; ring
            · simp [hji, Sigma.ext_iff]
          have hmem := W.smul_mem (MonoidAlgebra.single (1 : Eˣ) ((2 * v₀ ⟨i₀, default⟩)⁻¹ : ℚ)) hw1
          rw [← R.asModuleEquiv.symm_apply_apply ((MonoidAlgebra.single (1 : Eˣ)
            (2 * v₀ ⟨i₀, default⟩)⁻¹) • _), hact1, hv1, smul_smul,
            inv_mul_cancel₀ (mul_ne_zero two_ne_zero hi₀), one_smul] at hmem
          exact hmem
        have hbasis : ∀ (i : Fin 3) (p : threeBlockIdx i),
            R.asModuleEquiv.symm (Pi.single ⟨i, p⟩ 1) ∈ W := fun i p ↦ by
          have hp : p = default := Subsingleton.elim p default; subst hp
          by_cases hii₀ : i = i₀
          · subst hii₀; exact hsingle_i₀
          · obtain ⟨c, hc, hc0⟩ := hne0 i i₀ hii₀
            let us := offDiagUnit (hdiag := hdiag) (hmul := hmul) hii₀ ⟨c, hc⟩
            let e_i₀ := R.asModuleEquiv.symm (Pi.single ⟨i₀, default⟩ (1 : ℚ))
            have hw2 := W.sub_mem (W.smul_mem (MonoidAlgebra.single us (1 : ℚ)) hsingle_i₀)
              (W.smul_mem (MonoidAlgebra.single (1 : Eˣ) (1 : ℚ)) hsingle_i₀)
            have hv2 : R.asModuleEquiv (MonoidAlgebra.single us (1 : ℚ) • e_i₀ -
                MonoidAlgebra.single (1 : Eˣ) (1 : ℚ) • e_i₀) = c • Pi.single ⟨i, default⟩ 1 := by
              rw [map_sub, hact1, one_smul, Representation.asModuleEquiv_map_smul,
                Representation.asAlgebraHom_single_one, LinearEquiv.apply_symm_apply]
              ext ⟨j, q⟩; have hq : q = default := Subsingleton.elim q default; subst hq
              simp only [R, multiBlockGMARep_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
                Pi.single_apply, Matrix.mulVec_apply, dotProduct, Fintype.sum_sigma]
              rw [Finset.sum_eq_single i₀ (fun w _ hw ↦ Finset.sum_eq_zero fun r _ ↦ by
                  have hr : r = default := Subsingleton.elim r default; subst hr
                  rw [ite_eq_right_iff.mpr fun (h : (⟨w, default⟩ : Σ a, threeBlockIdx a) =
                    ⟨i₀, default⟩) ↦ absurd (congrArg Sigma.fst h) hw, mul_zero])
                  (by simp), Fintype.sum_unique]
              simp only [Matrix.row_apply, MonoidHom.id_apply, Subalgebra.coe_one, us, offDiagUnit,
                Subalgebra.coe_add, Matrix.add_apply, Matrix.one_apply, coe_multiBlockSingle,
                ↓reduceIte, mul_one]
              by_cases hji : j = i <;> by_cases hji₀ : j = i₀ <;>
                simp [hii₀, hji, hji₀, Sigma.ext_iff, eq_comm]
            have hmem := W.smul_mem (MonoidAlgebra.single (1 : Eˣ) c⁻¹) hw2
            rw [← R.asModuleEquiv.symm_apply_apply ((MonoidAlgebra.single (1 : Eˣ) c⁻¹) • _),
              hact1, hv2, smul_smul, inv_mul_cancel₀ hc0, one_smul] at hmem
            exact hmem
        have hz_eq : z = ∑ idx : Σ i : Fin 3, threeBlockIdx i,
            MonoidAlgebra.single (1 : Eˣ) (R.asModuleEquiv z idx) •
              R.asModuleEquiv.symm (Pi.single idx 1) := by
          apply R.asModuleEquiv.injective; rw [map_sum]
          simp_rw [hact1, LinearEquiv.apply_symm_apply]
          ext idx'; simp [Finset.sum_apply, Pi.single_apply]
        rw [hz_eq]; exact Submodule.sum_mem _ fun ⟨i, p⟩ _ ↦ W.smul_mem _ (hbasis i p)
  exact ⟨⟩

theorem threeAdic_irred :
    let E := multiBlockGMA threeBlockIdx threeAdicSubmodules threeAdicSubmodules_diag
      threeAdicSubmodules_mul
    Representation.IsIrreducible (multiBlockGMARep (MonoidHom.id Eˣ)) :=
  threeAdic_irred_of_sub threeAdicSubmodules_diag threeAdicSubmodules_mul fun i j _ ↦
    ⟨_, Submodule.subset_span rfl, by positivity⟩

theorem threeAdic_02_subsingleton :
    Subsingleton (threeAdicSubmodules 0 2 ⧸ compositeSubmodule threeAdicSubmodules 0 2) := by
  refine Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun b _ ↦ ?_)
  rw [mem_compositeSubmodule_iff]
  have h9 : threeAdicSubmodules 0 2 ≤ threeAdicSubmodules 0 1 * threeAdicSubmodules 1 2 := by
    rw [threeAdicSubmodules, Submodule.span_le, Set.singleton_subset_iff]
    simpa [show Int.natAbs ((0 : Fin 3) - (2 : Fin 3) : ℤ) = 2 by decide,
      show (3 : ℚ) ^ 2 = 3 * 3 by norm_num] using Submodule.mul_mem_mul
      (show (3 : ℚ) ∈ threeAdicSubmodules 0 1 by simp [threeAdicSubmodules])
      (show (3 : ℚ) ∈ threeAdicSubmodules 1 2 by simp [threeAdicSubmodules])
  exact le_trans h9 (le_trans (le_iSup (fun _ : (1 : Fin 3) ≠ 2 ↦ _) (by decide))
    (le_trans (le_iSup (fun _ : (1 : Fin 3) ≠ 0 ↦ _) (by decide))
      (le_iSup (fun k : Fin 3 ↦ ⨆ (_ : k ≠ 0) (_ : k ≠ 2),
        threeAdicSubmodules 0 k * threeAdicSubmodules k 2) 1))) b.2

private lemma threeAdic_nontrivial_of_le {Aij : Fin 3 → Fin 3 → Submodule ThreeAdicDVR ℚ}
    {i j : Fin 3} (h3 : (3 : ℚ) ∈ Aij i j)
    (hcomp : (⨆ (k : Fin 3) (_ : k ≠ i) (_ : k ≠ j), Aij i k * Aij k j) ≤
      Submodule.span ThreeAdicDVR {(9 : ℚ)}) :
    Nontrivial (Aij i j ⧸ compositeSubmodule Aij i j) := by
  rw [Submodule.Quotient.nontrivial_iff, ne_eq, eq_top_iff]; intro htop
  have hmem := htop (by trivial : (⟨3, h3⟩ : Aij i j) ∈ ⊤)
  rw [mem_compositeSubmodule_iff] at hmem
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hcomp hmem)
  have h3_9 : (1 : ThreeAdicDVR) = 3 * r := threeAdic_inj (by
    have hmul3 : (3 : ℚ) = algebraMap ThreeAdicDVR ℚ r * 9 := by
      simpa [Algebra.smul_def] using hr.symm
    have h1 : (1 : ℚ) = algebraMap ThreeAdicDVR ℚ r * 3 := by linarith
    simpa [map_mul, map_ofNat] using h1.trans (mul_comm _ _))
  have h1mem : (1 : ThreeAdicDVR) ∈ IsLocalRing.maximalIdeal ThreeAdicDVR := by
    rw [h3_9]
    exact Ideal.mul_mem_right r _ (by simpa [map_ofNat] using threeAdic_three_mem_maxIdeal)
  exact (IsLocalRing.maximalIdeal.isMaximal ThreeAdicDVR).ne_top
    (Ideal.eq_top_of_isUnit_mem _ h1mem isUnit_one)

theorem threeAdic_01_nontrivial :
    Nontrivial (threeAdicSubmodules 0 1 ⧸ compositeSubmodule threeAdicSubmodules 0 1) := by
  refine threeAdic_nontrivial_of_le (by simp [threeAdicSubmodules])
    (iSup_le fun k ↦ iSup_le fun hk0 ↦ iSup_le fun hk1 ↦ ?_)
  have hk2 : k = 2 := by fin_cases k <;> simp_all
  subst hk2; simpa [threeAdicSubmodules, show (9 : ℚ) = 3 ^ 2 by norm_num] using
    threeAdic_span_mul_le 2 1 2 (by omega)

theorem threeAdic_12_nontrivial :
    Nontrivial (threeAdicSubmodules 1 2 ⧸ compositeSubmodule threeAdicSubmodules 1 2) := by
  refine threeAdic_nontrivial_of_le (by simp [threeAdicSubmodules])
    (iSup_le fun k ↦ iSup_le fun hk1 ↦ iSup_le fun hk2 ↦ ?_)
  have hk0 : k = 0 := by fin_cases k <;> simp_all
  subst hk0; simpa [threeAdicSubmodules, show (9 : ℚ) = 3 ^ 2 by norm_num] using
    threeAdic_span_mul_le 1 2 2 (by omega)

/-- Modified `Fin 3` `(1, 1, 1)` submodule matrix with `A'_{0,2} = 3ℤ_{(3)}` so
`J'_{0,2} = 9ℤ_{(3)} ⊊ 3ℤ_{(3)} = A'_{0,2}`. -/
@[expose] noncomputable def threeAdicModSubmodules (i j : Fin 3) : Submodule ThreeAdicDVR ℚ :=
  Submodule.span ThreeAdicDVR
    {(3 : ℚ) ^ (if i = 0 ∧ j = 2 then 1 else Int.natAbs ((i : ℤ) - j))}

theorem threeAdicModSubmodules_diag (i : Fin 3) :
    threeAdicModSubmodules i i = LinearMap.range (Algebra.linearMap ThreeAdicDVR ℚ) := by
  have hne : ¬ (i = 0 ∧ i = 2) := fun ⟨h0, h2⟩ ↦ absurd (h0.symm.trans h2) (by decide)
  simp only [threeAdicModSubmodules, ite_eq_right_iff.mpr fun h ↦ absurd h hne, sub_self,
    Int.natAbs_zero, pow_zero]
  ext x; simp only [Submodule.mem_span_singleton, LinearMap.mem_range, Algebra.linearMap_apply,
    Algebra.smul_def, mul_one]

theorem threeAdicModSubmodules_mul (i j k : Fin 3) :
    threeAdicModSubmodules i j * threeAdicModSubmodules j k ≤ threeAdicModSubmodules i k := by
  let e : Fin 3 → Fin 3 → ℕ := fun a b ↦ if a = 0 ∧ b = 2 then 1 else Int.natAbs ((a : ℤ) - b)
  have hall : ∀ a b c : Fin 3, e a c ≤ e a b + e b c := by decide
  exact threeAdic_span_mul_le _ _ _ (hall i j k)

private lemma threeAdicMod_blockRed_le (i : Fin 3) :
    blockReducibilityIdeal threeAdicModSubmodules i ≤ IsLocalRing.maximalIdeal ThreeAdicDVR := by
  refine threeAdic_span_le_maximalIdeal i (iSup_le fun j ↦ iSup_le fun hji ↦ ?_)
  let e : Fin 3 → Fin 3 → ℕ := fun x y ↦ if x = 0 ∧ y = 2 then 1 else Int.natAbs ((x : ℤ) - y)
  have hpos : ∀ a b : Fin 3, b ≠ a → 1 ≤ e a b + e b a := by decide
  simpa [threeAdicModSubmodules, e] using threeAdic_span_mul_le (e i j) (e j i) 1 (hpos i j hji)

private lemma threeAdicMod_exists_order3_hom :
    let m := IsLocalRing.maximalIdeal ThreeAdicDVR
    let S := ThreeAdicDVR ⧸ m
    ∃ φ : (threeAdicModSubmodules 0 2 ⧸ compositeSubmodule threeAdicModSubmodules 0 2) →ₗ[
        ThreeAdicDVR] S,
      φ ≠ 0 ∧ (3 : ℕ) • φ = 0 ∧ ∀ k : ℕ, 0 < k → k < 3 → k • φ ≠ 0 := by
  let m := IsLocalRing.maximalIdeal ThreeAdicDVR
  let S := ThreeAdicDVR ⧸ m
  have h3_mem : (3 : ℚ) ∈ threeAdicModSubmodules 0 2 := by simp [threeAdicModSubmodules]
  let e3 : ThreeAdicDVR ≃ₗ[ThreeAdicDVR] threeAdicModSubmodules 0 2 :=
    LinearEquiv.ofBijective
      { toFun r := ⟨r • (3 : ℚ), Submodule.smul_mem _ r h3_mem⟩
        map_add' r₁ r₂ := Subtype.ext (add_smul r₁ r₂ (3 : ℚ))
        map_smul' r₁ r₂ := Subtype.ext (by simp [smul_eq_mul, mul_smul]) }
      ⟨fun r₁ r₂ h ↦ threeAdic_inj (mul_right_cancel₀ (by norm_num : (3 : ℚ) ≠ 0)
        (by simpa [Algebra.smul_def] using congrArg Subtype.val h)),
       fun ⟨b, hb⟩ ↦ by
        simp only [threeAdicModSubmodules, and_self, ↓reduceIte, pow_one,
          Submodule.mem_span_singleton] at hb
        obtain ⟨r, hr⟩ := hb; exact ⟨r, Subtype.ext hr⟩⟩
  have hker_comp : ∀ x ∈ compositeSubmodule threeAdicModSubmodules 0 2, m.mkQ (e3.symm x) = 0 := by
    intro x hx; rw [mem_compositeSubmodule_iff] at hx
    have hle : (⨆ (k : Fin 3) (_ : k ≠ 0) (_ : k ≠ 2),
        threeAdicModSubmodules 0 k * threeAdicModSubmodules k 2) ≤
        Submodule.span ThreeAdicDVR {(9 : ℚ)} := by
      refine iSup_le fun k ↦ iSup_le fun hk0 ↦ iSup_le fun hk2 ↦ ?_
      have hk1 : k = 1 := by fin_cases k <;> simp_all
      subst hk1; simpa [threeAdicModSubmodules, show (9 : ℚ) = 3 ^ 2 by norm_num] using
        threeAdic_span_mul_le 1 1 2 (by decide)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hle hx)
    have hxe : x = e3 (r * algebraMap ℤ ThreeAdicDVR 3) := Subtype.ext (by
      change _ = (r * algebraMap ℤ ThreeAdicDVR 3) • (3 : ℚ)
      simp only [Algebra.smul_def, map_mul, algebraMap_threeAdic_int, Int.cast_ofNat]
      linarith [show (r • (9 : ℚ)) = algebraMap ThreeAdicDVR ℚ r * 9 from Algebra.smul_def r 9, hr])
    rw [hxe, e3.symm_apply_apply]; change Ideal.Quotient.mk m _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mul_mem_left _ r threeAdic_three_mem_maxIdeal
  let φ : (threeAdicModSubmodules 0 2 ⧸ compositeSubmodule threeAdicModSubmodules 0 2) →ₗ[
      ThreeAdicDVR] S := Submodule.liftQ _ (m.mkQ.comp e3.symm.toLinearMap) hker_comp
  let q₀ := Submodule.Quotient.mk (p := compositeSubmodule threeAdicModSubmodules 0 2)
    (⟨3, h3_mem⟩ : threeAdicModSubmodules 0 2)
  have hφq₀ : φ q₀ = (1 : S) := by
    have hq : (⟨3, h3_mem⟩ : threeAdicModSubmodules 0 2) = e3 1 :=
      Subtype.ext (by change (3 : ℚ) = (1 : ThreeAdicDVR) • (3 : ℚ); rw [one_smul])
    change m.mkQ (e3.symm ⟨3, h3_mem⟩) = (1 : S); rw [hq, e3.symm_apply_apply]; rfl
  have h1ne : (1 : S) ≠ 0 := fun h ↦ (IsLocalRing.maximalIdeal.isMaximal ThreeAdicDVR).ne_top
    ((Ideal.eq_top_iff_one m).mpr (Ideal.Quotient.eq_zero_iff_mem.mp h))
  refine ⟨φ, fun h0 ↦ h1ne (hφq₀.symm.trans (congrArg (· q₀) h0)), LinearMap.ext fun q ↦ by
    rw [LinearMap.smul_apply, LinearMap.zero_apply, nsmul_eq_mul,
      show ((3 : ℕ) : S) = Ideal.Quotient.mk m (algebraMap ℤ ThreeAdicDVR 3) by simp [map_ofNat],
      Ideal.Quotient.eq_zero_iff_mem.mpr threeAdic_three_mem_maxIdeal, zero_mul],
    fun k hk0 hk3 hk ↦ ?_⟩
  have hq := congrArg (fun ψ : _ →ₗ[ThreeAdicDVR] S ↦ ψ q₀) hk
  rw [LinearMap.smul_apply, hφq₀, LinearMap.zero_apply, nsmul_eq_mul, mul_one] at hq
  have hk_not : (k : ℤ) ∉ threePrimeIdeal := by
    rw [threePrimeIdeal, Ideal.mem_span_singleton]; omega
  exact (IsLocalRing.maximalIdeal.isMaximal ThreeAdicDVR).ne_top
    (Ideal.eq_top_of_isUnit_mem m (Ideal.Quotient.eq_zero_iff_mem.mp
      (show Ideal.Quotient.mk m ((k : ℕ) : ThreeAdicDVR) = 0 from by simpa [map_natCast] using hq))
      (by simpa using IsLocalization.map_units ThreeAdicDVR (⟨(k : ℤ), hk_not⟩ :
        threePrimeIdeal.primeCompl)))

theorem threeAdicMod_02_order_three :
    ∃ (G : Type) (_ : Group G)
      (ρ : G →* (multiBlockGMA threeBlockIdx threeAdicModSubmodules
        threeAdicModSubmodules_diag threeAdicModSubmodules_mul)ˣ)
      (hIi : blockReducibilityIdeal threeAdicModSubmodules 0 ≤
        IsLocalRing.maximalIdeal ThreeAdicDVR)
      (hIj : blockReducibilityIdeal threeAdicModSubmodules 2 ≤
        IsLocalRing.maximalIdeal ThreeAdicDVR)
      (hIS : ∀ r ∈ IsLocalRing.maximalIdeal ThreeAdicDVR,
        algebraMap ThreeAdicDVR (ThreeAdicDVR ⧸ IsLocalRing.maximalIdeal ThreeAdicDVR) r = 0),
      let S := ThreeAdicDVR ⧸ IsLocalRing.maximalIdeal ThreeAdicDVR
      ∃ c₃ ∈ Set.range (multiBlockGMACocycleClass S threeAdic_inj (by decide : (0 : Fin 3) ≠ 2)
        hIi hIj hIS ρ), c₃ ≠ 0 ∧ (3 : ℕ) • c₃ = 0 ∧ ∀ k : ℕ, 0 < k → k < 3 → k • c₃ ≠ 0 := by
  let E := multiBlockGMA threeBlockIdx threeAdicModSubmodules
    threeAdicModSubmodules_diag threeAdicModSubmodules_mul
  let m := IsLocalRing.maximalIdeal ThreeAdicDVR
  let hIi := threeAdicMod_blockRed_le 0; let hIj := threeAdicMod_blockRed_le 2
  have hIS : ∀ r ∈ m, algebraMap ThreeAdicDVR (ThreeAdicDVR ⧸ m) r = 0 :=
    fun r hr ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hr
  refine ⟨Eˣ, inferInstance, MonoidHom.id Eˣ, hIi, hIj, hIS, ?_⟩
  let S := ThreeAdicDVR ⧸ m
  obtain ⟨φ, hφne, h3φ, hkφ⟩ := threeAdicMod_exists_order3_hom
  have hinj_cls : Function.Injective (multiBlockGMACocycleClass S threeAdic_inj
      (by decide : (0 : Fin 3) ≠ 2) hIi hIj hIS (MonoidHom.id Eˣ)) := by
    refine multiBlockGMACocycleClass_injective_of_single_mem_range threeAdic_inj
      (by decide : (0 : Fin 3) ≠ 2) hIi hIj hIS (MonoidHom.id Eˣ) default default fun b ↦ ?_
    refine ⟨MonoidAlgebra.single (offDiagUnit (by decide : (0 : Fin 3) ≠ 2) b) 1 -
      MonoidAlgebra.single 1 1, ?_⟩
    rw [map_sub, MonoidAlgebra.lift_single, MonoidAlgebra.lift_single, one_smul, one_smul]
    exact add_sub_cancel_left 1 _
  refine ⟨_, ⟨φ, rfl⟩, fun h0 ↦ hφne (hinj_cls (h0.trans (map_zero _).symm)),
    by rw [← map_nsmul, h3φ, map_zero],
    fun k hk0 hk3 hk ↦ hkφ k hk0 hk3 (hinj_cls (by rw [map_nsmul, hk, map_zero]))⟩

/-- **Worked Generically Irreducible 3-Block (`Fin 3`, `(1, 1, 1)`) Witness** over `ℤ_{(3)} ⊂ ℚ`. -/
theorem irredThreeBlockWitness :
    IsDiscreteValuationRing ThreeAdicDVR ∧
    totalReducibilityIdeal threeAdicSubmodules ≤ IsLocalRing.maximalIdeal ThreeAdicDVR ∧
    (∀ i j : Fin 3, Module.Finite ThreeAdicDVR (threeAdicSubmodules i j)) ∧
    Representation.IsIrreducible (multiBlockGMARep (MonoidHom.id (multiBlockGMA threeBlockIdx
      threeAdicSubmodules threeAdicSubmodules_diag threeAdicSubmodules_mul)ˣ)) ∧
    Subsingleton (threeAdicSubmodules 0 2 ⧸ compositeSubmodule threeAdicSubmodules 0 2) ∧
    Nontrivial (threeAdicSubmodules 0 1 ⧸ compositeSubmodule threeAdicSubmodules 0 1) ∧
    Nontrivial (threeAdicSubmodules 1 2 ⧸ compositeSubmodule threeAdicSubmodules 1 2) :=
  ⟨threeAdic_isDVR, threeAdic_totalReducibilityIdeal_le, threeAdicSubmodules_finite,
    threeAdic_irred, threeAdic_02_subsingleton, threeAdic_01_nontrivial, threeAdic_12_nontrivial⟩

/-- Concrete instantiation of `exists_nonCompositeEdge_of_partition` on `threeAdicSubmodules`
for the partition `{0}` vs `{1, 2}`. -/
theorem threeAdic_partition_nonCompositeEdge :
    ∃ i ∈ ({0} : Finset (Fin 3)), ∃ j ∈ ({1, 2} : Finset (Fin 3)),
      nonCompositeEdge threeAdicSubmodules i j :=
  exists_nonCompositeEdge_of_partition (fun _ ↦ inferInstance) threeAdicSubmodules_finite
    (IsLocalRing.maximalIdeal ThreeAdicDVR) threeAdic_totalReducibilityIdeal_le
    (IsLocalRing.maximalIdeal_le_jacobson ⊥) (MonoidHom.id _) threeAdic_irred
    {0} {1, 2} (by decide) (by decide) ⟨0, by simp⟩ ⟨1, by simp⟩

/-- Concrete instantiation of `exists_dynamicSCCOrder` on the non-composite edge relation of
`threeAdicSubmodules`. -/
theorem threeAdic_dynamicSCCOrder :
    ∃ σ : Fin (Nat.card (Quotient (sameSCCSetoid (nonCompositeEdge threeAdicSubmodules)))) ≃
        Quotient (sameSCCSetoid (nonCompositeEdge threeAdicSubmodules)),
      ∀ ⦃a b⦄, CondensationAdj (nonCompositeEdge threeAdicSubmodules) (σ a) (σ b) → a < b :=
  exists_dynamicSCCOrder (nonCompositeEdge threeAdicSubmodules)

/-- Explicit multi-SCC (`3` strongly connected components) instantiation of `exists_dynamicSCCOrder`
on the upper-triangular `threeBlockSubmodules` GMA. -/
theorem threeBlock_multiSCC_dynamicOrder :
    (∀ i j : Fin 3, nonCompositeEdge threeBlockSubmodules i j ↔ i < j) ∧
      Nat.card (Quotient (sameSCCSetoid (nonCompositeEdge threeBlockSubmodules))) = 3 ∧
      ∃ σ : Fin 3 ≃ Quotient (sameSCCSetoid (nonCompositeEdge threeBlockSubmodules)),
        ∀ ⦃a b : Fin 3⦄,
          CondensationAdj (nonCompositeEdge threeBlockSubmodules) (σ a) (σ b) → a < b := by
  let E := nonCompositeEdge threeBlockSubmodules
  have hbot_mul : ∀ P : Submodule ℤ ℚ, (⊥ : Submodule ℤ ℚ) * P = ⊥ := fun P ↦
    eq_bot_iff.mpr (Submodule.mul_le.mpr fun a ha _ _ ↦ by
      rw [Submodule.mem_bot] at ha; rw [ha, zero_mul]; exact Submodule.zero_mem _)
  have hmul_bot : ∀ P : Submodule ℤ ℚ, P * (⊥ : Submodule ℤ ℚ) = ⊥ := fun P ↦
    eq_bot_iff.mpr (Submodule.mul_le.mpr fun _ _ b hb ↦ by
      rw [Submodule.mem_bot] at hb; rw [hb, mul_zero]; exact Submodule.zero_mem _)
  have h01 : Nontrivial (threeBlockSubmodules 0 1 ⧸ compositeSubmodule threeBlockSubmodules 0 1)
    := by
    have hcomp : compositeSubmodule threeBlockSubmodules 0 1 = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      rw [Submodule.mem_bot]; apply Subtype.ext; rw [mem_compositeSubmodule_iff] at hx
      have hsup : (⨆ (k : Fin 3) (_ : k ≠ 0) (_ : k ≠ 1),
          threeBlockSubmodules 0 k * threeBlockSubmodules k 1) = ⊥ :=
        eq_bot_iff.mpr (iSup_le fun k ↦ iSup_le fun hk0 ↦ iSup_le fun hk1 ↦ by
          fin_cases k
          · exact absurd rfl hk0
          · exact absurd rfl hk1
          · change threeBlockSubmodules 0 2 * threeBlockSubmodules 2 1 ≤ ⊥
            rw [show threeBlockSubmodules 2 1 = ⊥ from rfl, hmul_bot])
      rw [hsup, Submodule.mem_bot] at hx; exact hx
    rw [Submodule.Quotient.nontrivial_iff, ne_eq, hcomp, eq_top_iff]; intro htop
    have h2 : (2 : ℚ) ∈ threeBlockSubmodules 0 1 := Submodule.subset_span rfl
    have h0 : (⟨2, h2⟩ : threeBlockSubmodules 0 1) ∈ (⊥ : Submodule ℤ _) := htop trivial
    rw [Submodule.mem_bot] at h0
    have h0' := congrArg Subtype.val h0; norm_num at h0'
  have h12 : Nontrivial (threeBlockSubmodules 1 2 ⧸ compositeSubmodule threeBlockSubmodules 1 2)
    := by
    have hcomp : compositeSubmodule threeBlockSubmodules 1 2 = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      rw [Submodule.mem_bot]; apply Subtype.ext; rw [mem_compositeSubmodule_iff] at hx
      have hsup : (⨆ (k : Fin 3) (_ : k ≠ 1) (_ : k ≠ 2),
          threeBlockSubmodules 1 k * threeBlockSubmodules k 2) = ⊥ :=
        eq_bot_iff.mpr (iSup_le fun k ↦ iSup_le fun hk1 ↦ iSup_le fun hk2 ↦ by
          fin_cases k
          · change threeBlockSubmodules 1 0 * threeBlockSubmodules 0 2 ≤ ⊥
            rw [show threeBlockSubmodules 1 0 = ⊥ from rfl, hbot_mul]
          · exact absurd rfl hk1
          · exact absurd rfl hk2)
      rw [hsup, Submodule.mem_bot] at hx; exact hx
    rw [Submodule.Quotient.nontrivial_iff, ne_eq, hcomp, eq_top_iff]; intro htop
    have h3 : (3 : ℚ) ∈ threeBlockSubmodules 1 2 := Submodule.subset_span rfl
    have h0 : (⟨3, h3⟩ : threeBlockSubmodules 1 2) ∈ (⊥ : Submodule ℤ _) := htop trivial
    rw [Submodule.mem_bot] at h0
    have h0' := congrArg Subtype.val h0; norm_num at h0'
  have h02 : Nontrivial (threeBlockSubmodules 0 2 ⧸ compositeSubmodule threeBlockSubmodules 0 2)
    := by
    rw [Submodule.Quotient.nontrivial_iff, ne_eq, eq_top_iff]; intro htop
    have h1 : (1 : ℚ) ∈ threeBlockSubmodules 0 2 := ⟨1, by simp⟩
    have hm := htop (by trivial : (⟨1, h1⟩ : threeBlockSubmodules 0 2) ∈ ⊤)
    rw [mem_compositeSubmodule_iff] at hm
    have hle : (⨆ (k : Fin 3) (_ : k ≠ 0) (_ : k ≠ 2),
        threeBlockSubmodules 0 k * threeBlockSubmodules k 2) ≤ Submodule.span ℤ {(6 : ℚ)} :=
      iSup_le fun k ↦ iSup_le fun hk0 ↦ iSup_le fun hk2 ↦ by
        fin_cases k
        · exact absurd rfl hk0
        · rw [Submodule.mul_le]; intro a ha b hb
          obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.mp ha
          obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp hb
          exact Submodule.mem_span_singleton.mpr ⟨x * y, by simp [zsmul_eq_mul]; ring⟩
        · exact absurd rfl hk2
    obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp (hle hm)
    simp only [zsmul_eq_mul] at hz
    have : z * 6 = 1 := Int.cast_injective (α := ℚ) (by push_cast; linarith)
    omega
  have hE_lt : ∀ {i j : Fin 3}, E i j → i < j := fun {i j} ⟨hij, hnt⟩ ↦ by
    have hsub : ∀ {a b : Fin 3}, threeBlockSubmodules a b = ⊥ → ¬ E a b :=
      fun hbot ⟨_, hnt'⟩ ↦ by
        have htop : compositeSubmodule threeBlockSubmodules _ _ = ⊤ := eq_top_iff.mpr fun x _ ↦ by
          have hx : x = 0 := Subtype.ext ((Submodule.mem_bot ℤ).mp (by rw [← hbot]; exact x.2))
          rw [hx]; exact Submodule.zero_mem _
        exact (not_nontrivial_iff_subsingleton.mpr
          (Submodule.Quotient.subsingleton_iff.mpr htop)) hnt'
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | decide | exact absurd ⟨hij, hnt⟩ (hsub rfl)
  have hE_iff : ∀ i j : Fin 3, E i j ↔ i < j := fun i j ↦
    ⟨fun h ↦ hE_lt h, fun h ↦ by
      fin_cases i <;> fin_cases j <;> first
        | exact absurd h (by decide)
        | exact ⟨by decide, h01⟩
        | exact ⟨by decide, h02⟩
        | exact ⟨by decide, h12⟩⟩
  have hreach_le : ∀ {i j : Fin 3}, Relation.ReflTransGen E i j → i ≤ j := fun h ↦ by
    induction h with
    | refl => exact le_rfl
    | tail _ hbc ih => exact ih.trans (le_of_lt (hE_lt hbc))
  let e : Fin 3 ≃ Quotient (sameSCCSetoid E) := Equiv.ofBijective (Quotient.mk (sameSCCSetoid E))
    ⟨fun a b h ↦ le_antisymm (hreach_le (Quotient.exact h).1) (hreach_le (Quotient.exact h).2),
     Quotient.mk_surjective⟩
  have hcard : Nat.card (Quotient (sameSCCSetoid E)) = 3 :=
    (Nat.card_congr e.symm).trans (by simp)
  obtain ⟨σ, hσ⟩ := exists_dynamicSCCOrder E
  exact ⟨hE_iff, hcard, (Fin.castOrderIso hcard.symm).toEquiv.trans σ, fun a b hab ↦ hσ hab⟩

end ThreeAdicIrredWitness

end GaloisDeformation

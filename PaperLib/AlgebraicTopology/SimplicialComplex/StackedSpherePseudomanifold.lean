/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import PaperLib.AlgebraicTopology.SimplicialComplex.SimplicialCircuit

import Mathlib.Tactic.Tauto

/-!
# Stacked Spheres, Simplicial Pseudomanifold Circuits, and Cycle Decomposition

This module develops standard sphere complexes (`completeComplexOn`, `completeComplex`,
`octahedralComplex`), single-facet stellar subdivision (`barycentricSubdivision`) and stacked
$k$-spheres (`IsStackedSphere`), $M$-connectivity (`IsMConnected`), the bridge from closed strong
$k$-pseudomanifolds (`PreAbstractSimplicialComplex` and `AbstractSimplicialComplex`) to simplicial
$k$-circuits, and finite circuit decomposition of nonempty $k$-cycles.

## Main definitions

* `SimplicialMulticomplex.completeComplexOn`, `SimplicialMulticomplex.completeComplex`:
  the complete $k$-complex $\mathcal{K}_k$ on a $(k + 2)$-element finset or finite type.
* `SimplicialMulticomplex.octahedralComplex`:
  the $(k + 3)$-vertex $k$-dimensional bipyramid $S^0 * \partial\Delta^k$ on `Fin (k + 3)`
  (coinciding with the $1$-dimensional octahedral/cross-polytope $4$-cycle at $k = 1$; for
  $k \ge 2$ it has $k + 3$ vertices and $2(k + 1)$ facets rather than the $2(k + 1)$ vertices
  and $2^{k + 1}$ facets of the $k$-dimensional cross-polytope).
* `SimplicialMulticomplex.barycentricSubdivision`, `SimplicialMulticomplex.IsStackedSphere`:
  single-facet stellar subdivision (stacking move across a fresh vertex, rather than the full
  barycentric subdivision of a complex) and inductively defined stacked $k$-spheres.
* `SimplicialMulticomplex.IsMConnected`:
  $M$-connectivity of simple $k$-multicomplexes via common $k$-circuit sub-multicomplexes.
* `PreAbstractSimplicialComplex.toSimplicialMulticomplex`,
  `AbstractSimplicialComplex.toSimplicialMulticomplex`:
  extraction of the simple $k$-multicomplex of $k$-simplices from a finite simplicial complex.

## Main results

* `SimplicialMulticomplex.completeComplexOn_isCircuit`,
  `SimplicialMulticomplex.completeComplex_isCircuit`,
  `SimplicialMulticomplex.octahedralComplex_isCircuit`:
  complete complexes and the $(k + 3)$-vertex bipyramid `octahedralComplex` are simple
  $k$-circuits.
* `SimplicialMulticomplex.IsCircuit.barycentricSubdivision`,
  `SimplicialMulticomplex.IsStackedSphere.isCircuit`:
  single-facet stellar subdivision preserves simple $k$-circuits, and every stacked $k$-sphere is
  a simple $k$-circuit.
* `SimplicialMulticomplex.IsCircuit.isMConnected`:
  every simple $k$-circuit is $M$-connected.
* `SimplicialMulticomplex.exists_isCircuit_le_of_isCycle`,
  `SimplicialMulticomplex.isCycle_partition_into_circuits`:
  every nonempty $k$-cycle contains a $k$-circuit and decomposes as a nonempty multiset sum of
  $k$-circuits.
* `PreAbstractSimplicialComplex.isCircuit_of_isPseudomanifold`,
  `AbstractSimplicialComplex.isCircuit_of_isPseudomanifold`:
  the $k$-simplices of a nonempty finite closed strong $k$-pseudomanifold ($k \ge 1$) form a
  simplicial $k$-circuit.

## References

* B. Grünbaum, *Convex Polytopes*, 2nd ed., Graduate Texts in Mathematics, Springer-Verlag,
  New York, 2003, doi:10.1007/978-1-4613-0019-9.
* D. W. Walkup, *The lower bound conjecture for 3- and 4-manifolds*, Acta Mathematica 125
  (1970), 75–107, doi:10.1007/bf02392331.
* G. Kalai, *Rigidity and the lower bound theorem 1*, Inventiones Mathematicae 88 (1987),
  125–151, doi:10.1007/bf01405094.
* R. P. Stanley, *Combinatorics and Commutative Algebra*, 2nd ed., Birkhäuser Boston, 1996,
  doi:10.1007/b139094.
* D. N. Kozlov, *Combinatorial Algebraic Topology*, Algorithms and Computation in Mathematics,
  Springer-Verlag, Berlin, 2007, doi:10.1007/978-3-540-71962-5.
* J. R. Munkres, *Elements of Algebraic Topology*, CRC Press, 2018,
  doi:10.1201/9780429493911.

## Tags

simplicial complex, stacked sphere, bipyramid complex, pseudomanifold, simplicial circuit,
cycle decomposition, M-connectivity
-/

public section

namespace SimplicialMulticomplex

private lemma multiset_ne_zero_of_mem {α : Type*} {m : Multiset α} {x : α} (hx : x ∈ m) :
    m ≠ 0 := fun h ↦ Multiset.notMem_zero x (h ▸ hx)

private lemma subset_eq_erase_of_card {α : Type*} [DecidableEq α] {W σ : Finset α}
    (hσW : σ ⊆ W) (hcard : σ.card + 1 = W.card) : ∃ x ∈ W, σ = W.erase x := by
  have hsd : (W \ σ).card = 1 := by rw [Finset.card_sdiff_of_subset hσW]; omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsd
  obtain ⟨hxW, hxσ⟩ := Finset.mem_sdiff.mp (hx.symm ▸ Finset.mem_singleton_self x)
  exact ⟨x, hxW, Finset.eq_of_subset_of_card_le
    (fun y hy ↦ Finset.mem_erase.mpr ⟨fun h ↦ hxσ (h ▸ hy), hσW hy⟩)
    (by rw [Finset.card_erase_of_mem hxW]; omega)⟩

private lemma card_powersetCard_filter_subset {α : Type*} [DecidableEq α] {W F : Finset α}
    (hFW : F ⊆ W) (hcard : F.card + 2 = W.card) :
    ((W.powersetCard (F.card + 1)).filter (F ⊆ ·)).card = 2 := by
  have hdiff : (W \ F).card = 2 := by rw [Finset.card_sdiff_of_subset hFW]; omega
  obtain ⟨a, b, hab, hab_eq⟩ := Finset.card_eq_two.mp hdiff
  have haW : a ∈ W := (Finset.mem_sdiff.mp (hab_eq ▸ Finset.mem_insert_self a {b})).1
  have hset : (W.powersetCard (F.card + 1)).filter (F ⊆ ·) = {W.erase a, W.erase b} := by
    ext σ; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hσW, hσc⟩, hFσ⟩
      obtain ⟨x, hxW, rfl⟩ := subset_eq_erase_of_card hσW (by omega)
      have hx_sd : x ∈ W \ F :=
        Finset.mem_sdiff.mpr ⟨hxW, fun h ↦ Finset.notMem_erase x W (hFσ h)⟩
      rw [hab_eq, Finset.mem_insert, Finset.mem_singleton] at hx_sd
      rcases hx_sd with rfl | rfl <;> simp
    · have hm : ∀ z ∈ W \ F,
          (W.erase z ⊆ W ∧ (W.erase z).card = F.card + 1) ∧ F ⊆ W.erase z := fun z hz ↦ by
        obtain ⟨hzW, hzF⟩ := Finset.mem_sdiff.mp hz
        exact ⟨⟨Finset.erase_subset z W, by rw [Finset.card_erase_of_mem hzW]; omega⟩,
          fun y hy ↦ Finset.mem_erase.mpr ⟨fun h ↦ hzF (h ▸ hy), hFW hy⟩⟩
      rintro (rfl | rfl)
      · exact hm a (hab_eq ▸ Finset.mem_insert_self a {b})
      · exact hm b (hab_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  rw [hset, Finset.card_pair (fun h ↦ hab ((Finset.erase_inj W haW).mp h))]

private lemma card_inter_eq_of_subset {α : Type*} [DecidableEq α] {k : ℕ} {W σ₁ σ₂ : Finset α}
    (h1W : σ₁ ⊆ W) (h2W : σ₂ ⊆ W) (hW : W.card = k + 2)
    (h1c : σ₁.card = k + 1) (h2c : σ₂.card = k + 1) (hne : σ₁ ≠ σ₂) :
    (σ₁ ∩ σ₂).card = k := by
  have hle : (σ₁ ∪ σ₂).card ≤ k + 2 := hW ▸ Finset.card_le_card (Finset.union_subset h1W h2W)
  have hgt : k + 1 < (σ₁ ∪ σ₂).card := by
    by_contra hnot
    have hsub := Finset.eq_of_subset_of_card_le (Finset.subset_union_left : σ₁ ⊆ σ₁ ∪ σ₂)
      (by rw [h1c]; omega)
    exact hne (Finset.eq_of_subset_of_card_le
      (hsub ▸ (Finset.subset_union_right : σ₂ ⊆ σ₁ ∪ σ₂)) (by rw [h1c, h2c])).symm
  have hinter := Finset.card_union_add_card_inter σ₁ σ₂
  rw [h1c, h2c] at hinter; omega

section StandardSpheres

variable {ι : Type*} {k : ℕ}

private theorem isCircuit_of_ridgeConnected {ι : Type*} [DecidableEq ι] {k : ℕ}
    {S : SimplicialMulticomplex ι k} (hsimple : S.IsSimple) (hne : S.simplices ≠ 0)
    (hcyc : S.IsCycle)
    (hdeg : ∀ ⦃F : Finset ι⦄, F.card = k → (∃ σ ∈ S.simplices, F ⊆ σ) →
      (S.star F).simplices.card = 2)
    (hconn : ∀ σ₁ ∈ S.simplices, ∀ σ₂ ∈ S.simplices,
      Relation.ReflTransGen (fun τ₁ τ₂ ↦ τ₁ ∈ S.simplices ∧ τ₂ ∈ S.simplices ∧
        τ₁ ≠ τ₂ ∧ (τ₁ ∩ τ₂).card = k) σ₁ σ₂) :
    S.IsCircuit := by
  rw [isCircuit_iff]
  refine ⟨hcyc, hne, fun T hTS hTne hTcyc ↦ ?_⟩
  obtain ⟨σ₀, hσ₀T⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_pos.mpr hTne)
  have hall : ∀ σ ∈ S.simplices, σ ∈ T.simplices := fun σ hσS ↦ by
    induction hconn σ₀ (Multiset.mem_of_le hTS hσ₀T) σ hσS with
    | refl => exact hσ₀T
    | @tail τ₁ τ₂ _ hstep ih =>
      obtain ⟨hτ₁S, hτ₂S, _, hinter⟩ := hstep
      have hS_card : (S.star (τ₁ ∩ τ₂)).simplices.card = 2 :=
        hdeg hinter ⟨τ₁, hτ₁S, Finset.inter_subset_left⟩
      have hTF_le := star_mono hTS (τ₁ ∩ τ₂)
      have hTF_pos : 0 < (T.star (τ₁ ∩ τ₂)).simplices.card :=
        Multiset.card_pos.mpr (multiset_ne_zero_of_mem
          (mem_star_iff.mpr ⟨ih hτ₁S, Finset.inter_subset_left⟩))
      have hTF_le_two : (T.star (τ₁ ∩ τ₂)).simplices.card ≤ 2 :=
        (Multiset.card_le_card hTF_le).trans_eq hS_card
      obtain ⟨m, hm⟩ := isCycle_iff.mp hTcyc (τ₁ ∩ τ₂) hinter
      have hstar_eq : (T.star (τ₁ ∩ τ₂)).simplices = (S.star (τ₁ ∩ τ₂)).simplices :=
        Multiset.eq_of_le_of_card_le hTF_le (by rw [hS_card]; omega)
      exact (mem_star_iff.mp
        (hstar_eq ▸ mem_star_iff.mpr ⟨hτ₂S, Finset.inter_subset_right⟩)).1
  exact le_antisymm hTS (le_of_forall_mem hsimple hall)

/-- The complete $k$-complex $\mathcal{K}_k$ supported on a $(k + 2)$-element finset $W$. -/
def completeComplexOn (W : Finset ι) (_ : W.card = k + 2) :
    SimplicialMulticomplex ι k where
  simplices := (W.powersetCard (k + 1)).val
  card_eq _ hs := (Finset.mem_powersetCard.mp (Finset.mem_def.mp hs)).2

/-- Definitional unfolding of `SimplicialMulticomplex.completeComplexOn`. -/
theorem completeComplexOn_def (W : Finset ι) (hW : W.card = k + 2) :
    (completeComplexOn W hW).simplices = (W.powersetCard (k + 1)).val := by rfl

/-- Membership in `(completeComplexOn W hW).simplices`. -/
@[simp, grind =] theorem mem_completeComplexOn_iff {W : Finset ι}
    {hW : W.card = k + 2} {s : Finset ι} :
    s ∈ (completeComplexOn W hW).simplices ↔ s ⊆ W ∧ s.card = k + 1 := Finset.mem_powersetCard

/-- `completeComplexOn W hW` is simple. -/
theorem completeComplexOn_isSimple (W : Finset ι) (hW : W.card = k + 2) :
    (completeComplexOn W hW).IsSimple := isSimple_iff.mpr (Finset.nodup _)

private lemma card_star_completeComplexOn {W : Finset ι} (hW : W.card = k + 2)
    {F : Finset ι} (hFW : F ⊆ W) (hFcard : F.card = k) :
    ((completeComplexOn W hW).star F).simplices.card = 2 := by
  classical
  have hfin : ((completeComplexOn W hW).star F).simplices.toFinset =
      (W.powersetCard (F.card + 1)).filter (F ⊆ ·) := by
    ext σ
    simp only [Multiset.mem_toFinset, mem_star_iff, mem_completeComplexOn_iff,
      Finset.mem_filter, Finset.mem_powersetCard, hFcard]
  rw [← Multiset.toFinset_card_of_nodup
    (isSimple_iff.mp ((completeComplexOn_isSimple W hW).star F)), hfin]
  exact card_powersetCard_filter_subset hFW (by rw [hFcard, hW])

/-- `completeComplexOn W hW` is a $k$-cycle. -/
theorem completeComplexOn_isCycle (W : Finset ι) (hW : W.card = k + 2) :
    (completeComplexOn W hW).IsCycle := isCycle_iff.mpr fun F hFcard ↦ by
  by_cases hFW : F ⊆ W
  · rw [card_star_completeComplexOn hW hFW hFcard]; exact even_two
  · have h0 : ((completeComplexOn W hW).star F).simplices = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]; intro σ hσ
      rw [mem_star_iff, mem_completeComplexOn_iff] at hσ; exact hFW (hσ.2.trans hσ.1.1)
    rw [h0, Multiset.card_zero]; exact Even.zero

/-- `completeComplexOn W hW` is a $k$-circuit. -/
theorem completeComplexOn_isCircuit (W : Finset ι) (hW : W.card = k + 2) :
    (completeComplexOn W hW).IsCircuit := by
  classical
  have hne : (completeComplexOn W hW).simplices ≠ 0 := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
    exact multiset_ne_zero_of_mem (mem_completeComplexOn_iff.mpr
      ⟨Finset.erase_subset x W, by rw [Finset.card_erase_of_mem hx, hW]; omega⟩)
  refine isCircuit_of_ridgeConnected (completeComplexOn_isSimple W hW) hne
    (completeComplexOn_isCycle W hW) (fun F hF ⟨σ, hσ, hFσ⟩ ↦
      card_star_completeComplexOn hW (hFσ.trans (mem_completeComplexOn_iff.mp hσ).1) hF)
    (fun σ₁ hσ₁ σ₂ hσ₂ ↦ ?_)
  by_cases h12 : σ₁ = σ₂
  · exact h12 ▸ Relation.ReflTransGen.refl
  · obtain ⟨h1W, h1c⟩ := mem_completeComplexOn_iff.mp hσ₁
    obtain ⟨h2W, h2c⟩ := mem_completeComplexOn_iff.mp hσ₂
    exact Relation.ReflTransGen.single
      ⟨hσ₁, hσ₂, h12, card_inter_eq_of_subset h1W h2W hW h1c h2c h12⟩

/-- The complete $k$-complex $\mathcal{K}_k$ on a finite vertex type $\alpha$ of size $k + 2$. -/
def completeComplex (α : Type*) [Fintype α] (hcard : Fintype.card α = k + 2) :
    SimplicialMulticomplex α k := completeComplexOn Finset.univ (by simpa using hcard)

/-- Definitional unfolding of `SimplicialMulticomplex.completeComplex`. -/
theorem completeComplex_def (α : Type*) [Fintype α]
    (hcard : Fintype.card α = k + 2) :
    completeComplex α hcard = completeComplexOn Finset.univ (by simpa using hcard) := by rfl

/-- Membership in `(completeComplex α hcard).simplices`. -/
@[simp, grind =] theorem mem_completeComplex_iff {α : Type*} [Fintype α]
    {hcard : Fintype.card α = k + 2} {s : Finset α} :
    s ∈ (completeComplex α hcard).simplices ↔ s.card = k + 1 := by simp [completeComplex_def]

/-- `completeComplex α hcard` is simple. -/
theorem completeComplex_isSimple (α : Type*) [Fintype α]
    (hcard : Fintype.card α = k + 2) : (completeComplex α hcard).IsSimple :=
  completeComplexOn_isSimple _ _

/-- `completeComplex α hcard` is a $k$-cycle. -/
theorem completeComplex_isCycle (α : Type*) [Fintype α]
    (hcard : Fintype.card α = k + 2) : (completeComplex α hcard).IsCycle :=
  completeComplexOn_isCycle _ _

/-- `completeComplex α hcard` is a $k$-circuit. -/
theorem completeComplex_isCircuit (α : Type*) [Fintype α]
    (hcard : Fintype.card α = k + 2) : (completeComplex α hcard).IsCircuit :=
  completeComplexOn_isCircuit _ _

/-- The $(k + 3)$-vertex $k$-dimensional bipyramid $S^0 * \partial\Delta^k$ on `Fin (k + 3)`,
defined as the symmetric difference of two complete $k$-complexes omitting vertices `0` and `1`.
At $k = 1$ this coincides with the $4$-cycle (the $1$-dimensional cross-polytope / octahedral
complex); for $k \ge 2$ it has $k + 3$ vertices and $2(k + 1)$ facets rather than the $2(k + 1)$
vertices and $2^{k + 1}$ facets of the $k$-dimensional cross-polytope. -/
def octahedralComplex (k : ℕ) (_ : 1 ≤ k) : SimplicialMulticomplex (Fin (k + 3)) k :=
  (completeComplexOn (Finset.univ.erase (0 : Fin (k + 3))) (by simp)).symmDiff
    (completeComplexOn (Finset.univ.erase (1 : Fin (k + 3))) (by simp))

/-- Definitional unfolding of `SimplicialMulticomplex.octahedralComplex`. -/
theorem octahedralComplex_def (k : ℕ) (h1 : 1 ≤ k) :
    octahedralComplex k h1 =
      (completeComplexOn (Finset.univ.erase (0 : Fin (k + 3))) (by simp)).symmDiff
        (completeComplexOn (Finset.univ.erase (1 : Fin (k + 3))) (by simp)) := by rfl

/-- Membership characterization of `octahedralComplex k h1`. -/
@[simp, grind =] theorem mem_octahedralComplex_iff (k : ℕ) (h1 : 1 ≤ k)
    {s : Finset (Fin (k + 3))} : s ∈ (octahedralComplex k h1).simplices ↔
      s.card = k + 1 ∧ ((0 ∈ s ∧ 1 ∉ s) ∨ (1 ∈ s ∧ 0 ∉ s)) := by
  rw [octahedralComplex_def, mem_symmDiff_iff, mem_completeComplexOn_iff, mem_completeComplexOn_iff]
  have hsub0 : s ⊆ Finset.univ.erase (0 : Fin (k + 3)) ↔ 0 ∉ s := by simp [Finset.subset_iff]
  have hsub1 : s ⊆ Finset.univ.erase (1 : Fin (k + 3)) ↔ 1 ∉ s := by simp [Finset.subset_iff]
  rw [hsub0, hsub1]; tauto

/-- `octahedralComplex k h1` is simple. -/
theorem octahedralComplex_isSimple (k : ℕ) (h1 : 1 ≤ k) : (octahedralComplex k h1).IsSimple :=
  symmDiff_isSimple _ _

/-- `octahedralComplex k h1` is a $k$-cycle. -/
theorem octahedralComplex_isCycle (k : ℕ) (h1 : 1 ≤ k) : (octahedralComplex k h1).IsCycle :=
  IsCycle.symmDiff (completeComplexOn_isSimple _ _) (completeComplexOn_isSimple _ _)
    (completeComplexOn_isCycle _ _) (completeComplexOn_isCycle _ _)

private lemma card_star_octahedralComplex {k : ℕ} (h1 : 1 ≤ k)
    {F : Finset (Fin (k + 3))} (hF : F.card = k) (hnot : ¬ ((0 : Fin (k + 3)) ∈ F ∧ 1 ∈ F)) :
    ((octahedralComplex k h1).star F).simplices.card = 2 := by
  classical
  have hdiff : (Finset.univ \ F).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_fin, hF]; omega
  have h01 : (0 : Fin (k + 3)) ≠ 1 := Fin.zero_ne_one
  let cand : Finset (Fin (k + 3)) := (Finset.univ \ F).filter fun x ↦
    (0 ∈ insert x F ∧ 1 ∉ insert x F) ∨ (1 ∈ insert x F ∧ 0 ∉ insert x F)
  have hcand_card : cand.card = 2 := by
    have hcase : ∀ {a b : Fin (k + 3)}, a ≠ b → a ∈ F → b ∉ F →
        ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) → cand.card = 2 := by
      intro a b _ haF hbF hab01
      have hce : cand = (Finset.univ \ F).erase b := by
        ext x
        simp only [cand, Finset.mem_filter, Finset.mem_erase, Finset.mem_sdiff,
          Finset.mem_univ, true_and, Finset.mem_insert]
        rcases hab01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨fun ⟨hxF, h⟩ ↦ ⟨fun h1x ↦ ?_, hxF⟩,
            fun ⟨h1x, hxF⟩ ↦ ⟨hxF, Or.inl ⟨Or.inr haF, by simp [Ne.symm h1x, hbF]⟩⟩⟩
          rcases h with ⟨_, h1n⟩ | ⟨_, h0n⟩
          · exact h1n (Or.inl h1x.symm)
          · exact h0n (Or.inr haF)
        · refine ⟨fun ⟨hxF, h⟩ ↦ ⟨fun h0x ↦ ?_, hxF⟩,
            fun ⟨h0x, hxF⟩ ↦ ⟨hxF, Or.inr ⟨Or.inr haF, by simp [Ne.symm h0x, hbF]⟩⟩⟩
          rcases h with ⟨_, h1n⟩ | ⟨_, h0n⟩
          · exact h1n (Or.inr haF)
          · exact h0n (Or.inl h0x.symm)
      rw [hce, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbF⟩), hdiff]
    by_cases h0F : (0 : Fin (k + 3)) ∈ F
    · exact hcase h01 h0F (fun h ↦ hnot ⟨h0F, h⟩) (Or.inl ⟨rfl, rfl⟩)
    · by_cases h1F : (1 : Fin (k + 3)) ∈ F
      · exact hcase h01.symm h1F h0F (Or.inr ⟨rfl, rfl⟩)
      · have hce : cand = {0, 1} := by
          ext x
          simp only [cand, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hx ↦ ?_⟩
          · rcases h with ⟨rfl | h0, _⟩ | ⟨rfl | h1', _⟩
            · exact Or.inl rfl
            · exact (h0F h0).elim
            · exact Or.inr rfl
            · exact (h1F h1').elim
          · rcases hx with rfl | rfl
            · exact ⟨h0F, Or.inl ⟨Or.inl rfl, by simp [h1F]⟩⟩
            · exact ⟨h1F, Or.inr ⟨Or.inl rfl, by simp [h0F]⟩⟩
        rw [hce, Finset.card_pair h01]
  have himg : ((octahedralComplex k h1).star F).simplices.toFinset = cand.image (insert · F) := by
    ext σ
    simp only [Multiset.mem_toFinset, mem_star_iff, mem_octahedralComplex_iff, Finset.mem_image]
    constructor
    · rintro ⟨⟨hσc, h01σ⟩, hFσ⟩
      have hsd : (σ \ F).card = 1 := by rw [Finset.card_sdiff_of_subset hFσ, hσc, hF]; omega
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsd
      obtain ⟨hxσ, hxF⟩ := Finset.mem_sdiff.mp (hx.symm ▸ Finset.mem_singleton_self x)
      have hσ_eq : insert x F = σ := Finset.eq_of_subset_of_card_le
        (Finset.insert_subset_iff.mpr ⟨hxσ, hFσ⟩)
        (by rw [Finset.card_insert_of_notMem hxF, hF, hσc])
      exact ⟨x, Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxF⟩, hσ_eq ▸ h01σ⟩, hσ_eq⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨hx_sd, h01x⟩ := Finset.mem_filter.mp hx
      have hxF : x ∉ F := (Finset.mem_sdiff.mp hx_sd).2
      exact ⟨⟨by rw [Finset.card_insert_of_notMem hxF, hF], h01x⟩, Finset.subset_insert x F⟩
  have hinj : Set.InjOn (fun x ↦ insert x F) (cand : Set (Fin (k + 3))) := fun x hx y _ hxy ↦ by
    have hxF : x ∉ F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
    change insert x F = insert y F at hxy
    exact (Finset.mem_insert.mp (hxy ▸ Finset.mem_insert_self x F)).elim id (fun h ↦ (hxF h).elim)
  rw [← Multiset.toFinset_card_of_nodup
      (isSimple_iff.mp ((octahedralComplex_isSimple k h1).star F)), himg,
    Finset.card_image_of_injOn hinj, hcand_card]

/-- `octahedralComplex k h1` is a $k$-circuit for every $k \ge 1$. -/
theorem octahedralComplex_isCircuit (k : ℕ) (h1 : 1 ≤ k) : (octahedralComplex k h1).IsCircuit := by
  have h01 : (0 : Fin (k + 3)) ≠ 1 := Fin.zero_ne_one
  have h12 : (1 : Fin (k + 3)) ≠ 2 := Fin.ne_of_val_ne (by rw [Fin.val_one, Fin.val_two]; decide)
  have h02 : (0 : Fin (k + 3)) ≠ 2 := Fin.ne_of_val_ne (by rw [Fin.val_zero, Fin.val_two]; decide)
  -- Step 1: Establish nonemptiness and apply the ridge-connectivity circuit criterion.
  let base₀ : Finset (Fin (k + 3)) := (Finset.univ.erase 1).erase 2
  have hbase_mem : base₀ ∈ (octahedralComplex k h1).simplices :=
    (mem_octahedralComplex_iff k h1).mpr ⟨by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega,
      Or.inl ⟨by simp [base₀, h02, h01], by simp [base₀]⟩⟩
  refine isCircuit_of_ridgeConnected (octahedralComplex_isSimple k h1)
    (multiset_ne_zero_of_mem hbase_mem) (octahedralComplex_isCycle k h1)
    (fun F hF ⟨σ, hσ, hFσ⟩ ↦ card_star_octahedralComplex h1 hF fun ⟨h0, h1'⟩ ↦ by
      rcases (mem_octahedralComplex_iff k h1).mp hσ with ⟨_, (⟨_, h⟩ | ⟨_, h⟩)⟩ <;>
        exact h (hFσ (by assumption)))
    (fun σ₁ hσ₁ σ₂ hσ₂ ↦ ?_)
  let R := fun τ₁ τ₂ : Finset (Fin (k + 3)) ↦
    τ₁ ∈ (octahedralComplex k h1).simplices ∧ τ₂ ∈ (octahedralComplex k h1).simplices ∧
      τ₁ ≠ τ₂ ∧ (τ₁ ∩ τ₂).card = k
  -- Step 2: Simplices sharing the same pole (`0` or `1`) are ridge-adjacent in one step.
  have hconn_same : ∀ τ₁ ∈ (octahedralComplex k h1).simplices,
      ∀ τ₂ ∈ (octahedralComplex k h1).simplices,
      ((0 ∈ τ₁ ∧ 0 ∈ τ₂) ∨ (1 ∈ τ₁ ∧ 1 ∈ τ₂)) → Relation.ReflTransGen R τ₁ τ₂ := by
    intro τ₁ hτ₁ τ₂ hτ₂ hsame
    by_cases heq : τ₁ = τ₂
    · exact heq ▸ Relation.ReflTransGen.refl
    · obtain ⟨h1c, h01_1⟩ := (mem_octahedralComplex_iff k h1).mp hτ₁
      obtain ⟨h2c, h01_2⟩ := (mem_octahedralComplex_iff k h1).mp hτ₂
      have hsub_er : ∀ {a b : Fin (k + 3)} {τ : Finset (Fin (k + 3))},
          ((0 ∈ τ ∧ 1 ∉ τ) ∨ (1 ∈ τ ∧ 0 ∉ τ)) → (a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) →
          a ∈ τ → τ ⊆ Finset.univ.erase b := fun h01t hab haτ y hy ↦
        Finset.mem_erase.mpr ⟨by rintro rfl; rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases h01t with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h (by assumption), Finset.mem_univ _⟩
      obtain ⟨x, hx1, hx2⟩ : ∃ x, τ₁ ⊆ Finset.univ.erase x ∧ τ₂ ⊆ Finset.univ.erase x := by
        rcases hsame with ⟨h0_1, h0_2⟩ | ⟨h1_1, h1_2⟩
        · exact ⟨1, hsub_er h01_1 (Or.inl ⟨rfl, rfl⟩) h0_1, hsub_er h01_2 (Or.inl ⟨rfl, rfl⟩) h0_2⟩
        · exact ⟨0, hsub_er h01_1 (Or.inr ⟨rfl, rfl⟩) h1_1, hsub_er h01_2 (Or.inr ⟨rfl, rfl⟩) h1_2⟩
      exact Relation.ReflTransGen.single ⟨hτ₁, hτ₂, heq,
        card_inter_eq_of_subset hx1 hx2 (by simp) h1c h2c heq⟩
  -- Step 3: Swapping the antipodal poles `0` and `1` crosses hemispheres in one ridge step.
  have hflip : ∀ {a b : Fin (k + 3)} {τ : Finset (Fin (k + 3))}, a ≠ b → a ∈ τ → b ∉ τ →
      ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) → τ ∈ (octahedralComplex k h1).simplices →
      insert b (τ.erase a) ∈ (octahedralComplex k h1).simplices ∧ R τ (insert b (τ.erase a)) := by
    intro a b τ hab haτ hbτ hab01 hτ
    have hτc := ((mem_octahedralComplex_iff k h1).mp hτ).1
    let τ' := insert b (τ.erase a)
    have hτ'_mem : τ' ∈ (octahedralComplex k h1).simplices := (mem_octahedralComplex_iff k h1).mpr
      ⟨by rw [Finset.card_insert_of_notMem (fun h ↦ hbτ (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem haτ, hτc]; omega,
        by rcases hab01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
           · exact Or.inr ⟨Finset.mem_insert_self _ _, by simp [τ', hab]⟩
           · exact Or.inl ⟨Finset.mem_insert_self _ _, by simp [τ', hab]⟩⟩
    have hinter_eq : τ ∩ τ' = τ.erase a := by
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase, τ']
      exact ⟨fun ⟨hx, hx'⟩ ↦ hx'.elim (fun h ↦ (hbτ (h ▸ hx)).elim) id, fun hx ↦ ⟨hx.2, Or.inr hx⟩⟩
    exact ⟨hτ'_mem, hτ, hτ'_mem, fun heq ↦ hbτ (heq ▸ Finset.mem_insert_self _ _),
      by rw [hinter_eq, Finset.card_erase_of_mem haτ, hτc]; omega⟩
  obtain ⟨_, h01_1⟩ := (mem_octahedralComplex_iff k h1).mp hσ₁
  obtain ⟨_, h01_2⟩ := (mem_octahedralComplex_iff k h1).mp hσ₂
  rcases h01_1 with ⟨h0_1, h1n_1⟩ | ⟨h1_1, h0n_1⟩ <;>
    rcases h01_2 with ⟨h0_2, _⟩ | ⟨h1_2, _⟩
  · exact hconn_same σ₁ hσ₁ σ₂ hσ₂ (Or.inl ⟨h0_1, h0_2⟩)
  · obtain ⟨hτ', hstep⟩ := hflip h01 h0_1 h1n_1 (Or.inl ⟨rfl, rfl⟩) hσ₁
    exact Relation.ReflTransGen.head hstep
      (hconn_same _ hτ' σ₂ hσ₂ (Or.inr ⟨Finset.mem_insert_self _ _, h1_2⟩))
  · obtain ⟨hτ', hstep⟩ := hflip h01.symm h1_1 h0n_1 (Or.inr ⟨rfl, rfl⟩) hσ₁
    exact Relation.ReflTransGen.head hstep
      (hconn_same _ hτ' σ₂ hσ₂ (Or.inl ⟨Finset.mem_insert_self _ _, h0_2⟩))
  · exact hconn_same σ₁ hσ₁ σ₂ hσ₂ (Or.inr ⟨h1_1, h1_2⟩)

/-- Single-facet **stellar subdivision** (stacking move) of a simplex $U \in S$ across a fresh
vertex $v \notin V(S)$, given by $S \triangle \mathcal{K}_k(U \cup \{v\})$. This subdivides only
the single $k$-simplex $U$, rather than forming the full barycentric subdivision of $S$. -/
def barycentricSubdivision [DecidableEq ι] (S : SimplicialMulticomplex ι k)
    (U : Finset ι) (v : ι) (hv : v ∉ S.vertices) (hU : U ∈ S.simplices) :
    SimplicialMulticomplex ι k :=
  S.symmDiff (completeComplexOn (insert v U) (by
    rw [Finset.card_insert_of_notMem (fun h ↦ hv (mem_vertices_iff.mpr ⟨U, hU, h⟩)),
      S.card_eq U hU]))

/-- Definitional unfolding of `SimplicialMulticomplex.barycentricSubdivision`. -/
theorem barycentricSubdivision_def [DecidableEq ι] (S : SimplicialMulticomplex ι k)
    (U : Finset ι) (v : ι) (hv : v ∉ S.vertices) (hU : U ∈ S.simplices) :
    S.barycentricSubdivision U v hv hU = S.symmDiff (completeComplexOn (insert v U) (by
      rw [Finset.card_insert_of_notMem (fun h ↦ hv (mem_vertices_iff.mpr ⟨U, hU, h⟩)),
        S.card_eq U hU])) := by rfl

/-- `barycentricSubdivision` always produces a simple multicomplex. -/
theorem barycentricSubdivision_isSimple [DecidableEq ι] (S : SimplicialMulticomplex ι k)
    (U : Finset ι) (v : ι) (hv : v ∉ S.vertices) (hU : U ∈ S.simplices) :
    (S.barycentricSubdivision U v hv hU).IsSimple := symmDiff_isSimple _ _

/-- `barycentricSubdivision` preserves simple $k$-cycles. -/
theorem IsCycle.barycentricSubdivision [DecidableEq ι] {S : SimplicialMulticomplex ι k}
    (hSs : S.IsSimple) (hS : S.IsCycle)
    (U : Finset ι) (v : ι) (hv : v ∉ S.vertices) (hU : U ∈ S.simplices) :
    (S.barycentricSubdivision U v hv hU).IsCycle :=
  IsCycle.symmDiff hSs (completeComplexOn_isSimple _ _) hS (completeComplexOn_isCycle _ _)

/-- `barycentricSubdivision` preserves simple $k$-circuits. -/
theorem IsCircuit.barycentricSubdivision [DecidableEq ι] {S : SimplicialMulticomplex ι k}
    (hSs : S.IsSimple) (hS : S.IsCircuit)
    (U : Finset ι) (v : ι) (hv : v ∉ S.vertices) (hU : U ∈ S.simplices) :
    (S.barycentricSubdivision U v hv hU).IsCircuit := by
  classical
  -- Step 1: Set up the subdivision simplex `K` and prove `S'` is nonempty.
  have hvU : v ∉ U := fun h ↦ hv (mem_vertices_iff.mpr ⟨U, hU, h⟩)
  have hW : (insert v U).card = k + 2 := by rw [Finset.card_insert_of_notMem hvU, S.card_eq U hU]
  let K := completeComplexOn (insert v U) hW
  let S' := S.barycentricSubdivision U v hv hU
  have hU_in_K : U ∈ K.simplices :=
    mem_completeComplexOn_iff.mpr ⟨Finset.subset_insert v U, S.card_eq U hU⟩
  have hv_mem_K : ∀ s ∈ K.simplices, s = U ∨ v ∈ s := fun s hs ↦ by
    obtain ⟨hsW, hsc⟩ := mem_completeComplexOn_iff.mp hs
    by_cases hvs : v ∈ s
    · exact Or.inr hvs
    · exact Or.inl (Finset.eq_of_subset_of_card_le (fun x hx ↦
        (Finset.mem_insert.mp (hsW hx)).elim (fun h ↦ (hvs (h ▸ hx)).elim) id)
        (by rw [hsc, S.card_eq U hU]))
  have hS'_ne : S'.simplices ≠ 0 := by
    obtain ⟨x, hxU⟩ := Finset.card_pos.mp (by rw [S.card_eq U hU]; omega : 0 < U.card)
    have hτK : insert v (U.erase x) ∈ K.simplices := mem_completeComplexOn_iff.mpr
      ⟨Finset.insert_subset_insert v (Finset.erase_subset x U), by
        rw [Finset.card_insert_of_notMem (fun h ↦ hvU (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hxU, S.card_eq U hU]; omega⟩
    exact multiset_ne_zero_of_mem (by
      change insert v (U.erase x) ∈ (S.symmDiff K).simplices
      exact mem_symmDiff_iff.mpr (Or.inr ⟨hτK, fun h ↦
        hv (mem_vertices_iff.mpr ⟨_, h, Finset.mem_insert_self v _⟩)⟩))
  rw [isCircuit_iff]
  refine ⟨hS.isCycle.barycentricSubdivision hSs U v hv hU, hS'_ne, fun T hTS' hTne hTcyc ↦ ?_⟩
  have hTs : T.IsSimple := (symmDiff_isSimple S K).mono hTS'
  by_cases hT_new : ∃ s ∈ T.simplices, v ∈ s
  · -- Step 2: If `T` contains any new simplex incident to `v`, it contains all of them.
    obtain ⟨s₀, hs₀T, hvs₀⟩ := hT_new
    have hall_new : ∀ s ∈ K.simplices, v ∈ s → s ∈ T.simplices := fun s hsK hvs ↦ by
      by_cases hss₀ : s = s₀
      · exact hss₀ ▸ hs₀T
      · have hs₀K : s₀ ∈ K.simplices := by
          rcases mem_symmDiff_iff.mp (Multiset.mem_of_le hTS' hs₀T) with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact (hv (mem_vertices_iff.mpr ⟨s₀, h1, hvs₀⟩)).elim
          · exact h1
        let F := s₀ ∩ s
        obtain ⟨hs₀W, hs₀c⟩ := mem_completeComplexOn_iff.mp hs₀K
        obtain ⟨hsW, hsc⟩ := mem_completeComplexOn_iff.mp hsK
        have hFcard : F.card = k := card_inter_eq_of_subset hs₀W hsW hW hs₀c hsc (Ne.symm hss₀)
        have hvF : v ∈ F := Finset.mem_inter.mpr ⟨hvs₀, hvs⟩
        let P := ((insert v U).powersetCard (F.card + 1)).filter (F ⊆ ·)
        have hPcard : P.card = 2 :=
          card_powersetCard_filter_subset (Finset.inter_subset_left.trans hs₀W) (by omega)
        have hsub : (S'.star F).simplices.toFinset ⊆ P := fun τ hτ ↦ by
          rw [Multiset.mem_toFinset, mem_star_iff] at hτ
          have hτK : τ ∈ K.simplices := by
            rcases mem_symmDiff_iff.mp hτ.1 with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact (hv (mem_vertices_iff.mpr ⟨τ, h1, hτ.2 hvF⟩)).elim
            · exact h1
          obtain ⟨hτW, hτc⟩ := mem_completeComplexOn_iff.mp hτK
          exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hτW, by omega⟩, hτ.2⟩
        have hTF_pos : 0 < (T.star F).simplices.card := Multiset.card_pos.mpr
          (multiset_ne_zero_of_mem (mem_star_iff.mpr ⟨hs₀T, Finset.inter_subset_left⟩))
        have hTF_sub : (T.star F).simplices.toFinset ⊆ P := Finset.Subset.trans
          (fun x hx ↦ Multiset.mem_toFinset.mpr
            (Multiset.mem_of_le (star_mono hTS' F) (Multiset.mem_toFinset.mp hx))) hsub
        have hTF_le : (T.star F).simplices.card ≤ 2 := by
          rw [← Multiset.toFinset_card_of_nodup (isSimple_iff.mp (hTs.star F))]
          exact (Finset.card_le_card hTF_sub).trans_eq hPcard
        obtain ⟨m, hm⟩ := isCycle_iff.mp hTcyc F hFcard
        have hTF_two : (T.star F).simplices.card = 2 := by omega
        have hTF_fin : (T.star F).simplices.toFinset = P := Finset.eq_of_subset_of_card_le
          hTF_sub (by
            rw [Multiset.toFinset_card_of_nodup (isSimple_iff.mp (hTs.star F)),
              hTF_two, hPcard])
        have hsP : s ∈ P := Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨hsW, by omega⟩, Finset.inter_subset_right⟩
        exact (mem_star_iff.mp (Multiset.mem_toFinset.mp (hTF_fin ▸ hsP))).1
    -- Step 3: Cancel `K` by symmetric difference and invoke minimality of `S`.
    let T' := T.symmDiff K
    have hT'_le_S : T' ≤ S := le_of_forall_mem (symmDiff_isSimple T K) fun τ hτT' ↦ by
      rw [mem_symmDiff_iff] at hτT'
      rcases hτT' with ⟨hτT, hτnK⟩ | ⟨hτK, hτnT⟩
      · rcases mem_symmDiff_iff.mp (Multiset.mem_of_le hTS' hτT) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact h1
        · exact (hτnK h1).elim
      · exact (hv_mem_K τ hτK).elim (fun h ↦ h ▸ hU) (fun h ↦ (hτnT (hall_new τ hτK h)).elim)
    have hU_in_T' : U ∈ T'.simplices := mem_symmDiff_iff.mpr (Or.inr ⟨hU_in_K, fun hUT ↦ by
      have hUS' : U ∈ (S.symmDiff K).simplices := Multiset.mem_of_le hTS' hUT
      rw [mem_symmDiff_iff] at hUS'; tauto⟩)
    have hT'_eq : T' = S := hS.minimal hT'_le_S (multiset_ne_zero_of_mem hU_in_T')
      (IsCycle.symmDiff hTs (completeComplexOn_isSimple _ _) hTcyc (completeComplexOn_isCycle _ _))
    have hiff : ∀ τ, τ ∈ T.simplices ↔ τ ∈ S'.simplices := fun τ ↦ by
      have h1 : τ ∈ (T.symmDiff K).simplices ↔ τ ∈ S.simplices := by rw [← hT'_eq]
      change τ ∈ T.simplices ↔ τ ∈ (S.symmDiff K).simplices
      rw [mem_symmDiff_iff] at h1 ⊢; tauto
    exact le_antisymm hTS' (le_of_forall_mem (barycentricSubdivision_isSimple S U v hv hU)
      fun τ hτ ↦ (hiff τ).mpr hτ)
  · -- Step 4: If `T` avoids `v`, then `T ≤ S` forces `T = S`, contradicting `U ∉ S'`.
    push Not at hT_new
    have hT_le_S : T ≤ S := le_of_forall_mem hTs fun τ hτT ↦ by
      have hτS' : τ ∈ (S.symmDiff K).simplices := Multiset.mem_of_le hTS' hτT
      rcases mem_symmDiff_iff.mp hτS' with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · rcases hv_mem_K τ h1 with rfl | hvτ
        · rw [mem_symmDiff_iff] at hτS'; exfalso; tauto
        · exact (hT_new τ hτT hvτ).elim
    have hTeq : T = S := hS.minimal hT_le_S hTne hTcyc
    exfalso; have hUS' : U ∈ (S.symmDiff K).simplices := Multiset.mem_of_le hTS' (hTeq ▸ hU)
    rw [mem_symmDiff_iff] at hUS'; tauto

/-- A simple $k$-multicomplex is a **stacked $k$-sphere** if it is obtained from `completeComplex`
on `Fin (k + 2)` (via an embedding into $\iota$) by single-facet stellar subdivisions. -/
inductive IsStackedSphere {ι : Type*} [DecidableEq ι] {k : ℕ} : SimplicialMulticomplex ι k → Prop
  | base (e : Fin (k + 2) ↪ ι) :
      IsStackedSphere ((completeComplex (Fin (k + 2)) (Fintype.card_fin (k + 2))).mapEmb e)
  | subdiv {S : SimplicialMulticomplex ι k} (hS : IsStackedSphere S)
      (U : Finset ι) (v : ι) (hv : v ∉ S.vertices) (hU : U ∈ S.simplices) :
      IsStackedSphere (S.barycentricSubdivision U v hv hU)

/-- Every stacked $k$-sphere is simple. -/
theorem IsStackedSphere.isSimple [DecidableEq ι] {S : SimplicialMulticomplex ι k}
    (hS : S.IsStackedSphere) : S.IsSimple := by
  induction hS with
  | base e => exact (completeComplex_isSimple _ _).mapEmb e
  | subdiv _ U v hv hU _ => exact barycentricSubdivision_isSimple _ U v hv hU

/-- Every stacked $k$-sphere is a $k$-cycle. -/
theorem IsStackedSphere.isCycle [DecidableEq ι] {S : SimplicialMulticomplex ι k}
    (hS : S.IsStackedSphere) : S.IsCycle := by
  induction hS with
  | base e => exact (completeComplex_isCycle _ _).mapEmb e
  | subdiv h _ _ hv hU ih => exact ih.barycentricSubdivision h.isSimple _ _ hv hU

/-- Every stacked $k$-sphere is a $k$-circuit. -/
theorem IsStackedSphere.isCircuit [DecidableEq ι] {S : SimplicialMulticomplex ι k}
    (hS : S.IsStackedSphere) : S.IsCircuit := by
  induction hS with
  | base e => exact (completeComplex_isCircuit _ _).mapEmb e
  | subdiv h _ _ hv hU ih => exact ih.barycentricSubdivision h.isSimple _ _ hv hU

/-- A simple $k$-multicomplex $S$ is **$M$-connected** if it is nonempty and any two $k$-simplices
of $S$ lie in a common $k$-circuit sub-multicomplex $C \le S$. -/
def IsMConnected (S : SimplicialMulticomplex ι k) : Prop :=
  S.IsSimple ∧ S.simplices ≠ 0 ∧
    ∀ σ₁ ∈ S.simplices, ∀ σ₂ ∈ S.simplices,
      ∃ C ≤ S, C.IsCircuit ∧ σ₁ ∈ C.simplices ∧ σ₂ ∈ C.simplices

/-- Definitional unfolding of `SimplicialMulticomplex.IsMConnected`. -/
theorem isMConnected_def (S : SimplicialMulticomplex ι k) :
    S.IsMConnected = (S.IsSimple ∧ S.simplices ≠ 0 ∧ ∀ σ₁ ∈ S.simplices, ∀ σ₂ ∈ S.simplices,
      ∃ C ≤ S, C.IsCircuit ∧ σ₁ ∈ C.simplices ∧ σ₂ ∈ C.simplices) := by rfl

/-- Characterization of `SimplicialMulticomplex.IsMConnected`. -/
theorem isMConnected_iff {S : SimplicialMulticomplex ι k} :
    S.IsMConnected ↔ S.IsSimple ∧ S.simplices ≠ 0 ∧ ∀ σ₁ ∈ S.simplices, ∀ σ₂ ∈ S.simplices,
      ∃ C ≤ S, C.IsCircuit ∧ σ₁ ∈ C.simplices ∧ σ₂ ∈ C.simplices := by rfl

/-- Every simple $k$-circuit is $M$-connected. -/
theorem IsCircuit.isMConnected {C : SimplicialMulticomplex ι k} (hC : C.IsCircuit)
    (hs : C.IsSimple) : C.IsMConnected :=
  ⟨hs, hC.simplices_ne_zero, fun _ h1 _ h2 ↦ ⟨C, le_rfl, hC, h1, h2⟩⟩

end StandardSpheres

section Decomposition

private lemma exists_isCircuit_le_of_isCycle_aux {ι : Type*} {k : ℕ} :
    ∀ (n : ℕ) (S : SimplicialMulticomplex ι k),
      S.simplices.card = n → S.IsCycle → S.simplices ≠ 0 → ∃ C ≤ S, C.IsCircuit := fun n ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hn hS hne
    by_cases hmin : ∀ T ≤ S, T.simplices ≠ 0 → T.IsCycle → T = S
    · exact ⟨S, le_rfl, isCircuit_iff.mpr ⟨hS, hne, hmin⟩⟩
    · push Not at hmin; obtain ⟨T, hTS, hTne, hTcyc, hTneq⟩ := hmin
      have hlt : T.simplices.card < n := hn ▸ Multiset.card_lt_card
        (lt_of_le_of_ne hTS fun h ↦ hTneq (SimplicialMulticomplex.ext h))
      obtain ⟨C, hCT, hC⟩ := ih T.simplices.card hlt T rfl hTcyc hTne
      exact ⟨C, hCT.trans hTS, hC⟩

/-- Every nonempty $k$-cycle contains a simplicial $k$-circuit. -/
theorem exists_isCircuit_le_of_isCycle {ι : Type*} {k : ℕ}
    {S : SimplicialMulticomplex ι k} (hS : S.IsCycle) (hne : S.simplices ≠ 0) :
    ∃ C ≤ S, C.IsCircuit :=
  exists_isCircuit_le_of_isCycle_aux S.simplices.card S rfl hS hne

private lemma isCycle_partition_aux {ι : Type*} {k : ℕ} :
    ∀ (n : ℕ) (S : SimplicialMulticomplex ι k),
      S.simplices.card = n → S.IsCycle → S.simplices ≠ 0 →
      ∃ cs : Multiset (SimplicialMulticomplex ι k),
        cs ≠ 0 ∧ (∀ C ∈ cs, C.IsCircuit) ∧ cs.sum = S := fun n ↦ by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hn hS hne
    obtain ⟨C, hCS, hC⟩ := exists_isCircuit_le_of_isCycle hS hne
    by_cases hrem : (S - C).simplices = 0
    · have hCS_eq : C = S := by
        have h1 := sub_add_cancel hCS; have h0 : S - C = 0 := SimplicialMulticomplex.ext hrem
        rw [h0, zero_add] at h1; exact h1
      exact ⟨{C}, by simp, fun D hD ↦ (Multiset.mem_singleton.mp hD) ▸ hC, by simpa using hCS_eq⟩
    · have hlt : (S - C).simplices.card < n := hn ▸ card_simplices_sub_lt hCS hC.simplices_ne_zero
      obtain ⟨cs, _, hcs_circ, hcs_sum⟩ := ih (S - C).simplices.card hlt (S - C) rfl
        (hS.sub hC.isCycle hCS) hrem
      exact ⟨C ::ₘ cs, by simp, fun D hD ↦
        (Multiset.mem_cons.mp hD).elim (fun h ↦ h ▸ hC) (hcs_circ D),
        by rw [Multiset.sum_cons, hcs_sum, add_comm, sub_add_cancel hCS]⟩

/-- **Circuit decomposition of $k$-cycles**: every nonempty $k$-cycle $S$ decomposes as a nonempty
multiset sum of $k$-circuits. -/
theorem isCycle_partition_into_circuits {ι : Type*} {k : ℕ}
    {S : SimplicialMulticomplex ι k} (hS : S.IsCycle) (hne : S.simplices ≠ 0) :
    ∃ cs : Multiset (SimplicialMulticomplex ι k),
      cs ≠ 0 ∧ (∀ C ∈ cs, C.IsCircuit) ∧ cs.sum = S :=
  isCycle_partition_aux S.simplices.card S rfl hS hne

end Decomposition

section Examples

/-- The $2$-simplex boundary on `Fin 3` is a simple $1$-circuit and $M$-connected. -/
theorem isCircuit_completeComplex_fin_three :
    let K := completeComplex (Fin 3) (by decide : Fintype.card (Fin 3) = 1 + 2)
    K.IsCircuit ∧ K.IsSimple ∧ K.IsMConnected := by
  intro K
  have hC := completeComplex_isCircuit (Fin 3) (by decide : Fintype.card (Fin 3) = 1 + 2)
  have hS := completeComplex_isSimple (Fin 3) (by decide : Fintype.card (Fin 3) = 1 + 2)
  exact ⟨hC, hS, hC.isMConnected hS⟩

/-- The tetrahedron boundary on `Fin 4` is a stacked $2$-sphere, $2$-circuit, and $M$-connected. -/
theorem isStackedSphere_completeComplex_fin_four :
    let K := (completeComplex (Fin 4) (Fintype.card_fin 4)).mapEmb (Function.Embedding.refl (Fin 4))
    K.IsStackedSphere ∧ K.IsCircuit ∧ K.IsMConnected := by
  intro K; have hst := IsStackedSphere.base (Function.Embedding.refl (Fin 4))
  exact ⟨hst, hst.isCircuit, hst.isCircuit.isMConnected hst.isSimple⟩

/-- Subdividing one triangle of the tetrahedron across vertex `4` in `Fin 5` yields a stacked
$2$-sphere that is a $2$-circuit and $M$-connected. -/
theorem isStackedSphere_barycentricSubdivision_fin_five :
    let emb : Fin 4 ↪ Fin 5 := Fin.castSuccEmb
    let K := (completeComplex (Fin 4) (Fintype.card_fin 4)).mapEmb emb
    let U : Finset (Fin 5) := ({0, 1, 2} : Finset (Fin 4)).map emb
    have hU : U ∈ K.simplices := (mem_mapEmb_iff emb _ U).mpr ⟨{0, 1, 2}, by simp, rfl⟩
    have hv : (4 : Fin 5) ∉ K.vertices := by
      intro hv4; obtain ⟨s, hs, h4⟩ := mem_vertices_iff.mp hv4
      obtain ⟨t, _, rfl⟩ := (mem_mapEmb_iff emb _ s).mp hs
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp h4; exact absurd hx (Fin.castSucc_lt_last x).ne
    let S := K.barycentricSubdivision U 4 hv hU
    S.IsStackedSphere ∧ S.IsCircuit ∧ S.IsMConnected := by
  intro emb K U hU hv S
  have hst := (IsStackedSphere.base emb).subdiv U 4 hv hU
  exact ⟨hst, hst.isCircuit, hst.isCircuit.isMConnected hst.isSimple⟩

/-- The $1$-dimensional octahedral complex on `Fin 4` ($4$-cycle) is a simple $1$-circuit and
$M$-connected. -/
theorem isCircuit_octahedralComplex_one :
    (octahedralComplex 1 le_rfl).IsCircuit ∧ (octahedralComplex 1 le_rfl).IsSimple ∧
      (octahedralComplex 1 le_rfl).IsMConnected :=
  ⟨octahedralComplex_isCircuit 1 le_rfl, octahedralComplex_isSimple 1 le_rfl,
    (octahedralComplex_isCircuit 1 le_rfl).isMConnected (octahedralComplex_isSimple 1 le_rfl)⟩

/-- A single $2$-simplex `{0, 1, 2}` on `Fin 3` is neither a $2$-cycle nor a $2$-circuit. -/
theorem not_isCycle_singleton_fin_three :
    let S : SimplicialMulticomplex (Fin 3) 2 :=
      ⟨{{0, 1, 2}}, fun s hs ↦ by simp only [Multiset.mem_singleton] at hs; subst hs; decide⟩
    ¬ S.IsCycle ∧ ¬ S.IsCircuit := by
  intro S
  have hnc : ¬ S.IsCycle := fun hcyc ↦ by
    have hev := isCycle_iff.mp hcyc {0, 1} (by decide)
    rw [simplices_star_eq_filter] at hev
    have hcard1 : ((({({0, 1, 2} : Finset (Fin 3))} : Multiset (Finset (Fin 3))).filter
        ({0, 1} ⊆ ·))).card = 1 := by decide
    rw [hcard1] at hev; exact absurd hev (by decide)
  exact ⟨hnc, fun hc ↦ hnc hc.isCycle⟩

/-- Two disjoint triangles `{0, 1, 2}` and `{3, 4, 5}` on `Fin 6` form a simple $1$-cycle that is
neither a $1$-circuit nor $M$-connected. -/
theorem not_isMConnected_disjoint_triangles_fin_six :
    let e₁ : Fin 3 ↪ Fin 6 := ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
    let e₂ : Fin 3 ↪ Fin 6 := ⟨fun i ↦ ⟨i.1 + 3, by omega⟩, fun _ _ h ↦ by
      have h1 := Fin.mk.inj h; exact Fin.ext (by omega)⟩
    let C₁ := (completeComplex (Fin 3) (by decide : Fintype.card (Fin 3) = 1 + 2)).mapEmb e₁
    let C₂ := (completeComplex (Fin 3) (by decide : Fintype.card (Fin 3) = 1 + 2)).mapEmb e₂
    (C₁ + C₂).IsCycle ∧ (C₁ + C₂).IsSimple ∧ ¬ (C₁ + C₂).IsCircuit ∧ ¬ (C₁ + C₂).IsMConnected := by
  intro e₁ e₂ C₁ C₂
  have hfc : Fintype.card (Fin 3) = 1 + 2 := by decide
  have hC₁ := (completeComplex_isCircuit (Fin 3) hfc).mapEmb e₁
  have hC₂ := (completeComplex_isCircuit (Fin 3) hfc).mapEmb e₂
  have hsep : ∀ {s₁ s₂ : Finset (Fin 6)}, s₁ ∈ C₁.simplices → s₂ ∈ C₂.simplices →
      Disjoint s₁ s₂ := fun hs₁ hs₂ ↦ Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ by
    obtain ⟨_, _, rfl⟩ := (mem_mapEmb_iff e₁ _ _).mp hs₁
    obtain ⟨_, _, rfl⟩ := (mem_mapEmb_iff e₂ _ _).mp hs₂
    obtain ⟨x, _, hx⟩ := Finset.mem_map.mp hz₁; obtain ⟨y, _, hy⟩ := Finset.mem_map.mp hz₂
    have hval : x.1 = y.1 + 3 := congrArg Fin.val (hx.trans hy.symm); have := x.2; omega
  have hdisj : Disjoint C₁.simplices C₂.simplices := by
    rw [Multiset.disjoint_left]; intro s hs₁ hs₂
    obtain ⟨t₁, ht₁, ht₁e⟩ := (mem_mapEmb_iff e₁ _ s).mp hs₁
    obtain ⟨x, hx₁⟩ := Finset.card_pos.mp (by rw [mem_completeComplex_iff.mp ht₁]; omega)
    exact Finset.disjoint_left.mp (hsep hs₁ hs₂)
      (ht₁e ▸ Finset.mem_map_of_mem e₁ hx₁) (ht₁e ▸ Finset.mem_map_of_mem e₁ hx₁)
  have hsimple : (C₁ + C₂).IsSimple := by
    rw [isSimple_iff, simplices_add, Multiset.nodup_add]
    exact ⟨isSimple_iff.mp ((completeComplex_isSimple _ hfc).mapEmb e₁),
      isSimple_iff.mp ((completeComplex_isSimple _ hfc).mapEmb e₂), hdisj⟩
  have hncirc : ¬ (C₁ + C₂).IsCircuit := fun hcirc ↦ by
    have hC₁_eq := hcirc.minimal
      (le_iff_simplices.mpr (by rw [simplices_add]; exact Multiset.le_add_right _ _))
      hC₁.simplices_ne_zero hC₁.isCycle
    have hcard : C₁.simplices.card = (C₁ + C₂).simplices.card :=
      congrArg (fun X : SimplicialMulticomplex (Fin 6) 1 ↦ X.simplices.card) hC₁_eq
    rw [simplices_add, Multiset.card_add] at hcard
    have hpos : 0 < C₂.simplices.card := Multiset.card_pos.mpr hC₂.simplices_ne_zero
    omega
  have hnmconn : ¬ (C₁ + C₂).IsMConnected := fun hm ↦ by
    let σ₁ : Finset (Fin 6) := ({0, 1} : Finset (Fin 3)).map e₁
    let σ₂ : Finset (Fin 6) := ({0, 1} : Finset (Fin 3)).map e₂
    have hσ₁ : σ₁ ∈ (C₁ + C₂).simplices := by
      rw [simplices_add, Multiset.mem_add]
      exact Or.inl ((mem_mapEmb_iff e₁ _ σ₁).mpr ⟨{0, 1}, by simp, rfl⟩)
    have hσ₂ : σ₂ ∈ (C₁ + C₂).simplices := by
      rw [simplices_add, Multiset.mem_add]
      exact Or.inr ((mem_mapEmb_iff e₂ _ σ₂).mpr ⟨{0, 1}, by simp, rfl⟩)
    obtain ⟨C, hCle, hCcirc, h1, h2⟩ := hm.2.2 σ₁ hσ₁ σ₂ hσ₂
    let D₁ : SimplicialMulticomplex (Fin 6) 1 :=
      ⟨C.simplices.filter (· ∈ C₁.simplices),
        fun s hs ↦ C.card_eq s (Multiset.mem_of_mem_filter hs)⟩
    have hD₁_ne : D₁.simplices ≠ 0 := multiset_ne_zero_of_mem (Multiset.mem_filter.mpr
      ⟨h1, (mem_mapEmb_iff e₁ _ σ₁).mpr ⟨{0, 1}, by simp, rfl⟩⟩)
    have hD₁_cyc : D₁.IsCycle := isCycle_iff.mpr fun F hFcard ↦ by
      by_cases hFC₁ : ∃ s ∈ C₁.simplices, F ⊆ s
      · have hstar_eq : (D₁.star F).simplices = (C.star F).simplices := by
          rw [simplices_star_eq_filter, simplices_star_eq_filter]; dsimp only [D₁]
          rw [Multiset.filter_filter]; refine Multiset.filter_congr fun s hsC ↦
            ⟨fun h ↦ h.1, fun hFs ↦ ⟨hFs, ?_⟩⟩
          have hmC := Multiset.mem_of_le hCle hsC
          rw [simplices_add, Multiset.mem_add] at hmC
          rcases hmC with hs₁' | hs₂'
          · exact hs₁'
          · obtain ⟨s₁, hs₁', hFs₁⟩ := hFC₁
            obtain ⟨x, hxF⟩ := Finset.card_pos.mp (by rw [hFcard]; omega : 0 < F.card)
            exact absurd (hFs hxF) (Finset.disjoint_left.mp (hsep hs₁' hs₂') (hFs₁ hxF))
        rw [hstar_eq]; exact isCycle_iff.mp hCcirc.isCycle F hFcard
      · have h0 : (D₁.star F).simplices = 0 := by
          rw [Multiset.eq_zero_iff_forall_notMem]; intro s hs
          rw [mem_star_iff] at hs; exact hFC₁ ⟨s, (Multiset.mem_filter.mp hs.1).2, hs.2⟩
        rw [h0, Multiset.card_zero]; exact Even.zero
    have hD₁_eq := hCcirc.minimal (le_iff_simplices.mpr (Multiset.filter_le _ _)) hD₁_ne hD₁_cyc
    have h2_C₁ : σ₂ ∈ C₁.simplices := (Multiset.mem_filter.mp (hD₁_eq ▸ h2)).2
    exact Multiset.disjoint_right.mp hdisj
      ((mem_mapEmb_iff e₂ _ σ₂).mpr ⟨{0, 1}, by simp, rfl⟩) h2_C₁
  exact ⟨hC₁.isCycle.add hC₂.isCycle, hsimple, hncirc, hnmconn⟩

/-- The simplex `{0, 1}` repeated twice on `Fin 3` is a non-simple trivial $1$-circuit. -/
theorem isTrivialCircuit_and_not_isSimple_fin_three :
    let S : SimplicialMulticomplex (Fin 3) 1 :=
      ⟨({0, 1} : Finset (Fin 3)) ::ₘ {{0, 1}}, fun s hs ↦ by
        simp only [Multiset.mem_cons, Multiset.mem_singleton, or_self] at hs; subst hs; decide⟩
    S.IsTrivialCircuit ∧ S.IsCircuit ∧ ¬ S.IsSimple := by
  intro S
  have htriv : S.IsTrivialCircuit := isTrivialCircuit_iff.mpr ⟨{0, 1}, by decide, rfl⟩
  exact ⟨htriv, htriv.isCircuit, by rw [isSimple_iff]; exact Multiset.not_nodup_pair _⟩

end Examples

end SimplicialMulticomplex

namespace PreAbstractSimplicialComplex

private lemma finite_setOf_simplices {ι : Type*} [Finite ι]
    (K : PreAbstractSimplicialComplex ι) (k : ℕ) :
    {σ : Finset ι | σ ∈ K ∧ σ.card = k + 1}.Finite :=
  let _ : Fintype ι := Fintype.ofFinite ι; Set.toFinite _

/-- Extract the simple $k$-multicomplex of $k$-simplices of a finite
`PreAbstractSimplicialComplex`. -/
noncomputable def toSimplicialMulticomplex {ι : Type*} [Finite ι]
    (K : PreAbstractSimplicialComplex ι) (k : ℕ) : SimplicialMulticomplex ι k :=
  ⟨(finite_setOf_simplices K k).toFinset.val,
    fun _ hσ ↦ ((Set.Finite.mem_toFinset _).mp (Finset.mem_def.mp hσ)).2⟩

/-- Definitional unfolding of `PreAbstractSimplicialComplex.toSimplicialMulticomplex`. -/
theorem toSimplicialMulticomplex_def {ι : Type*} [Finite ι]
    (K : PreAbstractSimplicialComplex ι) (k : ℕ) :
    (K.toSimplicialMulticomplex k).simplices =
      (let _ : Fintype ι := Fintype.ofFinite ι
       Set.toFinite {σ : Finset ι | σ ∈ K ∧ σ.card = k + 1}).toFinset.val := by rfl

/-- Membership in `(K.toSimplicialMulticomplex k).simplices`. -/
@[simp, grind =] theorem mem_toSimplicialMulticomplex_iff
    {ι : Type*} [Finite ι] {K : PreAbstractSimplicialComplex ι} {k : ℕ} {σ : Finset ι} :
    σ ∈ (K.toSimplicialMulticomplex k).simplices ↔ σ ∈ K ∧ σ.card = k + 1 := by
  change σ ∈ (finite_setOf_simplices K k).toFinset ↔ _
  rw [Set.Finite.mem_toFinset]; rfl

/-- `K.toSimplicialMulticomplex k` is always simple. -/
theorem isSimple_toSimplicialMulticomplex {ι : Type*} [Finite ι]
    (K : PreAbstractSimplicialComplex ι) (k : ℕ) :
    (K.toSimplicialMulticomplex k).IsSimple :=
  SimplicialMulticomplex.isSimple_iff.mpr (Finset.nodup _)

/-- **Pseudomanifold-to-circuit bridge** (`PreAbstractSimplicialComplex`): if $K$ is a nonempty
finite closed strong $k$-pseudomanifold ($k \ge 1$), then `K.toSimplicialMulticomplex k` is a
simplicial $k$-circuit. -/
theorem isCircuit_of_isPseudomanifold {ι : Type*} [Finite ι]
    {K : PreAbstractSimplicialComplex ι} {k : ℕ} (hk : 1 ≤ k)
    (hK_ne : K ≠ ⊥) (hpm : K.IsPseudomanifold k)
    (hbdry : K.pseudomanifoldBoundary k = ⊥) :
    (K.toSimplicialMulticomplex k).IsCircuit := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let S := K.toSimplicialMulticomplex k
  have hS_simple : S.IsSimple := K.isSimple_toSimplicialMulticomplex k
  have hS_ne : S.simplices ≠ 0 := by
    have hne_faces : ∃ τ : Finset ι, τ ∈ K := by
      by_contra hno; push Not at hno
      exact hK_ne (PreAbstractSimplicialComplex.ext (Set.eq_empty_iff_forall_notMem.mpr hno))
    obtain ⟨τ, hτ⟩ := hne_faces
    obtain ⟨σ, hσ, _, hσc⟩ := hpm.isWeakPseudomanifold.isPure.exists_coface hτ
    exact SimplicialMulticomplex.multiset_ne_zero_of_mem
      (mem_toSimplicialMulticomplex_iff.mpr ⟨hσ, hσc⟩)
  have hstar_eq : ∀ F : Finset ι, ((S.star F).simplices.toFinset : Set (Finset ι)) =
      K.incidentFacets k F := fun F ↦ by
    ext σ; simp only [Finset.mem_coe, Multiset.mem_toFinset, SimplicialMulticomplex.mem_star_iff,
      mem_toSimplicialMulticomplex_iff, mem_incidentFacets_iff, S]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h3, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, h2⟩⟩
  have hdeg : ∀ ⦃F : Finset ι⦄, F.card = k → (∃ σ ∈ S.simplices, F ⊆ σ) →
      (S.star F).simplices.card = 2 := by
    intro F hF ⟨σ, hσS, hFσ⟩
    obtain ⟨hσK, _⟩ := mem_toSimplicialMulticomplex_iff.mp hσS
    have hFK : F ∈ K := (K.isRelLowerSet_faces hσK).2 hFσ (Finset.card_pos.mp (by omega))
    have hint : K.IsInteriorRidge k F :=
      hpm.isWeakPseudomanifold.isInteriorRidge_iff_not_isBoundaryRidge.mpr
        ⟨K.isRidge_iff.mpr ⟨hFK, hF⟩, pseudomanifoldBoundary_eq_bot_iff.mp hbdry F⟩
    rw [← Multiset.toFinset_card_of_nodup
        (SimplicialMulticomplex.isSimple_iff.mp (hS_simple.star F)),
      ← Set.ncard_coe_finset, hstar_eq F]
    exact ((isInteriorRidge_iff_ncard_of_finite (Set.toFinite K.faces)).mp hint).2
  have hcyc : S.IsCycle := SimplicialMulticomplex.isCycle_iff.mpr fun F hF ↦ by
    by_cases hex : ∃ σ ∈ S.simplices, F ⊆ σ
    · rw [hdeg hF hex]; exact even_two
    · have h0 : (S.star F).simplices = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]; intro σ hσ
        exact hex ⟨σ, (SimplicialMulticomplex.mem_star_iff.mp hσ).1,
          (SimplicialMulticomplex.mem_star_iff.mp hσ).2⟩
      rw [h0, Multiset.card_zero]; exact Even.zero
  refine SimplicialMulticomplex.isCircuit_of_ridgeConnected hS_simple hS_ne hcyc hdeg
    fun σ₁ hσ₁ σ₂ hσ₂ ↦ ?_
  obtain ⟨h1K, h1c⟩ := mem_toSimplicialMulticomplex_iff.mp hσ₁
  obtain ⟨h2K, h2c⟩ := mem_toSimplicialMulticomplex_iff.mp hσ₂
  have hgen := (isPseudomanifold_iff.mp hpm).2 ⟨σ₁, h1K, h1c⟩ ⟨σ₂, h2K, h2c⟩
  have hstep : ∀ {a b : {σ : Finset ι // σ ∈ K ∧ σ.card = k + 1}},
      Relation.ReflTransGen (fun τ₁ τ₂ ↦ RidgeAdjacent k τ₁.1 τ₂.1) a b →
      Relation.ReflTransGen (fun τ₁ τ₂ ↦ τ₁ ∈ S.simplices ∧ τ₂ ∈ S.simplices ∧
        τ₁ ≠ τ₂ ∧ (τ₁ ∩ τ₂).card = k) a.1 b.1 := fun hrel ↦ by
    induction hrel with
    | refl => exact Relation.ReflTransGen.refl
    | @tail c d _ hcd ih =>
      obtain ⟨hne, hcard⟩ := ridgeAdjacent_iff_card_inter.mp hcd
      exact Relation.ReflTransGen.tail ih
        ⟨mem_toSimplicialMulticomplex_iff.mpr c.2,
         mem_toSimplicialMulticomplex_iff.mpr d.2, hne, hcard⟩
  exact hstep hgen

end PreAbstractSimplicialComplex

namespace AbstractSimplicialComplex

/-- Extract the simple $k$-multicomplex of $k$-simplices of a finite `AbstractSimplicialComplex`. -/
noncomputable def toSimplicialMulticomplex {ι : Type*} [Finite ι]
    (K : AbstractSimplicialComplex ι) (k : ℕ) : SimplicialMulticomplex ι k :=
  K.toPreAbstractSimplicialComplex.toSimplicialMulticomplex k

/-- Definitional unfolding of `AbstractSimplicialComplex.toSimplicialMulticomplex`. -/
theorem toSimplicialMulticomplex_def {ι : Type*} [Finite ι]
    (K : AbstractSimplicialComplex ι) (k : ℕ) :
    K.toSimplicialMulticomplex k =
      K.toPreAbstractSimplicialComplex.toSimplicialMulticomplex k := by rfl

/-- Membership in `(K.toSimplicialMulticomplex k).simplices`. -/
@[simp, grind =] theorem mem_toSimplicialMulticomplex_iff
    {ι : Type*} [Finite ι] {K : AbstractSimplicialComplex ι} {k : ℕ} {σ : Finset ι} :
    σ ∈ (K.toSimplicialMulticomplex k).simplices ↔ σ ∈ K ∧ σ.card = k + 1 :=
  PreAbstractSimplicialComplex.mem_toSimplicialMulticomplex_iff

/-- **Pseudomanifold-to-circuit bridge** (`AbstractSimplicialComplex`): if $K$ is a finite
closed strong $k$-pseudomanifold ($k \ge 1$) on a nonempty vertex type $\iota$, then
`K.toSimplicialMulticomplex k` is a simplicial $k$-circuit. -/
theorem isCircuit_of_isPseudomanifold {ι : Type*} [Finite ι] [Nonempty ι]
    {K : AbstractSimplicialComplex ι} {k : ℕ} (hk : 1 ≤ k)
    (hpm : K.IsPseudomanifold k) (hbdry : K.pseudomanifoldBoundary k = ⊥) :
    (K.toSimplicialMulticomplex k).IsCircuit := by
  have hK_ne : K.toPreAbstractSimplicialComplex ≠ ⊥ := fun hbot ↦ by
    have hv : ({Classical.arbitrary ι} : Finset ι) ∈ K.toPreAbstractSimplicialComplex :=
      K.singleton_mem _
    rw [hbot] at hv; exact hv.elim
  exact PreAbstractSimplicialComplex.isCircuit_of_isPseudomanifold hk hK_ne
    (isPseudomanifold_iff.mp hpm)
    (K.pseudomanifoldBoundary_toPreAbstractSimplicialComplex k ▸ hbdry)

end AbstractSimplicialComplex

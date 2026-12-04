/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.QuillenPlus.PlusHSpace.BlockDirectSum
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Functoriality
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

import Mathlib.Tactic.Linarith
import TauCeti.AlgebraicTopology.ClassifyingSpace.Contractible
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Homotopy

/-!
# Whitehead Inner-Automorphism Homotopy Lemma on Milnor Classifying Spaces

Building on `PaperLib.Algebra.KTheory.QuillenPlus.PlusHSpace.BlockDirectSum`, this module proves
the Whitehead inner-automorphism homotopy lemma on `TauCeti.classifyingSpace G` for every group
`G` and element `g ∈ G`:

1. **Equivariant Dyadic Coordinate-Shift Homotopy**: Constructs an explicit `G`-equivariant
   homotopy on `universalGSpace G` shifting join indices into even coordinates via a dyadic
   interpolation of contiguous simplicial maps, moves right multiplication by `g⁻¹` across
   disjoint even and odd coordinates to `1`, and returns to the identity.
2. **Descent to `BG` and Homology Consequences**: Descends the equivariant homotopy to a free
   homotopy `B(c_g) ≃ id_{BG}` (`classifyingSpaceConjHomotopy`), deduces that inner conjugation
   acts as the identity on singular homology `H_*(BG; k)` and group homology `H_*(G; k)`, shows
   that conjugate homomorphisms induce homotopic maps on classifying spaces, and proves that the
   trivial homomorphism `1 : G →* H` induces a map nullhomotopic to the basepoint.

## Main definitions

* `classifyingSpaceConjHomotopy`

## Main results

* `classifyingSpaceMap_conjHom_homotopic_id`, `homologyMap_classifyingSpaceMap_conjHom_eq_id`,
  `groupHomology_map_conjHom_eq_id`, `classifyingSpaceMap_homotopic_of_conj`,
  `homologyMap_classifyingSpaceMap_eq_of_conj`, `classifyingSpaceMap_one_homotopic_const`

## References

* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. 63 (1956), 430–436.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 1.B.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, GSM 145, AMS, 2013, Ch. IV.
-/

public section

noncomputable section

open CategoryTheory AlgebraicTopology Topology TauCeti
open scoped Topology.Homotopy unitInterval

namespace PaperLib.Algebra.KTheory.QuillenPlus.PlusHSpaceStructure

section InnerAutomorphismHomotopy

universe u

variable {G : Type u} [Group G]

private def indexShiftUniversal (e : ℕ → ℕ) (he : Function.Injective e) (k : G) :
    C(universalGSpace G, universalGSpace G) :=
  let : DecidableEq ℕ := Classical.decEq ℕ
  let : DecidableEq G := Classical.decEq G
  (indexedJoinMap (A := fun _ : ℕ ↦ G) (B := fun _ : ℕ ↦ G)
    e he (fun _ (a : G) ↦ a * k)).realizationMap

private lemma indexShiftUniversal_val (e : ℕ → ℕ) (he : Function.Injective e) (k : G)
    (x : universalGSpace G) :
    (indexShiftUniversal e he k x : (Σ _ : ℕ, G) →₀ ℝ) =
      Finsupp.mapDomain (fun v : Σ _ : ℕ, G ↦ (⟨e v.1, v.2 * k⟩ : Σ _ : ℕ, G)) x.1 := by
  let : DecidableEq ℕ := Classical.decEq ℕ
  let : DecidableEq G := Classical.decEq G
  exact (PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val
    (indexedJoinMap (A := fun _ : ℕ ↦ G) (B := fun _ : ℕ ↦ G)
      e he (fun _ a ↦ a * k)) x).trans
    (congrArg (Finsupp.mapDomain · x.1) (funext (indexedJoinMap_apply
      (A := fun _ : ℕ ↦ G) (B := fun _ : ℕ ↦ G) e he (fun _ a ↦ a * k))))

private lemma indexShiftUniversal_smul (e : ℕ → ℕ) (he : Function.Injective e) (k g : G)
    (x : universalGSpace G) :
    indexShiftUniversal e he k (g • x) = g • indexShiftUniversal e he k x := by
  apply Subtype.ext
  simp only [indexShiftUniversal_val, universalGSpace_smul_val, ← Finsupp.mapDomain_comp]
  congr 1; funext v; simp [mul_assoc]

private lemma conjHom_universalGSpaceMap_eq (g : G) (x : universalGSpace G) :
    (conjHom g).universalGSpaceMap x =
      g • indexShiftUniversal _root_.id Function.injective_id g⁻¹ x := by
  apply Subtype.ext
  simp only [MonoidHom.universalGSpaceMap_val, universalGSpace_smul_val, indexShiftUniversal_val,
    ← Finsupp.mapDomain_comp]
  congr 1; funext v; simp [mul_assoc]

private def evenStepIdx (n i : ℕ) : ℕ := if i < n then i else 2 * i

private lemma evenStepIdx_inj (n : ℕ) : Function.Injective (evenStepIdx n) := fun _ _ h ↦ by
  dsimp only [evenStepIdx] at h; split_ifs at h <;> omega

private lemma evenStepIdx_contig (n i j : ℕ) (h : evenStepIdx (n + 1) i = evenStepIdx n j) :
    i = j := by dsimp only [evenStepIdx] at h; split_ifs at h <;> omega

private lemma mulTwo_injective : Function.Injective (fun i : ℕ ↦ 2 * i) :=
  fun _ _ h ↦ by dsimp only at h; omega

private lemma mulTwoAddOne_injective : Function.Injective (fun i : ℕ ↦ 2 * i + 1) :=
  fun _ _ h ↦ by dsimp only at h; omega

private lemma linearInterp_mem_universalGSpace {e₁ e₂ : ℕ → ℕ}
    (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂) {k₁ k₂ : G}
    (hc : ∀ i j, e₁ i = e₂ j → i = j ∧ k₁ = k₂) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (x : universalGSpace G) :
    (1 - s) • (indexShiftUniversal e₁ he₁ k₁ x).1 +
      s • (indexShiftUniversal e₂ he₂ k₂ x).1 ∈
        (indexedJoin fun _ : ℕ ↦ G).standardGeometricComplex.space := by
  classical
  rw [mem_indexedJoin_realization_iff]
  set y₁ := indexShiftUniversal e₁ he₁ k₁ x
  set y₂ := indexShiftUniversal e₂ he₂ k₂ x
  have hy₁ := mem_indexedJoin_realization_iff.1 y₁.2
  have hy₂ := mem_indexedJoin_realization_iff.1 y₂.2
  refine ⟨fun v ↦ add_nonneg (mul_nonneg (by linarith) (hy₁.1 v))
    (mul_nonneg hs0 (hy₂.1 v)), ?_, fun v w hv hw hvw ↦ ?_⟩
  · rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_smul_index (fun _ ↦ rfl), Finsupp.sum_smul_index (fun _ ↦ rfl),
      ← Finsupp.mul_sum, ← Finsupp.mul_sum, hy₁.2.1, hy₂.2.1]; ring
  · have hmem : ∀ {e : ℕ → ℕ} (he : Function.Injective e) {k : G} {u : Σ _ : ℕ, G},
        (indexShiftUniversal e he k x).1 u ≠ 0 →
        ∃ a : Σ _ : ℕ, G, x.1 a ≠ 0 ∧ e a.1 = u.1 ∧ a.2 * k = u.2 := by
      intro e he k u hu
      rw [indexShiftUniversal_val] at hu
      obtain ⟨a, ha, hau⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support
        (Finsupp.mem_support_iff.2 hu))
      exact ⟨a, Finsupp.mem_support_iff.1 ha, congrArg Sigma.fst hau, by cases hau; rfl⟩
    have hv' : y₁.1 v ≠ 0 ∨ y₂.1 v ≠ 0 := by
      by_contra h; push Not at h; exact hv (by simp [h.1, h.2])
    have hw' : y₁.1 w ≠ 0 ∨ y₂.1 w ≠ 0 := by
      by_contra h; push Not at h; exact hw (by simp [h.1, h.2])
    rcases hv' with hv₁ | hv₂ <;> rcases hw' with hw₁ | hw₂
    · exact hy₁.2.2 v w hv₁ hw₁ hvw
    · obtain ⟨a, ha, ha1, ha2⟩ := hmem he₁ hv₁
      obtain ⟨b, hb, hb1, hb2⟩ := hmem he₂ hw₂
      obtain ⟨hij, hk⟩ := hc a.1 b.1 (ha1.trans (hvw.trans hb1.symm))
      have hab := (mem_indexedJoin_realization_iff.1 x.2).2.2 a b ha hb hij
      exact Sigma.ext hvw (heq_of_eq (by rw [← ha2, ← hb2, hab, hk]))
    · obtain ⟨a, ha, ha1, ha2⟩ := hmem he₂ hv₂
      obtain ⟨b, hb, hb1, hb2⟩ := hmem he₁ hw₁
      obtain ⟨hij, hk⟩ := hc b.1 a.1 (hb1.trans (hvw.symm.trans ha1.symm))
      have hab := (mem_indexedJoin_realization_iff.1 x.2).2.2 b a hb ha hij
      exact Sigma.ext hvw (heq_of_eq (by rw [← ha2, ← hb2, hab, hk]))
    · exact hy₂.2.2 v w hv₂ hw₂ hvw

private def contiguousShiftHomotopy {e₁ e₂ : ℕ → ℕ}
    (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂) {k₁ k₂ : G}
    (hc : ∀ i j, e₁ i = e₂ j → i = j ∧ k₁ = k₂) :
    (indexShiftUniversal e₁ he₁ k₁).Homotopy (indexShiftUniversal e₂ he₂ k₂) where
  toFun p :=
    ⟨(1 - (p.1 : ℝ)) • (indexShiftUniversal e₁ he₁ k₁ p.2).1 +
        (p.1 : ℝ) • (indexShiftUniversal e₂ he₂ k₂ p.2).1,
      linearInterp_mem_universalGSpace he₁ he₂ hc p.1.2.1 p.1.2.2 p.2⟩
  continuous_toFun := by
    classical
    apply AbstractSimplicialComplex.continuous_prod_iff_faceInclusion.2
    intro s
    have hs := mem_indexedJoin_iff.1 s.2
    let f₁ : (Σ _ : ℕ, G) → (Σ _ : ℕ, G) := fun v ↦ ⟨e₁ v.1, v.2 * k₁⟩
    let f₂ : (Σ _ : ℕ, G) → (Σ _ : ℕ, G) := fun v ↦ ⟨e₂ v.1, v.2 * k₂⟩
    let τ : Finset (Σ _ : ℕ, G) := s.1.image f₁ ∪ s.1.image f₂
    have hτ : τ ∈ indexedJoin fun _ : ℕ ↦ G := by
      rw [mem_indexedJoin_iff]
      refine ⟨(hs.1.image f₁).mono Finset.subset_union_left, fun u hu v hv huv ↦ ?_⟩
      simp only [τ, Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image] at hu hv
      rcases hu with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
        rcases hv with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · have hab := hs.2 ha hb (he₁ huv); subst hab; rfl
      · obtain ⟨hij, hk⟩ := hc a.1 b.1 huv
        have hab := hs.2 ha hb hij; subst hab
        exact Sigma.ext huv (heq_of_eq (by simp [f₁, f₂, hk]))
      · obtain ⟨hij, hk⟩ := hc b.1 a.1 huv.symm
        have hab := hs.2 hb ha hij; subst hab
        exact Sigma.ext huv (heq_of_eq (by simp [f₁, f₂, hk]))
      · have hab := hs.2 ha hb (he₂ huv); subst hab; rfl
    let g : I × AbstractSimplicialComplex.StandardSimplex s.1 →
        AbstractSimplicialComplex.StandardSimplex τ := fun p ↦
      ⟨(1 - (p.1 : ℝ)) • (indexShiftUniversal e₁ he₁ k₁
          (AbstractSimplicialComplex.faceInclusion _ s p.2)).1 +
        (p.1 : ℝ) • (indexShiftUniversal e₂ he₂ k₂
          (AbstractSimplicialComplex.faceInclusion _ s p.2)).1, by
        have hm := mem_indexedJoin_realization_iff.1
          (linearInterp_mem_universalGSpace he₁ he₂ hc
            p.1.2.1 p.1.2.2 (AbstractSimplicialComplex.faceInclusion _ s p.2))
        have hmem : (1 - (p.1 : ℝ)) • (indexShiftUniversal e₁ he₁ k₁
              (AbstractSimplicialComplex.faceInclusion _ s p.2)).1 +
            (p.1 : ℝ) • (indexShiftUniversal e₂ he₂ k₂
              (AbstractSimplicialComplex.faceInclusion _ s p.2)).1 ∈
            convexHull ℝ
              ((fun v ↦ Finsupp.single v (1 : ℝ)) '' (τ : Set (Σ _ : ℕ, G))) := by
          rw [AbstractSimplicialComplex.mem_standardSimplex_iff]
          refine ⟨hm.1, hm.2.1, fun v hv ↦ ?_⟩
          rw [Finsupp.mem_support_iff] at hv
          have hsub : ∀ {e : ℕ → ℕ} (he : Function.Injective e) {k : G},
              (indexShiftUniversal e he k
                (AbstractSimplicialComplex.faceInclusion _ s p.2)).1.support ⊆
                s.1.image (fun w : Σ _ : ℕ, G ↦ (⟨e w.1, w.2 * k⟩ : Σ _ : ℕ, G)) := by
            intro e he k w hw
            rw [indexShiftUniversal_val, AbstractSimplicialComplex.faceInclusion_val] at hw
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hw)
            exact Finset.mem_image_of_mem _
              (AbstractSimplicialComplex.StandardSimplex.support_subset p.2 ha)
          by_cases h1 : (indexShiftUniversal e₁ he₁ k₁
              (AbstractSimplicialComplex.faceInclusion _ s p.2)).1 v ≠ 0
          · exact Finset.mem_union_left _ (hsub he₁ (Finsupp.mem_support_iff.2 h1))
          · by_cases h2 : (indexShiftUniversal e₂ he₂ k₂
                (AbstractSimplicialComplex.faceInclusion _ s p.2)).1 v ≠ 0
            · exact Finset.mem_union_right _ (hsub he₂ (Finsupp.mem_support_iff.2 h2))
            · push Not at h1 h2; exact False.elim (hv (by simp [h1, h2]))
        convert hmem using 1
        ext x; simp⟩
    have hg : Continuous g := by
      apply continuous_induced_rng.2; apply continuous_pi; intro v
      have hcoord : ∀ {e : ℕ → ℕ} (he : Function.Injective e) (k : G),
          Continuous (fun q : AbstractSimplicialComplex.StandardSimplex s.1 ↦
            (indexShiftUniversal e he k
              (AbstractSimplicialComplex.faceInclusion _ s q)).1 v) := fun {e} he k ↦
        (((continuous_apply v).comp continuous_induced_dom).comp
          (AbstractSimplicialComplex.StandardSimplex.continuous_map
            (fun w : Σ _ : ℕ, G ↦ (⟨e w.1, w.2 * k⟩ : Σ _ : ℕ, G)))).congr
          fun q ↦ by simp [indexShiftUniversal_val]
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        ((hcoord he₁ k₁).comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).mul ((hcoord he₂ k₂).comp continuous_snd))
    exact ((AbstractSimplicialComplex.continuous_faceInclusion _ ⟨τ, hτ⟩).comp hg).congr
      fun p ↦ Subtype.ext (AbstractSimplicialComplex.faceInclusion_val _ ⟨τ, hτ⟩ (g p))
  map_zero_left x := Subtype.ext (by simp)
  map_one_left x := Subtype.ext (by simp)

private lemma exists_pow_half_le (t : ℝ) (ht : 0 < t) :
    ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) ≤ t := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one ht (by norm_num : (1 / 2 : ℝ) < 1)
  have hhalf : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ k := by
    rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
  exact ⟨k, hhalf.trans hk.le⟩

private lemma dyadic_rescale_mem_Icc {k : ℕ} {t : ℝ}
    (hlo : (1 / 2 : ℝ) ^ (k + 1) ≤ t) (hhi : t ≤ (1 / 2 : ℝ) ^ k) :
    (2 : ℝ) ^ (k + 1) * t - 1 ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · have h1 : (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
    nlinarith [mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1))]
  · have h1 : (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ k = 2 := by
      rw [pow_succ, mul_assoc, mul_comm (2 : ℝ), ← mul_assoc, ← mul_pow]; norm_num
    nlinarith [mul_le_mul_of_nonneg_left hhi (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1))]

private def evenShiftFun (p : I × universalGSpace G) :
    universalGSpace G :=
  if ht : (0 : ℝ) < p.1 then
    let k := Nat.find (exists_pow_half_le p.1 ht)
    have hlo : (1 / 2 : ℝ) ^ (k + 1) ≤ p.1 := Nat.find_spec (exists_pow_half_le p.1 ht)
    have hhi : (p.1 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by
      cases hk : k with
      | zero => simpa using p.1.2.2
      | succ m =>
          have hlt : m < k := by omega
          exact le_of_lt (lt_of_not_ge (Nat.find_min (exists_pow_half_le p.1 ht) hlt))
    let r : ℝ := (2 : ℝ) ^ (k + 1) * p.1 - 1
    have hr := dyadic_rescale_mem_Icc hlo hhi
    ⟨(1 - r) • (indexShiftUniversal (evenStepIdx (k + 1)) (evenStepIdx_inj (k + 1)) 1 p.2).1 +
        r • (indexShiftUniversal (evenStepIdx k) (evenStepIdx_inj k) 1 p.2).1,
      linearInterp_mem_universalGSpace (evenStepIdx_inj (k + 1)) (evenStepIdx_inj k)
        (fun i j hij ↦ ⟨evenStepIdx_contig k i j hij, rfl⟩) hr.1 hr.2 p.2⟩
  else p.2

private def evenShiftHomotopy :
    (ContinuousMap.id (universalGSpace G)).Homotopy
      (indexShiftUniversal (fun i ↦ 2 * i) mulTwo_injective (1 : G)) where
  toFun := evenShiftFun
  continuous_toFun := by
    classical
    apply AbstractSimplicialComplex.continuous_prod_iff_faceInclusion.2
    intro s
    let N : ℕ := s.1.sup (fun v ↦ v.1) + 1
    have hfix : ∀ (n : ℕ), N ≤ n → ∀ q : AbstractSimplicialComplex.StandardSimplex s.1,
        indexShiftUniversal (evenStepIdx n) (evenStepIdx_inj n) (1 : G)
          (AbstractSimplicialComplex.faceInclusion _ s q) =
          AbstractSimplicialComplex.faceInclusion _ s q := fun n hn q ↦ by
      apply Subtype.ext
      rw [indexShiftUniversal_val, AbstractSimplicialComplex.faceInclusion_val]
      refine (Finsupp.mapDomain_congr fun v hv ↦ ?_).trans Finsupp.mapDomain_id
      have hv' : v.1 < n := lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup
        (f := fun v : Σ _ : ℕ, G ↦ v.1)
        (AbstractSimplicialComplex.StandardSimplex.support_subset q hv))) hn
      simp [evenStepIdx, hv']
    let F : I × AbstractSimplicialComplex.StandardSimplex s.1 → universalGSpace G :=
      fun p ↦ evenShiftFun (p.1, AbstractSimplicialComplex.faceInclusion _ s p.2)
    let S0 : Set (I × AbstractSimplicialComplex.StandardSimplex s.1) :=
      {p | (p.1 : ℝ) ≤ (1 / 2 : ℝ) ^ N}
    let Sk (k : Fin N) : Set (I × AbstractSimplicialComplex.StandardSimplex s.1) :=
      {p | (1 / 2 : ℝ) ^ (k.1 + 1) ≤ (p.1 : ℝ) ∧ (p.1 : ℝ) ≤ (1 / 2 : ℝ) ^ k.1}
    have hS0_cl : IsClosed S0 :=
      isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const
    have hSk_cl : ∀ k : Fin N, IsClosed (Sk k) := fun k ↦
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
        (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const)
    have hS0_ct : ContinuousOn F S0 := by
      refine ((AbstractSimplicialComplex.continuous_faceInclusion _ s).comp
        continuous_snd).continuousOn.congr fun p hp ↦ ?_
      dsimp only [F, evenShiftFun]; split_ifs with ht
      · set k := Nat.find (exists_pow_half_le p.1 ht)
        have hlo : (1 / 2 : ℝ) ^ (k + 1) ≤ p.1 := Nat.find_spec (exists_pow_half_le p.1 ht)
        by_cases hk : N ≤ k
        · apply Subtype.ext; dsimp only
          rw [hfix (k + 1) (by omega) p.2, hfix k hk p.2, ← add_smul]; simp
        · have hle : (p.1 : ℝ) = (1 / 2 : ℝ) ^ N := le_antisymm hp (le_trans
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hlo)
          have hkeq : k + 1 = N := by
            by_contra hne
            linarith [pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2)
              (by norm_num) (by omega : k + 1 < N)]
          have hr0 : (2 : ℝ) ^ (k + 1) * (p.1 : ℝ) - 1 = 0 := by
            rw [hle, ← hkeq, ← mul_pow]; norm_num
          apply Subtype.ext; dsimp only
          rw [hr0, sub_zero, one_smul, zero_smul, add_zero]
          exact congrArg Subtype.val (hfix (k + 1) (by omega) p.2)
      · rfl
    have hSk_ct : ∀ k : Fin N, ContinuousOn F (Sk k) := fun k ↦ by
      let Hk := contiguousShiftHomotopy (G := G) (evenStepIdx_inj (k.1 + 1))
        (evenStepIdx_inj k.1) (k₁ := 1) (k₂ := 1)
        (fun i j hij ↦ ⟨evenStepIdx_contig k.1 i j hij, rfl⟩)
      let g : I × AbstractSimplicialComplex.StandardSimplex s.1 → universalGSpace G := fun p ↦
        Hk (Set.projIcc (0 : ℝ) 1 zero_le_one ((2 : ℝ) ^ (k.1 + 1) * p.1 - 1),
          AbstractSimplicialComplex.faceInclusion _ s p.2)
      have hg : Continuous g := Hk.continuous.comp ((continuous_projIcc.comp
        ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
          continuous_const)).prodMk
        ((AbstractSimplicialComplex.continuous_faceInclusion _ s).comp continuous_snd))
      refine hg.continuousOn.congr fun p hp ↦ ?_
      have hpos : (0 : ℝ) < p.1 := lt_of_lt_of_le (by positivity) hp.1
      have hproj :
          ((Set.projIcc (0 : ℝ) 1 zero_le_one ((2 : ℝ) ^ (k.1 + 1) * p.1 - 1) : I) : ℝ) =
          (2 : ℝ) ^ (k.1 + 1) * p.1 - 1 :=
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (dyadic_rescale_mem_Icc hp.1 hp.2))
      apply Subtype.ext
      change (evenShiftFun (p.1, AbstractSimplicialComplex.faceInclusion _ s p.2)).1 =
        (1 - ((Set.projIcc (0 : ℝ) 1 zero_le_one
            ((2 : ℝ) ^ (k.1 + 1) * p.1 - 1) : I) : ℝ)) •
          (indexShiftUniversal (evenStepIdx (k.1 + 1)) (evenStepIdx_inj (k.1 + 1)) 1
            (AbstractSimplicialComplex.faceInclusion _ s p.2)).1 +
        ((Set.projIcc (0 : ℝ) 1 zero_le_one ((2 : ℝ) ^ (k.1 + 1) * p.1 - 1) : I) : ℝ) •
          (indexShiftUniversal (evenStepIdx k.1) (evenStepIdx_inj k.1) 1
            (AbstractSimplicialComplex.faceInclusion _ s p.2)).1
      rw [hproj]
      dsimp only [evenShiftFun]; simp only [hpos, ↓reduceDIte]
      set m := Nat.find (exists_pow_half_le p.1 hpos) with hm_def
      have hlo_all : (1 / 2 : ℝ) ^ (m + 1) ≤ p.1 := Nat.find_spec (exists_pow_half_le p.1 hpos)
      have hm_le : m ≤ k.1 := Nat.find_min' (exists_pow_half_le p.1 hpos) hp.1
      by_cases hmk : m = k.1
      · simp only [indexShiftUniversal_val, ← hm_def, hmk]
      · have hpeq : (p.1 : ℝ) = (1 / 2 : ℝ) ^ k.1 := le_antisymm hp.2 (le_trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hlo_all)
        have hm1 : m + 1 = k.1 := by
          by_contra hne
          linarith [pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2)
            (by norm_num) (by omega : m + 1 < k.1)]
        have hsm : (2 : ℝ) ^ k.1 * (p.1 : ℝ) - 1 = 0 := by
          rw [hpeq, ← mul_pow]; norm_num
        have hsk : (2 : ℝ) ^ (k.1 + 1) * (p.1 : ℝ) - 1 = 1 := by
          rw [hpeq, pow_succ, mul_assoc, mul_comm (2 : ℝ), ← mul_assoc, ← mul_pow]; norm_num
        simp only [indexShiftUniversal_val, ← hm_def, hm1, hsm, hsk, sub_zero, sub_self, one_smul,
          zero_smul, add_zero, zero_add]
    have hcov : Set.univ ⊆ S0 ∪ ⋃ k : Fin N, Sk k := fun p _ ↦ by
      by_cases hp : (p.1 : ℝ) ≤ (1 / 2 : ℝ) ^ N
      · exact Or.inl hp
      · right
        have hpos : (0 : ℝ) < p.1 := lt_of_lt_of_le (by positivity) (le_of_not_ge hp)
        set k := Nat.find (exists_pow_half_le p.1 hpos)
        have hlo : (1 / 2 : ℝ) ^ (k + 1) ≤ p.1 := Nat.find_spec (exists_pow_half_le p.1 hpos)
        have hhi : (p.1 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by
          cases hk : k with
          | zero => simpa using p.1.2.2
          | succ m =>
              have hlt : m < k := by omega
              exact le_of_lt (lt_of_not_ge (Nat.find_min (exists_pow_half_le p.1 hpos) hlt))
        have hkN : k < N := by
          by_contra hge
          exact hp (le_trans hhi (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)))
        exact Set.mem_iUnion.2 ⟨⟨k, hkN⟩, hlo, hhi⟩
    exact continuousOn_univ.1 ((hS0_ct.union_of_isClosed
      ((locallyFinite_of_finite _).continuousOn_iUnion hSk_cl hSk_ct)
      hS0_cl (isClosed_iUnion_of_finite hSk_cl)).mono hcov)
  map_zero_left x := by simp [evenShiftFun]
  map_one_left x := by
    have hpos : (0 : ℝ) < (1 : I) := zero_lt_one
    have hk0 : Nat.find (exists_pow_half_le (1 : I) hpos) = 0 :=
      (Nat.find_eq_zero (exists_pow_half_le (1 : I) hpos)).2 (by norm_num)
    apply Subtype.ext
    dsimp only [evenShiftFun]; simp only [hpos, ↓reduceDIte]
    simp only [hk0, zero_add, pow_one, Set.Icc.coe_one, mul_one,
      show (2 : ℝ) - 1 = 1 by norm_num, sub_self, zero_smul, one_smul, zero_add,
      indexShiftUniversal_val, evenStepIdx, Nat.not_lt_zero, ↓reduceIte]

private lemma evenShiftFun_smul (g : G) (t : I) (x : universalGSpace G) :
    evenShiftFun (t, g • x) = g • evenShiftFun (t, x) := by
  dsimp only [evenShiftFun]; split_ifs with ht
  · apply Subtype.ext
    simp only [indexShiftUniversal_smul, universalGSpace_smul_val,
      Finsupp.mapDomain_add, Finsupp.mapDomain_smul]
  · rfl

private def descendClassifyingSpaceHomotopy {f₀ f₁ : C(classifyingSpace G, classifyingSpace G)}
    {F₀ F₁ : C(universalGSpace G, universalGSpace G)} (H : F₀.Homotopy F₁)
    (hG : ∀ (g : G) (t : I) (x : universalGSpace G), H (t, g • x) = g • H (t, x))
    (h0 : ∀ x, f₀ (classifyingSpaceProj G x) = classifyingSpaceProj G (F₀ x))
    (h1 : ∀ x, f₁ (classifyingSpaceProj G x) = classifyingSpaceProj G (F₁ x)) :
    f₀.Homotopy f₁ := by
  let step (t : I) : C(classifyingSpace G, classifyingSpace G) :=
    classifyingSpaceLift ⟨fun x ↦ classifyingSpaceProj G (H (t, x)),
      (continuous_classifyingSpaceProj G).comp (H.continuous.comp
        (continuous_const.prodMk continuous_id))⟩
      fun g x ↦ by
        change classifyingSpaceProj G (H (t, g • x)) = classifyingSpaceProj G (H (t, x))
        rw [hG g t x, classifyingSpaceProj_smul]
  have hstep : ∀ t x, step t (classifyingSpaceProj G x) = classifyingSpaceProj G (H (t, x)) :=
    fun t x ↦ classifyingSpaceLift_apply _ _ x
  exact
    { toFun := fun p ↦ step p.1 p.2
      continuous_toFun := (isQuotientMap_classifyingSpaceProj G).continuous_lift_prod_right
        (((continuous_classifyingSpaceProj G).comp H.continuous).congr
          fun p ↦ (hstep p.1 p.2).symm)
      map_zero_left := fun y ↦ by
        obtain ⟨x, rfl⟩ := classifyingSpaceProj_surjective G y; rw [hstep, H.apply_zero, h0]
      map_one_left := fun y ↦ by
        obtain ⟨x, rfl⟩ := classifyingSpaceProj_surjective G y; rw [hstep, H.apply_one, h1] }

/-- **Whitehead Inner-Automorphism Homotopy on `BG`**: explicit free homotopy between `B(c_g)` and
`id_{BG}` on Milnor's classifying space `classifyingSpace G`. -/
def classifyingSpaceConjHomotopy (g : G) :
    (conjHom g).classifyingSpaceMap.Homotopy (ContinuousMap.id (classifyingSpace G)) := by
  let rMap := indexShiftUniversal (G := G) _root_.id Function.injective_id g⁻¹
  let H1 : rMap.Homotopy (indexShiftUniversal (fun i ↦ 2 * i) mulTwo_injective g⁻¹) :=
    { toFun := fun p ↦ evenShiftFun (p.1, rMap p.2)
      continuous_toFun := (evenShiftHomotopy (G := G)).continuous.comp
        (continuous_fst.prodMk (rMap.continuous.comp continuous_snd))
      map_zero_left := fun x ↦ (evenShiftHomotopy (G := G)).apply_zero (rMap x)
      map_one_left := fun x ↦
        ((evenShiftHomotopy (G := G)).apply_one (rMap x)).trans (Subtype.ext <| by
        rw [indexShiftUniversal_val, indexShiftUniversal_val, indexShiftUniversal_val,
          ← Finsupp.mapDomain_comp]
        exact Finsupp.mapDomain_congr fun v _ ↦ by simp) }
  let H2 := contiguousShiftHomotopy (G := G) mulTwo_injective mulTwoAddOne_injective
    (k₁ := g⁻¹) (k₂ := 1) fun _ _ h ↦ by exfalso; omega
  let H3 := contiguousShiftHomotopy (G := G) mulTwoAddOne_injective mulTwo_injective
    (k₁ := 1) (k₂ := 1) fun _ _ h ↦ by exfalso; omega
  let H4 := (evenShiftHomotopy (G := G)).symm
  refine descendClassifyingSpaceHomotopy ((H1.trans H2).trans (H3.trans H4)) ?_ ?_ (fun _ ↦ rfl)
  · intro h t x
    have htr : ∀ {A B C : C(universalGSpace G, universalGSpace G)} (P : A.Homotopy B)
        (Q : B.Homotopy C), (∀ s y, P (s, h • y) = h • P (s, y)) →
        (∀ s y, Q (s, h • y) = h • Q (s, y)) →
        ∀ s y, (P.trans Q) (s, h • y) = h • (P.trans Q) (s, y) := fun P Q hP hQ s y ↦ by
      simp only [ContinuousMap.Homotopy.trans_apply]; split_ifs <;> [exact hP _ y; exact hQ _ y]
    have hct : ∀ {e₁ e₂ : ℕ → ℕ} (he₁ : Function.Injective e₁)
        (he₂ : Function.Injective e₂) {k₁ k₂ : G}
        (hc : ∀ i j, e₁ i = e₂ j → i = j ∧ k₁ = k₂) (s : I) (y : universalGSpace G),
        contiguousShiftHomotopy he₁ he₂ hc (s, h • y) =
          h • contiguousShiftHomotopy he₁ he₂ hc (s, y) := by
      intro _ _ _ _ _ _ _ s y
      apply Subtype.ext
      change (1 - (s : ℝ)) • (indexShiftUniversal _ _ _ (h • y)).1 +
          (s : ℝ) • (indexShiftUniversal _ _ _ (h • y)).1 =
        (h • (⟨(1 - (s : ℝ)) • (indexShiftUniversal _ _ _ y).1 +
          (s : ℝ) • (indexShiftUniversal _ _ _ y).1, _⟩ : universalGSpace G)).1
      simp only [indexShiftUniversal_smul, universalGSpace_smul_val, Finsupp.mapDomain_add,
        Finsupp.mapDomain_smul]
    refine htr (H1.trans H2) (H3.trans H4)
      (htr H1 H2 (fun s y ↦ by
        change evenShiftFun (s, rMap (h • y)) = h • evenShiftFun (s, rMap y)
        rw [indexShiftUniversal_smul, evenShiftFun_smul])
        (hct mulTwo_injective mulTwoAddOne_injective _))
      (htr H3 H4 (hct mulTwoAddOne_injective mulTwo_injective _)
        (fun s y ↦ evenShiftFun_smul h (σ s) y)) t x
  · intro x; rw [MonoidHom.classifyingSpaceMap_proj, conjHom_universalGSpaceMap_eq,
      classifyingSpaceProj_smul]

/-- **Whitehead Inner-Automorphism Homotopy Lemma**: `B(c_g)` is freely homotopic to `id_{BG}`. -/
theorem classifyingSpaceMap_conjHom_homotopic_id (g : G) :
    (conjHom g).classifyingSpaceMap.Homotopic (ContinuousMap.id (classifyingSpace G)) :=
  ⟨classifyingSpaceConjHomotopy g⟩

/-- Inner conjugation induces the identity on `H_n(BG; k)` for every commutative ring `k`. -/
theorem homologyMap_classifyingSpaceMap_conjHom_eq_id (k : Type u) [CommRing k] (g : G) (n : ℕ) :
    HomologicalComplex.homologyMap
        ((TauCeti.singularChains k).map
          (TopCat.ofHom (conjHom g).classifyingSpaceMap :
            TopCat.of (classifyingSpace G) ⟶ TopCat.of (classifyingSpace G))) n =
      𝟙 (((TauCeti.singularChains k).obj (TopCat.of (classifyingSpace G))).homology n) := by
  have h := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom (conjHom g).classifyingSpaceMap) (g := 𝟙 (TopCat.of (classifyingSpace G)))
    (classifyingSpaceConjHomotopy g) (ModuleCat.of k k) n
  simpa only [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id] using h

/-- Inner conjugation induces the identity on group homology `H_n(G; k)`. -/
theorem groupHomology_map_conjHom_eq_id (k : Type u) [CommRing k] (g : G) (n : ℕ) :
    groupHomology.map (conjHom g) (A := Rep.trivial k G k) (B := Rep.trivial k G k)
        (𝟙 (Rep.trivial k G k)) n =
      𝟙 (groupHomology (Rep.trivial k G k) n) := by
  have hnat := (conjHom g).classifyingSpaceSingularHomologyIsoGroupHomology_hom_naturality k n
  rw [homologyMap_classifyingSpaceMap_conjHom_eq_id k g n, Category.id_comp] at hnat
  exact (cancel_epi (classifyingSpaceSingularHomologyIsoGroupHomology k G n).hom).1
    (hnat.symm.trans (Category.comp_id _).symm)

/-- Conjugate homomorphisms `ψ = c_g ∘ φ` induce homotopic maps on Milnor classifying spaces. -/
theorem classifyingSpaceMap_homotopic_of_conj {H : Type u} [Group H] (φ ψ : H →* G) (g : G)
    (h : (conjHom g).comp φ = ψ) :
    ψ.classifyingSpaceMap.Homotopic φ.classifyingSpaceMap := by
  rw [← h, MonoidHom.classifyingSpaceMap_comp]
  exact ⟨{
    toFun := fun p ↦ classifyingSpaceConjHomotopy g (p.1, φ.classifyingSpaceMap p.2)
    continuous_toFun := (classifyingSpaceConjHomotopy g).continuous.comp
      (continuous_fst.prodMk (φ.classifyingSpaceMap.continuous.comp continuous_snd))
    map_zero_left := fun x ↦
      (classifyingSpaceConjHomotopy g).apply_zero (φ.classifyingSpaceMap x)
    map_one_left := fun x ↦
      (classifyingSpaceConjHomotopy g).apply_one (φ.classifyingSpaceMap x) }⟩

/-- Conjugate homomorphisms `ψ = c_g ∘ φ` induce equal morphisms on `H_n(B-; k)`. -/
theorem homologyMap_classifyingSpaceMap_eq_of_conj {H : Type u} [Group H] (k : Type u)
    [CommRing k] (φ ψ : H →* G) (g : G) (h : (conjHom g).comp φ = ψ) (n : ℕ) :
    HomologicalComplex.homologyMap
        ((TauCeti.singularChains k).map (TopCat.ofHom ψ.classifyingSpaceMap)) n =
      HomologicalComplex.homologyMap
        ((TauCeti.singularChains k).map (TopCat.ofHom φ.classifyingSpaceMap)) n :=
  TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (classifyingSpaceMap_homotopic_of_conj φ ψ g h).some (ModuleCat.of k k) n

end InnerAutomorphismHomotopy

section TrivialHomotopy

universe u

/-- The trivial homomorphism `1 : G →* H` induces a map `BG → BH` homotopic to `const b₀`. -/
theorem classifyingSpaceMap_one_homotopic_const (G H : Type u) [Group G] [Group H] :
    (1 : G →* H).classifyingSpaceMap.Homotopic
      (ContinuousMap.const (classifyingSpace G) (classifyingSpaceBasepoint H)) := by
  let invP : C(classifyingSpace PUnit.{u + 1}, universalGSpace PUnit.{u + 1}) :=
    classifyingSpaceLift (ContinuousMap.id _) fun g x ↦ by
      have hg : g = 1 := Subsingleton.elim g 1
      subst hg
      exact congrArg (ContinuousMap.id _)
        (Subtype.ext (by simp [universalGSpace_smul_val]))
  let eP : universalGSpace PUnit.{u + 1} ≃ₜ classifyingSpace PUnit.{u + 1} :=
    { toFun := classifyingSpaceProj PUnit.{u + 1}
      invFun := invP
      left_inv := fun x ↦ classifyingSpaceLift_apply _ _ x
      right_inv := fun y ↦ by
        obtain ⟨x, rfl⟩ := classifyingSpaceProj_surjective PUnit.{u + 1} y
        exact congrArg (classifyingSpaceProj PUnit.{u + 1}) (classifyingSpaceLift_apply _ _ x)
      continuous_toFun := continuous_classifyingSpaceProj PUnit.{u + 1}
      continuous_invFun := invP.continuous }
  have hC : ContractibleSpace (classifyingSpace PUnit.{u + 1}) := eP.symm.contractibleSpace
  obtain ⟨p₀, ⟨Hp⟩⟩ := id_nullhomotopic (classifyingSpace PUnit.{u + 1})
  have h1 : (1 : G →* H) = (1 : PUnit.{u + 1} →* H).comp (1 : G →* PUnit.{u + 1}) := by
    ext; rfl
  have h0 : ContinuousMap.const (classifyingSpace G) (classifyingSpaceBasepoint H) =
      (1 : PUnit.{u + 1} →* H).classifyingSpaceMap.comp
        (ContinuousMap.const (classifyingSpace G) (classifyingSpaceBasepoint PUnit.{u + 1})) := by
    ext x; exact (MonoidHom.classifyingSpaceMap_basepoint (1 : PUnit.{u + 1} →* H)).symm
  rw [h1, MonoidHom.classifyingSpaceMap_comp, h0]
  have hP : (1 : G →* PUnit.{u + 1}).classifyingSpaceMap.Homotopic
      (ContinuousMap.const (classifyingSpace G) (classifyingSpaceBasepoint PUnit.{u + 1})) := by
    let Hc (f : C(classifyingSpace G, classifyingSpace PUnit.{u + 1})) :
        f.Homotopy (ContinuousMap.const (classifyingSpace G) p₀) :=
      { toFun := fun q ↦ Hp (q.1, f q.2)
        continuous_toFun := Hp.continuous.comp
          (continuous_fst.prodMk (f.continuous.comp continuous_snd))
        map_zero_left := fun x ↦ Hp.apply_zero (f x)
        map_one_left := fun x ↦ Hp.apply_one (f x) }
    exact ⟨(Hc _).trans (Hc _).symm⟩
  exact ⟨{
    toFun := fun q ↦ (1 : PUnit.{u + 1} →* H).classifyingSpaceMap (hP.some q)
    continuous_toFun :=
      (1 : PUnit.{u + 1} →* H).classifyingSpaceMap.continuous.comp hP.some.continuous
    map_zero_left := fun x ↦ congrArg _ (hP.some.apply_zero x)
    map_one_left := fun x ↦ congrArg _ (hP.some.apply_one x) }⟩

end TrivialHomotopy

end PaperLib.Algebra.KTheory.QuillenPlus.PlusHSpaceStructure

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.ToleratedTverberg.Basic

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Mulzer–Stein Projection-Halving Bounds and Cardinality Lower Bounds

This module establishes the all-dimension projection-halving upper bound of Mulzer and Stein
(*Internat. J. Comput. Geom. Appl.* 24 (2014), 261–273) on tolerant Tverberg partitions and the
tolerated Tverberg number `Convex.toleratedTverbergNumber`, together with the general cardinality
lower bound and hypothesis-sharpness counterexamples for the Soberón–Strausz bound:

1. **All-dimension Mulzer–Stein (2014) projection-halving theorem**:
   `Convex.hasIndexedTolerantPartition_mulzer_stein`, `Convex.hasTolerantPartition_mulzer_stein`,
   and `Convex.mulzer_stein_toleratedTverbergNumber_le`, proving by median-coordinate halving on
   point families that `N(d, t, r) ≤ 2 ^ (d - 1) * (r * (t + 2) - 1)` for all `1 ≤ d` and `1 ≤ r`.
2. **Cardinality lower bound and hypothesis-sharpness counterexamples**:
   `Convex.mul_succ_le_of_hasIndexedTolerantPartition` (showing `r * (t + 1) ≤ n` for any indexed
   `t`-tolerant `r`-partition of `n` points),
   `Convex.not_toleratedTverbergNumber_le_soberonStrausz_r_eq_one` (refuting the Soberón–Strausz
   formula at `r = 1` for `1 ≤ d` and `1 ≤ t`), and
   `Convex.not_hasIndexedTolerantPartition_dim_zero_three` (refuting indexed tolerant partitions of
   `3` points at `d = 0, r = 2, t = 1`).

## Main declarations

* `Convex.hasIndexedTolerantPartition_mulzer_stein`
* `Convex.hasTolerantPartition_mulzer_stein`
* `Convex.mulzer_stein_toleratedTverbergNumber_le`
* `Convex.mul_succ_le_of_hasIndexedTolerantPartition`
* `Convex.not_toleratedTverbergNumber_le_soberonStrausz_r_eq_one`
* `Convex.not_hasIndexedTolerantPartition_dim_zero_three`
-/

namespace Convex

section MulzerSteinAllDim

open scoped Pointwise

private lemma exists_mem_convexHull_pair_last_eq {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin (d + 1))} {c : ℝ}
    (huc : u (Fin.last d) ≤ c) (hcv : c ≤ v (Fin.last d)) :
    ∃ z ∈ convexHull ℝ ({u, v} : Set (EuclideanSpace ℝ (Fin (d + 1)))),
      z (Fin.last d) = c := by
  by_cases huv : u (Fin.last d) = v (Fin.last d)
  · refine ⟨u, subset_convexHull ℝ _ (Set.mem_insert u {v}), by linarith⟩
  · have hlt : u (Fin.last d) < v (Fin.last d) := lt_of_le_of_ne (huc.trans hcv) huv
    have hpos : 0 < v (Fin.last d) - u (Fin.last d) := sub_pos.mpr hlt
    let θ : ℝ := (v (Fin.last d) - c) / (v (Fin.last d) - u (Fin.last d))
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hcv) hpos.le
    have hθ1 : 0 ≤ 1 - θ := by
      have hle : θ ≤ 1 := (div_le_one hpos).mpr (by linarith)
      linarith
    refine ⟨θ • u + (1 - θ) • v,
      (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Set.mem_insert u {v}))
        (subset_convexHull ℝ _ (Set.mem_insert_of_mem u rfl)) hθ0 hθ1 (by ring), ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, θ]
    field_simp [hpos.ne']
    ring

private lemma hasIndexedTolerantPartition_succ_of_two_mul {d m r t : ℕ} (hm : 0 < m)
    (ih : ∀ z' : Fin m → EuclideanSpace ℝ (Fin d), HasIndexedTolerantPartition z' r t)
    (f : Fin (2 * m) → EuclideanSpace ℝ (Fin (d + 1))) :
    HasIndexedTolerantPartition f r t := by
  let g : Fin (2 * m) → ℝ := fun j ↦ f j (Fin.last d)
  let σ : Equiv.Perm (Fin (2 * m)) := Tuple.sort g
  have hg_mono : Monotone (g ∘ σ) := Tuple.monotone_sort g
  let p : Fin m ↪ Fin (2 * m) :=
    ⟨fun k ↦ σ ⟨k.val, by omega⟩,
      fun k₁ k₂ h ↦ Fin.ext (Fin.mk.inj (σ.injective h))⟩
  let q : Fin m ↪ Fin (2 * m) :=
    ⟨fun k ↦ σ ⟨m + k.val, by omega⟩,
      fun k₁ k₂ h ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj (σ.injective h)))⟩
  have hpq_ne : ∀ k₁ k₂ : Fin m, p k₁ ≠ q k₂ := by
    intro k₁ k₂ h
    have hval := Fin.mk.inj (σ.injective h)
    have hk₁ := k₁.isLt
    omega
  let c : ℝ := g (σ ⟨m - 1, by omega⟩)
  have hpc : ∀ k : Fin m, f (p k) (Fin.last d) ≤ c := fun k ↦
    hg_mono (Fin.mk_le_mk.mpr (by have := k.isLt; omega))
  have hcq : ∀ k : Fin m, c ≤ f (q k) (Fin.last d) := fun k ↦
    hg_mono (Fin.mk_le_mk.mpr (by omega))
  choose z hz_mem hz_last using fun k : Fin m ↦
    exists_mem_convexHull_pair_last_eq (hpc k) (hcq k)
  let z' : Fin m → EuclideanSpace ℝ (Fin d) :=
    fun k ↦ WithLp.toLp 2 (fun l : Fin d ↦ z k l.castSucc)
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    { toFun := fun w ↦ WithLp.toLp 2 (Fin.lastCases 0 (fun l ↦ w l))
      map_add' := fun u v ↦ by ext j; refine Fin.lastCases ?_ (fun l ↦ ?_) j <;> simp
      map_smul' := fun s u ↦ by ext j; refine Fin.lastCases ?_ (fun l ↦ ?_) j <;> simp }
  let v₀ : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 (Fin.lastCases c (fun _ ↦ 0))
  have hlift_z' : ∀ k : Fin m, v₀ + L (z' k) = z k := by
    intro k
    ext j
    refine Fin.lastCases ?_ (fun l ↦ ?_) j
    · simp [v₀, L, hz_last k]
    · simp [v₀, L, z']
  rcases hasIndexedTolerantPartition_iff.mp (ih z') with ⟨Q, hQ⟩
  rcases isIndexedTolerantPartition_iff.mp hQ with ⟨hQ_disj, hQ_cov, hQ_tol⟩
  let P : Fin r → Finset (Fin (2 * m)) := fun i ↦ (Q i).map p ∪ (Q i).map q
  refine hasIndexedTolerantPartition_iff.mpr ⟨P, isIndexedTolerantPartition_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · intro i₁ i₂ hne
    dsimp only [Function.onFun, P]
    have hdisjQ := hQ_disj hne
    have hpp : Disjoint ((Q i₁).map p) ((Q i₂).map p) := (Finset.disjoint_map p).mpr hdisjQ
    have hqq : Disjoint ((Q i₁).map q) ((Q i₂).map q) := (Finset.disjoint_map q).mpr hdisjQ
    have hpq : Disjoint ((Q i₁).map p) ((Q i₂).map q) := by
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      rcases Finset.mem_map.mp hj₁ with ⟨k₁, -, rfl⟩
      rcases Finset.mem_map.mp hj₂ with ⟨k₂, -, hqk₂⟩
      exact hpq_ne k₁ k₂ hqk₂.symm
    have hqp : Disjoint ((Q i₁).map q) ((Q i₂).map p) := by
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      rcases Finset.mem_map.mp hj₁ with ⟨k₁, -, rfl⟩
      rcases Finset.mem_map.mp hj₂ with ⟨k₂, -, hpk₂⟩
      exact hpq_ne k₂ k₁ hpk₂
    exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hpp, hpq⟩, Finset.disjoint_union_right.mpr ⟨hqp, hqq⟩⟩
  · intro j
    let a : Fin (2 * m) := σ.symm j
    by_cases ha : a.val < m
    · let k : Fin m := ⟨a.val, ha⟩
      obtain ⟨i, hkQ⟩ := hQ_cov k
      refine ⟨i, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨k, hkQ, ?_⟩)⟩
      change σ ⟨a.val, _⟩ = j
      simp [a]
    · let k : Fin m := ⟨a.val - m, by omega⟩
      obtain ⟨i, hkQ⟩ := hQ_cov k
      refine ⟨i, Finset.mem_union_right _ (Finset.mem_map.mpr ⟨k, hkQ, ?_⟩)⟩
      have hmk : (⟨m + k.val, by omega⟩ : Fin (2 * m)) = a := Fin.ext (by dsimp [k]; omega)
      change σ ⟨m + k.val, _⟩ = j
      rw [hmk]
      simp [a]
  · intro J hJ_card
    let K : Finset (Fin m) := Finset.univ.filter (fun k : Fin m ↦ p k ∈ J ∨ q k ∈ J)
    have hK_card : K.card ≤ t := by
      let toJ : K → J := fun k ↦
        if hpJ : p k.1 ∈ J then ⟨p k.1, hpJ⟩
        else ⟨q k.1, ((Finset.mem_filter.mp k.2).2).resolve_left hpJ⟩
      have htoJ_inj : Function.Injective toJ := by
        intro k₁ k₂ heq
        have hval : (toJ k₁).1 = (toJ k₂).1 := congrArg Subtype.val heq
        dsimp only [toJ] at hval
        split_ifs at hval with h₁ h₂ h₂
        · exact Subtype.ext (p.injective hval)
        · exact (hpq_ne k₁.1 k₂.1 hval).elim
        · exact (hpq_ne k₂.1 k₁.1 hval.symm).elim
        · exact Subtype.ext (q.injective hval)
      have hleJ : K.card ≤ J.card := by
        simpa using Fintype.card_le_of_injective toJ htoJ_inj
      exact hleJ.trans hJ_card
    obtain ⟨w', hw'⟩ := hQ_tol K hK_card
    refine ⟨v₀ + L w', Set.mem_iInter.mpr fun i ↦ ?_⟩
    have hw'_i := Set.mem_iInter.mp hw' i
    have h_in_z : v₀ + L w' ∈ convexHull ℝ (z '' ((Q i : Set (Fin m)) \ (K : Set (Fin m)))) := by
      have h1 : v₀ +ᵥ L w' ∈ v₀ +ᵥ (L '' convexHull ℝ (z' '' ((Q i : Set _) \ (K : Set _)))) :=
        ⟨L w', ⟨w', hw'_i, rfl⟩, rfl⟩
      rw [LinearMap.image_convexHull, ← convexHull_vadd] at h1
      have hset : v₀ +ᵥ (L '' (z' '' ((Q i : Set (Fin m)) \ (K : Set (Fin m))))) =
          z '' ((Q i : Set (Fin m)) \ (K : Set (Fin m))) := by
        ext y
        simp only [Set.mem_vadd_set, Set.mem_image, vadd_eq_add]
        constructor
        · rintro ⟨_, ⟨_, ⟨k, hk, rfl⟩, rfl⟩, rfl⟩
          exact ⟨k, hk, (hlift_z' k).symm⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨L (z' k), ⟨z' k, ⟨k, hk, rfl⟩, rfl⟩, hlift_z' k⟩
      rwa [hset] at h1
    refine convexHull_min ?_ (convex_convexHull ℝ _) h_in_z
    rintro _ ⟨k, ⟨hkQ, hkK⟩, rfl⟩
    have hnot : ¬ (p k ∈ J ∨ q k ∈ J) := fun hor ↦
      hkK (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hor⟩))
    push Not at hnot
    have hp_mem : f (p k) ∈ f '' ((P i : Set (Fin (2 * m))) \ (J : Set (Fin (2 * m)))) :=
      ⟨p k, ⟨Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨k, hkQ, rfl⟩)),
        hnot.1⟩, rfl⟩
    have hq_mem : f (q k) ∈ f '' ((P i : Set (Fin (2 * m))) \ (J : Set (Fin (2 * m)))) :=
      ⟨q k, ⟨Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_map.mpr ⟨k, hkQ, rfl⟩)),
        hnot.2⟩, rfl⟩
    refine convexHull_mono ?_ (hz_mem k)
    rintro _ (rfl | rfl)
    · exact hp_mem
    · exact hq_mem

/-- **Mulzer–Stein (2014) all-dimension indexed projection-halving theorem**: for every `1 ≤ d`,
`1 ≤ r`, and `t : ℕ`, every indexed point family of length `2 ^ (d - 1) * (r * (t + 2) - 1)` in
`EuclideanSpace ℝ (Fin d)` admits an indexed `t`-tolerant `r`-partition. -/
public theorem hasIndexedTolerantPartition_mulzer_stein {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r)
    (t : ℕ) (f : Fin (2 ^ (d - 1) * (r * (t + 2) - 1)) → EuclideanSpace ℝ (Fin d)) :
    HasIndexedTolerantPartition f r t := by
  induction d, hd using Nat.le_induction with
  | base =>
    have hm : 2 ^ (1 - 1) * (r * (t + 2) - 1) = r * (t + 2) - 1 := by simp
    let e : Fin (r * (t + 2) - 1) ≃ Fin (2 ^ (1 - 1) * (r * (t + 2) - 1)) :=
      (Fin.castOrderIso hm.symm).toEquiv
    exact (hasIndexedTolerantPartition_comp_equiv_iff e f).mp
      (hasIndexedTolerantPartition_dim_one hr t (f ∘ e))
  | succ d hd ih =>
    let m := 2 ^ (d - 1) * (r * (t + 2) - 1)
    have hm_pos : 0 < m := by
      have hpow : 0 < 2 ^ (d - 1) := Nat.pos_of_ne_zero (by positivity)
      have hrt : 0 < r * (t + 2) - 1 := by
        have hmul : 2 ≤ r * (t + 2) := by nlinarith
        omega
      exact Nat.mul_pos hpow hrt
    have hm_eq : 2 ^ (d + 1 - 1) * (r * (t + 2) - 1) = 2 * m := by
      have hd_sub : d + 1 - 1 = (d - 1) + 1 := by omega
      rw [hd_sub, pow_succ']
      ring
    let e : Fin (2 * m) ≃ Fin (2 ^ (d + 1 - 1) * (r * (t + 2) - 1)) :=
      (Fin.castOrderIso hm_eq.symm).toEquiv
    exact (hasIndexedTolerantPartition_comp_equiv_iff e f).mp
      (hasIndexedTolerantPartition_succ_of_two_mul hm_pos ih (f ∘ e))

/-- **Mulzer–Stein (2014) finite-dimensional vector-space bound**: in any finite-dimensional real
vector space `E` with `1 ≤ Module.finrank ℝ E` and `1 ≤ r`, every finite set `X : Finset E` with
`2 ^ (Module.finrank ℝ E - 1) * (r * (t + 2) - 1) ≤ X.card` admits a `t`-tolerant `r`-partition. -/
public theorem hasTolerantPartition_mulzer_stein {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {r t : ℕ} (hd : 1 ≤ Module.finrank ℝ E) (hr : 1 ≤ r)
    {X : Finset E} (hcard : 2 ^ (Module.finrank ℝ E - 1) * (r * (t + 2) - 1) ≤ X.card) :
    HasTolerantPartition X r t := by
  let d := Module.finrank ℝ E
  let m := 2 ^ (d - 1) * (r * (t + 2) - 1)
  obtain ⟨X₀, hX₀_sub, hX₀_card⟩ := Finset.exists_subset_card_eq hcard
  let eX : Fin m ≃ X₀ := (Fin.castOrderIso hX₀_card).toEquiv.symm.trans X₀.equivFin.symm
  let emb : Fin m ↪ E := ⟨fun j ↦ (eX j).1, fun i j hij ↦ eX.injective (Subtype.ext hij)⟩
  have hsub : Finset.univ.map emb ⊆ X := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨j, -, rfl⟩
    exact hX₀_sub (eX j).2
  let eE : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (Module.finBasis ℝ E).equivFun.trans (EuclideanSpace.equiv (Fin d) ℝ).symm.toLinearEquiv
  have hind : HasIndexedTolerantPartition emb r t :=
    (hasIndexedTolerantPartition_comp_affineEquiv_iff eE.toAffineEquiv emb).mp
      (hasIndexedTolerantPartition_mulzer_stein hd hr t (eE.toAffineEquiv ∘ emb))
  exact hind.hasTolerantPartition_of_subset hr hsub

/-- **Mulzer–Stein (2014) tolerated Tverberg number upper bound**: for `1 ≤ d`, `1 ≤ r`, and any
`t : ℕ`, `toleratedTverbergNumber d t r ≤ 2 ^ (d - 1) * (r * (t + 2) - 1)`. -/
theorem mulzer_stein_toleratedTverbergNumber_le {d r : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (t : ℕ) :
    toleratedTverbergNumber d t r ≤ 2 ^ (d - 1) * (r * (t + 2) - 1) :=
  toleratedTverbergNumber_le_of_forall fun _ hcard ↦
    hasTolerantPartition_mulzer_stein (by simpa [finrank_euclideanSpace_fin] using hd) hr
      (by simpa [finrank_euclideanSpace_fin] using hcard)

end MulzerSteinAllDim


section Sharpness

/-- Hypothesis-sharpness at `r = 1`: for `1 ≤ d` and `1 ≤ t`, the Soberón–Strausz expression
`(r - 1) * (t + 1) * (d + 1) + 1` evaluates to `1`, whereas
`toleratedTverbergNumber d t 1 = t + 1 ≥ 2`. -/
theorem not_toleratedTverbergNumber_le_soberonStrausz_r_eq_one {d t : ℕ} (hd : 1 ≤ d)
    (ht : 1 ≤ t) :
    ¬ toleratedTverbergNumber d t 1 ≤ (1 - 1) * (t + 1) * (d + 1) + 1 := by
  rw [toleratedTverbergNumber_one_right hd t]
  omega

/-- Hypothesis-sharpness at `d = 0`: although `(2 - 1) * (1 + 1) * (0 + 1) + 1 = 3`, no indexed
family `f : Fin 3 → EuclideanSpace ℝ (Fin 0)` admits an indexed `1`-tolerant `2`-partition. -/
theorem not_hasIndexedTolerantPartition_dim_zero_three :
    ∀ f : Fin 3 → EuclideanSpace ℝ (Fin 0), ¬ HasIndexedTolerantPartition f 2 1 := by
  rintro f ⟨P, hP⟩
  have h0 : 1 < (P 0).card := hP.lt_card_part 0
  have h1 : 1 < (P 1).card := hP.lt_card_part 1
  have hdisj : Disjoint (P 0) (P 1) := hP.1 (by decide)
  have hunion : (P 0 ∪ P 1).card = (P 0).card + (P 1).card :=
    Finset.card_union_of_disjoint hdisj
  have hle : (P 0 ∪ P 1).card ≤ 3 :=
    (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Finset.card_fin 3)
  omega

end Sharpness

end Convex

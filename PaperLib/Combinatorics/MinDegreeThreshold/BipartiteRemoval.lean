module

public import PaperLib.Combinatorics.MinDegreeThreshold.Removal

import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Non-Bipartite Behrend Barrier for Polynomial Graph Removal at Zero Minimum Degree

This module proves the reverse direction of Alon's (2002) bipartite characterization of
unrestricted polynomial graph removal (`γ = 0`) on canonical `SimpleGraph` carriers under standard
Lean axioms: no finite non-`2`-colorable simple graph `H` satisfies `H.IsPolyRemovalAdmissible 0`.

## Proof outline

1. Every finite simple graph `H` retracts onto a vertex-minimal subgraph `S₀` (`s = |V(S₀)| ≤ |W|`)
   whose endomorphisms obtained by restricting `g : H →g S₀` are automorphisms. When `H` is not
   `2`-colorable, `S₀` is not acyclic and contains a simple cycle of length `ℓ ≥ 3`.
2. Encoding points of the discrete Euclidean sphere in base `B = ℓ * d` yields a subset
   `A ⊆ {0, ..., M - 1}` (`M = B ^ D`) with no nontrivial solutions to
   `a₁ + ⋯ + a_{ℓ - 1} = (ℓ - 1) * b`.
3. Planting modulo-`r` separated shifted copies along `(x, a) ∈ Fin M × A` on `N = r * s ^ 2 * M`
   vertices (`r = |W|`) produces `M * #A` pairwise edge-disjoint copies of `H`, while core
   surjectivity and sphere convexity bound `cop(H, G)` by `O_H(M ^ (r - 1))`, refuting polynomial
   removal for large dimension `D` and box width `d`.

## Main declarations

* `SimpleGraph.not_isPolyRemovalAdmissible_zero_of_not_colorable_two`: `¬ H.Colorable 2 →
  ¬ H.IsPolyRemovalAdmissible 0` for every finite simple graph `H`.
-/

public section

open scoped Finset

namespace SimpleGraph

private noncomputable def isoOfBijectiveHomSelf {U : Type*} [Finite U] {F : SimpleGraph U}
    (h : F →g F) (hbij : Function.Bijective h) : F ≃g F where
  toEquiv := Equiv.ofBijective h hbij
  map_rel_iff' {a b} := by
    let fEdge : F.edgeSet → F.edgeSet := fun e ↦ ⟨Sym2.map h e.1, h.map_mem_edgeSet e.2⟩
    have hinj : Function.Injective fEdge := fun e₁ e₂ heq ↦
      Subtype.ext (Sym2.map.injective hbij.injective (congrArg Subtype.val heq))
    have hsurj : Function.Surjective fEdge := Finite.injective_iff_surjective.mp hinj
    change F.Adj (h a) (h b) ↔ F.Adj a b
    refine ⟨fun hab ↦ ?_, fun hab ↦ h.map_adj hab⟩
    obtain ⟨⟨e', he'⟩, heq⟩ := hsurj ⟨s(h a, h b), hab⟩
    have he_eq : e' = s(a, b) :=
      Sym2.map.injective hbij.injective (congrArg Subtype.val heq)
    rw [he_eq] at he'
    exact he'

@[simp]
private lemma isoOfBijectiveHomSelf_apply {U : Type*} [Finite U] {F : SimpleGraph U}
    (h : F →g F) (hbij : Function.Bijective h) (u : U) :
    isoOfBijectiveHomSelf h hbij u = h u := rfl

private lemma exists_core_subgraph {W : Type*} [Finite W] (H : SimpleGraph W) :
    ∃ S₀ : H.Subgraph, Nonempty (H →g S₀.coe) ∧
      ∀ g : H →g S₀.coe, Function.Bijective (g.comp S₀.coeCopy.toHom) := by
  classical
  have hex : ∃ s : ℕ, ∃ S : H.Subgraph, Nat.card S.verts = s ∧ Nonempty (H →g S.coe) :=
    ⟨Nat.card (⊤ : H.Subgraph).verts, ⊤, rfl, ⟨Subgraph.topIso.symm.toHom⟩⟩
  let s := Nat.find hex
  obtain ⟨S₀, hcard₀, hret⟩ := Nat.find_spec hex
  have hmin : ∀ (S : H.Subgraph), Nonempty (H →g S.coe) → s ≤ Nat.card S.verts :=
    fun S hne ↦ by
      by_contra hlt
      exact Nat.find_min hex (Nat.lt_of_not_ge hlt) ⟨S, rfl, hne⟩
  refine ⟨S₀, hret, fun g ↦ ?_⟩
  let h : S₀.coe →g S₀.coe := g.comp S₀.coeCopy.toHom
  let f : H →g S₀.coe := h.comp g
  let S₁ : H.Subgraph :=
    { verts := Subtype.val '' Set.range f
      Adj := fun a b ↦ ∃ x y : W, H.Adj x y ∧ (f x).1 = a ∧ (f y).1 = b
      adj_sub := by
        rintro _ _ ⟨x, y, hxy, rfl, rfl⟩
        exact S₀.adj_sub (f.map_adj hxy)
      edge_vert := by
        rintro _ _ ⟨x, _, _, rfl, _⟩
        exact ⟨f x, ⟨x, rfl⟩, rfl⟩
      symm := ⟨fun _ _ ⟨x, y, hxy, ha, hb⟩ ↦ ⟨y, x, hxy.symm, hb, ha⟩⟩ }
  have hhom₁ : Nonempty (H →g S₁.coe) :=
    ⟨⟨fun x ↦ ⟨(f x).1, ⟨f x, ⟨x, rfl⟩, rfl⟩⟩, fun {x y} hxy ↦ ⟨x, y, hxy, rfl, rfl⟩⟩⟩
  have hsub : S₁.verts ⊆ S₀.verts := by
    rintro _ ⟨u, _, rfl⟩; exact u.2
  have hle_card : Nat.card S₁.verts ≤ Nat.card S₀.verts :=
    Nat.card_mono S₀.verts.toFinite hsub
  have heq_card : Nat.card S₁.verts = Nat.card S₀.verts :=
    le_antisymm hle_card (hcard₀.trans_le (hmin S₁ hhom₁))
  have hsurj_f : Function.Surjective f := by
    cases nonempty_fintype W
    have heq_fin : S₁.verts.toFinset = S₀.verts.toFinset :=
      Finset.eq_of_subset_of_card_le (Set.toFinset_subset_toFinset.mpr hsub)
        (by simpa [Set.toFinset_card, ← Nat.card_eq_fintype_card] using heq_card.ge)
    intro u
    have hu_mem : u.1 ∈ S₁.verts := by
      have : u.1 ∈ S₀.verts.toFinset := Set.mem_toFinset.mpr u.2
      rwa [← heq_fin, Set.mem_toFinset] at this
    obtain ⟨u', ⟨x, rfl⟩, hval⟩ := hu_mem
    exact ⟨x, Subtype.ext hval⟩
  have hsurj_h : Function.Surjective h := fun u ↦ by
    obtain ⟨x, hx⟩ := hsurj_f u
    exact ⟨g x, hx⟩
  exact ⟨Finite.injective_iff_surjective.mpr hsurj_h, hsurj_h⟩

private lemma exists_core_cycle_relabel {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hnc : ¬ H.Colorable 2) :
    ∃ (s ℓ : ℕ) (H' : SimpleGraph (Fin s)) (ι : H'.Copy H) (ret : H →g H')
      (hℓ3 : 3 ≤ ℓ) (hℓs : ℓ ≤ s), s ≤ Fintype.card W ∧
      (∀ g : H →g H', Function.Bijective (g.comp ι.toHom)) ∧
      ((∀ t : ℕ, (ht : t + 1 < ℓ) → H'.Adj ⟨t, by omega⟩ ⟨t + 1, by omega⟩) ∧
        H'.Adj ⟨0, by omega⟩ ⟨ℓ - 1, by omega⟩) := by
  classical
  obtain ⟨S₀, ⟨ret₀⟩, hcore₀⟩ := exists_core_subgraph H
  have hnc_S₀ : ¬ S₀.coe.Colorable 2 := fun ⟨C⟩ ↦ hnc ⟨C.comp ret₀⟩
  have hnacyc : ¬ S₀.coe.IsAcyclic := fun hacyc ↦ hnc_S₀ hacyc.colorable_two
  obtain ⟨v₀, w₀, hw₀⟩ := not_isAcyclic_iff_exists_isCycle.mp hnacyc
  let ℓ := w₀.length
  have hℓ3 : 3 ≤ ℓ := hw₀.three_le_length
  obtain ⟨cyc⟩ := (cycleGraph_isContained_iff (n := ℓ) (by omega)).mpr ⟨v₀, w₀, hw₀, rfl⟩
  let s := Fintype.card S₀.verts
  have hℓs : ℓ ≤ s := by
    simpa [s] using Fintype.card_le_of_injective cyc cyc.injective
  have hsr : s ≤ Fintype.card W := by
    simpa [s] using Fintype.card_le_of_injective S₀.coeCopy S₀.coeCopy.injective
  let Cset : Finset S₀.verts := Finset.univ.image cyc.toHom
  have hCset_card : #Cset = ℓ := by
    rw [Finset.card_image_of_injective Finset.univ cyc.injective, Finset.card_fin]
  have hrem_card : #(Finset.univ \ Cset) = s - ℓ := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hCset_card]
  let eqRem : Fin (s - ℓ) ≃ (Finset.univ \ Cset : Finset S₀.verts) :=
    ((Finset.univ \ Cset).equivFinOfCardEq hrem_card).symm
  let toS₀ : Fin s → S₀.verts := fun i ↦
    if hi : i.1 < ℓ then cyc ⟨i.1, hi⟩ else (eqRem ⟨i.1 - ℓ, by omega⟩).1
  have htoS₀_inj : Function.Injective toS₀ := fun i₁ i₂ heq ↦ by
    dsimp only [toS₀] at heq
    split_ifs at heq with h1 h2 h2
    · exact Fin.ext (Fin.mk.inj (cyc.injective heq))
    · exfalso
      have hmem : cyc ⟨i₁.1, h1⟩ ∈ Cset := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      rw [heq] at hmem
      exact (Finset.mem_sdiff.mp (eqRem _).2).2 hmem
    · exfalso
      have hmem : cyc ⟨i₂.1, h2⟩ ∈ Cset := Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      rw [← heq] at hmem
      exact (Finset.mem_sdiff.mp (eqRem _).2).2 hmem
    · have hv := Fin.mk.inj (eqRem.injective (Subtype.ext heq))
      exact Fin.ext (by omega)
  let eS₀ : Fin s ≃ S₀.verts :=
    Equiv.ofBijective toS₀
      ((Fintype.bijective_iff_injective_and_card toS₀).mpr ⟨htoS₀_inj, Fintype.card_fin s⟩)
  let H' : SimpleGraph (Fin s) := S₀.coe.comap eS₀
  let isoH' : H' ≃g S₀.coe := { toEquiv := eS₀, map_rel_iff' := Iff.rfl }
  let ι : H'.Copy H := S₀.coeCopy.comp isoH'.toCopy
  let ret : H →g H' := isoH'.symm.toHom.comp ret₀
  have hcore : ∀ g : H →g H', Function.Bijective (g.comp ι.toHom) := fun g ↦ by
    have hbij := hcore₀ (isoH'.toHom.comp g)
    have hcomp_eq : (g.comp ι.toHom : Fin s → Fin s) =
        isoH'.symm ∘ ((isoH'.toHom.comp g).comp S₀.coeCopy.toHom) ∘ isoH' := by
      ext z; simp [ι, Iso.toCopy]
    rw [hcomp_eq]
    exact isoH'.symm.bijective.comp (hbij.comp isoH'.bijective)
  refine ⟨s, ℓ, H', ι, ret, hℓ3, hℓs, hsr, hcore, fun t ht ↦ ?_, ?_⟩
  · have ht_lt : t < ℓ := by omega
    have hadj_cyc : (cycleGraph ℓ).Adj ⟨t, ht_lt⟩ ⟨t + 1, ht⟩ := by
      rw [cycleGraph_adj']
      right
      rw [Fin.sub_val_of_le (Fin.le_iff_val_le_val.mpr (Nat.le_succ t))]
      dsimp; omega
    change S₀.coe.Adj (toS₀ ⟨t, _⟩) (toS₀ ⟨t + 1, _⟩)
    have h1 : toS₀ ⟨t, by omega⟩ = cyc ⟨t, ht_lt⟩ := by simp only [toS₀, ht_lt, ↓reduceDIte]
    have h2 : toS₀ ⟨t + 1, by omega⟩ = cyc ⟨t + 1, ht⟩ := by simp only [toS₀, ht, ↓reduceDIte]
    rw [h1, h2]
    exact cyc.toHom.map_adj hadj_cyc
  · have h0_lt : 0 < ℓ := by omega
    have hL_lt : ℓ - 1 < ℓ := by omega
    have hadj_cyc : (cycleGraph ℓ).Adj ⟨0, h0_lt⟩ ⟨ℓ - 1, hL_lt⟩ := by
      rw [cycleGraph_adj']
      left
      have hsub : (⟨0, h0_lt⟩ - ⟨ℓ - 1, hL_lt⟩ : Fin ℓ) = ⟨1, by omega⟩ := by
        ext; rw [Fin.coe_sub_iff_lt.mpr (show (⟨0, h0_lt⟩ : Fin ℓ) < ⟨ℓ - 1, hL_lt⟩ by
          simp [Fin.lt_def]; omega)]; dsimp; omega
      rw [hsub]
    change S₀.coe.Adj (toS₀ ⟨0, _⟩) (toS₀ ⟨ℓ - 1, _⟩)
    have h1 : toS₀ ⟨0, by omega⟩ = cyc ⟨0, h0_lt⟩ := by simp only [toS₀, h0_lt, ↓reduceDIte]
    have h2 : toS₀ ⟨ℓ - 1, by omega⟩ = cyc ⟨ℓ - 1, hL_lt⟩ := by simp only [toS₀, hL_lt, ↓reduceDIte]
    rw [h1, h2]
    exact cyc.toHom.map_adj hadj_cyc

private lemma behrend_map_lt_pow {D B : ℕ} {v : Fin D → ℕ}
    (hv : ∀ j, v j < B) :
    Behrend.map B v < B ^ D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [Behrend.map_succ', pow_succ']
    have hv0 : v 0 < B := hv 0
    have hrec : Behrend.map B (v ∘ Fin.succ) < B ^ D := ih fun j ↦ hv j.succ
    have hle : Behrend.map B (v ∘ Fin.succ) + 1 ≤ B ^ D := hrec
    calc
      v 0 + Behrend.map B (v ∘ Fin.succ) * B < B + Behrend.map B (v ∘ Fin.succ) * B :=
        Nat.add_lt_add_right hv0 _
      _ = (Behrend.map B (v ∘ Fin.succ) + 1) * B := by ring
      _ ≤ B ^ D * B := Nat.mul_le_mul_right B hle
      _ = B * B ^ D := mul_comm _ _

private lemma behrend_sphere_sum_eq_const {D d R_sq ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hd : 1 ≤ d)
    {a : Fin (ℓ - 1) → ℕ} {b : ℕ}
    (ha : ∀ t, a t ∈ (Behrend.sphere D d R_sq).image (Behrend.map (ℓ * d)))
    (hb : b ∈ (Behrend.sphere D d R_sq).image (Behrend.map (ℓ * d)))
    (hsum : (∑ t : Fin (ℓ - 1), a t) = (ℓ - 1) * b) :
    ∀ t : Fin (ℓ - 1), a t = b := by
  let B := ℓ * d
  let k := ℓ - 1
  have hkd : k * (d - 1) < ℓ * d :=
    Nat.mul_lt_mul_of_le_of_lt (by omega : k ≤ ℓ) (by omega : d - 1 < d) (by omega : 0 < ℓ)
  choose vx hvx_mem hvx_eq using fun t ↦ Finset.mem_image.mp (ha t)
  obtain ⟨vy, hvy_mem, hvy_eq⟩ := Finset.mem_image.mp hb
  have hmap_lhs : Behrend.map B (∑ t : Fin k, vx t) = ∑ t : Fin k, a t := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun t _ ↦ hvx_eq t
  have hmap_rhs : Behrend.map B (k • vy) = k * b := by
    rw [map_nsmul, smul_eq_mul, hvy_eq]
  have hbound_lhs : ∀ j : Fin D, (∑ t : Fin k, vx t) j < B := fun j ↦ by
    rw [Finset.sum_apply]
    have hle : ∑ t : Fin k, vx t j ≤ ∑ _t : Fin k, (d - 1) :=
      Finset.sum_le_sum fun t _ ↦
        Nat.le_sub_one_of_lt (Behrend.mem_box.mp (Behrend.sphere_subset_box (hvx_mem t)) j)
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hle
    exact hle.trans_lt hkd
  have hbound_rhs : ∀ j : Fin D, (k • vy) j < B := fun j ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]
    have hyj : vy j ≤ d - 1 :=
      Nat.le_sub_one_of_lt (Behrend.mem_box.mp (Behrend.sphere_subset_box hvy_mem) j)
    exact (Nat.mul_le_mul_left k hyj).trans_lt hkd
  have hvec_eq : (∑ t : Fin k, vx t) = k • vy :=
    Behrend.map_injOn hbound_lhs hbound_rhs (hmap_lhs.trans (hsum.trans hmap_rhs.symm))
  have hsq_x : ∀ t : Fin k, (∑ j : Fin D, ((vx t j : ℤ) ^ 2)) = (R_sq : ℤ) := fun t ↦ by
    exact_mod_cast (Finset.mem_filter.mp (hvx_mem t)).2
  have hsq_y : (∑ j : Fin D, ((vy j : ℤ) ^ 2)) = (R_sq : ℤ) := by
    exact_mod_cast (Finset.mem_filter.mp hvy_mem).2
  have hsum_coord : ∀ j : Fin D, (∑ t : Fin k, (vx t j : ℤ)) = (k : ℤ) * (vy j : ℤ) := fun j ↦ by
    have hj := congrFun hvec_eq j
    rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    exact_mod_cast hj
  have hzero_sq : ∑ t : Fin k, ∑ j : Fin D, ((vx t j : ℤ) - (vy j : ℤ)) ^ 2 = 0 := by
    have hexpand : ∀ t : Fin k, ∀ j : Fin D,
        ((vx t j : ℤ) - (vy j : ℤ)) ^ 2 =
          (vx t j : ℤ) ^ 2 - 2 * (vy j : ℤ) * (vx t j : ℤ) + (vy j : ℤ) ^ 2 :=
      fun _ _ ↦ by ring
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsq_x]
    have hmid : (∑ t : Fin k, ∑ j : Fin D, 2 * (vy j : ℤ) * (vx t j : ℤ)) =
        2 * (k : ℤ) * (R_sq : ℤ) := by
      rw [Finset.sum_comm]
      calc
        (∑ j : Fin D, ∑ t : Fin k, 2 * (vy j : ℤ) * (vx t j : ℤ))
          = ∑ j : Fin D, 2 * (vy j : ℤ) * ∑ t : Fin k, (vx t j : ℤ) :=
            Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ j : Fin D, 2 * (k : ℤ) * ((vy j : ℤ) ^ 2) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hsum_coord j]; ring
        _ = 2 * (k : ℤ) * ∑ j : Fin D, ((vy j : ℤ) ^ 2) := (Finset.mul_sum _ _ _).symm
        _ = 2 * (k : ℤ) * (R_sq : ℤ) := by rw [hsq_y]
    rw [hmid]
    simp only [hsq_y, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  intro t
  have ht_zero : ∑ j : Fin D, ((vx t j : ℤ) - (vy j : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun t' _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hzero_sq t (Finset.mem_univ t)
  have hvx_eq_vy : vx t = vy := by
    ext j
    have hj_zero : ((vx t j : ℤ) - (vy j : ℤ)) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp ht_zero j (Finset.mem_univ j)
    have hsub : (vx t j : ℤ) - (vy j : ℤ) = 0 := sq_eq_zero_iff.mp hj_zero
    omega
  rw [← hvx_eq t, ← hvy_eq, hvx_eq_vy]

private def alonVert {W : Type*} {r s M : ℕ} (eW : W ≃ Fin r) (ret : W → Fin s)
    (x : Fin M) (a : ℕ) (ha : a < M) (u : W) : Fin s × Fin (r * s * M) :=
  (ret u,
   ⟨r * (x.1 + (ret u).1 * a) + (eW u).1, by
     have h1 : (ret u).1 + 1 ≤ s := (ret u).2
     have h2 : x.1 + (ret u).1 * a < s * M := by
       calc
         x.1 + (ret u).1 * a < M + (ret u).1 * M :=
           Nat.add_lt_add_of_lt_of_le x.2 (Nat.mul_le_mul_left _ (Nat.le_of_lt ha))
         _ = ((ret u).1 + 1) * M := by ring
         _ ≤ s * M := Nat.mul_le_mul_right M h1
     have h3 : (eW u).1 < r := (eW u).2
     have h4 : x.1 + (ret u).1 * a + 1 ≤ s * M := h2
     calc
       r * (x.1 + (ret u).1 * a) + (eW u).1 < r * (x.1 + (ret u).1 * a) + r :=
         Nat.add_lt_add_left h3 _
       _ = r * (x.1 + (ret u).1 * a + 1) := by ring
       _ ≤ r * (s * M) := Nat.mul_le_mul_left r h4
       _ = r * s * M := by ring⟩)

private lemma alonVert_mod {W : Type*} {r s M : ℕ} (eW : W ≃ Fin r)
    (ret : W → Fin s) (x : Fin M) (a : ℕ) (ha : a < M) (u : W) :
    (alonVert eW ret x a ha u).2.1 % r = (eW u).1 := by
  dsimp [alonVert]
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (eW u).2]

private lemma alonVert_div {W : Type*} {r s M : ℕ} (hr : 0 < r) (eW : W ≃ Fin r)
    (ret : W → Fin s) (x : Fin M) (a : ℕ) (ha : a < M) (u : W) :
    (alonVert eW ret x a ha u).2.1 / r = x.1 + (ret u).1 * a := by
  dsimp [alonVert]
  rw [Nat.mul_add_div hr, Nat.div_eq_of_lt (eW u).2, Nat.add_zero]

private def alonHostGraph {W : Type*} {r s M : ℕ} (H : SimpleGraph W)
    (eW : W ≃ Fin r) (ret : W → Fin s) (A : Finset ℕ) (hA : ∀ a ∈ A, a < M) :
    SimpleGraph (Fin s × Fin (r * s * M)) where
  Adj p₁ p₂ :=
    ∃ (x : Fin M) (a : A) (u v : W),
      H.Adj u v ∧
      ((p₁ = alonVert eW ret x a.1 (hA a.1 a.2) u ∧
        p₂ = alonVert eW ret x a.1 (hA a.1 a.2) v) ∨
       (p₁ = alonVert eW ret x a.1 (hA a.1 a.2) v ∧
        p₂ = alonVert eW ret x a.1 (hA a.1 a.2) u))
  symm := ⟨by
    rintro p₁ p₂ ⟨x, a, u, v, huv, h | h⟩
    · exact ⟨x, a, u, v, huv, Or.inr ⟨h.2, h.1⟩⟩
    · exact ⟨x, a, u, v, huv, Or.inl ⟨h.2, h.1⟩⟩⟩
  loopless := ⟨by
    rintro p ⟨x, a, u, v, huv, ⟨hp₁, hp₂⟩ | ⟨hp₁, hp₂⟩⟩
    · have hmod : (alonVert eW ret x a.1 (hA a.1 a.2) u).2.1 % r =
          (alonVert eW ret x a.1 (hA a.1 a.2) v).2.1 % r := by rw [← hp₁, ← hp₂]
      rw [alonVert_mod, alonVert_mod] at hmod
      exact H.ne_of_adj huv (eW.injective (Fin.ext hmod))
    · have hmod : (alonVert eW ret x a.1 (hA a.1 a.2) v).2.1 % r =
          (alonVert eW ret x a.1 (hA a.1 a.2) u).2.1 % r := by rw [← hp₁, ← hp₂]
      rw [alonVert_mod, alonVert_mod] at hmod
      exact H.ne_of_adj huv (eW.injective (Fin.ext hmod.symm))⟩

private lemma hasEdgeDisjointCopies_alonHostGraph {W : Type*} {r s M : ℕ}
    (hr : 0 < r) (H : SimpleGraph W) {H' : SimpleGraph (Fin s)}
    (eW : W ≃ Fin r) (ret : H →g H') (A : Finset ℕ) (hA : ∀ a ∈ A, a < M) :
    H.HasEdgeDisjointCopies (alonHostGraph H eW ret A hA) (M * #A) := by
  classical
  let eqIdx : Fin (M * #A) ≃ Fin M × A :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) A.equivFin.symm)
  let copyOf : Fin (M * #A) → H.Copy (alonHostGraph H eW ret A hA) := fun idx ↦
    let x := (eqIdx idx).1
    let a := (eqIdx idx).2
    ⟨⟨fun u ↦ alonVert eW ret x a.1 (hA a.1 a.2) u,
      fun {u v} huv ↦ ⟨x, a, u, v, huv, Or.inl ⟨rfl, rfl⟩⟩⟩,
     fun u v heq ↦ by
       change alonVert eW ret x a.1 (hA a.1 a.2) u =
         alonVert eW ret x a.1 (hA a.1 a.2) v at heq
       have hmod := congrArg (fun p ↦ p.2.1 % r) heq
       rw [alonVert_mod, alonVert_mod] at hmod
       exact eW.injective (Fin.ext hmod)⟩
  refine ⟨copyOf, fun idx₁ idx₂ hne ↦ Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, heq⟩
  induction e₁ using Sym2.ind with | _ u₁ v₁ =>
  induction e₂ using Sym2.ind with | _ u₂ v₂ =>
  change H.Adj u₁ v₁ at he₁
  change H.Adj u₂ v₂ at he₂
  change s(copyOf idx₂ u₂, copyOf idx₂ v₂) = s(copyOf idx₁ u₁, copyOf idx₁ v₁) at heq
  rw [Sym2.eq_iff] at heq
  have hsolve : ∀ (p₁ q₁ p₂ q₂ : W), H.Adj p₁ q₁ →
      copyOf idx₁ p₁ = copyOf idx₂ p₂ → copyOf idx₁ q₁ = copyOf idx₂ q₂ → idx₁ = idx₂ := by
    intro p₁ q₁ p₂ q₂ hpq hp hq
    change alonVert eW ret (eqIdx idx₁).1 (eqIdx idx₁).2.1 (hA _ (eqIdx idx₁).2.2) p₁ =
      alonVert eW ret (eqIdx idx₂).1 (eqIdx idx₂).2.1 (hA _ (eqIdx idx₂).2.2) p₂ at hp
    change alonVert eW ret (eqIdx idx₁).1 (eqIdx idx₁).2.1 (hA _ (eqIdx idx₁).2.2) q₁ =
      alonVert eW ret (eqIdx idx₂).1 (eqIdx idx₂).2.1 (hA _ (eqIdx idx₂).2.2) q₂ at hq
    have hp_eq : p₁ = p₂ := by
      have hm := congrArg (fun z ↦ z.2.1 % r) hp
      rw [alonVert_mod, alonVert_mod] at hm
      exact eW.injective (Fin.ext hm)
    have hq_eq : q₁ = q₂ := by
      have hm := congrArg (fun z ↦ z.2.1 % r) hq
      rw [alonVert_mod, alonVert_mod] at hm
      exact eW.injective (Fin.ext hm)
    subst hp_eq; subst hq_eq
    have hdiv_p := congrArg (fun z ↦ z.2.1 / r) hp
    have hdiv_q := congrArg (fun z ↦ z.2.1 / r) hq
    rw [alonVert_div hr, alonVert_div hr] at hdiv_p hdiv_q
    have hret_ne : (ret p₁).1 ≠ (ret q₁).1 :=
      Fin.val_ne_of_ne (H'.ne_of_adj (ret.map_adj hpq))
    have hZ_p : ((eqIdx idx₁).1.1 : ℤ) + ((ret p₁).1 : ℤ) * ((eqIdx idx₁).2.1 : ℤ) =
        ((eqIdx idx₂).1.1 : ℤ) + ((ret p₁).1 : ℤ) * ((eqIdx idx₂).2.1 : ℤ) := by
      exact_mod_cast hdiv_p
    have hZ_q : ((eqIdx idx₁).1.1 : ℤ) + ((ret q₁).1 : ℤ) * ((eqIdx idx₁).2.1 : ℤ) =
        ((eqIdx idx₂).1.1 : ℤ) + ((ret q₁).1 : ℤ) * ((eqIdx idx₂).2.1 : ℤ) := by
      exact_mod_cast hdiv_q
    have hdiff :
        (((ret p₁).1 : ℤ) - ((ret q₁).1 : ℤ)) *
          (((eqIdx idx₁).2.1 : ℤ) - ((eqIdx idx₂).2.1 : ℤ)) = 0 := by linarith
    have hneZ : ((ret p₁).1 : ℤ) - ((ret q₁).1 : ℤ) ≠ 0 := by omega
    have haZ : ((eqIdx idx₁).2.1 : ℤ) - ((eqIdx idx₂).2.1 : ℤ) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left hneZ
    have ha_eq : (eqIdx idx₁).2.1 = (eqIdx idx₂).2.1 := by omega
    have hx_eq : (eqIdx idx₁).1.1 = (eqIdx idx₂).1.1 := by rw [ha_eq] at hdiv_p; omega
    exact eqIdx.injective (Prod.ext (Fin.ext hx_eq) (Subtype.ext ha_eq))
  apply hne
  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hsolve u₁ v₁ u₂ v₂ he₁ h1.symm h2.symm
  · exact hsolve u₁ v₁ v₂ u₂ he₁ h2.symm h1.symm

private lemma alonHostGraph_adj_div {W : Type*} {r s M : ℕ} (hr : 0 < r) (H : SimpleGraph W)
    {H' : SimpleGraph (Fin s)} (eW : W ≃ Fin r) (ret : H →g H') (A : Finset ℕ)
    (hA : ∀ a ∈ A, a < M) {p₁ p₂ : Fin s × Fin (r * s * M)}
    (hadj : (alonHostGraph H eW ret A hA).Adj p₁ p₂) :
    H'.Adj p₁.1 p₂.1 ∧
      ∃ (x : Fin M) (a : A),
        p₁.2.1 / r = x.1 + p₁.1.1 * a.1 ∧ p₂.2.1 / r = x.1 + p₂.1.1 * a.1 := by
  obtain ⟨x, a, u, v, huv, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hadj
  · exact ⟨ret.map_adj huv, x, a, alonVert_div hr eW ret x a.1 _ u,
      alonVert_div hr eW ret x a.1 _ v⟩
  · exact ⟨(ret.map_adj huv).symm, x, a, alonVert_div hr eW ret x a.1 _ v,
      alonVert_div hr eW ret x a.1 _ u⟩

private noncomputable def evalRem {W V : Type*} (k : ℕ)
    (S : Finset W) (ψ : W → V) (v₀ : V) : Fin k → V :=
  if h : #S = k then fun j ↦ ψ ((S.equivFinOfCardEq h).symm j).1 else fun _ ↦ v₀

private lemma evalRem_eq_imp {W V : Type*} {k : ℕ}
    {S : Finset W} (hS : #S = k) {ψ₁ ψ₂ : W → V} {v₀ : V}
    (heq : evalRem k S ψ₁ v₀ = evalRem k S ψ₂ v₀) {w : W} (hw : w ∈ S) :
    ψ₁ w = ψ₂ w := by
  let emb := S.equivFinOfCardEq hS
  have hj := congrFun heq (emb ⟨w, hw⟩)
  simp only [evalRem, hS, ↓reduceDIte] at hj
  simpa only [emb, Equiv.symm_apply_apply] using hj

private lemma exists_cycle_code_alonHostGraph {W : Type*} {r s ℓ D d R_sq : ℕ}
    (hℓ3 : 3 ≤ ℓ) (hℓs : ℓ ≤ s) (hsr : s ≤ r) (hd1 : 1 ≤ d)
    (H : SimpleGraph W) {H' : SimpleGraph (Fin s)} (eW : W ≃ Fin r)
    (ι : H'.Copy H) (ret : H →g H')
    (hcore : ∀ g : H →g H', Function.Bijective (g.comp ι.toHom))
    (hcyc_adj : (∀ t : ℕ, (ht : t + 1 < ℓ) → H'.Adj ⟨t, by omega⟩ ⟨t + 1, by omega⟩) ∧
      H'.Adj ⟨0, by omega⟩ ⟨ℓ - 1, by omega⟩)
    (hA : ∀ a ∈ (Behrend.sphere D d R_sq).image (Behrend.map (ℓ * d)), a < (ℓ * d) ^ D)
    (ψ : H.Copy (alonHostGraph H eW ret
      ((Behrend.sphere D d R_sq).image (Behrend.map (ℓ * d))) hA)) :
    let M := (ℓ * d) ^ D
    let A := (Behrend.sphere D d R_sq).image (Behrend.map (ℓ * d))
    ∃ p : (Fin ℓ → Fin r) × Fin M × A × (Fin ℓ → Fin r),
      (Function.Injective fun t : Fin ℓ ↦ eW.symm (p.1 t)) ∧
      ∀ t : Fin ℓ,
        (ψ (eW.symm (p.1 t))).1 = ⟨t.1, lt_of_lt_of_le t.2 hℓs⟩ ∧
        (ψ (eW.symm (p.1 t))).2.1 = r * (p.2.1.1 + t.1 * p.2.2.1.1) + (p.2.2.2 t).1 := by
  classical
  intro M A
  have hr_pos : 0 < r := by omega
  let G := alonHostGraph H eW ret A hA
  let π : G →g H' :=
    ⟨Prod.fst, fun {p₁ p₂} hadj ↦ (alonHostGraph_adj_div hr_pos H eW ret A hA hadj).1⟩
  let g : H →g H' := π.comp ψ.toHom
  let hiso : H' ≃g H' := isoOfBijectiveHomSelf (g.comp ι.toHom) (hcore g)
  have hiso_apply : ∀ z : Fin s, g (ι (hiso.symm z)) = z := fun z ↦ by
    have hz := hiso.apply_symm_apply z
    rwa [isoOfBijectiveHomSelf_apply] at hz
  let cW : Fin ℓ → W := fun t ↦ ι (hiso.symm ⟨t.1, lt_of_lt_of_le t.2 hℓs⟩)
  have hcW_inj : Function.Injective cW := fun t₁ t₂ heq ↦
    Fin.ext (Fin.mk.inj (hiso.symm.injective (ι.injective heq)))
  have hfst_cW : ∀ t : Fin ℓ, (ψ (cW t)).1 = ⟨t.1, lt_of_lt_of_le t.2 hℓs⟩ := fun t ↦
    hiso_apply ⟨t.1, lt_of_lt_of_le t.2 hℓs⟩
  let qOf : Fin ℓ → ℕ := fun t ↦ (ψ (cW t)).2.1 / r
  have hstep : ∀ t : Fin (ℓ - 1), ∃ a : A,
      qOf ⟨t.1 + 1, by omega⟩ = qOf ⟨t.1, by omega⟩ + a.1 := fun t ↦ by
    have hadj_H' : H'.Adj ⟨t.1, lt_of_lt_of_le (by omega) hℓs⟩
        ⟨t.1 + 1, lt_of_lt_of_le (by omega) hℓs⟩ := hcyc_adj.1 t.1 (by omega)
    have hadj_G : G.Adj (ψ (cW ⟨t.1, by omega⟩)) (ψ (cW ⟨t.1 + 1, by omega⟩)) :=
      ψ.toHom.map_adj (ι.toHom.map_adj (hiso.symm.toHom.map_adj hadj_H'))
    obtain ⟨_, x_t, a_t, hq1, hq2⟩ := alonHostGraph_adj_div hr_pos H eW ret A hA hadj_G
    rw [hfst_cW] at hq1 hq2
    refine ⟨a_t, ?_⟩
    change (ψ (cW ⟨t.1 + 1, _⟩)).2.1 / r = (ψ (cW ⟨t.1, _⟩)).2.1 / r + a_t.1
    rw [hq1, hq2]; ring
  choose aStep haStep using hstep
  have hclose : ∃ (xStar : Fin M) (b : A),
      qOf ⟨0, by omega⟩ = xStar.1 ∧ qOf ⟨ℓ - 1, by omega⟩ = xStar.1 + (ℓ - 1) * b.1 := by
    have hadj_G : G.Adj (ψ (cW ⟨0, by omega⟩)) (ψ (cW ⟨ℓ - 1, by omega⟩)) :=
      ψ.toHom.map_adj (ι.toHom.map_adj (hiso.symm.toHom.map_adj hcyc_adj.2))
    obtain ⟨_, xStar, b, hq0, hqL⟩ := alonHostGraph_adj_div hr_pos H eW ret A hA hadj_G
    rw [hfst_cW] at hq0 hqL
    exact ⟨xStar, b, by simpa using hq0, hqL⟩
  obtain ⟨xStar, b, hq0, hqL⟩ := hclose
  have htele : ∀ m : ℕ, (hm : m ≤ ℓ - 1) →
      qOf ⟨m, by omega⟩ =
        qOf ⟨0, by omega⟩ +
          ∑ t ∈ Finset.univ.filter (fun t : Fin (ℓ - 1) ↦ t.1 < m), (aStep t).1 := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_lt : m < ℓ - 1 := by omega
      rw [haStep ⟨m, hm_lt⟩, ih (by omega), add_assoc]
      congr 1
      have hfilt : (Finset.univ.filter fun t : Fin (ℓ - 1) ↦ t.1 < m + 1) =
          insert ⟨m, hm_lt⟩ (Finset.univ.filter fun t : Fin (ℓ - 1) ↦ t.1 < m) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      rw [hfilt, Finset.sum_insert (by simp), add_comm]
  have htele_top := htele (ℓ - 1) le_rfl
  have huniv_filt : (Finset.univ.filter fun t : Fin (ℓ - 1) ↦ t.1 < ℓ - 1) = Finset.univ :=
    Finset.filter_eq_self.mpr fun t _ ↦ t.2
  rw [huniv_filt, hq0, hqL] at htele_top
  have ha_const : ∀ t : Fin (ℓ - 1), (aStep t).1 = b.1 :=
    behrend_sphere_sum_eq_const hℓ3 hd1 (fun t ↦ (aStep t).2) b.2
      (Nat.add_left_cancel htele_top.symm)
  have hq_formula : ∀ t : Fin ℓ, qOf t = xStar.1 + t.1 * b.1 := fun t ↦ by
    have h := htele t.1 (by omega)
    have hcard_filt :
        #(Finset.univ.filter (fun s_idx : Fin (ℓ - 1) ↦ s_idx.1 < t.1)) = t.1 := by
      conv_rhs => rw [← Finset.card_range t.1]
      refine Finset.card_bij (fun (s_idx : Fin (ℓ - 1)) _ ↦ s_idx.1)
        (fun _ hs ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
        (fun _ _ _ _ heq ↦ Fin.ext heq) fun m hm ↦ ?_
      have hm_lt : m < t.1 := Finset.mem_range.mp hm
      exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_lt⟩, rfl⟩
    have hconst_sum :
        (∑ s_idx ∈ Finset.univ.filter (fun s_idx : Fin (ℓ - 1) ↦ s_idx.1 < t.1),
          (aStep s_idx).1) = t.1 * b.1 := by
      calc
        (∑ s_idx ∈ Finset.univ.filter (fun s_idx : Fin (ℓ - 1) ↦ s_idx.1 < t.1),
          (aStep s_idx).1)
          = ∑ _s_idx ∈ Finset.univ.filter (fun s_idx : Fin (ℓ - 1) ↦ s_idx.1 < t.1), b.1 :=
            Finset.sum_congr rfl fun s_idx _ ↦ ha_const s_idx
        _ = t.1 * b.1 := by rw [Finset.sum_const, smul_eq_mul, hcard_filt]
    rwa [hq0, hconst_sum] at h
  let cIdx : Fin ℓ → Fin r := fun t ↦ eW (cW t)
  have hcW_eq : ∀ t : Fin ℓ, eW.symm (cIdx t) = cW t := fun t ↦ eW.symm_apply_apply (cW t)
  let rem : Fin ℓ → Fin r := fun t ↦ ⟨(ψ (cW t)).2.1 % r, Nat.mod_lt _ hr_pos⟩
  refine ⟨(cIdx, xStar, b, rem), by simpa only [hcW_eq] using hcW_inj, fun t ↦ ?_⟩
  rw [hcW_eq]
  refine ⟨hfst_cW t, ?_⟩
  have hdiv_mod := Nat.div_add_mod (ψ (cW t)).2.1 r
  change (ψ (cW t)).2.1 = r * (xStar.1 + t.1 * b.1) + (rem t).1
  rw [← hq_formula t]
  exact hdiv_mod.symm

private lemma labelledCopyCount_alonHostGraph_le {W : Type*} [Fintype W] {r s ℓ D d R_sq : ℕ}
    (hr_card : Fintype.card W = r) (hℓ3 : 3 ≤ ℓ) (hℓs : ℓ ≤ s) (hsr : s ≤ r) (hd1 : 1 ≤ d)
    (H : SimpleGraph W) {H' : SimpleGraph (Fin s)} (eW : W ≃ Fin r)
    (ι : H'.Copy H) (ret : H →g H')
    (hcore : ∀ g : H →g H', Function.Bijective (g.comp ι.toHom))
    (hcyc_adj : (∀ t : ℕ, (ht : t + 1 < ℓ) → H'.Adj ⟨t, by omega⟩ ⟨t + 1, by omega⟩) ∧
      H'.Adj ⟨0, by omega⟩ ⟨ℓ - 1, by omega⟩) :
    let B := ℓ * d
    let M := B ^ D
    let A := (Behrend.sphere D d R_sq).image (Behrend.map B)
    have hA : ∀ a ∈ A, a < M := fun a ha ↦ by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
      refine behrend_map_lt_pow fun j ↦ ?_
      exact (Behrend.mem_box.mp (Behrend.sphere_subset_box hv) j).trans_le
        (Nat.le_mul_of_pos_left d (by omega))
    (alonHostGraph H eW ret A hA).labelledCopyCount H ≤
      r ^ (2 * ℓ) * (r * s ^ 2) ^ (r - ℓ) * M ^ (r - 1) := by
  classical
  intro B M A hA
  let G := alonHostGraph H eW ret A hA
  have hr_pos : 0 < r := by omega
  have hM_pos : 1 ≤ M := Nat.one_le_pow D B (Nat.mul_pos (by omega) (by omega))
  have hA_le_M : #A ≤ M :=
    Finset.card_image_le.trans ((Finset.card_le_card Behrend.sphere_subset_box).trans
      (Behrend.card_box.trans_le (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left d (by omega)) D)))
  let Code :=
    ((Fin ℓ → Fin r) × Fin M × A × (Fin ℓ → Fin r)) × (Fin (r - ℓ) → Fin s × Fin (r * s * M))
  let cfinOf : (Fin ℓ → Fin r) → Finset W := fun c ↦
    Finset.univ.image fun t : Fin ℓ ↦ eW.symm (c t)
  choose cycCode hcyc_inj hcyc_val using
    exists_cycle_code_alonHostGraph hℓ3 hℓs hsr hd1 H eW ι ret hcore hcyc_adj hA
  have hcard_rem : ∀ ψ : H.Copy G, #(Finset.univ \ cfinOf (cycCode ψ).1) = r - ℓ := fun ψ ↦ by
    have hcard_Cfin : #(cfinOf (cycCode ψ).1) = ℓ := by
      rw [Finset.card_image_of_injective Finset.univ (hcyc_inj ψ), Finset.card_fin]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hr_card, hcard_Cfin]
  have hrsm_pos : 0 < r * s * M := Nat.mul_pos (Nat.mul_pos hr_pos (by omega)) hM_pos
  let v₀ : Fin s × Fin (r * s * M) := (⟨0, by omega⟩, ⟨0, hrsm_pos⟩)
  let codeOf : H.Copy G → Code := fun ψ ↦
    (cycCode ψ, evalRem (r - ℓ) (Finset.univ \ cfinOf (cycCode ψ).1) ψ v₀)
  have hinj_code : Function.Injective codeOf := fun ψ₁ ψ₂ heq ↦ by
    refine Copy.ext fun w ↦ ?_
    have h1_eq : cycCode ψ₁ = cycCode ψ₂ := congrArg Prod.fst heq
    have hc_eq : (cycCode ψ₁).1 = (cycCode ψ₂).1 := congrArg Prod.fst h1_eq
    have h2_eq : evalRem (r - ℓ) (Finset.univ \ cfinOf (cycCode ψ₁).1) ψ₁ v₀ =
        evalRem (r - ℓ) (Finset.univ \ cfinOf (cycCode ψ₂).1) ψ₂ v₀ := congrArg Prod.snd heq
    by_cases hw : w ∈ cfinOf (cycCode ψ₁).1
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hw
      have hv1 := hcyc_val ψ₁ t
      have hv2 := hcyc_val ψ₂ t
      rw [← h1_eq] at hv2
      exact Prod.ext (hv1.1.trans hv2.1.symm) (Fin.ext (hv1.2.trans hv2.2.symm))
    · rw [← hc_eq] at h2_eq
      exact evalRem_eq_imp (hcard_rem ψ₁) h2_eq (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩)
  have hcard_copy : G.labelledCopyCount H ≤ Fintype.card Code := by
    rw [labelledCopyCount]
    convert Fintype.card_le_of_injective codeOf hinj_code
  have hcard_Code : Fintype.card Code =
      r ^ (2 * ℓ) * (r * s ^ 2) ^ (r - ℓ) * (M * #A * M ^ (r - ℓ)) := by
    simp only [Code, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Fintype.card_coe]
    have hpart : (s * (r * s * M)) ^ (r - ℓ) = (r * s ^ 2) ^ (r - ℓ) * M ^ (r - ℓ) := by
      rw [← mul_pow]; congr 1; ring
    rw [hpart, pow_mul]
    ring
  have hpow_M : M * #A * M ^ (r - ℓ) ≤ M ^ (r - 1) := by
    calc
      M * #A * M ^ (r - ℓ) ≤ M * M * M ^ (r - ℓ) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left M hA_le_M)
      _ = M ^ (2 + (r - ℓ)) := by rw [pow_add, sq]
      _ ≤ M ^ (r - 1) := Nat.pow_le_pow_right hM_pos (by omega)
  exact hcard_copy.trans (hcard_Code ▸ Nat.mul_le_mul_left _ hpow_M)

private lemma labelledCopyCount_eq_natCard {U W : Type*} [Fintype U] [Fintype W]
    (F : SimpleGraph U) (H : SimpleGraph W) :
    F.labelledCopyCount H = Nat.card (H.Copy F) := by
  classical
  rw [labelledCopyCount]
  convert (Nat.card_eq_fintype_card (α := H.Copy F)).symm

/-- **Non-bipartite polynomial removal lower bound (Alon 2002, reverse direction)**: if a finite
simple graph `H` is not `2`-colorable, then `0` is not polynomial-removal admissible for `H`. -/
theorem not_isPolyRemovalAdmissible_zero_of_not_colorable_two {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hnc : ¬ H.Colorable 2) :
    ¬ H.IsPolyRemovalAdmissible 0 := by
  classical
  rw [isPolyRemovalAdmissible_iff]
  rintro ⟨_, μ, hμ_pos, hpoly⟩
  obtain ⟨s, ℓ, H', ι, ret, hℓ3, hℓs, hsr, hcore, hcyc_adj⟩ := exists_core_cycle_relabel hnc
  let r := Fintype.card W
  let eW : W ≃ Fin r := Fintype.equivFin W
  let D : ℕ := ⌈2 / μ⌉₊ + 3
  have hD_sub_ge1 : (1 : ℝ) ≤ (D : ℝ) - 2 / μ := by
    have hceil : 2 / μ ≤ (⌈2 / μ⌉₊ : ℝ) := Nat.le_ceil _
    have hD_cast : (D : ℝ) = (⌈2 / μ⌉₊ : ℝ) + 3 := by push_cast [D]; rfl
    linarith
  let c₁ : ℝ := 1 / ((D : ℝ) * (r : ℝ) ^ 2 * (s : ℝ) ^ 4 * (ℓ : ℝ) ^ D)
  have hc₁_pos : 0 < c₁ := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    positivity
  let c₂ : ℝ := μ * c₁ ^ (1 / μ) * ((r : ℝ) * (s : ℝ) ^ 2) ^ r * (ℓ : ℝ) ^ D
  have hc₂_pos : 0 < c₂ := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
    positivity
  let C_H : ℝ := (r : ℝ) ^ (2 * ℓ) * ((r : ℝ) * (s : ℝ) ^ 2) ^ (r - ℓ)
  let d : ℕ := max 2 (⌈C_H / c₂⌉₊ + 1)
  have hd2 : 2 ≤ d := le_max_left _ _
  have hd_gt : C_H < c₂ * (d : ℝ) := by
    have hd_nat : ⌈C_H / c₂⌉₊ < d := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    linarith [(div_lt_iff₀ hc₂_pos).mp ((Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hd_nat))]
  obtain ⟨R_sq, hR_sq⟩ := Behrend.exists_large_sphere D d
  let B := ℓ * d
  let M := B ^ D
  let A := (Behrend.sphere D d R_sq).image (Behrend.map B)
  have hA_card_eq : #A = #(Behrend.sphere D d R_sq) := by
    refine Finset.card_image_of_injOn (Behrend.map_injOn.mono fun v hv ↦ ?_)
    intro j
    exact (Behrend.mem_box.mp (Behrend.sphere_subset_box (Finset.mem_coe.mp hv)) j).trans_le
      (Nat.le_mul_of_pos_left d (by omega))
  have hA_lb : (d : ℝ) ^ (D - 2) / (D : ℝ) ≤ (#A : ℝ) := by
    rw [hA_card_eq]
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hrew : ((d ^ D : ℕ) : ℝ) / ((D * d ^ 2 : ℕ) : ℝ) = (d : ℝ) ^ (D - 2) / (D : ℝ) := by
      push_cast
      rw [mul_comm (D : ℝ), ← div_div, div_eq_mul_inv ((d : ℝ) ^ D),
        ← pow_sub₀ (d : ℝ) hd_ne (by omega : 2 ≤ D)]
    exact hrew ▸ hR_sq
  have hA_pos : 0 < #A := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hA_lb)
  have hA_lt_M : ∀ a ∈ A, a < M := fun a ha ↦ by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ha
    exact behrend_map_lt_pow fun j ↦
      (Behrend.mem_box.mp (Behrend.sphere_subset_box hv) j).trans_le
        (Nat.le_mul_of_pos_left d (by omega))
  let G₀ := alonHostGraph H eW ret A hA_lt_M
  let N := r * s ^ 2 * M
  have hM_pos : 0 < M := Nat.pow_pos (Nat.mul_pos (by omega) (by omega))
  have hN_pos : 0 < N :=
    Nat.mul_pos (Nat.mul_pos (by omega : 0 < r) (Nat.pow_pos (by omega : 0 < s))) hM_pos
  have hcard_V : Fintype.card (Fin s × Fin (r * s * M)) = N := by
    simp only [Fintype.card_prod, Fintype.card_fin, N]; ring
  let eqV : (Fin s × Fin (r * s * M)) ≃ Fin N := Fintype.equivFinOfCardEq hcard_V
  let G : SimpleGraph (Fin N) := G₀.comap eqV.symm
  let hisoG : G₀ ≃g G :=
    { toEquiv := eqV
      map_rel_iff' := fun {a b} ↦ by change G₀.Adj (eqV.symm (eqV a)) (eqV.symm (eqV b)) ↔ _; simp }
  let k_pack := M * #A
  have hpack_G : H.HasEdgeDisjointCopies G k_pack := by
    obtain ⟨f₀, hf₀⟩ := hasEdgeDisjointCopies_alonHostGraph (by omega) H eW ret A hA_lt_M
    refine ⟨fun i ↦ hisoG.toCopy.comp (f₀ i), fun i j hij ↦ Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, heq⟩
    have heq₀ : Sym2.map (f₀ j) e₂ = Sym2.map (f₀ i) e₁ := by
      apply Sym2.map.injective hisoG.injective
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ => exact heq
    exact Set.disjoint_left.mp (hf₀ hij) ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, heq₀⟩
  let ε : ℝ := (k_pack : ℝ) / (N : ℝ) ^ 2
  have hε_pos : 0 < ε := div_pos (Nat.cast_pos.mpr (Nat.mul_pos hM_pos hA_pos))
    (pow_pos (Nat.cast_pos.mpr hN_pos) 2)
  have hε_le_one : ε ≤ 1 := by
    have hH_edge : 1 ≤ #H.edgeFinset := by
      refine Finset.card_pos.mpr ?_
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hbot : H = ⊥ := by
        ext u v; simp only [bot_adj, iff_false]; intro huv
        have hm : s(u, v) ∈ H.edgeFinset := mem_edgeFinset.mpr huv
        rw [hemp] at hm; simp at hm
      exact hnc (hbot ▸ isAcyclic_bot.colorable_two)
    have hk_le : k_pack ≤ #G.edgeFinset :=
      (le_mul_of_one_le_right (Nat.zero_le _) hH_edge).trans hpack_G.mul_card_edgeFinset_le
    have hG_le : #G.edgeFinset ≤ N ^ 2 := by
      have h1 := G.card_edgeFinset_le_card_choose_two
      rw [Fintype.card_fin, Nat.choose_two_right] at h1; rw [sq]
      exact h1.trans ((Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left N (Nat.sub_le N 1)))
    rw [div_le_one (pow_pos (Nat.cast_pos.mpr hN_pos) 2)]
    exact_mod_cast hk_le.trans hG_le
  have hlow_copy : (μ * ε ^ (1 / μ)) * (N : ℝ) ^ r ≤ (G.copyCount H : ℝ) := by
    have hrem := (H.isGreatest_isRemovalDelta ε 0).1.2.2 N G (by simp)
      ⟨k_pack, by
        dsimp [ε]
        rw [div_mul_cancel₀ _ (pow_pos (Nat.cast_pos.mpr hN_pos) 2).ne'], hpack_G⟩
    exact (mul_le_mul_of_nonneg_right (hpoly ε hε_pos hε_le_one) (by positivity)).trans hrem
  have hupp_copy : (G.copyCount H : ℝ) ≤ C_H * (M : ℝ) ^ (r - 1) := by
    have h1 : G.copyCount H ≤ G.labelledCopyCount H := copyCount_le_labelledCopyCount
    have h2 : G.labelledCopyCount H = G₀.labelledCopyCount H := by
      rw [labelledCopyCount_eq_natCard, labelledCopyCount_eq_natCard]
      exact Nat.card_congr
        { toFun := fun φ ↦ hisoG.symm.toCopy.comp φ
          invFun := fun φ ↦ hisoG.toCopy.comp φ
          left_inv := fun φ ↦ Copy.ext fun w ↦ by simp [Iso.toCopy]
          right_inv := fun φ ↦ Copy.ext fun w ↦ by simp [Iso.toCopy] }
    have h3 := labelledCopyCount_alonHostGraph_le (D := D) (R_sq := R_sq) rfl hℓ3 hℓs hsr
      (by omega : 1 ≤ d) H eW ι ret hcore hcyc_adj
    dsimp [C_H]
    exact_mod_cast h1.trans (h2.trans_le h3)
  have hε_ge : c₁ * (d : ℝ) ^ (-2 : ℝ) ≤ ε := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hM_eq : (M : ℝ) = (ℓ : ℝ) ^ D * (d : ℝ) ^ D := by dsimp [M, B]; push_cast; rw [mul_pow]
    have hN2_eq : (N : ℝ) ^ 2 = (r : ℝ) ^ 2 * (s : ℝ) ^ 4 * (M : ℝ) ^ 2 := by
      dsimp [N]; push_cast; ring
    have hd_pow : (d : ℝ) ^ (D - 2) / (d : ℝ) ^ D = (d : ℝ) ^ (-2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_sub hd_pos,
        Nat.cast_sub (by omega : 2 ≤ D)]
      congr 1; push_cast; ring
    rw [show ε = ((M : ℝ) * (#A : ℝ)) / (N : ℝ) ^ 2 by dsimp [ε, k_pack]; push_cast; rfl, hN2_eq]
    have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM_pos).ne'
    calc
      c₁ * (d : ℝ) ^ (-2 : ℝ)
        = ((d : ℝ) ^ (D - 2) / (D : ℝ)) /
            ((r : ℝ) ^ 2 * (s : ℝ) ^ 4 * ((ℓ : ℝ) ^ D * (d : ℝ) ^ D)) := by
          rw [← hd_pow]; dsimp [c₁]; field_simp [hd_pos.ne']
      _ = ((M : ℝ) * ((d : ℝ) ^ (D - 2) / (D : ℝ))) /
            ((r : ℝ) ^ 2 * (s : ℝ) ^ 4 * (M : ℝ) ^ 2) := by rw [← hM_eq]; field_simp [hM_ne]
      _ ≤ ((M : ℝ) * (#A : ℝ)) / ((r : ℝ) ^ 2 * (s : ℝ) ^ 4 * (M : ℝ) ^ 2) := by gcongr
  have hlow_alg : c₂ * (d : ℝ) * (M : ℝ) ^ (r - 1) ≤ (μ * ε ^ (1 / μ)) * (N : ℝ) ^ r := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have hrpow_ge : c₁ ^ (1 / μ) * (d : ℝ) ^ (-(2 / μ)) ≤ ε ^ (1 / μ) := by
      have h := Real.rpow_le_rpow (by positivity) hε_ge (by positivity : 0 ≤ 1 / μ)
      rwa [Real.mul_rpow hc₁_pos.le (by positivity), ← Real.rpow_mul hd_pos.le,
        show (-2 : ℝ) * (1 / μ) = -(2 / μ) by ring] at h
    have hNr_eq : (N : ℝ) ^ r =
        ((r : ℝ) * (s : ℝ) ^ 2) ^ r * (ℓ : ℝ) ^ D * (d : ℝ) ^ D * (M : ℝ) ^ (r - 1) := by
      have hMr : (M : ℝ) ^ r = (M : ℝ) * (M : ℝ) ^ (r - 1) := by
        conv_lhs => rw [show r = 1 + (r - 1) by omega, pow_add, pow_one]
      have hM_eq : (M : ℝ) = (ℓ : ℝ) ^ D * (d : ℝ) ^ D := by dsimp [M, B]; push_cast; rw [mul_pow]
      dsimp [N]; push_cast
      rw [show ((r : ℝ) * (s : ℝ) ^ 2 * (M : ℝ)) ^ r =
        ((r : ℝ) * (s : ℝ) ^ 2) ^ r * (M : ℝ) ^ r by rw [mul_pow], hMr, hM_eq]; ring
    have hd_comb : (d : ℝ) ^ (-(2 / μ)) * (d : ℝ) ^ D = (d : ℝ) ^ ((D : ℝ) - 2 / μ) := by
      rw [← Real.rpow_natCast (d : ℝ) D, ← Real.rpow_add hd_pos]; congr 1; ring
    have hd_lin : (d : ℝ) ≤ (d : ℝ) ^ ((D : ℝ) - 2 / μ) := by
      conv_lhs => rw [← Real.rpow_one (d : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hd_ge1 hD_sub_ge1
    calc
      c₂ * (d : ℝ) * (M : ℝ) ^ (r - 1)
        ≤ c₂ * (d : ℝ) ^ ((D : ℝ) - 2 / μ) * (M : ℝ) ^ (r - 1) := by gcongr
      _ = (μ * (c₁ ^ (1 / μ) * (d : ℝ) ^ (-(2 / μ)))) * (N : ℝ) ^ r := by
        rw [← hd_comb, hNr_eq]; dsimp [c₂]; ring
      _ ≤ (μ * ε ^ (1 / μ)) * (N : ℝ) ^ r :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_ge hμ_pos.le)
          (pow_nonneg (Nat.cast_nonneg N) r)
  exact lt_irrefl _ ((mul_lt_mul_of_pos_right hd_gt (by positivity)).trans_le
    (hlow_alg.trans (hlow_copy.trans hupp_copy)))

end SimpleGraph

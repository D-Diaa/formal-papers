/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ForcingArcSet.ChainTwist
public import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
# Cartesian Product Lift of Forcing Arc Sets and Zero Forcing Bounds

Under standard Lean axioms, this module develops the Cartesian product (`G □ H`) theory of
forcing arc sets and chain twists:

## Main definitions

- `PaperLib.SimpleGraph.boxProdArcSet`: lifts an arc set `F` of `G` across every `H`-fiber of
  `G □ H`.

## Main results

- `PaperLib.SimpleGraph.isArcSet_boxProdArcSet`,
  `PaperLib.SimpleGraph.isChainArcSet_boxProdArcSet`,
  `PaperLib.SimpleGraph.arcSources_boxProdArcSet`: preservation of arc sets, chain arc sets, and
  arc sources under `boxProdArcSet`.
- `PaperLib.SimpleGraph.not_exists_isChainTwist_boxProdArcSet` and
  `PaperLib.SimpleGraph.isForcingArcSet_boxProdArcSet`: chain-twist avoidance and forcing arc set
  lifting across `G □ H` (for finite `W`).
- `PaperLib.SimpleGraph.zeroForcingNumber_boxProd_le_mul_left`,
  `PaperLib.SimpleGraph.zeroForcingNumber_boxProd_le_min`,
  `PaperLib.SimpleGraph.zGrundyDominationNumber_boxProd_ge_max`: Cartesian product bounds
  `Z(G □ H) ≤ min (Z(G) * |W|) (Z(H) * |V|)` and dual Z-Grundy lower bounds.
- Concrete witnesses on `pathGraph 2 □ pathGraph 3` and sharpness on
  `⊤ : SimpleGraph (Fin 2 × Fin 2)`.

## References

- L. Hogben, J. C.-H. Lin, and B. L. Shader, *Inverse Problems and Zero Forcing for Graphs*,
  AMS, 2022. DOI: `10.1090/surv/270`.
- R. Hammack, W. Imrich, and S. Klavžar, *Handbook of Product Graphs*, CRC Press, 2011.
  DOI: `10.1201/b10959`.
- F. Barioli et al., *Zero forcing sets and the minimum rank of graphs*, Linear Algebra Appl.
  (2007). DOI: `10.1016/j.laa.2007.10.009`.
- F. Barioli et al., *Parameters Related to Tree-Width, Zero Forcing, and Maximum Nullity of a
  Graph*, J. Graph Theory (2012). DOI: `10.1002/jgt.21637`.
- N. Karst, X. Shen, D. S. Troxell, and M. Vu, *Blocking zero forcing processes in Cartesian
  products of graphs*, Discrete Appl. Math. (2020). DOI: `10.1016/j.dam.2020.06.002`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Cartesian Product Lift of Arc Sets and Chain Arc Sets -/

section BoxProdArcSet

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The **Cartesian product lift** of an arc set `F : Set (V × V)` to `G □ H`:
all horizontal pairs `((u₁, y), (u₂, y))` with `(u₁, u₂) ∈ F` and `y : W`. -/
def boxProdArcSet (F : Set (V × V)) : Set ((V × W) × (V × W)) :=
  {p | p.1.2 = p.2.2 ∧ (p.1.1, p.2.1) ∈ F}

lemma boxProdArcSet_def (F : Set (V × V)) :
    boxProdArcSet (W := W) F = {p | p.1.2 = p.2.2 ∧ (p.1.1, p.2.1) ∈ F} := by rfl

@[simp, grind =]
lemma mem_boxProdArcSet (F : Set (V × V)) (p : (V × W) × (V × W)) :
    p ∈ boxProdArcSet F ↔ p.1.2 = p.2.2 ∧ (p.1.1, p.2.1) ∈ F := by rfl

@[simp]
lemma boxProdArcSet_empty : boxProdArcSet (W := W) (∅ : Set (V × V)) = ∅ := by
  ext p; simp

lemma boxProdArcSet_eq_image (F : Set (V × V)) :
    boxProdArcSet (W := W) F =
      (fun (x : (V × V) × W) ↦ ((x.1.1, x.2), (x.1.2, x.2))) '' (F ×ˢ Set.univ) := by
  ext ⟨⟨u₁, y₁⟩, ⟨u₂, y₂⟩⟩
  simp only [mem_boxProdArcSet, Set.mem_image, Set.mem_prod, Set.mem_univ, and_true]
  constructor
  · rintro ⟨hy, hF⟩
    exact ⟨((u₁, u₂), y₁), hF, by simp [hy]⟩
  · rintro ⟨⟨⟨a, b⟩, y⟩, hF, hpair⟩
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    exact ⟨rfl, hF⟩

lemma finite_boxProdArcSet [Finite W] {F : Set (V × V)} (hF : F.Finite) :
    (boxProdArcSet (W := W) F).Finite := by
  rw [boxProdArcSet_eq_image]
  exact (hF.prod Set.finite_univ).image _

/-- Cardinality of the Cartesian product lift `boxProdArcSet F`: `|F| * |W|`. -/
lemma ncard_boxProdArcSet (F : Set (V × V)) :
    (boxProdArcSet (W := W) F).ncard = F.ncard * Nat.card W := by
  rw [boxProdArcSet_eq_image]
  have hinj : Function.Injective (fun (x : (V × V) × W) ↦ ((x.1.1, x.2), (x.1.2, x.2))) :=
    fun ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by
      simp only [Prod.ext_iff] at h
      exact Prod.ext (Prod.ext h.1.1 h.2.1) h.1.2
  rw [Set.ncard_image_of_injective _ hinj, Set.ncard_prod, Set.ncard_univ]

/-- The Cartesian product lift `boxProdArcSet F` of an arc set `F` of `G` is an arc set of
`G □ H`. -/
lemma isArcSet_boxProdArcSet {F : Set (V × V)} (hF : IsArcSet G F) :
    IsArcSet (G □ H) (boxProdArcSet F) := by
  refine (isArcSet_iff _ _).mpr fun ⟨u₁, y₁⟩ ⟨u₂, y₂⟩ hmem ↦ ?_
  rcases (mem_boxProdArcSet F _).mp hmem with ⟨hy, huF⟩
  refine ⟨Or.inl ⟨hF.adj_of_mem huF, hy⟩, ?_⟩
  intro hsym
  exact hF.symm_notMem huF ((mem_boxProdArcSet F _).mp hsym).2

/-- The Cartesian product lift `boxProdArcSet F` of a chain arc set `F` of `G` is a chain arc set
of `G □ H`. -/
lemma isChainArcSet_boxProdArcSet {F : Set (V × V)} (hF : IsChainArcSet G F) :
    IsChainArcSet (G □ H) (boxProdArcSet F) := by
  refine (isChainArcSet_iff _ _).mpr
    ⟨fun _ _ h ↦ (isArcSet_iff _ _).mp (isArcSet_boxProdArcSet hF.isArcSet) h, ?_, ?_⟩
  · rintro ⟨u, y⟩ ⟨v₁, y₁⟩ ⟨v₂, y₂⟩ h₁ h₂
    rcases (mem_boxProdArcSet F _).mp h₁ with ⟨hy₁, h₁'⟩
    rcases (mem_boxProdArcSet F _).mp h₂ with ⟨hy₂, h₂'⟩
    exact Prod.ext (hF.eq_of_fst_eq h₁' h₂') (hy₁.symm.trans hy₂)
  · rintro ⟨u₁, y₁⟩ ⟨u₂, y₂⟩ ⟨v, y⟩ h₁ h₂
    rcases (mem_boxProdArcSet F _).mp h₁ with ⟨hy₁, h₁'⟩
    rcases (mem_boxProdArcSet F _).mp h₂ with ⟨hy₂, h₂'⟩
    exact Prod.ext (hF.eq_of_snd_eq h₁' h₂') (hy₁.trans hy₂.symm)

/-- The arc sources of `boxProdArcSet F` on `G □ H` are `(arcSources F) ×ˢ Set.univ`. -/
@[simp]
lemma arcSources_boxProdArcSet (F : Set (V × V)) :
    arcSources (boxProdArcSet (W := W) F) = arcSources F ×ˢ Set.univ := by
  ext ⟨v, y⟩
  simp only [mem_arcSources, mem_boxProdArcSet, Set.mem_prod, Set.mem_univ, and_true]
  exact ⟨fun h u huv ↦ h (u, y) ⟨rfl, huv⟩, fun h ⟨u, y'⟩ ⟨hy, huv⟩ ↦ h u huv⟩

end BoxProdArcSet

/-! ### 2. Chain-Twist Absence and Forcing Arc Set Lift -/

section BoxProdForcing

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Absence of chain twists passes from `(G, F)` to `(G □ H, boxProdArcSet F)`. -/
theorem not_exists_isChainTwist_boxProdArcSet {F : Set (V × V)} (hF : IsArcSet G F)
    (hno : ¬ ∃ (v : V) (c : G.Walk v v), Walk.IsChainTwist F c) :
    ¬ ∃ (p : V × W) (c : (G □ H).Walk p p), Walk.IsChainTwist (boxProdArcSet F) c := by
  rintro ⟨p, c, hc⟩
  apply hno
  refine Walk.IsChainTwist.exists_isChainTwist_proj hF hc Prod.fst
    (fun d _ ↦ ?_) (fun d₁ _ d₂ _ ↦ ?_)
  · rcases boxProd_adj.mp d.adj with ⟨hadj, hy⟩ | ⟨hadj, hx⟩
    · exact Or.inr ⟨hadj, by simp [hy]⟩
    · refine Or.inl ⟨hx, fun hmem ↦ ?_⟩
      exact H.ne_of_adj hadj ((mem_boxProdArcSet F d.toProd).mp hmem).1
  · intro hsnd hne hfst
    have h₁ : d₁.fst.2 = d₁.snd.2 := by
      rcases boxProd_adj.mp d₁.adj with ⟨_, hy⟩ | ⟨_, hx⟩
      · exact hy
      · exact absurd hx hne
    have h₂ : d₂.fst.2 = d₂.snd.2 := by
      rcases boxProd_adj.mp d₂.adj with ⟨_, hy⟩ | ⟨_, hx⟩
      · exact hy
      · exfalso; apply hne
        have : d₂.fst.1 = d₂.snd.1 := hx
        rw [← hsnd] at this; exact hfst.trans this.symm
    exact Prod.ext hfst (h₁.trans ((congrArg Prod.snd hsnd).trans h₂))

private lemma flatMap_map_take_mul_add {α β γ : Type*} (L : List α) (lW : List β)
    (g : α → β → γ) (i j : ℕ) (hi : i < L.length) (hj : j < lW.length) :
    (L.flatMap (fun p ↦ lW.map (g p))).take (i * lW.length + j) =
      (L.take i).flatMap (fun p ↦ lW.map (g p)) ++ (lW.take j).map (g (L[i]'hi)) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.take_zero, List.flatMap_nil,
        List.nil_append, List.getElem_cons_zero]
      rw [List.take_append_of_le_length (by simp [hj.le]), List.map_take]
    | succ i' =>
      have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
      have hsplit : (i' + 1) * lW.length + j = lW.length + (i' * lW.length + j) := by
        rw [Nat.succ_mul]; omega
      rw [List.flatMap_cons, hsplit, List.take_append,
        List.take_of_length_le (by rw [List.length_map]; exact Nat.le_add_right _ _),
        List.length_map, Nat.add_sub_cancel_left,
        List.take_succ_cons, List.flatMap_cons, List.append_assoc, ih i' hi']
      rfl

private lemma flatMap_map_getElem_mul_add {α β γ : Type*} (L : List α) (lW : List β)
    (g : α → β → γ) (i j : ℕ) (hi : i < L.length) (hj : j < lW.length)
    (hk : i * lW.length + j < (L.flatMap (fun p ↦ lW.map (g p))).length) :
    (L.flatMap (fun p ↦ lW.map (g p)))[i * lW.length + j]'hk = g (L[i]'hi) (lW[j]'hj) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by simp [hj]), List.getElem_map]
    | succ i' =>
      have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
      have hk' : i' * lW.length + j < (rest.flatMap (fun p ↦ lW.map (g p))).length := by
        simp only [List.flatMap_cons, List.length_append, List.length_map, Nat.succ_mul] at hk
        omega
      have hge : (lW.map (g a)).length ≤ (i' + 1) * lW.length + j := by
        rw [List.length_map, Nat.succ_mul]; omega
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right hge]
      have hsub : (i' + 1) * lW.length + j - (lW.map (g a)).length = i' * lW.length + j := by
        rw [List.length_map, Nat.succ_mul]; omega
      simp_rw [hsub]
      exact ih i' hi' hk'

/-- If `F` is a forcing arc set of `G` and `W` is finite, then `boxProdArcSet F` is a forcing
arc set of `G □ H`. -/
theorem isForcingArcSet_boxProdArcSet [Finite W] {F : Set (V × V)} (hF : IsForcingArcSet G F) :
    IsForcingArcSet (G □ H) (boxProdArcSet F) := by
  by_cases hW : IsEmpty W
  · have hemp : boxProdArcSet (W := W) F = ∅ := by
      ext ⟨⟨_, y⟩, _⟩; exact (hW.false y).elim
    rw [hemp]; exact isForcingArcSet_empty (G □ H)
  · rw [not_isEmpty_iff] at hW
    obtain ⟨B, L, hL, hcov, hmem⟩ := (isForcingArcSet_iff G F).mp hF
    let _ := Fintype.ofFinite W
    let lW : List W := (Finset.univ : Finset W).toList
    have hlW_nodup : lW.Nodup := Finset.nodup_toList Finset.univ
    have hlW_mem : ∀ y : W, y ∈ lW := fun y ↦ Finset.mem_toList.mpr (Finset.mem_univ y)
    have hlW_pos : 0 < lW.length := List.length_pos_of_mem (hlW_mem hW.some)
    let g : V × V → W → (V × W) × (V × W) := fun p y ↦ ((p.1, y), (p.2, y))
    let L' : List ((V × W) × (V × W)) := L.flatMap (fun p ↦ lW.map (g p))
    have hL'len : L'.length = L.length * lW.length := by
      dsimp only [L']
      clear hL hcov hmem
      induction L with
      | nil => simp
      | cons _ _ ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
          Nat.succ_mul]
        rw [ih, Nat.add_comm]
    refine (isForcingArcSet_iff _ _).mpr ⟨B ×ˢ Set.univ, L', fun k ↦ ?_, ?_, fun q ↦ ?_⟩
    · have hk' : k.1 < L.length * lW.length := hL'len ▸ k.2
      let i : ℕ := k.1 / lW.length
      let j : ℕ := k.1 % lW.length
      have hi : i < L.length := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hj : j < lW.length := Nat.mod_lt k.1 hlW_pos
      have hk_eq : k.1 = i * lW.length + j := by
        dsimp [i, j]; rw [Nat.mul_comm]; exact (Nat.div_add_mod k.1 lW.length).symm
      have hget : L'[k.1] = g (L[i]'hi) (lW[j]'hj) := by
        have h' := flatMap_map_getElem_mul_add L lW g i j hi hj (hk_eq ▸ k.2)
        simpa only [← hk_eq] using h'
      have htake : L'.take k.1 =
          (L.take i).flatMap (fun p ↦ lW.map (g p)) ++ (lW.take j).map (g (L[i]'hi)) := by
        simpa only [← hk_eq] using flatMap_map_take_mul_add L lW g i j hi hj
      let P := forcingPrefix (B ×ˢ Set.univ) L' k.1
      have hmem_P : ∀ (u : V) (z : W),
          (u, z) ∈ P ↔ u ∈ forcingPrefix B L i ∨ (u = L[i].2 ∧ z ∈ lW.take j) := by
        intro u z
        simp only [P, mem_forcingPrefix, htake, List.map_append, List.mem_append, List.mem_map,
          List.mem_flatMap, Set.mem_prod, Set.mem_univ, and_true, g]
        constructor
        · rintro (huB | ⟨q, ⟨p, hp, z', _, rfl⟩, hqeq⟩ | ⟨q, ⟨y', hy', rfl⟩, hqeq⟩)
          · exact Or.inl (Or.inl huB)
          · simp only [Prod.mk.injEq] at hqeq
            exact Or.inl (Or.inr ⟨p, hp, hqeq.1⟩)
          · simp only [Prod.mk.injEq] at hqeq
            exact Or.inr ⟨hqeq.1.symm, hqeq.2 ▸ hy'⟩
        · rintro ((huB | ⟨p, hp, rfl⟩) | ⟨rfl, hz⟩)
          · exact Or.inl huB
          · exact Or.inr (Or.inl ⟨((p.1, z), (p.2, z)), ⟨p, hp, z, hlW_mem z, rfl⟩, rfl⟩)
          · exact Or.inr (Or.inr ⟨((L[i].1, z), (L[i].2, z)), ⟨z, hz, rfl⟩, rfl⟩)
      have hzf_i := hL ⟨i, hi⟩
      rw [zeroForces_iff] at hzf_i ⊢
      rcases hzf_i with ⟨hL1, hL2, hLadj, hLuniq⟩
      simp only [Fin.getElem_fin, hget]; dsimp only [g]
      refine ⟨(hmem_P L[i].1 lW[j]).mpr (Or.inl hL1), fun hin ↦ ?_, Or.inl ⟨hLadj, rfl⟩, ?_⟩
      · rcases (hmem_P L[i].2 lW[j]).mp hin with hcon | ⟨_, htake_j⟩
        · exact hL2 hcon
        · obtain ⟨s, hs, hseq⟩ := List.mem_take_iff_getElem.mp htake_j
          have hsj : s < j := lt_of_lt_of_le hs (min_le_left _ _)
          have hfin_eq := (List.nodup_iff_injective_getElem.mp hlW_nodup)
            (a₁ := ⟨s, lt_trans hsj hj⟩) (a₂ := ⟨j, hj⟩) hseq
          have hval : s = j := Fin.val_eq_of_eq hfin_eq
          omega
      · rintro ⟨w, z⟩ hadj hwP
        rcases boxProd_adj.mp hadj with ⟨hGadj, rfl⟩ | ⟨_, rfl⟩
        · have hw_not : w ∉ forcingPrefix B L i := fun hw ↦ hwP ((hmem_P w lW[j]).mpr (Or.inl hw))
          exact Prod.ext (hLuniq w hGadj hw_not) rfl
        · exact absurd ((hmem_P L[i].1 z).mpr (Or.inl hL1)) hwP
    · ext ⟨v, y⟩
      simp only [Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq,
        List.mem_map, List.mem_flatMap, L', g, iff_true]
      have hv_cov : v ∈ B ∪ {v | v ∈ L.map Prod.snd} := hcov ▸ Set.mem_univ v
      rcases hv_cov with hvB | hvL
      · exact Or.inl hvB
      · simp only [Set.mem_ofPred_eq, List.mem_map] at hvL
        obtain ⟨p, hp, rfl⟩ := hvL
        exact Or.inr ⟨((p.1, y), (p.2, y)), ⟨p, hp, y, hlW_mem y, rfl⟩, rfl⟩
    · simp only [L', List.mem_flatMap, List.mem_map, g, mem_boxProdArcSet]
      constructor
      · rintro ⟨hy, hqF⟩
        refine ⟨(q.1.1, q.2.1), (hmem _).mp hqF, q.1.2, hlW_mem q.1.2, ?_⟩
        exact Prod.ext (Prod.ext rfl rfl) (Prod.ext rfl hy)
      · rintro ⟨p, hp, y, _, rfl⟩
        exact ⟨rfl, (hmem p).mpr hp⟩

end BoxProdForcing

/-! ### 3. Zero Forcing and Z-Grundy Product Bounds -/

section ProductBounds

variable {V W : Type*}

/-- **Cartesian product bound (left factor)**: `Z(G □ H) ≤ Z(G) * |W|`. -/
theorem zeroForcingNumber_boxProd_le_mul_left [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G □ H).zeroForcingNumber ≤ G.zeroForcingNumber * Nat.card W := by
  obtain ⟨F, hF, hFcard⟩ := exists_isForcingArcSet_ncard_eq_zGrundyDominationNumber G
  have hF' : IsForcingArcSet (G □ H) (boxProdArcSet (W := W) F) :=
    isForcingArcSet_boxProdArcSet hF
  have hle := hF'.zeroForcingNumber_le_natCard_sub_ncard
  rw [Nat.card_prod, ncard_boxProdArcSet F, ← Nat.sub_mul] at hle
  have hdual := G.zGrundyDominationNumber_add_zeroForcingNumber_eq_natCard
  have hsub : Nat.card V - F.ncard = G.zeroForcingNumber := by rw [hFcard]; omega
  rwa [hsub] at hle

/-- **Cartesian product upper bound for zero forcing** (`\label{thm:fas_zf_box_prod}`):
for finite graphs `G` and `H`, `Z(G □ H) ≤ min (Z(G) * |W|) (Z(H) * |V|)`. -/
theorem zeroForcingNumber_boxProd_le_min [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G □ H).zeroForcingNumber ≤
      min (G.zeroForcingNumber * Nat.card W) (H.zeroForcingNumber * Nat.card V) := by
  refine le_min (zeroForcingNumber_boxProd_le_mul_left G H) ?_
  rw [(boxProdComm G H).zeroForcingNumber_eq]
  exact zeroForcingNumber_boxProd_le_mul_left H G

/-- **Cartesian product lower bound for Z-Grundy domination** (`\label{thm:fas_zf_box_prod}`):
for finite graphs `G` and `H`, `max (γ_gr^Z(G) * |W|) (γ_gr^Z(H) * |V|) ≤ γ_gr^Z(G □ H)`. -/
theorem zGrundyDominationNumber_boxProd_ge_max [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    max (G.zGrundyDominationNumber * Nat.card W) (H.zGrundyDominationNumber * Nat.card V) ≤
      (G □ H).zGrundyDominationNumber := by
  have hGH := (G □ H).zGrundyDominationNumber_add_zeroForcingNumber_eq_natCard
  have hG := G.zGrundyDominationNumber_add_zeroForcingNumber_eq_natCard
  have hH := H.zGrundyDominationNumber_add_zeroForcingNumber_eq_natCard
  have hcard : Nat.card (V × W) = Nat.card V * Nat.card W := Nat.card_prod V W
  have hmin := zeroForcingNumber_boxProd_le_min G H
  rw [le_min_iff] at hmin
  refine max_le ?_ ?_
  · have hmul : G.zGrundyDominationNumber * Nat.card W + G.zeroForcingNumber * Nat.card W =
        Nat.card (V × W) := by
      rw [← Nat.add_mul, hG, hcard]
    omega
  · have hmul : H.zGrundyDominationNumber * Nat.card V + H.zeroForcingNumber * Nat.card V =
        Nat.card (V × W) := by
      rw [← Nat.add_mul, hH, hcard, Nat.mul_comm]
    omega

end ProductBounds

/-! ### 4. Concrete Witnesses on `pathGraph 2 □ pathGraph 3` and Sharpness -/

section ProductWitnesses

open _root_.SimpleGraph.Walk (cons nil cons_isCycle_iff isPath_def)

/-- Lifting the forcing arc set `{(0, 1), (1, 2)}` of `pathGraph 3` across `Fin 2` yields a
forcing arc set of size `4` on `pathGraph 3 □ pathGraph 2`. -/
theorem isForcingArcSet_pathGraph_three_box_two :
    IsForcingArcSet (pathGraph 3 □ pathGraph 2)
      (boxProdArcSet (W := Fin 2) ({(0, 1), (1, 2)} : Set (Fin 3 × Fin 3))) :=
  isForcingArcSet_boxProdArcSet isForcingArcSet_pathGraph_three

/-- Exact zero forcing number on the `2 × 3` grid (`\label{ex:fas_p2_box_p3}`):
`(pathGraph 2 □ pathGraph 3).zeroForcingNumber = 2`. -/
theorem zeroForcingNumber_pathGraph_two_box_three :
    (pathGraph 2 □ pathGraph 3).zeroForcingNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have hle := zeroForcingNumber_boxProd_le_min (pathGraph 2) (pathGraph 3)
    rw [zeroForcingNumber_pathGraph (by omega), zeroForcingNumber_pathGraph (by omega),
      Nat.card_fin, Nat.card_fin] at hle
    omega
  · rw [le_zeroForcingNumber_iff]
    intro B hB
    by_contra hlt
    have hB_le : B.ncard ≤ 1 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hB_le with h0 | h1
    · have hemp : B = ∅ := (Set.ncard_eq_zero (s := B)).mp h0
      rw [hemp, (pathGraph 2 □ pathGraph 3).isZeroForcingSet_empty_iff] at hB
      exact hB.false (0, 0)
    · obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp h1
      subst hx
      have hstep : (pathGraph 2 □ pathGraph 3).zeroForcingStep {x} = {x} := by
        ext v; rw [mem_zeroForcingStep]
        refine ⟨fun hv ↦ hv.elim id fun ⟨u, huB, hvB, huv, huniq⟩ ↦ ?_, Or.inl⟩
        exfalso
        rw [Set.mem_singleton_iff] at huB; subst huB
        have hdeg : 2 ≤ ((pathGraph 2 □ pathGraph 3).neighborFinset u).card := by
          fin_cases u <;> decide
        have h2 : ∃ w, (pathGraph 2 □ pathGraph 3).Adj u w ∧ w ≠ v := by
          obtain ⟨w, hw, hwne⟩ := Finset.exists_mem_ne (by omega : 1 <
            ((pathGraph 2 □ pathGraph 3).neighborFinset u).card) v
          exact ⟨w, (mem_neighborFinset _ _ _).mp hw, hwne⟩
        obtain ⟨w, huw, hwv⟩ := h2
        have hwB : w ∉ ({u} : Set (Fin 2 × Fin 3)) := fun h ↦
          (pathGraph 2 □ pathGraph 3).ne_of_adj huw (Set.mem_singleton_iff.mp h).symm
        exact hwv (huniq w huw hwB)
      have hcl : (pathGraph 2 □ pathGraph 3).zeroForcingClosure {x} = {x} := by
        rw [← (pathGraph 2 □ pathGraph 3).zeroForcingStep_iterate_natCard_eq_zeroForcingClosure]
        have hiter : ∀ k, ((pathGraph 2 □ pathGraph 3).zeroForcingStep)^[k] {x} = {x} := fun k ↦ by
          induction k with
          | zero => rfl
          | succ k ih => rw [Function.iterate_succ_apply', ih, hstep]
        rw [hiter]
      rw [(pathGraph 2 □ pathGraph 3).isZeroForcingSet_iff, hcl] at hB
      have hcard := congrArg Set.ncard hB
      rw [Set.ncard_singleton, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin] at hcard
      omega

/-- Exact Z-Grundy domination number on the `2 × 3` grid (`\label{ex:fas_p2_box_p3}`):
`(pathGraph 2 □ pathGraph 3).zGrundyDominationNumber = 4`. -/
theorem zGrundyDominationNumber_pathGraph_two_box_three :
    (pathGraph 2 □ pathGraph 3).zGrundyDominationNumber = 4 := by
  have h := (pathGraph 2 □ pathGraph 3).zGrundyDominationNumber_add_zeroForcingNumber_eq_card
  rw [zeroForcingNumber_pathGraph_two_box_three, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h
  omega

/-- Sharpness witness for `Walk.IsChainTwist.exists_isChainTwist_proj`: omitting the unique
horizontal fiber lift hypothesis fails on `⊤ : SimpleGraph (Fin 2 × Fin 2)` (modeling
`K_2 ⊠ K_2`) under `Prod.fst` and `boxProdArcSet {(0, 1)}`, where `(0,0) → (1,0) → (0,1) →
(1,1) → (0,0)` forms a chain twist despite `pathGraph 2` admitting no chain twist. -/
theorem exists_isChainTwist_top_fin_two_prod :
    ∃ (p : Fin 2 × Fin 2) (c : (⊤ : SimpleGraph (Fin 2 × Fin 2)).Walk p p),
      Walk.IsChainTwist (boxProdArcSet (W := Fin 2) ({(0, 1)} : Set (Fin 2 × Fin 2))) c := by
  let c : (⊤ : SimpleGraph (Fin 2 × Fin 2)).Walk (0, 0) (0, 0) :=
    cons (v := (1, 0)) (by decide) (cons (v := (0, 1)) (by decide)
      (cons (v := (1, 1)) (by decide) (cons (v := (0, 0)) (by decide) nil)))
  have hcyc : c.IsCycle := by
    rw [cons_isCycle_iff]; exact ⟨by rw [isPath_def]; decide, by simp⟩
  refine ⟨(0, 0), c, (Walk.isChainTwist_iff _ _).mpr ⟨hcyc,
    (Walk.isChainTwistWalk_iff _ _).mpr ⟨by simp [c], fun i hmem ↦ ?_⟩⟩⟩
  fin_cases i <;> simp [c] at hmem ⊢

end ProductWitnesses

end PaperLib.SimpleGraph

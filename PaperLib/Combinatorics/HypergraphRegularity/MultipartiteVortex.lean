/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteConcentration
public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteTiling

/-!
# Multipartite Vortex Construction and Part-Equivalence Transport

Provides two core building blocks for the multipartite clique decomposition proof:
1. Part-preserving bijection transport (`pullGraph`, `liftGraph`, `pullSet`, `exists_partEquiv`,
   and degree/divisibility/decomposition transfer lemmas) between `Fin r × Fin m` and balanced
   subsets `S ⊆ Fin r × Fin n`.
2. Level-by-level inductive vortex sampling (`exists_vortex_chain`) producing a nested chain
   `U_0 ⊇ U_1 ⊇ ... ⊇ U_ℓ` with exact balanced part sizes and uniform relative-degree concentration.
-/

namespace SimpleGraph

@[expose] public section PartEquivTransport

/-- Pullback of a graph along a part-preserving bijection `e : Fin r × Fin m ≃ {v // v ∈ S}`. -/
def pullGraph {r n m : ℕ} {S : Finset (Fin r × Fin n)}
    (e : Fin r × Fin m ≃ {v : Fin r × Fin n // v ∈ S})
    (G : SimpleGraph (Fin r × Fin n)) : SimpleGraph (Fin r × Fin m) where
  Adj x y := G.Adj (e x).1 (e y).1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h⟩

/-- Pushforward (lift) of a graph on `Fin r × Fin m` into `Fin r × Fin n` supported on `S`. -/
def liftGraph {r n m : ℕ} {S : Finset (Fin r × Fin n)}
    (e : Fin r × Fin m ≃ {v : Fin r × Fin n // v ∈ S})
    (H : SimpleGraph (Fin r × Fin m)) : SimpleGraph (Fin r × Fin n) where
  Adj u v := ∃ hu : u ∈ S, ∃ hv : v ∈ S, H.Adj (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩)
  symm := ⟨fun _ _ ⟨hu, hv, h⟩ ↦ ⟨hv, hu, h.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, h⟩ ↦ H.loopless.irrefl _ h⟩

/-- Pullback of a subset `T ⊆ Fin r × Fin n` along `e`. -/
def pullSet {r n m : ℕ} {S : Finset (Fin r × Fin n)}
    (e : Fin r × Fin m ≃ {v : Fin r × Fin n // v ∈ S})
    (T : Finset (Fin r × Fin n)) : Finset (Fin r × Fin m) :=
  Finset.univ.filter fun z ↦ (e z).1 ∈ T

@[simp] lemma pullGraph_adj {r n m : ℕ} {S : Finset (Fin r × Fin n)}
    (e : Fin r × Fin m ≃ {v : Fin r × Fin n // v ∈ S})
    (G : SimpleGraph (Fin r × Fin n)) (x y : Fin r × Fin m) :
    (pullGraph e G).Adj x y ↔ G.Adj (e x).1 (e y).1 := Iff.rfl

@[simp] lemma liftGraph_adj {r n m : ℕ} {S : Finset (Fin r × Fin n)}
    (e : Fin r × Fin m ≃ {v : Fin r × Fin n // v ∈ S})
    (H : SimpleGraph (Fin r × Fin m)) (u v : Fin r × Fin n) :
    (liftGraph e H).Adj u v ↔
      ∃ hu : u ∈ S, ∃ hv : v ∈ S, H.Adj (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩) := Iff.rfl

@[simp] lemma mem_pullSet {r n m : ℕ} {S : Finset (Fin r × Fin n)}
    (e : Fin r × Fin m ≃ {v : Fin r × Fin n // v ∈ S})
    (T : Finset (Fin r × Fin n)) (z : Fin r × Fin m) :
    z ∈ pullSet e T ↔ (e z).1 ∈ T := by
  simp [pullSet]

/-- Every balanced subset `S ⊆ Fin r × Fin n` admits a part-preserving bijection from
`Fin r × Fin m`. -/
lemma exists_partEquiv {r n m : ℕ} (S : Finset (Fin r × Fin n))
    (hS : ∀ i : Fin r, (S ∩ multipartitePart r n i).card = m) :
    ∃ e : Fin r × Fin m ≃ {v : Fin r × Fin n // v ∈ S},
      ∀ z : Fin r × Fin m, (e z).1.1 = z.1 := by
  classical
  let eP (i : Fin r) : Fin m ≃ {v : Fin r × Fin n // v ∈ S ∩ multipartitePart r n i} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS i])).symm
  let f : Fin r × Fin m → {v : Fin r × Fin n // v ∈ S} := fun z ↦
    ⟨(eP z.1 z.2).1, (Finset.mem_inter.mp (eP z.1 z.2).2).1⟩
  have hf_fst : ∀ z : Fin r × Fin m, (f z).1.1 = z.1 := fun z ↦
    mem_multipartitePart_iff.mp (Finset.mem_inter.mp (eP z.1 z.2).2).2
  have hf_inj : Function.Injective f := by
    rintro ⟨i₁, u₁⟩ ⟨i₂, u₂⟩ h
    have hi : i₁ = i₂ := by
      have h1 := congrArg (fun p : {v : Fin r × Fin n // v ∈ S} ↦ p.1.1) h
      simpa only [hf_fst] using h1
    subst hi
    have hu : (eP i₁ u₁).1 = (eP i₁ u₂).1 := by simpa only [f] using congrArg Subtype.val h
    exact Prod.ext rfl ((eP i₁).injective (Subtype.ext hu))
  have hf_surj : Function.Surjective f := by
    rintro ⟨v, hv⟩
    have hv' : v ∈ S ∩ multipartitePart r n v.1 :=
      Finset.mem_inter.mpr ⟨hv, mem_multipartitePart_iff.mpr rfl⟩
    refine ⟨(v.1, (eP v.1).symm ⟨v, hv'⟩), Subtype.ext ?_⟩
    simpa only [f] using congrArg Subtype.val ((eP v.1).apply_symm_apply ⟨v, hv'⟩)
  exact ⟨Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, hf_fst⟩

lemma liftGraph_le {r n m : ℕ} {S : Finset (Fin r × Fin n)}
    (e : Fin r × Fin m ≃ {v : Fin r × Fin n // v ∈ S})
    {G : SimpleGraph (Fin r × Fin n)} {H : SimpleGraph (Fin r × Fin m)}
    (hH : H ≤ pullGraph e G) : liftGraph e H ≤ G := by
  intro u v ⟨hu, hv, huv⟩
  have hG := hH huv
  simpa only [pullGraph, Equiv.apply_symm_apply] using hG

lemma liftGraph_supp {r n m : ℕ} {S : Finset (Fin r × Fin n)}
    (e : Fin r × Fin m ≃ {v : Fin r × Fin n // v ∈ S})
    (H : SimpleGraph (Fin r × Fin m)) {u v : Fin r × Fin n}
    (h : (liftGraph e H).Adj u v) : u ∈ S ∧ v ∈ S :=
  ⟨h.1, h.2.1⟩

lemma hasPureCliqueDecomp_liftGraph {r n m : ℕ} {S : Finset (Fin r × Fin n)}
    (e : Fin r × Fin m ≃ {v : Fin r × Fin n // v ∈ S})
    {H : SimpleGraph (Fin r × Fin m)} (hH : H.HasPureCliqueDecomp r) :
    (liftGraph e H).HasPureCliqueDecomp r := by
  classical
  rcases hH with ⟨𝒯, hcl, hcov⟩
  let emb : Fin r × Fin m ↪ Fin r × Fin n :=
    ⟨fun z ↦ (e z).1, fun x y h ↦ e.injective (Subtype.ext h)⟩
  have hemb : ∀ z, emb z = (e z).1 := fun _ ↦ rfl
  let mapK : Finset (Fin r × Fin m) ↪ Finset (Fin r × Fin n) :=
    ⟨Finset.map emb, Finset.map_injective emb⟩
  have hmapK : ∀ K, mapK K = K.map emb := fun _ ↦ rfl
  refine ⟨𝒯.map mapK, ?_, ?_⟩
  · intro K' hK'
    rcases Finset.mem_map.mp hK' with ⟨K, hK, rfl⟩
    refine ⟨fun u hu v hv huv ↦ ?_, by rw [hmapK, Finset.card_map]; exact (hcl K hK).2⟩
    rw [hmapK] at hu hv
    rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h ↦ huv (by rw [h])
    refine ⟨(e x).2, (e y).2, ?_⟩
    simpa only [hemb, Subtype.coe_eta, Equiv.symm_apply_apply] using (hcl K hK).1 hx hy hxy
  · intro u v ⟨hu, hv, huv⟩
    rcases hcov (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩) huv with ⟨K₀, ⟨hK₀, hx₀, hy₀⟩, huniq⟩
    refine ⟨mapK K₀, ⟨Finset.mem_map_of_mem mapK hK₀, ?_, ?_⟩, ?_⟩
    · rw [hmapK]; exact Finset.mem_map.mpr ⟨e.symm ⟨u, hu⟩, hx₀, by simp [hemb]⟩
    · rw [hmapK]; exact Finset.mem_map.mpr ⟨e.symm ⟨v, hv⟩, hy₀, by simp [hemb]⟩
    · rintro K' ⟨hK', hu', hv'⟩
      rcases Finset.mem_map.mp hK' with ⟨K, hK, rfl⟩
      congr 1
      rw [hmapK] at hu' hv'
      refine huniq K ⟨hK, ?_, ?_⟩
      · rcases Finset.mem_map.mp hu' with ⟨x, hx, heq⟩
        rw [hemb] at heq
        have hx' : x = e.symm ⟨u, hu⟩ := (e.eq_symm_apply).mpr (Subtype.ext heq)
        exact hx' ▸ hx
      · rcases Finset.mem_map.mp hv' with ⟨y, hy, heq⟩
        rw [hemb] at heq
        have hy' : y = e.symm ⟨v, hv⟩ := (e.eq_symm_apply).mpr (Subtype.ext heq)
        exact hy' ▸ hy

lemma pullSet_inter_part {r n m : ℕ} {S : Finset (Fin r × Fin n)}
    (e : Fin r × Fin m ≃ {v : Fin r × Fin n // v ∈ S})
    (he : ∀ z, (e z).1.1 = z.1) (T : Finset (Fin r × Fin n)) (i : Fin r) :
    pullSet e T ∩ multipartitePart r m i = pullSet e (T ∩ multipartitePart r n i) := by
  ext z
  simp only [pullSet, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_multipartitePart_iff, he]

lemma pullSet_sdiff {r n m : ℕ} {S : Finset (Fin r × Fin n)}
    (e : Fin r × Fin m ≃ {v : Fin r × Fin n // v ∈ S})
    (A B : Finset (Fin r × Fin n)) :
    pullSet e (A \ B) = pullSet e A \ pullSet e B := by
  ext z; simp [pullSet]

lemma pullSet_self {r n m : ℕ} {S : Finset (Fin r × Fin n)}
    (e : Fin r × Fin m ≃ {v : Fin r × Fin n // v ∈ S}) :
    pullSet e S = Finset.univ := by
  ext z; simp [pullSet]

lemma card_pullSet {r n m : ℕ} {S : Finset (Fin r × Fin n)}
    (e : Fin r × Fin m ≃ {v : Fin r × Fin n // v ∈ S})
    {T : Finset (Fin r × Fin n)} (hTS : T ⊆ S) :
    (pullSet e T).card = T.card := by
  let emb : Fin r × Fin m ↪ Fin r × Fin n :=
    ⟨fun z ↦ (e z).1, fun x y h ↦ e.injective (Subtype.ext h)⟩
  have hemb : ∀ z, emb z = (e z).1 := fun _ ↦ rfl
  have hmap : (pullSet e T).map emb = T := by
    ext v
    simp only [Finset.mem_map, pullSet, Finset.mem_filter, Finset.mem_univ, true_and, hemb]
    constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hv
      refine ⟨e.symm ⟨v, hTS hv⟩, ?_, by simp⟩
      simpa using hv
  calc (pullSet e T).card = ((pullSet e T).map emb).card := (Finset.card_map emb).symm
    _ = T.card := by rw [hmap]

lemma crossDegree_pullGraph {r n m : ℕ} {S : Finset (Fin r × Fin n)}
    (e : Fin r × Fin m ≃ {v : Fin r × Fin n // v ∈ S})
    (G : SimpleGraph (Fin r × Fin n)) [DecidableRel G.Adj] [DecidableRel (pullGraph e G).Adj]
    {T : Finset (Fin r × Fin n)} (hTS : T ⊆ S) (x : Fin r × Fin m) :
    (pullGraph e G).crossDegree (pullSet e T) x = G.crossDegree T (e x).1 := by
  let emb : Fin r × Fin m ↪ Fin r × Fin n :=
    ⟨fun z ↦ (e z).1, fun a b h ↦ e.injective (Subtype.ext h)⟩
  have hemb : ∀ z, emb z = (e z).1 := fun _ ↦ rfl
  have hmap : ((pullGraph e G).crossNeighbors (pullSet e T) x).map emb =
      G.crossNeighbors T (e x).1 := by
    ext v
    simp only [Finset.mem_map, mem_crossNeighbors_iff, pullSet, Finset.mem_filter,
      Finset.mem_univ, true_and, hemb]
    constructor
    · rintro ⟨z, ⟨hzT, hG⟩, rfl⟩; exact ⟨hzT, hG⟩
    · rintro ⟨hvT, hG⟩
      refine ⟨e.symm ⟨v, hTS hvT⟩, ⟨by simpa using hvT, ?_⟩, by simp⟩
      change G.Adj (e x).1 (e (e.symm ⟨v, hTS hvT⟩)).1
      simpa using hG
  rw [crossDegree_def, crossDegree_def, ← hmap, Finset.card_map]

lemma crossDegree_pullGraph_part {r n m : ℕ} {S : Finset (Fin r × Fin n)}
    (e : Fin r × Fin m ≃ {v : Fin r × Fin n // v ∈ S})
    (he : ∀ z, (e z).1.1 = z.1)
    (G : SimpleGraph (Fin r × Fin n)) [DecidableRel G.Adj] [DecidableRel (pullGraph e G).Adj]
    (i : Fin r) (x : Fin r × Fin m) :
    (pullGraph e G).crossDegree (multipartitePart r m i) x =
      G.crossDegree (S ∩ multipartitePart r n i) (e x).1 := by
  have hp : multipartitePart r m i = pullSet e (S ∩ multipartitePart r n i) := by
    rw [← pullSet_inter_part e he S i, pullSet_self, Finset.univ_inter]
  rw [hp, crossDegree_pullGraph e G Finset.inter_subset_left x]

lemma crossDegree_liftGraph {r n m : ℕ} {S : Finset (Fin r × Fin n)}
    (e : Fin r × Fin m ≃ {v : Fin r × Fin n // v ∈ S})
    (H : SimpleGraph (Fin r × Fin m)) [DecidableRel H.Adj] [DecidableRel (liftGraph e H).Adj]
    {T : Finset (Fin r × Fin n)} (_hTS : T ⊆ S) {u : Fin r × Fin n} (hu : u ∈ S) :
    (liftGraph e H).crossDegree T u = H.crossDegree (pullSet e T) (e.symm ⟨u, hu⟩) := by
  let emb : Fin r × Fin m ↪ Fin r × Fin n :=
    ⟨fun z ↦ (e z).1, fun a b h ↦ e.injective (Subtype.ext h)⟩
  have hemb : ∀ z, emb z = (e z).1 := fun _ ↦ rfl
  have hmap : (H.crossNeighbors (pullSet e T) (e.symm ⟨u, hu⟩)).map emb =
      (liftGraph e H).crossNeighbors T u := by
    ext v
    simp only [Finset.mem_map, mem_crossNeighbors_iff, pullSet, Finset.mem_filter,
      Finset.mem_univ, true_and, hemb]
    constructor
    · rintro ⟨z, ⟨hzT, hH⟩, rfl⟩
      exact ⟨hzT, hu, (e z).2, by simpa using hH⟩
    · rintro ⟨hvT, _, hvS, hH⟩
      exact ⟨e.symm ⟨v, hvS⟩, ⟨by simpa using hvT, hH⟩, by simp⟩
  rw [crossDegree_def, crossDegree_def, ← hmap, Finset.card_map]

lemma isCliqueDivisible_pullGraph {r n m : ℕ} {S : Finset (Fin r × Fin n)}
    (e : Fin r × Fin m ≃ {v : Fin r × Fin n // v ∈ S})
    (he : ∀ z, (e z).1.1 = z.1)
    {G : SimpleGraph (Fin r × Fin n)} [DecidableRel G.Adj] [DecidableRel (pullGraph e G).Adj]
    (hdiv : G.IsCliqueDivisibleMultipartite (multipartitePart r n))
    (hsupp : ∀ u v, G.Adj u v → u ∈ S ∧ v ∈ S) :
    (pullGraph e G).IsCliqueDivisibleMultipartite (multipartitePart r m) := by
  refine ⟨isMultipartiteWith_of_not_adj_fst_eq fun x y hxy hadj ↦ ?_, fun i j k hij hik x hx ↦ ?_⟩
  · have hfst : (e x).1.1 = (e y).1.1 := by rw [he x, he y, hxy]
    exact hdiv.1.2.2 (e x).1.1 (e x).1 (mem_multipartitePart_iff.mpr rfl)
      (e y).1 (mem_multipartitePart_iff.mpr hfst.symm) hadj
  · rw [crossDegree_pullGraph_part e he G j x, crossDegree_pullGraph_part e he G k x]
    have hdeg_eq : ∀ c : Fin r,
        G.crossDegree (S ∩ multipartitePart r n c) (e x).1 =
          G.crossDegree (multipartitePart r n c) (e x).1 := fun c ↦ by
      rw [crossDegree_def, crossDegree_def]; congr 1; ext w
      simp only [mem_crossNeighbors_iff, Finset.mem_inter]
      exact ⟨fun ⟨⟨_, hw⟩, hG⟩ ↦ ⟨hw, hG⟩, fun ⟨hw, hG⟩ ↦ ⟨⟨(hsupp _ _ hG).2, hw⟩, hG⟩⟩
    rw [hdeg_eq j, hdeg_eq k]
    exact hdiv.2 i j k hij hik (e x).1
      (mem_multipartitePart_iff.mpr ((he x).trans (mem_multipartitePart_iff.mp hx)))

end PartEquivTransport

section VortexSampling

/-- Two-sided concentration for a Bernoulli subset sum on `Fin E → Bool`. -/
private lemma vortex_bernoulli_tail {E : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (S : Finset (Fin E)) {M u : ℝ} (hM : (S.card : ℝ) ≤ M) (hu : 0 < u) :
    let w : ∀ _ : Fin E, Bool → ℝ := fun _ ↦ bernoulliBoolWeight q
    ∑ ω ∈ Finset.univ.filter (fun ω : Fin E → Bool ↦
      u ≤ |((S.filter fun i ↦ ω i = true).card : ℝ) - q * (S.card : ℝ)|),
      prodDistWeight w ω ≤
        2 * Real.exp (-u ^ 2 / (4 * q * M + 2 * u)) := by
  classical
  intro w
  let f : (Fin E → Bool) → ℝ := fun ω ↦ ∑ i ∈ S, if ω i then (1 : ℝ) else 0
  have hf_eq : ∀ ω : Fin E → Bool,
      f ω = ((S.filter fun i ↦ ω i = true).card : ℝ) := fun ω ↦ by
    dsimp only [f]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp
  have hμ : ∑ ω : Fin E → Bool, prodDistWeight w ω * f ω = q * (S.card : ℝ) := by
    have h := sum_prodDistWeight_bernoulli_sum (fun _ : Fin E ↦ q) S (fun _ ↦ (1 : ℝ))
    simpa [w, f, mul_comm] using h
  let c : Fin E → ℝ := fun i ↦ if i ∈ S then 1 else 0
  have hM0 : 0 ≤ M := le_trans (Nat.cast_nonneg _) hM
  have hV : ∑ i : Fin E, q * (c i) ^ 2 ≤ q * M := by
    have hsum : ∑ i : Fin E, q * (c i) ^ 2 = q * (S.card : ℝ) := by
      have hpt : ∀ i : Fin E, q * (c i) ^ 2 = if i ∈ S then q else 0 := fun i ↦ by
        dsimp only [c]; split_ifs <;> ring
      simp_rw [hpt, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun i : Fin E ↦ i ∈ S) = S := by ext i; simp
      rw [hf, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hsum]; exact mul_le_mul_of_nonneg_left hM hq0
  have hlip : ∀ (i : Fin E) (ω : Fin E → Bool),
      |f (Function.update ω i true) - f (Function.update ω i false)| ≤ c i := fun i ω ↦ by
    by_cases hi : i ∈ S
    · have h1 : f (Function.update ω i true) =
          (1 : ℝ) + ∑ j ∈ S.erase i, if ω j then (1 : ℝ) else 0 := by
        dsimp only [f]
        rw [← Finset.add_sum_erase S _ hi, Function.update_self]
        simp only [↓reduceIte, add_right_inj]
        exact Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      have h2 : f (Function.update ω i false) =
          (0 : ℝ) + ∑ j ∈ S.erase i, if ω j then (1 : ℝ) else 0 := by
        dsimp only [f]
        rw [← Finset.add_sum_erase S _ hi, Function.update_self]
        simp only [Bool.false_eq_true, ↓reduceIte, add_right_inj]
        exact Finset.sum_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [h1, h2]; simp [c, hi]
    · have heq : f (Function.update ω i true) = f (Function.update ω i false) := by
        dsimp only [f]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
        rw [Function.update_of_ne hji, Function.update_of_ne hji]
      rw [heq, sub_self, abs_zero]; dsimp only [c]; split_ifs; norm_num
  have htail := bernoulliBool_abs_tail (q := fun _ : Fin E ↦ q) (fun _ ↦ hq0) (fun _ ↦ hq1)
    f c (b := 1) (V := q * M) (u := u)
    (fun i ↦ by dsimp only [c]; split_ifs <;> norm_num)
    (fun i ↦ by dsimp only [c]; split_ifs <;> norm_num)
    zero_le_one hV hu hlip (by nlinarith)
  have hfilt : Finset.univ.filter (fun ω : Fin E → Bool ↦
      u ≤ |((S.filter fun i ↦ ω i = true).card : ℝ) - q * (S.card : ℝ)|) =
      Finset.univ.filter (fun ω : Fin E → Bool ↦
      u ≤ |f ω - ∑ ω', prodDistWeight w ω' * f ω'|) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hμ, hf_eq]
  have hden : 4 * (q * M) + 2 * 1 * u = 4 * q * M + 2 * u := by ring
  rw [hfilt, ← hden]
  exact htail

/-- Event index type for single-step vortex sampling. -/
private inductive VortexStepEvent (r n : ℕ)
  | part (i : Fin r)
  | deg (x : Fin r × Fin n) (b : Fin r)
  deriving DecidableEq

/-- Single vortex sampling step: given balanced `U_prev` (part size `m_prev`) and observer set
`W_obs`, extracts balanced `U_next ⊆ U_prev` (exact part size `m_next`) preserving all relative
`G`-degrees from `W_obs` within `δ`. -/
private lemma exists_vortex_step {r n m_prev m_next : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hm_pos : 1 ≤ m_next) (hm_le : m_next ≤ m_prev)
    (G : SimpleGraph (Fin r × Fin n)) [DecidableRel G.Adj]
    (W_obs U_prev : Finset (Fin r × Fin n))
    (hU_card : ∀ i : Fin r, (U_prev ∩ multipartitePart r n i).card = m_prev)
    (hbound : 2 * ((r : ℝ) + (r : ℝ) * (W_obs.card : ℝ)) *
      Real.exp (-(δ ^ 2 / 96) * (m_next : ℝ)) < 1) :
    ∃ U_next : Finset (Fin r × Fin n),
      U_next ⊆ U_prev ∧
      (∀ i : Fin r, (U_next ∩ multipartitePart r n i).card = m_next) ∧
      (∀ x ∈ W_obs, ∀ b : Fin r,
        |(G.crossDegree (U_next ∩ multipartitePart r n b) x : ℝ) / (m_next : ℝ) -
          (G.crossDegree (U_prev ∩ multipartitePart r n b) x : ℝ) / (m_prev : ℝ)| ≤ δ) := by
  classical
  have hm_n_pos : (0 : ℝ) < (m_next : ℝ) := by exact_mod_cast hm_pos
  have hm_p_pos : (0 : ℝ) < (m_prev : ℝ) := by exact_mod_cast (hm_pos.trans hm_le)
  let q_s : ℝ := (m_next : ℝ) / (m_prev : ℝ)
  have hq0 : 0 ≤ q_s := by positivity
  have hq1 : q_s ≤ 1 := (div_le_one hm_p_pos).mpr (by exact_mod_cast hm_le)
  let u : ℝ := (δ / 4) * (m_next : ℝ)
  have hu_pos : 0 < u := by positivity
  let E : ℕ := U_prev.card
  let eU : Fin E ≃ U_prev := U_prev.equivFin.symm
  let wDist : ∀ _ : Fin E, Bool → ℝ := fun _ ↦ bernoulliBoolWeight q_s
  let Sraw (ω : Fin E → Bool) : Finset (Fin r × Fin n) :=
    U_prev.attach.filter (fun v ↦ ω (eU.symm v) = true) |>.image Subtype.val
  have hSraw_sub : ∀ ω, Sraw ω ⊆ U_prev := fun ω v hv ↦ by
    rcases Finset.mem_image.mp hv with ⟨⟨w, hw⟩, _, rfl⟩; exact hw
  have hSraw_mem : ∀ ω {v} (hv : v ∈ U_prev),
      v ∈ Sraw ω ↔ ω (eU.symm ⟨v, hv⟩) = true := fun ω v hv ↦ by
    simp only [Sraw, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
      Subtype.exists]
    constructor
    · rintro ⟨_, _, hω, rfl⟩; exact hω
    · intro hω; exact ⟨v, hv, hω, rfl⟩
  have hexp_le : 2 * Real.exp (-u ^ 2 / (4 * q_s * (m_prev : ℝ) + 2 * u)) ≤
      2 * Real.exp (-(δ ^ 2 / 96) * (m_next : ℝ)) := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hqm : q_s * (m_prev : ℝ) = (m_next : ℝ) := div_mul_cancel₀ _ hm_p_pos.ne'
    rw [mul_assoc, hqm, neg_div]
    have hden_pos : 0 < 4 * (m_next : ℝ) + 2 * u := by positivity
    have hden_le : 4 * (m_next : ℝ) + 2 * u ≤ 6 * (m_next : ℝ) := by dsimp only [u]; nlinarith
    have h1 : u ^ 2 / (6 * (m_next : ℝ)) ≤ u ^ 2 / (4 * (m_next : ℝ) + 2 * u) :=
      div_le_div_of_nonneg_left (sq_nonneg u) hden_pos hden_le
    have h2 : u ^ 2 / (6 * (m_next : ℝ)) = (δ ^ 2 / 96) * (m_next : ℝ) := by
      dsimp only [u]; field_simp [hm_n_pos.ne']; ring
    linarith
  have hsub_tail : ∀ (T : Finset (Fin r × Fin n)), T ⊆ U_prev → (T.card : ℝ) ≤ (m_prev : ℝ) →
      ∑ ω ∈ Finset.univ.filter (fun ω : Fin E → Bool ↦
        u ≤ |((Sraw ω ∩ T).card : ℝ) - q_s * (T.card : ℝ)|), prodDistWeight wDist ω ≤
        2 * Real.exp (-(δ ^ 2 / 96) * (m_next : ℝ)) := by
    intro T hTU hTcard
    let fE : {v // v ∈ T} → Fin E := fun v ↦ eU.symm ⟨v.1, hTU v.2⟩
    have hfE_inj : Function.Injective fE := fun a b hab ↦ by
      have h1 := congrArg (fun i ↦ (eU i).1) hab
      simp only [fE, Equiv.apply_symm_apply] at h1
      exact Subtype.ext h1
    let S : Finset (Fin E) := T.attach.image fE
    have hScard : S.card = T.card := by
      rw [Finset.card_image_of_injective _ hfE_inj, Finset.card_attach]
    have hfilt_eq : ∀ ω : Fin E → Bool,
        (S.filter fun i ↦ ω i = true).card = (Sraw ω ∩ T).card := fun ω ↦ by
      have hsub : S.filter (fun i ↦ ω i = true) =
          (T.attach.filter fun v ↦ v.1 ∈ Sraw ω).image fE := by
        ext i
        simp only [S, Finset.mem_filter, Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨⟨v, rfl⟩, hω⟩
          exact ⟨v, (hSraw_mem ω (hTU v.2)).mpr hω, rfl⟩
        · rintro ⟨v, hvS, rfl⟩
          exact ⟨⟨v, rfl⟩, (hSraw_mem ω (hTU v.2)).mp hvS⟩
      rw [hsub, Finset.card_image_of_injective _ hfE_inj]
      have hsub2 : Sraw ω ∩ T = (T.attach.filter fun v ↦ v.1 ∈ Sraw ω).image Subtype.val := by
        ext v
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter, Finset.mem_attach,
          true_and, Subtype.exists]
        constructor
        · rintro ⟨hS, hT⟩; exact ⟨v, hT, hS, rfl⟩
        · rintro ⟨_, hT, hS, rfl⟩; exact ⟨hS, hT⟩
      rw [hsub2, Finset.card_image_of_injective _ Subtype.val_injective]
    have htail := vortex_bernoulli_tail (M := (m_prev : ℝ)) hq0 hq1 S
      (by rw [hScard]; exact hTcard) hu_pos
    have heq : Finset.univ.filter (fun ω : Fin E → Bool ↦
        u ≤ |((Sraw ω ∩ T).card : ℝ) - q_s * (T.card : ℝ)|) =
        Finset.univ.filter (fun ω : Fin E → Bool ↦
        u ≤ |((S.filter fun i ↦ ω i = true).card : ℝ) - q_s * (S.card : ℝ)|) := by
      ext ω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hfilt_eq, hScard]
    rw [heq]
    exact htail.trans hexp_le
  let I : Finset (VortexStepEvent r n) :=
    (Finset.univ.image VortexStepEvent.part) ∪
    ((W_obs ×ˢ (Finset.univ : Finset (Fin r))).image fun p ↦ VortexStepEvent.deg p.1 p.2)
  let Bad : VortexStepEvent r n → (Fin E → Bool) → Prop
    | .part i, ω => u ≤ |((Sraw ω ∩ multipartitePart r n i).card : ℝ) - (m_next : ℝ)|
    | .deg x b, ω =>
        u ≤ |(G.crossDegree (Sraw ω ∩ multipartitePart r n b) x : ℝ) -
          q_s * (G.crossDegree (U_prev ∩ multipartitePart r n b) x : ℝ)|
  have hbad_le : ∀ ev ∈ I,
      ∑ ω ∈ Finset.univ.filter (Bad ev), prodDistWeight wDist ω ≤
        2 * Real.exp (-(δ ^ 2 / 96) * (m_next : ℝ)) := by
    intro ev hev
    simp only [I, Finset.mem_union, Finset.mem_image] at hev
    rcases hev with ⟨i, _, rfl⟩ | ⟨⟨x, b⟩, _, rfl⟩
    · let T := U_prev ∩ multipartitePart r n i
      have hqm : q_s * (T.card : ℝ) = (m_next : ℝ) := by
        rw [hU_card i]; exact div_mul_cancel₀ _ hm_p_pos.ne'
      have hEq : ∀ ω, Sraw ω ∩ T = Sraw ω ∩ multipartitePart r n i := fun ω ↦ by
        ext v; simp only [T, Finset.mem_inter]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hSraw_sub ω h1, h3⟩⟩
      have heq : Finset.univ.filter (Bad (VortexStepEvent.part i)) =
          Finset.univ.filter (fun ω : Fin E → Bool ↦
            u ≤ |((Sraw ω ∩ T).card : ℝ) - q_s * (T.card : ℝ)|) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad]
        rw [hEq, hqm]
      rw [heq]
      exact hsub_tail T Finset.inter_subset_left (by rw [hU_card i])
    · let T := G.crossNeighbors (U_prev ∩ multipartitePart r n b) x
      have hTU : T ⊆ U_prev := fun w hw ↦
        (Finset.mem_inter.mp ((mem_crossNeighbors_iff _ _ _ _).mp hw).1).1
      have hTcard : (T.card : ℝ) ≤ (m_prev : ℝ) := by
        rw [← hU_card b]
        exact_mod_cast Finset.card_le_card fun w hw ↦ ((mem_crossNeighbors_iff _ _ _ _).mp hw).1
      have hEq : ∀ ω, (Sraw ω ∩ T).card = G.crossDegree (Sraw ω ∩ multipartitePart r n b) x :=
        fun ω ↦ by
          rw [crossDegree_def]; congr 1; ext w
          simp only [T, Finset.mem_inter, mem_crossNeighbors_iff]
          exact ⟨fun ⟨hS, ⟨_, hwP⟩, hG⟩ ↦ ⟨⟨hS, hwP⟩, hG⟩,
            fun ⟨⟨hS, hwP⟩, hG⟩ ↦ ⟨hS, ⟨hSraw_sub ω hS, hwP⟩, hG⟩⟩
      have heq : Finset.univ.filter (Bad (VortexStepEvent.deg x b)) =
          Finset.univ.filter (fun ω : Fin E → Bool ↦
            u ≤ |((Sraw ω ∩ T).card : ℝ) - q_s * (T.card : ℝ)|) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bad]
        rw [hEq, crossDegree_def G (U_prev ∩ multipartitePart r n b) x]
      rw [heq]
      exact hsub_tail T hTU hTcard
  have hI_card : (I.card : ℝ) ≤ (r : ℝ) + (r : ℝ) * (W_obs.card : ℝ) := by
    have hnat : I.card ≤ r + r * W_obs.card := by
      calc I.card
          ≤ (Finset.univ.image VortexStepEvent.part).card +
              ((W_obs ×ˢ (Finset.univ : Finset (Fin r))).image
                fun p ↦ VortexStepEvent.deg p.1 p.2).card := Finset.card_union_le _ _
        _ ≤ (Finset.univ : Finset (Fin r)).card +
              (W_obs ×ˢ (Finset.univ : Finset (Fin r))).card :=
            Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = r + r * W_obs.card := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]; ring
    exact_mod_cast hnat
  have hsum_lt : ∑ ev ∈ I, ∑ ω ∈ Finset.univ.filter (Bad ev), prodDistWeight wDist ω < 1 := by
    calc ∑ ev ∈ I, ∑ ω ∈ Finset.univ.filter (Bad ev), prodDistWeight wDist ω
        ≤ ∑ _ev ∈ I, (2 * Real.exp (-(δ ^ 2 / 96) * (m_next : ℝ))) := Finset.sum_le_sum hbad_le
      _ = (I.card : ℝ) * (2 * Real.exp (-(δ ^ 2 / 96) * (m_next : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((r : ℝ) + (r : ℝ) * (W_obs.card : ℝ)) *
            (2 * Real.exp (-(δ ^ 2 / 96) * (m_next : ℝ))) :=
          mul_le_mul_of_nonneg_right hI_card (by positivity)
      _ = 2 * ((r : ℝ) + (r : ℝ) * (W_obs.card : ℝ)) *
            Real.exp (-(δ ^ 2 / 96) * (m_next : ℝ)) := by ring
      _ < 1 := hbound
  obtain ⟨ω, hω⟩ := exists_good_of_prodDist_sum_lt_one
    (fun _ ↦ bernoulliBoolWeight_nonneg hq0 hq1)
    (fun _ ↦ sum_bernoulliBoolWeight q_s) I Bad hsum_lt
  have hpart_good : ∀ i : Fin r,
      |((Sraw ω ∩ multipartitePart r n i).card : ℝ) - (m_next : ℝ)| < u := fun i ↦
    lt_of_not_ge (hω _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
  have hdeg_good : ∀ x ∈ W_obs, ∀ b : Fin r,
      |(G.crossDegree (Sraw ω ∩ multipartitePart r n b) x : ℝ) -
        q_s * (G.crossDegree (U_prev ∩ multipartitePart r n b) x : ℝ)| < u := fun x hx b ↦
    lt_of_not_ge (hω _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(x, b), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩)))
  have hex_adj : ∀ i : Fin r,
      ∃ A : Finset (Fin r × Fin n),
        A ⊆ U_prev ∩ multipartitePart r n i ∧ A.card = m_next ∧
        (((A \ (Sraw ω ∩ multipartitePart r n i)).card : ℝ) +
          (((Sraw ω ∩ multipartitePart r n i) \ A).card : ℝ) < u) := fun i ↦ by
    let P_i := U_prev ∩ multipartitePart r n i
    let R_i := Sraw ω ∩ multipartitePart r n i
    have hRP : R_i ⊆ P_i := Finset.inter_subset_inter_right (hSraw_sub ω)
    have hdiff := hpart_good i
    by_cases hle : m_next ≤ R_i.card
    · obtain ⟨A, hAR, hAcard⟩ := Finset.exists_subset_card_eq hle
      refine ⟨A, hAR.trans hRP, hAcard, ?_⟩
      have h1 : A \ R_i = ∅ := Finset.sdiff_eq_empty_iff_subset.mpr hAR
      have h2 : (R_i \ A).card = R_i.card - m_next := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hAR, hAcard]
      rw [h1, Finset.card_empty, Nat.cast_zero, zero_add, h2, Nat.cast_sub hle]
      exact (abs_lt.mp hdiff).2
    · have hlt : R_i.card < m_next := by omega
      have hrem : m_next - R_i.card ≤ (P_i \ R_i).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hRP, hU_card i]; omega
      obtain ⟨Add, hAdd_sub, hAdd_card⟩ := Finset.exists_subset_card_eq hrem
      have hdisj : Disjoint R_i Add :=
        Finset.disjoint_left.mpr fun v hvR hvA ↦ (Finset.mem_sdiff.mp (hAdd_sub hvA)).2 hvR
      refine ⟨R_i ∪ Add, Finset.union_subset hRP (hAdd_sub.trans Finset.sdiff_subset), ?_, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hAdd_card]; omega
      · have h1 : R_i \ (R_i ∪ Add) = ∅ :=
          Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_left
        have h2 : (R_i ∪ Add) \ R_i = Add := by
          ext v; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨h, hn⟩ ↦ h.elim (fun h' ↦ (hn h').elim) id,
            fun h ↦ ⟨Or.inr h, (Finset.mem_sdiff.mp (hAdd_sub h)).2⟩⟩
        rw [h1, Finset.card_empty, Nat.cast_zero, add_zero, h2, hAdd_card, Nat.cast_sub hlt.le]
        linarith [(abs_lt.mp hdiff).1]
  choose A hA_sub hA_card hA_diff using hex_adj
  let U_next : Finset (Fin r × Fin n) := Finset.univ.biUnion A
  have hUnext_part : ∀ i : Fin r, U_next ∩ multipartitePart r n i = A i := fun i ↦ by
    ext v
    simp only [U_next, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, hvA⟩, hvi⟩
      have hvj : v ∈ multipartitePart r n j := (Finset.mem_inter.mp (hA_sub j hvA)).2
      have hij : j = i :=
        (mem_multipartitePart_iff.mp hvj).symm.trans (mem_multipartitePart_iff.mp hvi)
      exact hij ▸ hvA
    · intro hvA
      exact ⟨⟨i, hvA⟩, (Finset.mem_inter.mp (hA_sub i hvA)).2⟩
  refine ⟨U_next, ?_, fun i ↦ by rw [hUnext_part i, hA_card i], ?_⟩
  · intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨i, _, hvA⟩
    exact (Finset.mem_inter.mp (hA_sub i hvA)).1
  · intro x hxW b
    rw [hUnext_part b]
    let R_b := Sraw ω ∩ multipartitePart r n b
    have hcd_diff : |(G.crossDegree (A b) x : ℝ) - (G.crossDegree R_b x : ℝ)| < u := by
      have h1 : G.crossDegree (A b) x ≤ G.crossDegree R_b x + (A b \ R_b).card := by
        rw [crossDegree_def, crossDegree_def]
        refine (Finset.card_le_card (?_ : G.crossNeighbors (A b) x ⊆
            G.crossNeighbors R_b x ∪ (A b \ R_b))).trans (Finset.card_union_le _ _)
        intro w hw
        rcases (mem_crossNeighbors_iff _ _ _ _).mp hw with ⟨hwA, hG⟩
        by_cases hwR : w ∈ R_b
        · exact Finset.mem_union_left _ ((mem_crossNeighbors_iff _ _ _ _).mpr ⟨hwR, hG⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwA, hwR⟩)
      have h2 : G.crossDegree R_b x ≤ G.crossDegree (A b) x + (R_b \ A b).card := by
        rw [crossDegree_def, crossDegree_def]
        refine (Finset.card_le_card (?_ : G.crossNeighbors R_b x ⊆
            G.crossNeighbors (A b) x ∪ (R_b \ A b))).trans (Finset.card_union_le _ _)
        intro w hw
        rcases (mem_crossNeighbors_iff _ _ _ _).mp hw with ⟨hwR, hG⟩
        by_cases hwA : w ∈ A b
        · exact Finset.mem_union_left _ ((mem_crossNeighbors_iff _ _ _ _).mpr ⟨hwA, hG⟩)
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwR, hwA⟩)
      have h1R : (G.crossDegree (A b) x : ℝ) ≤ (G.crossDegree R_b x : ℝ) + ((A b \ R_b).card : ℝ) :=
        by exact_mod_cast h1
      have h2R : (G.crossDegree R_b x : ℝ) ≤ (G.crossDegree (A b) x : ℝ) + ((R_b \ A b).card : ℝ) :=
        by exact_mod_cast h2
      have hd := hA_diff b
      rw [abs_lt]; constructor <;> linarith
    have htri : |(G.crossDegree (A b) x : ℝ) -
        q_s * (G.crossDegree (U_prev ∩ multipartitePart r n b) x : ℝ)| ≤ δ * (m_next : ℝ) := by
      have hdg := hdeg_good x hxW b
      have hsum := (abs_sub_le (G.crossDegree (A b) x : ℝ) (G.crossDegree R_b x : ℝ)
        (q_s * (G.crossDegree (U_prev ∩ multipartitePart r n b) x : ℝ)))
      dsimp only [R_b, u] at hcd_diff hdg hsum ⊢
      nlinarith
    have hdiv_eq : (G.crossDegree (A b) x : ℝ) / (m_next : ℝ) -
        (G.crossDegree (U_prev ∩ multipartitePart r n b) x : ℝ) / (m_prev : ℝ) =
        ((G.crossDegree (A b) x : ℝ) -
          q_s * (G.crossDegree (U_prev ∩ multipartitePart r n b) x : ℝ)) / (m_next : ℝ) := by
      dsimp only [q_s]; field_simp [hm_n_pos.ne', hm_p_pos.ne']
    rw [hdiv_eq, abs_div, abs_of_pos hm_n_pos, div_le_iff₀ hm_n_pos]
    exact htri

/-- Deterministic decreasing vortex part sizes `m_{k+1} = ⌊p * m_k⌋`. -/
private noncomputable def vortexSizes (p : ℝ) : ℕ → ℕ → ℕ
  | n, 0 => n
  | n, k + 1 => Nat.floor (p * (vortexSizes p n k : ℝ))

private lemma vortexSizes_shift (p : ℝ) (n k : ℕ) :
    vortexSizes p n (k + 1) = vortexSizes p (Nat.floor (p * (n : ℝ))) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change Nat.floor (p * (vortexSizes p n (k + 1) : ℝ)) =
      Nat.floor (p * (vortexSizes p (Nat.floor (p * (n : ℝ))) k : ℝ))
    rw [ih]

private lemma exists_vortex_length {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1 / 2) (M_min : ℕ) :
    let M_max := Nat.ceil (((M_min : ℝ) + 2) / p)
    ∀ n : ℕ, M_max < n →
      ∃ ℓ : ℕ, 1 ≤ ℓ ∧
        M_min ≤ vortexSizes p n ℓ ∧ vortexSizes p n ℓ ≤ M_max ∧
        ∀ k < ℓ, M_max < vortexSizes p n k := by
  intro M_max n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hMn
    let n₁ := Nat.floor (p * (n : ℝ))
    have hM_pos : 1 ≤ M_max := by
      have hgt : (0 : ℝ) < ((M_min : ℝ) + 2) / p := by positivity
      exact Nat.ceil_pos.mpr hgt
    have hn_lt : n₁ < n := by
      have h1 : (n₁ : ℝ) ≤ p * (n : ℝ) := Nat.floor_le (by positivity)
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      exact_mod_cast (show (n₁ : ℝ) < (n : ℝ) by nlinarith)
    have hn₁_ge : M_min ≤ n₁ := by
      have hceil : ((M_min : ℝ) + 2) / p ≤ (M_max : ℝ) := Nat.le_ceil _
      have hMnR : (M_max : ℝ) < (n : ℝ) := by exact_mod_cast hMn
      have hpn : (M_min : ℝ) + 2 < p * (n : ℝ) := by
        have := lt_of_le_of_lt hceil hMnR
        rwa [div_lt_iff₀ hp0, mul_comm] at this
      exact Nat.le_floor (by linarith)
    by_cases hle : n₁ ≤ M_max
    · refine ⟨1, le_refl 1, hn₁_ge, hle, fun k hk ↦ ?_⟩
      obtain rfl : k = 0 := by omega
      exact hMn
    · obtain ⟨ℓ', hℓ'1, hlo, hhi, hgt⟩ := ih n₁ hn_lt (by omega)
      refine ⟨ℓ' + 1, by omega, ?_, ?_, ?_⟩
      · rwa [vortexSizes_shift]
      · rwa [vortexSizes_shift]
      · intro k hk
        cases k with
        | zero => exact hMn
        | succ k' => rw [vortexSizes_shift]; exact hgt k' (by omega)

private lemma sum_half_pow_le_two (N : ℕ) :
    ∑ i ∈ Finset.range N, ((1 / 2 : ℝ) ^ i) ≤ 2 := by
  have h : ∀ m : ℕ, ∑ i ∈ Finset.range m, ((1 / 2 : ℝ) ^ i) = 2 - 2 * ((1 / 2 : ℝ) ^ m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  rw [h N]
  linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) N]

private lemma vortex_step_prob_bound {r M_min m_next : ℕ} {p ε_v : ℝ}
    (hr : 3 ≤ r) (hp0 : 0 < p) (hp_le : p ≤ 1 / 128) (hε0 : 0 < ε_v)
    (hM_4 : 4 ≤ M_min)
    (hM₁ : (M_min : ℝ) ^ 1 * Real.exp (-((ε_v ^ 2 / 1536) / 2) * (M_min : ℝ)) <
      p ^ 2 / (20 * (r : ℝ) ^ 2))
    (hM₂ : (M_min : ℝ) ^ 0 * Real.exp (-((ε_v ^ 2 / 1536) / 2) * (M_min : ℝ)) < p / 2)
    (t : ℕ) (hm_lo : ((1 / p) ^ t) * (M_min : ℝ) ≤ (m_next : ℝ))
    (hm_ub : (m_next : ℝ) ≤ (2 / p) ^ (t + 1) * (M_min : ℝ))
    {W_card : ℕ} (hW : (W_card : ℝ) ≤ (4 * (r : ℝ) / p ^ 2) * (m_next : ℝ)) :
    2 * ((r : ℝ) + (r : ℝ) * (W_card : ℝ)) *
      Real.exp (-(((ε_v / 4) * ((1 / 2 : ℝ) ^ t)) ^ 2 / 96) * (m_next : ℝ)) < 1 := by
  have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  let c_v : ℝ := ε_v ^ 2 / 1536
  have hcv_pos : 0 < c_v := by positivity
  have h32_ge : ((t : ℝ) + 1) ≤ (32 : ℝ) ^ t := by
    clear hm_lo hm_ub
    induction t with
    | zero => norm_num
    | succ s ih => push_cast; rw [pow_succ]; linarith [Nat.cast_nonneg (α := ℝ) s]
  have hmk1_pos : (1 : ℝ) ≤ (m_next : ℝ) := by
    have h2 : (1 : ℝ) ≤ (1 / p) ^ t :=
      one_le_pow₀ (by rw [one_div]; exact (one_le_inv₀ hp0).mpr (by linarith))
    have hM4R : (4 : ℝ) ≤ (M_min : ℝ) := by exact_mod_cast hM_4
    nlinarith
  have hexp_arg : c_v * ((t : ℝ) + 1) * (M_min : ℝ) ≤
      (((ε_v / 4) * ((1 / 2 : ℝ) ^ t)) ^ 2 / 96) * (m_next : ℝ) := by
    have hsimp : (((ε_v / 4) * ((1 / 2 : ℝ) ^ t)) ^ 2 / 96) * (m_next : ℝ) =
        c_v * (((1 / 4 : ℝ) ^ t) * (m_next : ℝ)) := by
      dsimp only [c_v]
      have h14 : ((1 / 2 : ℝ) ^ t) ^ 2 = (1 / 4 : ℝ) ^ t := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [mul_pow, h14]; ring
    rw [hsimp]
    have h32 : (32 : ℝ) ^ t * (M_min : ℝ) ≤ (1 / 4 : ℝ) ^ t * (m_next : ℝ) := by
      have hbase : (32 : ℝ) ≤ (1 / 4 : ℝ) * (1 / p) := by
        rw [one_div_mul_one_div, le_div_iff₀ (by positivity)]; linarith
      have hpow : (32 : ℝ) ^ t ≤ ((1 / 4 : ℝ) * (1 / p)) ^ t :=
        pow_le_pow_left₀ (by positivity) hbase t
      rw [mul_pow] at hpow
      calc (32 : ℝ) ^ t * (M_min : ℝ)
          ≤ (1 / 4 : ℝ) ^ t * (1 / p) ^ t * (M_min : ℝ) :=
            mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
        _ = (1 / 4 : ℝ) ^ t * ((1 / p) ^ t * (M_min : ℝ)) := by ring
        _ ≤ (1 / 4 : ℝ) ^ t * (m_next : ℝ) :=
            mul_le_mul_of_nonneg_left hm_lo (by positivity)
    have ht_le : ((t : ℝ) + 1) * (M_min : ℝ) ≤ (1 / 4 : ℝ) ^ t * (m_next : ℝ) :=
      (mul_le_mul_of_nonneg_right h32_ge (Nat.cast_nonneg _)).trans h32
    nlinarith
  have hcoeff : 2 * ((r : ℝ) + (r : ℝ) * (W_card : ℝ)) ≤
      (10 * (r : ℝ) ^ 2 / p ^ 2) * (m_next : ℝ) := by
    have hr1 : (r : ℝ) ≤ ((r : ℝ) ^ 2 / p ^ 2) * (m_next : ℝ) := by
      have h1 : (1 : ℝ) ≤ (r : ℝ) / p ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg p]
      have hprod : (1 : ℝ) ≤ ((r : ℝ) / p ^ 2) * (m_next : ℝ) :=
        one_le_mul_of_one_le_of_one_le h1 hmk1_pos
      have h2 : (r : ℝ) ≤ (r : ℝ) * (((r : ℝ) / p ^ 2) * (m_next : ℝ)) := by nlinarith
      linarith [show (r : ℝ) * (((r : ℝ) / p ^ 2) * (m_next : ℝ)) =
        ((r : ℝ) ^ 2 / p ^ 2) * (m_next : ℝ) by ring]
    have hW2 : (r : ℝ) * (W_card : ℝ) ≤ (4 * (r : ℝ) ^ 2 / p ^ 2) * (m_next : ℝ) := by
      have := mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ (r : ℝ))
      linarith [show (r : ℝ) * (4 * (r : ℝ) / p ^ 2 * (m_next : ℝ)) =
        (4 * (r : ℝ) ^ 2 / p ^ 2) * (m_next : ℝ) by ring]
    have hring : 2 * (((r : ℝ) ^ 2 / p ^ 2) * (m_next : ℝ) +
        (4 * (r : ℝ) ^ 2 / p ^ 2) * (m_next : ℝ)) =
        (10 * (r : ℝ) ^ 2 / p ^ 2) * (m_next : ℝ) := by ring
    linarith
  have hfac1 : (10 * (r : ℝ) ^ 2 / p ^ 2) * ((M_min : ℝ) * Real.exp (-(c_v / 2) * (M_min : ℝ))) <
      1 / 2 := by
    simp only [pow_one] at hM₁
    calc (10 * (r : ℝ) ^ 2 / p ^ 2) * ((M_min : ℝ) * Real.exp (-(c_v / 2) * (M_min : ℝ)))
        < (10 * (r : ℝ) ^ 2 / p ^ 2) * (p ^ 2 / (20 * (r : ℝ) ^ 2)) :=
          mul_lt_mul_of_pos_left hM₁ (by positivity)
      _ = 1 / 2 := by field_simp [hp0.ne', (show (r : ℝ) ≠ 0 by linarith)]; ring
  have hfac2 : ((2 / p) * Real.exp (-(c_v / 2) * (M_min : ℝ))) ^ (t + 1) ≤ 1 := by
    simp only [pow_zero, one_mul] at hM₂
    have hbase : (2 / p) * Real.exp (-(c_v / 2) * (M_min : ℝ)) ≤ 1 := by
      have h1 : (2 / p) * Real.exp (-(c_v / 2) * (M_min : ℝ)) < (2 / p) * (p / 2) :=
        mul_lt_mul_of_pos_left hM₂ (by positivity)
      have h2 : (2 / p) * (p / 2) = 1 := by field_simp [hp0.ne']
      linarith
    exact pow_le_one₀ (by positivity) hbase
  have hexp_split : Real.exp (-c_v * ((t : ℝ) + 1) * (M_min : ℝ)) ≤
      Real.exp (-(c_v / 2) * (M_min : ℝ)) *
        (Real.exp (-(c_v / 2) * (M_min : ℝ))) ^ (t + 1) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have ht_ge0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    nlinarith [show 0 ≤ c_v * (M_min : ℝ) by positivity]
  calc 2 * ((r : ℝ) + (r : ℝ) * (W_card : ℝ)) *
        Real.exp (-(((ε_v / 4) * ((1 / 2 : ℝ) ^ t)) ^ 2 / 96) * (m_next : ℝ))
      ≤ ((10 * (r : ℝ) ^ 2 / p ^ 2) * (m_next : ℝ)) *
          Real.exp (-c_v * ((t : ℝ) + 1) * (M_min : ℝ)) :=
        mul_le_mul hcoeff (Real.exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)
    _ ≤ ((10 * (r : ℝ) ^ 2 / p ^ 2) * ((2 / p) ^ (t + 1) * (M_min : ℝ))) *
          (Real.exp (-(c_v / 2) * (M_min : ℝ)) *
            (Real.exp (-(c_v / 2) * (M_min : ℝ))) ^ (t + 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hm_ub (by positivity))
          hexp_split (by positivity) (by positivity)
    _ = ((10 * (r : ℝ) ^ 2 / p ^ 2) * ((M_min : ℝ) * Real.exp (-(c_v / 2) * (M_min : ℝ)))) *
          ((2 / p) * Real.exp (-(c_v / 2) * (M_min : ℝ))) ^ (t + 1) := by
        rw [mul_pow]; ring
    _ ≤ ((10 * (r : ℝ) ^ 2 / p ^ 2) * ((M_min : ℝ) * Real.exp (-(c_v / 2) * (M_min : ℝ)))) * 1 :=
        mul_le_mul_of_nonneg_left hfac2 (by positivity)
    _ < 1 := by linarith

end VortexSampling

public section

/-- **Inductive multipartite vortex**: builds a nested chain `U 0 ⊇ U 1 ⊇ ... ⊇ U ℓ` with exact
balanced part sizes `m k` satisfying `(p/2) m_k ≤ m_{k+1} ≤ p m_k`, terminal size
`M_min ≤ m ℓ ≤ M_max`, and uniform relative-degree concentration for all `x ∈ U (k - 2)`. -/
theorem exists_vortex_chain {r : ℕ} (hr : 3 ≤ r) {p ε_v : ℝ}
    (hp0 : 0 < p) (hp_le : p ≤ 1 / 128) (hε0 : 0 < ε_v) (hε1 : ε_v ≤ 1) (M_base : ℕ) :
    ∃ M_min M_max N_v : ℕ,
      M_base ≤ M_min ∧ 4 ≤ M_min ∧ M_min ≤ M_max ∧ M_max < N_v ∧
      ∀ {n : ℕ}, N_v ≤ n →
        ∀ (G : SimpleGraph (Fin r × Fin n)) [DecidableRel G.Adj],
          ∃ (ℓ : ℕ) (m : ℕ → ℕ) (U : ℕ → Finset (Fin r × Fin n)),
            1 ≤ ℓ ∧ m 0 = n ∧ M_min ≤ m ℓ ∧ m ℓ ≤ M_max ∧
            U 0 = Finset.univ ∧
            (∀ k < ℓ, (p / 2) * (m k : ℝ) ≤ (m (k + 1) : ℝ) ∧
              (m (k + 1) : ℝ) ≤ p * (m k : ℝ)) ∧
            (∀ k < ℓ, U (k + 1) ⊆ U k) ∧
            (∀ k ≤ ℓ, ∀ i : Fin r, (U k ∩ multipartitePart r n i).card = m k) ∧
            (∀ k ≤ ℓ, ∀ x ∈ U (k - 2), ∀ b : Fin r,
              |(G.crossDegree (U k ∩ multipartitePart r n b) x : ℝ) / (m k : ℝ) -
                (G.crossDegree (multipartitePart r n b) x : ℝ) / (n : ℝ)| ≤ ε_v / 2) := by
  classical
  have hrR : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  let c_v : ℝ := ε_v ^ 2 / 1536
  have hcv_pos : 0 < c_v := by positivity
  obtain ⟨M₁, hM₁⟩ := exists_poly_exp_lt 1 (show 0 < c_v / 2 by positivity)
    (show 0 < p ^ 2 / (20 * (r : ℝ) ^ 2) by positivity)
  obtain ⟨M₂, hM₂⟩ := exists_poly_exp_lt 0 (show 0 < c_v / 2 by positivity)
    (show 0 < p / 2 by positivity)
  let M_min : ℕ := max (max M₁ M₂) (max M_base 4)
  let M_max : ℕ := Nat.ceil (((M_min : ℝ) + 2) / p)
  have hM_base : M_base ≤ M_min := (le_max_left _ _).trans (le_max_right _ _)
  have hM_4 : 4 ≤ M_min := (le_max_right _ _).trans (le_max_right _ _)
  have hM_1 : M₁ ≤ M_min := (le_max_left _ _).trans (le_max_left _ _)
  have hM_2 : M₂ ≤ M_min := (le_max_right _ _).trans (le_max_left _ _)
  have hMmin_le_max : M_min ≤ M_max := by
    have h1 : (M_min : ℝ) ≤ ((M_min : ℝ) + 2) / p := by
      rw [le_div_iff₀ hp0]; nlinarith
    exact Nat.cast_le (α := ℝ).mp (h1.trans (Nat.le_ceil _))
  have hMmax_ub : (M_max : ℝ) ≤ (2 / p) * (M_min : ℝ) := by
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ ((M_min : ℝ) + 2) / p by positivity)
    have hM4R : (4 : ℝ) ≤ (M_min : ℝ) := by exact_mod_cast hM_4
    have h2 : ((M_min : ℝ) + 2) / p + 1 ≤ (2 / p) * (M_min : ℝ) := by
      rw [div_add_one hp0.ne', div_mul_eq_mul_div, div_le_div_iff₀ hp0 hp0]; nlinarith
    linarith
  refine ⟨M_min, M_max, M_max + 1, hM_base, hM_4, hMmin_le_max, Nat.lt_succ_self _, ?_⟩
  intro n hn G _
  obtain ⟨ℓ, hℓ1, hmℓ_lo, hmℓ_hi, hm_gt⟩ :=
    exists_vortex_length hp0 (by linarith) M_min n (by omega)
  let m : ℕ → ℕ := vortexSizes p n
  have hm_step : ∀ k < ℓ, (p / 2) * (m k : ℝ) ≤ (m (k + 1) : ℝ) ∧
      (m (k + 1) : ℝ) ≤ p * (m k : ℝ) := fun k hk ↦ by
    have hhi : (m (k + 1) : ℝ) ≤ p * (m k : ℝ) := Nat.floor_le (by positivity)
    have hgt : M_max < m k := hm_gt k hk
    have hceil : ((M_min : ℝ) + 2) / p ≤ (M_max : ℝ) := Nat.le_ceil _
    have hpmk : 2 ≤ p * (m k : ℝ) := by
      have hmkR : (M_max : ℝ) < (m k : ℝ) := by exact_mod_cast hgt
      have h1 : (M_min : ℝ) + 2 < p * (m k : ℝ) := by
        have := lt_of_le_of_lt hceil hmkR; rwa [div_lt_iff₀ hp0, mul_comm] at this
      linarith [Nat.cast_nonneg (α := ℝ) M_min]
    have hlo : (p / 2) * (m k : ℝ) ≤ (m (k + 1) : ℝ) := by
      have hfl : p * (m k : ℝ) < (m (k + 1) : ℝ) + 1 := Nat.lt_floor_add_one (p * (m k : ℝ))
      linarith
    exact ⟨hlo, hhi⟩
  have hm_ge_inv : ∀ k ≤ ℓ, ((1 / p) ^ (ℓ - k)) * (M_min : ℝ) ≤ (m k : ℝ) := by
    intro k hk
    obtain ⟨t, ht⟩ : ∃ t, k + t = ℓ := ⟨ℓ - k, by omega⟩
    have heq : ℓ - k = t := by omega
    rw [heq]; clear heq
    induction t generalizing k with
    | zero =>
      rw [show k = ℓ by omega]
      simpa using (Nat.cast_le (α := ℝ).mpr hmℓ_lo)
    | succ t ih =>
      have hk_lt : k < ℓ := by omega
      have hprev := ih (k + 1) (by omega) (by omega)
      have hstep := (hm_step k hk_lt).2
      have h1 : (1 / p) * (m (k + 1) : ℝ) ≤ (m k : ℝ) := by
        rw [one_div, inv_mul_le_iff₀ hp0]; linarith
      calc (1 / p) ^ (t + 1) * (M_min : ℝ)
          = (1 / p) * ((1 / p) ^ t * (M_min : ℝ)) := by ring
        _ ≤ (1 / p) * (m (k + 1) : ℝ) := mul_le_mul_of_nonneg_left hprev (by positivity)
        _ ≤ (m k : ℝ) := h1
  have hm_le_pow : ∀ k ≤ ℓ, (m k : ℝ) ≤ ((2 / p) ^ (ℓ - k)) * (M_max : ℝ) := by
    intro k hk
    obtain ⟨t, ht⟩ : ∃ t, k + t = ℓ := ⟨ℓ - k, by omega⟩
    have heq : ℓ - k = t := by omega
    rw [heq]; clear heq
    induction t generalizing k with
    | zero =>
      rw [show k = ℓ by omega]
      simpa using (Nat.cast_le (α := ℝ).mpr hmℓ_hi)
    | succ t ih =>
      have hk_lt : k < ℓ := by omega
      have hprev := ih (k + 1) (by omega) (by omega)
      have hstep := (hm_step k hk_lt).1
      have h1 : (m k : ℝ) ≤ (2 / p) * (m (k + 1) : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hp0]; linarith
      calc (m k : ℝ) ≤ (2 / p) * (m (k + 1) : ℝ) := h1
        _ ≤ (2 / p) * ((2 / p) ^ t * (M_max : ℝ)) := mul_le_mul_of_nonneg_left hprev (by positivity)
        _ = (2 / p) ^ (t + 1) * (M_max : ℝ) := by ring
  have hstep_bound : ∀ k < ℓ, ∀ W_obs : Finset (Fin r × Fin n),
      (W_obs.card : ℝ) ≤ (4 * (r : ℝ) / p ^ 2) * (m (k + 1) : ℝ) →
      2 * ((r : ℝ) + (r : ℝ) * (W_obs.card : ℝ)) *
        Real.exp (-(((ε_v / 4) * ((1 / 2 : ℝ) ^ (ℓ - (k + 1)))) ^ 2 / 96) *
          (m (k + 1) : ℝ)) < 1 := by
    intro k hk W_obs hW
    have hmk1_ub : (m (k + 1) : ℝ) ≤ (2 / p) ^ (ℓ - (k + 1) + 1) * (M_min : ℝ) := by
      calc (m (k + 1) : ℝ) ≤ (2 / p) ^ (ℓ - (k + 1)) * (M_max : ℝ) :=
            hm_le_pow (k + 1) (by omega)
        _ ≤ (2 / p) ^ (ℓ - (k + 1)) * ((2 / p) * (M_min : ℝ)) :=
            mul_le_mul_of_nonneg_left hMmax_ub (by positivity)
        _ = (2 / p) ^ (ℓ - (k + 1) + 1) * (M_min : ℝ) := by ring
    exact vortex_step_prob_bound hr hp0 hp_le hε0 hM_4 (hM₁ M_min hM_1) (hM₂ M_min hM_2)
      (ℓ - (k + 1)) (hm_ge_inv (k + 1) (by omega)) hmk1_ub hW
  have hbuild : ∀ k ≤ ℓ,
      ∃ U : ℕ → Finset (Fin r × Fin n),
        U 0 = Finset.univ ∧
        (∀ j < k, U (j + 1) ⊆ U j) ∧
        (∀ j ≤ k, ∀ i : Fin r, (U j ∩ multipartitePart r n i).card = m j) ∧
        (∀ j < k, ∀ x ∈ U (j - 1), ∀ b : Fin r,
          |(G.crossDegree (U (j + 1) ∩ multipartitePart r n b) x : ℝ) / (m (j + 1) : ℝ) -
            (G.crossDegree (U j ∩ multipartitePart r n b) x : ℝ) / (m j : ℝ)| ≤
            (ε_v / 4) * ((1 / 2 : ℝ) ^ (ℓ - (j + 1)))) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ ↦ Finset.univ, rfl, fun _ h ↦ (Nat.not_lt_zero _ h).elim,
        fun j hj i ↦ ?_, fun _ h ↦ (Nat.not_lt_zero _ h).elim⟩
      obtain rfl : j = 0 := by omega
      simp [m, vortexSizes, card_multipartitePart]
    | succ k ih =>
      obtain ⟨U, hU0, hUsub, hUcard, hUdeg⟩ := ih (by omega)
      have hk_lt : k < ℓ := by omega
      let δ_k : ℝ := (ε_v / 4) * ((1 / 2 : ℝ) ^ (ℓ - (k + 1)))
      have hδ0 : 0 < δ_k := by positivity
      have hδ1 : δ_k ≤ 1 := by
        have hpow : (1 / 2 : ℝ) ^ (ℓ - (k + 1)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        dsimp only [δ_k]; nlinarith
      have hm_pos : 1 ≤ m (k + 1) := by
        have h1 := hm_ge_inv (k + 1) (by omega)
        have h2 : (1 : ℝ) ≤ (1 / p) ^ (ℓ - (k + 1)) :=
          one_le_pow₀ (by rw [one_div]; exact (one_le_inv₀ hp0).mpr (by linarith))
        have hM4R : (4 : ℝ) ≤ (M_min : ℝ) := by exact_mod_cast hM_4
        exact_mod_cast (show (1 : ℝ) ≤ (m (k + 1) : ℝ) by nlinarith)
      have hm_le : m (k + 1) ≤ m k := by
        have hhi := (hm_step k hk_lt).2
        exact_mod_cast (show (m (k + 1) : ℝ) ≤ (m k : ℝ) by nlinarith)
      have hW_card : ((U (k - 1)).card : ℝ) ≤ (4 * (r : ℝ) / p ^ 2) * (m (k + 1) : ℝ) := by
        have hcov : (U (k - 1)).card = r * m (k - 1) := by
          have heq : U (k - 1) =
              Finset.univ.biUnion fun i : Fin r ↦ U (k - 1) ∩ multipartitePart r n i := by
            ext v
            simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter,
              mem_multipartitePart_iff, true_and]
            exact ⟨fun hv ↦ ⟨v.1, hv, rfl⟩, fun ⟨_, hv, _⟩ ↦ hv⟩
          rw [heq, Finset.card_biUnion (fun i _ j _ hij ↦
            Finset.disjoint_left.mpr fun v h1 h2 ↦
              hij ((mem_multipartitePart_iff.mp (Finset.mem_inter.mp h1).2).symm.trans
                (mem_multipartitePart_iff.mp (Finset.mem_inter.mp h2).2)))]
          simp [hUcard (k - 1) (by omega)]
        rw [hcov, Nat.cast_mul]
        have hm_obs : (m (k - 1) : ℝ) ≤ (4 / p ^ 2) * (m (k + 1) : ℝ) := by
          by_cases hk0 : k = 0
          · subst hk0
            have h1 := (hm_step 0 hk_lt).1
            have h2 : (m 0 : ℝ) ≤ (2 / p) * (m 1 : ℝ) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hp0]; linarith
            have h3 : (2 / p) ≤ 4 / p ^ 2 := by
              rw [div_le_div_iff₀ hp0 (by positivity)]; nlinarith
            exact h2.trans (mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg _))
          · have h1 := (hm_step (k - 1) (by omega)).1
            have h2 := (hm_step k hk_lt).1
            have hsub : k - 1 + 1 = k := by omega
            rw [hsub] at h1
            have h3 : (m (k - 1) : ℝ) ≤ (2 / p) * (m k : ℝ) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hp0]; linarith
            have h4 : (m k : ℝ) ≤ (2 / p) * (m (k + 1) : ℝ) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hp0]; linarith
            calc (m (k - 1) : ℝ) ≤ (2 / p) * (m k : ℝ) := h3
              _ ≤ (2 / p) * ((2 / p) * (m (k + 1) : ℝ)) :=
                  mul_le_mul_of_nonneg_left h4 (by positivity)
              _ = (4 / p ^ 2) * (m (k + 1) : ℝ) := by ring
        calc (r : ℝ) * (m (k - 1) : ℝ)
            ≤ (r : ℝ) * ((4 / p ^ 2) * (m (k + 1) : ℝ)) :=
              mul_le_mul_of_nonneg_left hm_obs (by positivity)
          _ = (4 * (r : ℝ) / p ^ 2) * (m (k + 1) : ℝ) := by ring
      obtain ⟨U_next, hUn_sub, hUn_card, hUn_deg⟩ :=
        exists_vortex_step hδ0 hδ1 hm_pos hm_le G (U (k - 1)) (U k)
          (hUcard k (le_refl k)) (hstep_bound k hk_lt (U (k - 1)) hW_card)
      let U' : ℕ → Finset (Fin r × Fin n) := fun j ↦ if j = k + 1 then U_next else U j
      refine ⟨U', by simp [U', hU0], ?_, ?_, ?_⟩
      · intro j hj
        by_cases hjk : j = k
        · subst hjk; simpa [U'] using hUn_sub
        · have hj0 : j ≠ k + 1 := by omega
          simpa [U', hjk, hj0] using hUsub j (by omega)
      · intro j hj i
        by_cases hjk : j = k + 1
        · subst hjk; simpa [U'] using hUn_card i
        · simpa [U', hjk] using hUcard j (by omega) i
      · intro j hj x hx b
        have hj_prev : j - 1 ≠ k + 1 := by omega
        simp only [U', hj_prev, ↓reduceIte] at hx
        by_cases hjk : j = k
        · subst hjk
          simpa [U', δ_k] using hUn_deg x hx b
        · have hj0 : j ≠ k + 1 := by omega
          simpa [U', hjk, hj0] using hUdeg j (by omega) x hx b
  obtain ⟨U, hU0, hUsub, hUcard, hUdeg⟩ := hbuild ℓ (le_refl ℓ)
  have hU_anti : ∀ {a b : ℕ}, a ≤ b → b ≤ ℓ → U b ⊆ U a := by
    intro a b hab hb
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact Finset.Subset.rfl
    | succ b ih =>
      by_cases ha : a = b + 1
      · subst ha; exact Finset.Subset.rfl
      · exact (hUsub b (by omega)).trans (ih (by omega) (by omega))
  refine ⟨ℓ, m, U, hℓ1, rfl, hmℓ_lo, hmℓ_hi, hU0, hm_step, hUsub, hUcard, ?_⟩
  intro k hk x hx b
  let g : ℕ → ℝ := fun j ↦ (G.crossDegree (U j ∩ multipartitePart r n b) x : ℝ) / (m j : ℝ)
  have hg0 : g 0 = (G.crossDegree (multipartitePart r n b) x : ℝ) / (n : ℝ) := by
    simp [g, hU0, m, vortexSizes]
  rw [← hg0]
  have htele : g k - g 0 = ∑ j ∈ Finset.range k, (g (j + 1) - g j) :=
    (Finset.sum_range_sub g k).symm
  rw [htele]
  have hsum_le : |∑ j ∈ Finset.range k, (g (j + 1) - g j)| ≤
      ∑ j ∈ Finset.range k, (ε_v / 4) * ((1 / 2 : ℝ) ^ (ℓ - (j + 1))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hjk : j < k := Finset.mem_range.mp hj
    have hx_j : x ∈ U (j - 1) := hU_anti (by omega) (by omega) hx
    exact hUdeg j (by omega) x hx_j b
  have hgeom : ∑ j ∈ Finset.range k, ((1 / 2 : ℝ) ^ (ℓ - (j + 1))) ≤ 2 := by
    have hinj : Set.InjOn (fun j ↦ ℓ - (j + 1)) (Finset.range k : Set ℕ) := by
      intro a ha b' hb' heq
      dsimp only at heq
      have ha' : a < k := Finset.mem_range.mp (Finset.mem_coe.mp ha)
      have hb'' : b' < k := Finset.mem_range.mp (Finset.mem_coe.mp hb')
      omega
    have himg : (Finset.range k).image (fun j ↦ ℓ - (j + 1)) ⊆ Finset.range ℓ := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      have hjk : j < k := Finset.mem_range.mp hj
      exact Finset.mem_range.mpr (by omega)
    calc ∑ j ∈ Finset.range k, ((1 / 2 : ℝ) ^ (ℓ - (j + 1)))
        = ∑ i ∈ (Finset.range k).image (fun j ↦ ℓ - (j + 1)), ((1 / 2 : ℝ) ^ i) :=
          (Finset.sum_image (fun a ha b' hb' h ↦ hinj ha hb' h)).symm
      _ ≤ ∑ i ∈ Finset.range ℓ, ((1 / 2 : ℝ) ^ i) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ ↦ by positivity)
      _ ≤ 2 := sum_half_pow_le_two ℓ
  rw [← Finset.mul_sum] at hsum_le
  nlinarith

end

end SimpleGraph

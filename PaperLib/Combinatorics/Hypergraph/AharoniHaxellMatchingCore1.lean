module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

namespace PaperLib.Combinatorics.Hypergraph.AharoniHaxellMatching

/-!
# Hypergraph Matching Criteria

This module develops finite hypergraph matchings, vertex covers (pinning sets),
and rainbow matchings (systems of pairwise disjoint representatives) for a finite
family of bounded-rank hypergraphs, and proves Haxell's alternating-tree
vertex-cover criterion.

## Main definitions

* `IsBounded`, `IsMatching`, `matchingNum`: bounded-rank hypergraphs and matching
  number `ν(H)`.
* `IsVertexCover`, `HasPinningSetLe`, `pinningNum`: vertex covers (pinning sets)
  and pinning number `τ(H)`.
* `IsRainbowMatching`, `IsPartialRainbowMatching`: rainbow matchings and partial
  rainbow matchings.
* `HaxellWitness`: alternating-tree witness for augmenting a partial rainbow
  matching.

## Main results

* `haxell_vertexCover_criterion`: alternating-tree vertex-cover criterion — if
  every nonempty subfamily `J` has no pinning set of cardinality at most
  `(2r - 1)(|J| - 1)`, then a rainbow matching exists.
* `haxell_pinningNum_criterion`: pinning-number (`τ`) formulation of the
  criterion.
* `haxell_matchingNum_corollary`: matching-number (`ν`) corollary via
  `ν(H) ≤ τ(H)`.
-/

section BasicDefs

variable {V I : Type*} [DecidableEq V]

/-- A finite hypergraph `H` is `r`-bounded if every edge has cardinality at most `r`. -/
def IsBounded (r : ℕ) (H : Finset (Finset V)) : Prop :=
  ∀ e ∈ H, e.card ≤ r

/-- A finite family `M` of edges is a matching if distinct edges in `M` are disjoint. -/
def IsMatching (M : Finset (Finset V)) : Prop :=
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂

instance instDecidablePredIsMatching : DecidablePred (IsMatching (V := V)) :=
  fun _ => inferInstanceAs (Decidable (∀ e₁ ∈ _, ∀ e₂ ∈ _, e₁ ≠ e₂ → Disjoint e₁ e₂))

omit [DecidableEq V] in
lemma isMatching_empty : IsMatching (∅ : Finset (Finset V)) := by
  intro e₁ he₁; simp at he₁

omit [DecidableEq V] in
lemma isMatching_subset {M₁ M₂ : Finset (Finset V)} (h : M₁ ⊆ M₂) (hM : IsMatching M₂) :
    IsMatching M₁ :=
  fun e₁ he₁ e₂ he₂ hne => hM e₁ (h he₁) e₂ (h he₂) hne

/-- The matching number `ν(H)` is the maximum cardinality of a matching contained in `H`. -/
def matchingNum (H : Finset (Finset V)) : ℕ :=
  (H.powerset.filter IsMatching).sup Finset.card

lemma matchingNum_empty : matchingNum (∅ : Finset (Finset V)) = 0 := by
  simp [matchingNum]

lemma card_le_matchingNum {H M : Finset (Finset V)} (hMH : M ⊆ H) (hM : IsMatching M) :
    M.card ≤ matchingNum H := by
  apply Finset.le_sup (f := Finset.card)
  simp [hMH, hM]

lemma exists_max_matching (H : Finset (Finset V)) :
    ∃ M ⊆ H, IsMatching M ∧ M.card = matchingNum H := by
  have hne : (H.powerset.filter IsMatching).Nonempty :=
    ⟨∅, by simp [isMatching_empty]⟩
  obtain ⟨M, hM, hcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  simp only [Finset.mem_filter, Finset.mem_powerset] at hM
  exact ⟨M, hM.1, hM.2, hcard.symm⟩

lemma matchingNum_mono {H₁ H₂ : Finset (Finset V)} (h : H₁ ⊆ H₂) :
    matchingNum H₁ ≤ matchingNum H₂ := by
  obtain ⟨M, hMH, hM, hcard⟩ := exists_max_matching H₁
  rw [← hcard]
  exact card_le_matchingNum (hMH.trans h) hM

/-- A vertex set `T` is a vertex cover (pinning set) of `H` if every edge of `H` meets `T`. -/
def IsVertexCover (H : Finset (Finset V)) (T : Finset V) : Prop :=
  ∀ e ∈ H, ¬ Disjoint e T

/-- `H` admits a pinning set of cardinality at most `k`. -/
def HasPinningSetLe (H : Finset (Finset V)) (k : ℕ) : Prop :=
  ∃ T : Finset V, T.card ≤ k ∧ IsVertexCover H T

/-- The vertex-cover (pinning) number `τ(H)` in `ℕ∞`. It is `⊤` if `∅ ∈ H`. -/
noncomputable def pinningNum (H : Finset (Finset V)) : ℕ∞ :=
  ⨅ (T : Finset V) (_ : IsVertexCover H T), (T.card : ℕ∞)

omit [DecidableEq V] in
lemma lt_pinningNum_iff (H : Finset (Finset V)) (k : ℕ) :
    (k : ℕ∞) < pinningNum H ↔ ¬ HasPinningSetLe H k := by
  constructor
  · intro h ⟨T, hcard, hcov⟩
    have hle : pinningNum H ≤ (k : ℕ∞) :=
      (iInf₂_le T hcov).trans (Nat.cast_le.mpr hcard)
    exact lt_irrefl (k : ℕ∞) (h.trans_le hle)
  · intro h
    refine lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self k)) ?_
    refine le_iInf fun T => le_iInf fun hT => ?_
    rw [Nat.cast_le]
    by_contra hlt
    exact h ⟨T, by omega, hT⟩

lemma matchingNum_le_pinningNum (H : Finset (Finset V)) :
    (matchingNum H : ℕ∞) ≤ pinningNum H := by
  obtain ⟨M, hMH, hM, hcard⟩ := exists_max_matching H
  rw [← hcard, pinningNum]
  refine le_iInf fun T => le_iInf fun hT => Nat.cast_le.mpr ?_
  have hex : ∀ e ∈ M, ∃ v ∈ T, v ∈ e := fun e he => by
    obtain ⟨v, hve, hvT⟩ := Finset.not_disjoint_iff.mp (hT e (hMH he))
    exact ⟨v, hvT, hve⟩
  choose f hfT hfe using hex
  rw [← Finset.card_attach]
  refine Finset.card_le_card_of_injOn (fun e => f e.1 e.2) (fun e _ => hfT e.1 e.2) ?_
  intro e₁ _ e₂ _ heq
  dsimp only at heq
  by_contra hne
  have hne' : e₁.1 ≠ e₂.1 := fun h => hne (Subtype.ext h)
  have hdisj := hM e₁.1 e₁.2 e₂.1 e₂.2 hne'
  exact Finset.disjoint_left.mp hdisj (hfe e₁.1 e₁.2) (by rw [heq]; exact hfe e₂.1 e₂.2)

lemma pinningNum_le_mul_matchingNum (r : ℕ) (H : Finset (Finset V))
    (hr : IsBounded r H) (hne : ∀ e ∈ H, e.Nonempty) :
    pinningNum H ≤ (r * matchingNum H : ℕ) := by
  obtain ⟨M, hMH, hM, hcard⟩ := exists_max_matching H
  let T : Finset V := M.biUnion id
  have hT : IsVertexCover H T := by
    intro e he hdisj
    have heM : e ∉ M := by
      intro hem
      obtain ⟨v, hv⟩ := hne e he
      exact Finset.disjoint_left.mp hdisj hv (Finset.subset_biUnion_of_mem id hem hv)
    have hM' : IsMatching (insert e M) := by
      intro e₁ he₁ e₂ he₂ hne12
      rcases Finset.mem_insert.mp he₁ with rfl | he₁M <;>
        rcases Finset.mem_insert.mp he₂ with rfl | he₂M
      · exact (hne12 rfl).elim
      · exact hdisj.mono_right (Finset.subset_biUnion_of_mem id he₂M)
      · exact (hdisj.mono_right (Finset.subset_biUnion_of_mem id he₁M)).symm
      · exact hM e₁ he₁M e₂ he₂M hne12
    have hle := card_le_matchingNum (Finset.insert_subset he hMH) hM'
    simp [heM, hcard] at hle
  have hTcard : T.card ≤ r * matchingNum H := by
    calc
      T.card ≤ ∑ e ∈ M, e.card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ M, r := Finset.sum_le_sum fun e he => hr e (hMH he)
      _ = M.card * r := by simp
      _ = r * matchingNum H := by rw [hcard, mul_comm]
  calc
    pinningNum H ≤ (T.card : ℕ∞) := iInf₂_le T hT
    _ ≤ (r * matchingNum H : ℕ) := by exact_mod_cast hTcard

/-- A rainbow matching (system of pairwise disjoint representatives) for a family `H`. -/
def IsRainbowMatching (H : I → Finset (Finset V)) (e : I → Finset V) : Prop :=
  (∀ i, e i ∈ H i) ∧ Pairwise (fun i j => Disjoint (e i) (e j))

/-- A partial rainbow matching defined on a finite subset `S` of indices. -/
def IsPartialRainbowMatching (H : I → Finset (Finset V)) (S : Finset I)
    (e : I → Finset V) : Prop :=
  (∀ i ∈ S, e i ∈ H i) ∧ (S : Set I).PairwiseDisjoint e

omit [DecidableEq V] in
lemma isPartialRainbowMatching_empty (H : I → Finset (Finset V)) (e : I → Finset V) :
    IsPartialRainbowMatching H ∅ e := by
  refine ⟨by intro i hi; simp at hi, by simp⟩

omit [DecidableEq V] in
lemma isPartialRainbowMatching_univ_iff [Fintype I] (H : I → Finset (Finset V))
    (e : I → Finset V) :
    IsPartialRainbowMatching H Finset.univ e ↔ IsRainbowMatching H e := by
  constructor
  · rintro ⟨hmem, hdisj⟩
    refine ⟨fun i => hmem i (Finset.mem_univ i), fun i j hij => ?_⟩
    exact hdisj (Finset.mem_univ i) (Finset.mem_univ j) hij
  · rintro ⟨hmem, hdisj⟩
    refine ⟨fun i _ => hmem i, fun i _ j _ hij => hdisj hij⟩

end BasicDefs

/-!
## Part 1: Alternating-Tree Vertex-Cover Criterion
-/

section HaxellAlternatingTree

variable {V I : Type*} [DecidableEq V] [DecidableEq I]

/-- The subset of matched colors in `S` whose assigned edge intersects `x`. -/
def hitColors (S : Finset I) (e : I → Finset V) (x : Finset V) : Finset I :=
  S.filter (fun i => ¬ Disjoint x (e i))

omit [DecidableEq I] in
lemma mem_hitColors (S : Finset I) (e : I → Finset V) (x : Finset V) (i : I) :
    i ∈ hitColors S e x ↔ i ∈ S ∧ ¬ Disjoint x (e i) := by
  simp [hitColors]

omit [DecidableEq I] in
lemma hitColors_subset (S : Finset I) (e : I → Finset V) (x : Finset V) :
    hitColors S e x ⊆ S :=
  Finset.filter_subset _ _

/-- An alternating-tree witness for augmenting a partial rainbow matching on `S`
with a new index `i₀ ∉ S`. -/
structure HaxellWitness (H : I → Finset (Finset V)) (S : Finset I) (i₀ : I) where
  /-- The current partial rainbow matching indexed by color. -/
  e : I → Finset V
  he : IsPartialRainbowMatching H S e
  /-- The number of augmenting edges in the alternating tree. -/
  k : ℕ
  /-- The sequence of `k` augmenting hyperedges in the alternating tree. -/
  a : Fin k → Finset V
  /-- The sequence of `k` colors associated with the augmenting hyperedges. -/
  c : Fin k → I
  ha_disj : Pairwise (fun p q => Disjoint (a p) (a q))
  hB_disj : Pairwise (fun p q => Disjoint (hitColors S e (a p)) (hitColors S e (a q)))
  hB_nonempty : ∀ p : Fin k, (hitColors S e (a p)).Nonempty
  hc_mem : ∀ p : Fin k,
    c p = i₀ ∨ ∃ q : Fin k, q.val < p.val ∧ c p ∈ hitColors S e (a q)
  ha_mem : ∀ p : Fin k, a p ∈ H (c p)

/-- The union of all hit-color sets `B_p` in a witness. -/
def HaxellWitness.coveredColors {H : I → Finset (Finset V)} {S : Finset I} {i₀ : I}
    (w : HaxellWitness H S i₀) : Finset I :=
  Finset.univ.biUnion (fun p => hitColors S w.e (w.a p))

/-- The vertex union `(⋃ p, a p) ∪ (⋃ i ∈ C, e i)` covered by a witness. -/
def HaxellWitness.coveredVerts {H : I → Finset (Finset V)} {S : Finset I} {i₀ : I}
    (w : HaxellWitness H S i₀) : Finset V :=
  (Finset.univ.biUnion w.a) ∪ (w.coveredColors.biUnion w.e)

/-- Base-`(S.card + 2)` lexicographic potential of a witness. -/
def HaxellWitness.potential {H : I → Finset (Finset V)} {S : Finset I} {i₀ : I}
    (w : HaxellWitness H S i₀) : ℕ :=
  ∑ p : Fin S.card,
    (if h : p.val < w.k then (hitColors S w.e (w.a ⟨p.val, h⟩)).card else S.card + 1) *
      (S.card + 2) ^ (S.card - 1 - p.val)

lemma haxellWitness_coveredColors_subset {H : I → Finset (Finset V)} {S : Finset I} {i₀ : I}
    (w : HaxellWitness H S i₀) : w.coveredColors ⊆ S := by
  intro i hi
  simp only [HaxellWitness.coveredColors, Finset.mem_biUnion, Finset.mem_univ, true_and] at hi
  obtain ⟨p, hp⟩ := hi
  exact hitColors_subset S w.e (w.a p) hp

lemma haxellWitness_k_le_coveredColors_card {H : I → Finset (Finset V)} {S : Finset I} {i₀ : I}
    (w : HaxellWitness H S i₀) : w.k ≤ w.coveredColors.card := by
  rw [HaxellWitness.coveredColors, Finset.card_biUnion (fun p _ q _ hpq => w.hB_disj hpq)]
  calc
    w.k = ∑ _p : Fin w.k, 1 := by simp
    _ ≤ ∑ p : Fin w.k, (hitColors S w.e (w.a p)).card :=
      Finset.sum_le_sum fun p _ => Finset.card_pos.mpr (w.hB_nonempty p)

omit [DecidableEq I] in
lemma haxellWitness_k_le_card {H : I → Finset (Finset V)} {S : Finset I} {i₀ : I}
    (w : HaxellWitness H S i₀) : w.k ≤ S.card := by
  classical
  exact (haxellWitness_k_le_coveredColors_card w).trans
    (Finset.card_le_card (haxellWitness_coveredColors_subset w))

/-- Strict lexicographic decrease implies strict decrease of base-`B` expansion. -/
lemma base_expansion_lt {N B : ℕ} (hB : 2 ≤ B) (f g : Fin N → ℕ)
    (hf : ∀ j, f j < B) (_hg : ∀ j, g j < B)
    (p : Fin N) (heq : ∀ q : Fin N, q.val < p.val → f q = g q) (hlt : f p < g p) :
    ∑ q : Fin N, f q * B ^ (N - 1 - q.val) < ∑ q : Fin N, g q * B ^ (N - 1 - q.val) := by
  have hgeom : ∀ m : ℕ, ∑ i ∈ Finset.range m, (B - 1) * B ^ i + 1 = B ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_right_comm, ih, pow_succ']
      have h1 : B - 1 + 1 = B := Nat.sub_add_cancel (by omega)
      calc
        B ^ m + (B - 1) * B ^ m = (B - 1 + 1) * B ^ m := by ring
        _ = B * B ^ m := by rw [h1]
  have hsplit : ∀ h : Fin N → ℕ,
      ∑ q : Fin N, h q =
        (∑ q ∈ Finset.univ.filter (fun q : Fin N => q.val < p.val), h q) +
        h p +
        (∑ q ∈ Finset.univ.filter (fun q : Fin N => p.val < q.val), h q) := by
    intro h
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Fin N => q.val < p.val) h]
    have hp_mem : p ∈ Finset.univ.filter (fun q : Fin N => ¬ q.val < p.val) := by
      simp
    have herase : (Finset.univ.filter (fun q : Fin N => ¬ q.val < p.val)).erase p =
        Finset.univ.filter (fun q : Fin N => p.val < q.val) := by
      ext q
      simp [Fin.ext_iff]
      omega
    rw [← Finset.add_sum_erase _ _ hp_mem, ← add_assoc, herase]
  rw [hsplit (fun q => f q * B ^ (N - 1 - q.val)),
    hsplit (fun q => g q * B ^ (N - 1 - q.val))]
  have hleft :
      ∑ q ∈ Finset.univ.filter (fun q : Fin N => q.val < p.val), f q * B ^ (N - 1 - q.val) =
      ∑ q ∈ Finset.univ.filter (fun q : Fin N => q.val < p.val), g q * B ^ (N - 1 - q.val) := by
    apply Finset.sum_congr rfl
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [heq q hq]
  have htail :
      ∑ q ∈ Finset.univ.filter (fun q : Fin N => p.val < q.val), f q * B ^ (N - 1 - q.val) <
      B ^ (N - 1 - p.val) := by
    let S := Finset.univ.filter (fun q : Fin N => p.val < q.val)
    let φ : Fin N → ℕ := fun q => N - 1 - q.val
    have hle1 : ∑ q ∈ S, f q * B ^ (N - 1 - q.val) ≤
        ∑ q ∈ S, (B - 1) * B ^ (N - 1 - q.val) := by
      apply Finset.sum_le_sum
      intro q _
      exact Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hf q))
    have hinj : Set.InjOn φ (S : Set (Fin N)) := by
      intro q₁ _ q₂ _ hφ
      ext
      dsimp [φ] at hφ
      have h1 := q₁.isLt
      have h2 := q₂.isLt
      omega
    have himg : ∑ q ∈ S, (B - 1) * B ^ (N - 1 - q.val) =
        ∑ i ∈ S.image φ, (B - 1) * B ^ i := by
      exact (Finset.sum_image (f := fun i => (B - 1) * B ^ i) hinj).symm
    have hsub : S.image φ ⊆ Finset.range (N - 1 - p.val) := by
      intro i hi
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S, φ] at hi
      obtain ⟨q, hq, rfl⟩ := hi
      simp only [Finset.mem_range]
      have hqlt := q.isLt
      omega
    have hle2 : ∑ i ∈ S.image φ, (B - 1) * B ^ i ≤
        ∑ i ∈ Finset.range (N - 1 - p.val), (B - 1) * B ^ i :=
      Finset.sum_le_sum_of_subset hsub
    have hlt_geom : ∑ i ∈ Finset.range (N - 1 - p.val), (B - 1) * B ^ i < B ^ (N - 1 - p.val) := by
      have := hgeom (N - 1 - p.val)
      omega
    exact lt_of_le_of_lt (hle1.trans (himg.le.trans hle2)) hlt_geom
  have hmid : (f p + 1) * B ^ (N - 1 - p.val) ≤ g p * B ^ (N - 1 - p.val) :=
    Nat.mul_le_mul_right _ hlt
  rw [hleft]
  have hmid' : f p * B ^ (N - 1 - p.val) + B ^ (N - 1 - p.val) ≤ g p * B ^ (N - 1 - p.val) := by
    simpa [add_mul] using hmid
  omega

/-- The vertex set covered by an alternating-tree witness has size at most
`(2r - 1) * |C|`. -/
lemma haxellWitness_coveredVerts_card_le (r : ℕ) {H : I → Finset (Finset V)}
    (hr : ∀ i, IsBounded r (H i)) {S : Finset I} {i₀ : I} (w : HaxellWitness H S i₀) :
    w.coveredVerts.card ≤ (2 * r - 1) * w.coveredColors.card := by
  set A : Finset V := Finset.univ.biUnion w.a
  have hsub : w.coveredVerts ⊆ A ∪ w.coveredColors.biUnion (fun i => w.e i \ A) := by
    intro v hv
    simp only [HaxellWitness.coveredVerts, Finset.mem_union, Finset.mem_biUnion] at hv ⊢
    rcases hv with hvA | ⟨i, hi, hve⟩
    · exact Or.inl (Finset.mem_biUnion.mpr hvA)
    · by_cases hvA : v ∈ A
      · exact Or.inl hvA
      · exact Or.inr ⟨i, hi, Finset.mem_sdiff.mpr ⟨hve, hvA⟩⟩
  have hA : A.card ≤ r * w.coveredColors.card := by
    calc A.card
        ≤ ∑ p : Fin w.k, (w.a p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p : Fin w.k, r := Finset.sum_le_sum fun p _ => hr (w.c p) (w.a p) (w.ha_mem p)
      _ = r * w.k := by simp [mul_comm]
      _ ≤ r * w.coveredColors.card :=
        Nat.mul_le_mul_left r (haxellWitness_k_le_coveredColors_card w)
  have hB :
      (w.coveredColors.biUnion (fun i => w.e i \ A)).card ≤ (r - 1) * w.coveredColors.card := by
    calc (w.coveredColors.biUnion (fun i => w.e i \ A)).card
        ≤ ∑ i ∈ w.coveredColors, (w.e i \ A).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ w.coveredColors, (r - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hiS : i ∈ S := haxellWitness_coveredColors_subset w hi
          have hcard : (w.e i).card ≤ r := hr i (w.e i) (w.he.1 i hiS)
          simp only [HaxellWitness.coveredColors, Finset.mem_biUnion, Finset.mem_univ,
            true_and] at hi
          obtain ⟨p, hp⟩ := hi
          rw [mem_hitColors] at hp
          obtain ⟨v, hva, hve⟩ := Finset.not_disjoint_iff.mp hp.2
          have hvA : v ∈ A := Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ p, hva⟩
          have hinter : 0 < (w.e i ∩ A).card :=
            Finset.card_pos.mpr ⟨v, Finset.mem_inter.mpr ⟨hve, hvA⟩⟩
          have hsum := Finset.card_sdiff_add_card_inter (w.e i) A
          omega
      _ = (r - 1) * w.coveredColors.card := by simp [mul_comm]
  have hcomb : r + (r - 1) = 2 * r - 1 := by omega
  calc w.coveredVerts.card
      ≤ (A ∪ w.coveredColors.biUnion (fun i => w.e i \ A)).card := Finset.card_le_card hsub
    _ ≤ A.card + (w.coveredColors.biUnion (fun i => w.e i \ A)).card := Finset.card_union_le _ _
    _ ≤ r * w.coveredColors.card + (r - 1) * w.coveredColors.card := Nat.add_le_add hA hB
    _ = (r + (r - 1)) * w.coveredColors.card := (add_mul r (r - 1) w.coveredColors.card).symm
    _ = (2 * r - 1) * w.coveredColors.card := by rw [hcomb]

/-- Cascade augmentation or lexicographic contraction with explicit prefix witness. -/
lemma cascade_augment_or_contract (H : I → Finset (Finset V)) (S : Finset I) (i₀ : I)
    (hi₀ : i₀ ∉ S) :
    ∀ (t : ℕ) (w : HaxellWitness H S i₀), t ≤ w.k →
    ∀ (d : I) (x : Finset V),
      x ∈ H d →
      (d = i₀ ∨ ∃ q : Fin w.k, q.val < t ∧ d ∈ hitColors S w.e (w.a q)) →
      (∀ q : Fin w.k, q.val < t → Disjoint x (w.a q)) →
      (∀ i ∈ S, Disjoint x (w.e i)) →
      (∃ e', IsPartialRainbowMatching H (insert i₀ S) e') ∨
        ∃ (w' : HaxellWitness H S i₀) (q : Fin w.k) (_ : q.val < t) (hk : w'.k = q.val + 1),
          (∀ (u : ℕ) (hu : u < q.val),
            (hitColors S w'.e (w'.a ⟨u, by omega⟩)).card =
              (hitColors S w.e (w.a ⟨u, by omega⟩)).card) ∧
          (hitColors S w'.e (w'.a ⟨q.val, by omega⟩)).card <
            (hitColors S w.e (w.a q)).card := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro w htk d x hx hd hx_a hx_e
    rcases hd with hd_eq | ⟨p, hpt, hdp⟩
    · rw [hd_eq] at hx
      left
      refine ⟨Function.update w.e i₀ x, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with hi_eq | hiS
        · subst i; simpa using hx
        · have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hiS)
          simpa [Function.update, hne] using w.he.1 i hiS
      · intro i hi j hj hij
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hi hj
        simp only [Function.onFun]
        rcases hi with hi_eq | hiS <;> rcases hj with hj_eq | hjS
        · exact absurd (hi_eq.trans hj_eq.symm) hij
        · subst i
          have hne : j ≠ i₀ := fun h => hi₀ (h ▸ hjS)
          simpa [Function.update, hne] using hx_e j hjS
        · subst j
          have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hiS)
          simpa [Function.update, hne] using (hx_e i hiS).symm
        · have hni : i ≠ i₀ := fun h => hi₀ (h ▸ hiS)
          have hnj : j ≠ i₀ := fun h => hi₀ (h ▸ hjS)
          simpa [Function.update, hni, hnj] using w.he.2 hiS hjS hij
    · have hdS : d ∈ S := (mem_hitColors S w.e (w.a p) d).mp hdp |>.1
      let e₁ : I → Finset V := Function.update w.e d x
      have he₁ : IsPartialRainbowMatching H S e₁ := by
        refine ⟨?_, ?_⟩
        · intro i hi
          by_cases hid : i = d
          · subst i; simpa [e₁] using hx
          · simpa [e₁, Function.update, hid] using w.he.1 i hi
        · intro i hi j hj hij
          simp only [Function.onFun]
          by_cases hid : i = d
          · subst i
            have hjd : j ≠ d := hij.symm
            simpa [e₁, Function.update, hjd] using hx_e j hj
          · by_cases hjd : j = d
            · subst j
              simpa [e₁, Function.update, hid] using (hx_e i hi).symm
            · simpa [e₁, Function.update, hid, hjd] using w.he.2 hi hj hij
      have hhit_lt : ∀ (q : Fin w.k), q.val < p.val →
          hitColors S e₁ (w.a q) = hitColors S w.e (w.a q) := by
        intro q hqp
        ext i
        simp only [mem_hitColors]
        by_cases hid : i = d
        · subst i
          have hdisj_x : Disjoint (w.a q) x := (hx_a q (lt_trans hqp hpt)).symm
          have hne : q ≠ p := fun h => by rw [h] at hqp; exact lt_irrefl _ hqp
          have hnot : d ∉ hitColors S w.e (w.a q) :=
            Finset.disjoint_right.mp (w.hB_disj hne) hdp
          simp only [mem_hitColors] at hnot
          simp only [e₁, Function.update_self, hdisj_x, not_true_eq_false, and_false, false_iff]
          exact hnot
        · simp [e₁, hid]
      have hhit_p : hitColors S e₁ (w.a p) = (hitColors S w.e (w.a p)).erase d := by
        ext i
        simp only [Finset.mem_erase, mem_hitColors]
        by_cases hid : i = d
        · subst i
          have hdisj_x : Disjoint (w.a p) x := (hx_a p hpt).symm
          simp [e₁, hdisj_x]
        · simp [e₁, hid]
      have hhit_sub : ∀ (u : Fin (p.val + 1)),
          hitColors S e₁ (w.a ⟨u.val, by omega⟩) ⊆ hitColors S w.e (w.a ⟨u.val, by omega⟩) := by
        intro u
        by_cases hup : u.val < p.val
        · rw [hhit_lt ⟨u.val, by omega⟩ hup]
        · have hupeq : (⟨u.val, by omega⟩ : Fin w.k) = p := by
            ext; dsimp; have := u.isLt; omega
          rw [hupeq, hhit_p]
          exact Finset.erase_subset _ _
      by_cases hnonempty : ((hitColors S w.e (w.a p)).erase d).Nonempty
      · right
        let w' : HaxellWitness H S i₀ :=
          { e := e₁
            he := he₁
            k := p.val + 1
            a := fun u => w.a ⟨u.val, by omega⟩
            c := fun u => w.c ⟨u.val, by omega⟩
            ha_disj := by
              intro u v huv
              apply w.ha_disj
              intro heq
              apply huv
              exact Fin.ext (Fin.mk.inj heq)
            hB_disj := by
              intro u v huv
              have hne : (⟨u.val, by omega⟩ : Fin w.k) ≠ ⟨v.val, by omega⟩ := by
                intro heq
                apply huv
                exact Fin.ext (Fin.mk.inj heq)
              exact (w.hB_disj hne).mono (hhit_sub u) (hhit_sub v)
            hB_nonempty := by
              intro u
              by_cases hup : u.val < p.val
              · rw [hhit_lt ⟨u.val, by omega⟩ hup]
                exact w.hB_nonempty ⟨u.val, by omega⟩
              · have hupeq : (⟨u.val, by omega⟩ : Fin w.k) = p := by
                  ext; dsimp; have := u.isLt; omega
                rw [hupeq, hhit_p]
                exact hnonempty
            hc_mem := by
              intro u
              rcases w.hc_mem ⟨u.val, by omega⟩ with hci | ⟨q, hqu, hcq⟩
              · exact Or.inl hci
              · right
                dsimp only at hqu
                have hqp : q.val < p.val := by have := u.isLt; omega
                refine ⟨⟨q.val, by omega⟩, hqu, ?_⟩
                change w.c ⟨u.val, by omega⟩ ∈ hitColors S e₁ (w.a ⟨q.val, by omega⟩)
                rw [hhit_lt ⟨q.val, by omega⟩ hqp]
                exact hcq
            ha_mem := fun u => w.ha_mem ⟨u.val, by omega⟩ }
        refine ⟨w', p, hpt, rfl, ?_, ?_⟩
        · intro u hu
          change (hitColors S e₁ (w.a ⟨u, by omega⟩)).card =
            (hitColors S w.e (w.a ⟨u, by omega⟩)).card
          rw [hhit_lt ⟨u, by omega⟩ hu]
        · change (hitColors S e₁ (w.a ⟨p.val, by omega⟩)).card <
            (hitColors S w.e (w.a p)).card
          have hp_eq : (⟨p.val, by omega⟩ : Fin w.k) = p := by ext; rfl
          rw [hp_eq, hhit_p]
          exact Finset.card_erase_lt_of_mem hdp
      · have hempty : hitColors S e₁ (w.a p) = ∅ := by
          rw [hhit_p]
          exact Finset.not_nonempty_iff_eq_empty.mp hnonempty
        let w_p : HaxellWitness H S i₀ :=
          { e := e₁
            he := he₁
            k := p.val
            a := fun u => w.a ⟨u.val, by omega⟩
            c := fun u => w.c ⟨u.val, by omega⟩
            ha_disj := by
              intro u v huv
              apply w.ha_disj
              intro heq
              apply huv
              exact Fin.ext (Fin.mk.inj heq)
            hB_disj := by
              intro u v huv
              have hne : (⟨u.val, by omega⟩ : Fin w.k) ≠ ⟨v.val, by omega⟩ := by
                intro heq
                apply huv
                exact Fin.ext (Fin.mk.inj heq)
              rw [hhit_lt ⟨u.val, by omega⟩ u.isLt, hhit_lt ⟨v.val, by omega⟩ v.isLt]
              exact w.hB_disj hne
            hB_nonempty := by
              intro u
              rw [hhit_lt ⟨u.val, by omega⟩ u.isLt]
              exact w.hB_nonempty ⟨u.val, by omega⟩
            hc_mem := by
              intro u
              rcases w.hc_mem ⟨u.val, by omega⟩ with hci | ⟨q, hqu, hcq⟩
              · exact Or.inl hci
              · right
                dsimp only at hqu
                have hqp : q.val < p.val := by have := u.isLt; omega
                refine ⟨⟨q.val, by omega⟩, hqu, ?_⟩
                change w.c ⟨u.val, by omega⟩ ∈ hitColors S e₁ (w.a ⟨q.val, by omega⟩)
                rw [hhit_lt ⟨q.val, by omega⟩ hqp]
                exact hcq
            ha_mem := fun u => w.ha_mem ⟨u.val, by omega⟩ }
        have hres := ih p.val hpt w_p (le_refl p.val) (w.c p) (w.a p) (w.ha_mem p)
          (by
            rcases w.hc_mem p with hci | ⟨q, hqp, hcq⟩
            · exact Or.inl hci
            · right
              refine ⟨⟨q.val, hqp⟩, hqp, ?_⟩
              change w.c p ∈ hitColors S e₁ (w.a ⟨q.val, by omega⟩)
              rw [hhit_lt ⟨q.val, by omega⟩ hqp]
              exact hcq)
          (by
            intro q _
            apply w.ha_disj
            intro heq
            have : p.val = q.val := congrArg Fin.val heq
            have := q.isLt
            omega)
          (by
            intro i hi
            by_contra hndisj
            have him : i ∈ hitColors S e₁ (w.a p) := (mem_hitColors S e₁ (w.a p) i).mpr ⟨hi, hndisj⟩
            rw [hempty] at him
            exact Finset.notMem_empty i him)
        rcases hres with hleft | ⟨w', q, hqp, hk, hcard_eq, hcard_lt⟩
        · exact Or.inl hleft
        · right
          refine ⟨w', ⟨q.val, by omega⟩, lt_trans hqp hpt, hk, ?_, ?_⟩
          · intro u hu
            dsimp only at hu
            have h1 := hcard_eq u hu
            change (hitColors S w'.e (w'.a ⟨u, by omega⟩)).card =
              (hitColors S e₁ (w.a ⟨u, by omega⟩)).card at h1
            rw [h1, hhit_lt ⟨u, by omega⟩ (lt_trans hu hqp)]
          · have h2 := hcard_lt
            change (hitColors S w'.e (w'.a ⟨q.val, by omega⟩)).card <
              (hitColors S e₁ (w.a ⟨q.val, by omega⟩)).card at h2
            rw [hhit_lt ⟨q.val, by omega⟩ hqp] at h2
            exact h2

/-- Cascade augmentation or potential decrease from a free edge `x ∈ H d`. -/
lemma cascade_augment_or_decrease (H : I → Finset (Finset V)) (S : Finset I) (i₀ : I)
    (hi₀ : i₀ ∉ S) (w : HaxellWitness H S i₀)
    (d : I) (x : Finset V)
    (hx : x ∈ H d)
    (hd : d = i₀ ∨ ∃ q : Fin w.k, d ∈ hitColors S w.e (w.a q))
    (hxa : ∀ q : Fin w.k, Disjoint x (w.a q))
    (hxe : ∀ i ∈ S, Disjoint x (w.e i)) :
    (∃ e', IsPartialRainbowMatching H (insert i₀ S) e') ∨
      ∃ w' : HaxellWitness H S i₀, w'.potential < w.potential := by
  rcases cascade_augment_or_contract H S i₀ hi₀ w.k w le_rfl d x hx
      (hd.imp_right fun ⟨q, hq⟩ => ⟨q, q.isLt, hq⟩) (fun q _ => hxa q) hxe with
    h | ⟨w', q, _, hk, heq, hlt⟩
  · exact Or.inl h
  · refine Or.inr ⟨w', ?_⟩
    dsimp only [HaxellWitness.potential]
    refine base_expansion_lt (by omega) _ _ ?_ ?_
      ⟨q.val, lt_of_lt_of_le q.isLt (haxellWitness_k_le_card w)⟩ ?_ ?_
    · intro j
      split_ifs with h
      · have hle := Finset.card_le_card (hitColors_subset S w'.e (w'.a ⟨j.val, h⟩))
        omega
      · omega
    · intro j
      split_ifs with h
      · have hle := Finset.card_le_card (hitColors_subset S w.e (w.a ⟨j.val, h⟩))
        omega
      · omega
    · intro r hr
      dsimp only at hr
      have hr1 : r.val < w'.k := by omega
      have hr2 : r.val < w.k := lt_trans hr q.isLt
      simp only [dite_eq_left hr1, dite_eq_left hr2]
      exact heq r.val hr
    · have hq1 : q.val < w'.k := by omega
      have hq2 : q.val < w.k := q.isLt
      simp only [dite_eq_left hq1, dite_eq_left hq2]
      exact hlt

/-- One step of the alternating-tree procedure: either augment to `insert i₀ S`
or produce a witness with strictly smaller potential. -/
lemma haxell_step (r : ℕ) (H : I → Finset (Finset V))
    (hr : ∀ i, IsBounded r (H i))
    (hcov : ∀ J : Finset I, J.Nonempty →
      ¬ HasPinningSetLe (J.biUnion H) ((2 * r - 1) * (J.card - 1)))
    (S : Finset I) (i₀ : I) (hi₀ : i₀ ∉ S) (w : HaxellWitness H S i₀) :
    (∃ e', IsPartialRainbowMatching H (insert i₀ S) e') ∨
      ∃ w' : HaxellWitness H S i₀, w'.potential < w.potential := by
  let J : Finset I := insert i₀ w.coveredColors
  have hJne : J.Nonempty := Finset.insert_nonempty i₀ w.coveredColors
  have hi₀C : i₀ ∉ w.coveredColors :=
    fun h => hi₀ (haxellWitness_coveredColors_subset w h)
  have hJcard : J.card - 1 = w.coveredColors.card := by
    simp [J, hi₀C]
  have hcard : w.coveredVerts.card ≤ (2 * r - 1) * (J.card - 1) := by
    rw [hJcard]
    exact haxellWitness_coveredVerts_card_le r hr w
  have hnotcov : ¬ IsVertexCover (J.biUnion H) w.coveredVerts :=
    fun hvc => hcov J hJne ⟨w.coveredVerts, hcard, hvc⟩
  simp only [IsVertexCover, not_forall, Classical.not_not] at hnotcov
  obtain ⟨x, hxJ, hxdisj⟩ := hnotcov
  rw [Finset.mem_biUnion] at hxJ
  obtain ⟨d, hdJ, hx⟩ := hxJ
  have hd : d = i₀ ∨ ∃ q : Fin w.k, d ∈ hitColors S w.e (w.a q) := by
    simp only [J, Finset.mem_insert, HaxellWitness.coveredColors,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at hdJ
    exact hdJ
  have hxa : ∀ q : Fin w.k, Disjoint x (w.a q) := by
    intro q
    refine hxdisj.mono_right ?_
    exact (Finset.subset_biUnion_of_mem w.a (Finset.mem_univ q)).trans Finset.subset_union_left
  have hxe_cov : ∀ i ∈ w.coveredColors, Disjoint x (w.e i) := by
    intro i hi
    refine hxdisj.mono_right ?_
    exact (Finset.subset_biUnion_of_mem w.e hi).trans Finset.subset_union_right
  by_cases hhit : (hitColors S w.e x).Nonempty
  · right
    have hxB_disj : ∀ q : Fin w.k, Disjoint (hitColors S w.e x) (hitColors S w.e (w.a q)) := by
      intro q
      rw [Finset.disjoint_left]
      intro i hix hiq
      have hiC : i ∈ w.coveredColors := by
        simp only [HaxellWitness.coveredColors, Finset.mem_biUnion, Finset.mem_univ, true_and]
        exact ⟨q, hiq⟩
      exact (mem_hitColors S w.e x i).mp hix |>.2 (hxe_cov i hiC)
    let w' : HaxellWitness H S i₀ :=
      { e := w.e
        he := w.he
        k := w.k + 1
        a := fun p => if h : p.val < w.k then w.a ⟨p.val, h⟩ else x
        c := fun p => if h : p.val < w.k then w.c ⟨p.val, h⟩ else d
        ha_disj := by
          intro p q hpq
          by_cases hp : p.val < w.k <;> by_cases hq : q.val < w.k
          · simp only [hp, hq, ↓reduceDIte]
            exact w.ha_disj (fun h => hpq (Fin.ext (Fin.mk.inj h)))
          · simp only [hp, hq, ↓reduceDIte]
            exact (hxa ⟨p.val, hp⟩).symm
          · simp only [hp, hq, ↓reduceDIte]
            exact hxa ⟨q.val, hq⟩
          · exact absurd (Fin.ext (by omega)) hpq
        hB_disj := by
          intro p q hpq
          by_cases hp : p.val < w.k <;> by_cases hq : q.val < w.k
          · simp only [hp, hq, ↓reduceDIte]
            exact w.hB_disj (fun h => hpq (Fin.ext (Fin.mk.inj h)))
          · simp only [hp, hq, ↓reduceDIte]
            exact (hxB_disj ⟨p.val, hp⟩).symm
          · simp only [hp, hq, ↓reduceDIte]
            exact hxB_disj ⟨q.val, hq⟩
          · exact absurd (Fin.ext (by omega)) hpq
        hB_nonempty := by
          intro p
          by_cases hp : p.val < w.k
          · simp only [hp, ↓reduceDIte]
            exact w.hB_nonempty ⟨p.val, hp⟩
          · simp only [hp, ↓reduceDIte]
            exact hhit
        hc_mem := by
          intro p
          by_cases hp : p.val < w.k
          · simp only [hp, ↓reduceDIte]
            rcases w.hc_mem ⟨p.val, hp⟩ with hc | ⟨q, hqp, hcq⟩
            · exact Or.inl hc
            · refine Or.inr ⟨⟨q.val, by omega⟩, hqp, ?_⟩
              simp only [q.isLt, ↓reduceDIte]
              exact hcq
          · simp only [hp, ↓reduceDIte]
            rcases hd with rfl | ⟨q, hq⟩
            · exact Or.inl rfl
            · refine Or.inr ⟨⟨q.val, Nat.lt_succ_of_lt q.isLt⟩,
                lt_of_lt_of_le q.isLt (Nat.le_of_not_lt hp), ?_⟩
              simp only [q.isLt, ↓reduceDIte]
              exact hq
        ha_mem := by
          intro p
          by_cases hp : p.val < w.k
          · simp only [hp, ↓reduceDIte]
            exact w.ha_mem ⟨p.val, hp⟩
          · simp only [hp, ↓reduceDIte]
            exact hx }
    refine ⟨w', ?_⟩
    have hw'k : w'.k ≤ S.card := haxellWitness_k_le_card w'
    have hwk : w.k < S.card := by
      change w.k + 1 ≤ S.card at hw'k
      omega
    refine base_expansion_lt (by omega) _ _ ?_ ?_ ⟨w.k, hwk⟩ ?_ ?_
    · intro j
      by_cases hj : j.val < w'.k
      · simp only [hj, ↓reduceDIte]
        have hle : (hitColors S w'.e (w'.a ⟨j.val, hj⟩)).card ≤ S.card :=
          Finset.card_le_card (hitColors_subset _ _ _)
        omega
      · simp only [hj, ↓reduceDIte]
        omega
    · intro j
      by_cases hj : j.val < w.k
      · simp only [hj, ↓reduceDIte]
        have hle : (hitColors S w.e (w.a ⟨j.val, hj⟩)).card ≤ S.card :=
          Finset.card_le_card (hitColors_subset _ _ _)
        omega
      · simp only [hj, ↓reduceDIte]
        omega
    · intro q hq
      have hq0 : q.val < w.k := hq
      have hq' : q.val < w'.k := by
        change q.val < w.k + 1
        omega
      simp only [hq', hq0, ↓reduceDIte, w']
    · have h1 : w.k < w'.k := by change w.k < w.k + 1; omega
      have h2 : ¬ (w.k < w.k) := Nat.lt_irrefl w.k
      simp only [h1, h2, ↓reduceDIte, w']
      have hle : (hitColors S w.e x).card ≤ S.card :=
        Finset.card_le_card (hitColors_subset _ _ _)
      omega
  · have hxe : ∀ i ∈ S, Disjoint x (w.e i) := by
      intro i hi
      by_contra hndisj
      exact hhit ⟨i, (mem_hitColors S w.e x i).mpr ⟨hi, hndisj⟩⟩
    exact cascade_augment_or_decrease H S i₀ hi₀ w d x hx hd hxa hxe

/-- Augmenting a partial rainbow matching by one new index `i₀ ∉ S`. -/
lemma haxell_augment (r : ℕ) (H : I → Finset (Finset V))
    (hr : ∀ i, IsBounded r (H i))
    (hcov : ∀ J : Finset I, J.Nonempty →
      ¬ HasPinningSetLe (J.biUnion H) ((2 * r - 1) * (J.card - 1)))
    (S : Finset I) (i₀ : I) (hi₀ : i₀ ∉ S)
    {e : I → Finset V} (he : IsPartialRainbowMatching H S e) :
    ∃ e', IsPartialRainbowMatching H (insert i₀ S) e' := by
  let w₀ : HaxellWitness H S i₀ :=
    { e := e
      he := he
      k := 0
      a := Fin.elim0
      c := Fin.elim0
      ha_disj := fun p => Fin.elim0 p
      hB_disj := fun p => Fin.elim0 p
      hB_nonempty := fun p => Fin.elim0 p
      hc_mem := fun p => Fin.elim0 p
      ha_mem := fun p => Fin.elim0 p }
  suffices h : ∀ n : ℕ, ∀ w : HaxellWitness H S i₀, w.potential = n →
      ∃ e', IsPartialRainbowMatching H (insert i₀ S) e' from
    h w₀.potential w₀ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw
    rcases haxell_step r H hr hcov S i₀ hi₀ w with haug | ⟨w', hlt⟩
    · exact haug
    · exact ih w'.potential (hw ▸ hlt) w' rfl

omit [DecidableEq I] in
/-- Alternating-tree vertex-cover criterion for rainbow matchings:
if every nonempty subfamily `J ⊆ I` has no vertex cover of size at most
`(2r - 1)(|J| - 1)`, then `H` admits a rainbow matching. -/
theorem haxell_vertexCover_criterion [Finite I] (r : ℕ) (H : I → Finset (Finset V))
    (hr : ∀ i, IsBounded r (H i))
    (hcov : ∀ J : Finset I, J.Nonempty →
      ¬ HasPinningSetLe (J.biUnion H) ((2 * r - 1) * (J.card - 1))) :
    ∃ e : I → Finset V, IsRainbowMatching H e := by
  classical
  have : Fintype I := Fintype.ofFinite I
  suffices ∀ S : Finset I, ∃ e : I → Finset V, IsPartialRainbowMatching H S e by
    obtain ⟨e, he⟩ := this Finset.univ
    exact ⟨e, (isPartialRainbowMatching_univ_iff H e).mp he⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, isPartialRainbowMatching_empty H _⟩
  | @insert i₀ S hi₀ ih =>
    obtain ⟨e, he⟩ := ih
    exact haxell_augment r H hr hcov S i₀ hi₀ he

omit [DecidableEq I] in
/-- Pinning-number formulation of the alternating-tree criterion. -/
theorem haxell_pinningNum_criterion [Finite I] (r : ℕ) (H : I → Finset (Finset V))
    (hr : ∀ i, IsBounded r (H i))
    (hpin : ∀ J : Finset I, J.Nonempty →
      (((2 * r - 1) * (J.card - 1) : ℕ) : ℕ∞) < pinningNum (J.biUnion H)) :
    ∃ e : I → Finset V, IsRainbowMatching H e :=
  haxell_vertexCover_criterion r H hr
    (fun J hJ => (lt_pinningNum_iff _ _).mp (hpin J hJ))

omit [DecidableEq I] in
/-- Matching-number corollary of the alternating-tree criterion via `ν(H) ≤ τ(H)`. -/
theorem haxell_matchingNum_corollary [Finite I] (r : ℕ) (H : I → Finset (Finset V))
    (hr : ∀ i, IsBounded r (H i))
    (hmatch : ∀ J : Finset I, J.Nonempty →
      (2 * r - 1) * (J.card - 1) < matchingNum (J.biUnion H)) :
    ∃ e : I → Finset V, IsRainbowMatching H e := by
  refine haxell_pinningNum_criterion r H hr (fun J hJ => ?_)
  exact lt_of_lt_of_le (Nat.cast_lt.mpr (hmatch J hJ)) (matchingNum_le_pinningNum _)

end HaxellAlternatingTree

end PaperLib.Combinatorics.Hypergraph.AharoniHaxellMatching

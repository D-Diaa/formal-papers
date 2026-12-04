module

public import PaperLib.Combinatorics.GraphMinor.ConnectedMatching.Basic
public import PaperLib.Combinatorics.GraphImmersion.Conjectures

/-!
# The Seagull Problem and the Füredi–Gyárfás–Simonyi Conjecture

This module defines canonical `Prop` predicates for the Seagull Problem and the
Füredi–Gyárfás–Simonyi Conjecture on graphs with independence number $2$, together with their
universe-polymorphic characterizations, the conditional implication from Hadwiger's Conjecture to
the Seagull Problem, the relaxation from $\alpha(G) = 2$ to $\alpha(G) \le 2$, the $t = 1$ base
case, and the sharpness construction $K_{2t-1} \oplus_g K_{2t-1}$ on $4t - 2$ vertices.

## Main declarations

* `PaperLib.SimpleGraph.SeagullProblem`, `PaperLib.SimpleGraph.seagullProblem_def`,
  `PaperLib.SimpleGraph.seagullProblem_iff_fin`, `PaperLib.SimpleGraph.seagullProblem_iff`,
  `PaperLib.SimpleGraph.SeagullProblem.hasCliqueMinor`,
  `PaperLib.SimpleGraph.seagullProblem_iff_hadwigerNumber`,
  `PaperLib.SimpleGraph.seagullProblem_iff_two_mul_hadwigerNumber`.
* `PaperLib.SimpleGraph.FurediGyarfasSimonyiConjecture`,
  `PaperLib.SimpleGraph.furediGyarfasSimonyiConjecture_def`,
  `PaperLib.SimpleGraph.furediGyarfasSimonyiConjecture_iff_fin`,
  `PaperLib.SimpleGraph.furediGyarfasSimonyiConjecture_iff`,
  `PaperLib.SimpleGraph.FurediGyarfasSimonyiConjecture.le_connectedMatchingNum`.
* `PaperLib.SimpleGraph.HadwigerConjecture.seagullProblem`,
  `PaperLib.SimpleGraph.SeagullProblem.hasCliqueMinor_of_indepNum_le_two`.
* `PaperLib.SimpleGraph.indepNum_top_sum_top`,
  `PaperLib.SimpleGraph.furediGyarfasSimonyi_sharpness_top_sum_top`,
  `PaperLib.SimpleGraph.furediGyarfasSimonyi_base_one`.

## References

* P. Duchet and H. Meyniel, *On Hadwiger's Number and the Stability Number*, Annals of Discrete
  Mathematics (1982), `doi:10.1016/s0304-0208(08)73549-7`.
* M. D. Plummer, M. Stiebitz, and B. Toft, *On a special case of Hadwiger's conjecture*,
  Discussiones Mathematicae Graph Theory (2003), `doi:10.7151/dmgt.1206`.
* K. Kawarabayashi, M. D. Plummer, and B. Toft, *Improvements of the theorem of Duchet and
  Meyniel on Hadwiger's conjecture*, Journal of Combinatorial Theory, Series B (2005),
  `doi:10.1016/j.jctb.2005.04.001`.
* R. Diestel, *Graph Theory*, Graduate Texts in Mathematics **173**, Springer, 2025,
  `doi:10.1007/978-3-662-70107-2`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section PrivateHelpers

private lemma indepNum_eq_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.indepNum = H.indepNum := by
  have hmem : ∀ n : ℕ, (∃ s : Finset V, G.IsNIndepSet n s) ↔ (∃ t : Finset W, H.IsNIndepSet n t) :=
    fun n ↦ ⟨fun ⟨s, hs⟩ ↦ ⟨s.map e.toEquiv.toEmbedding,
      ⟨fun x hx y hy hne hadj ↦ by
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
        rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
        exact hs.isIndepSet ha hb (fun hab ↦ hne (congrArg e hab)) (e.map_rel_iff.mp hadj),
       by simpa using hs.card_eq⟩⟩,
      fun ⟨t, ht⟩ ↦ ⟨t.map e.symm.toEquiv.toEmbedding,
      ⟨fun x hx y hy hne hadj ↦ by
        simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx hy
        rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
        exact ht.isIndepSet ha hb (fun hab ↦ hne (congrArg e.symm hab))
          (e.symm.map_rel_iff.mp hadj),
       by simpa using ht.card_eq⟩⟩⟩
  simp only [indepNum]
  congr 1
  ext n
  exact hmem n

private lemma eq_top_of_indepNum_le_one {V : Type*} [Finite V] {G : SimpleGraph V}
    (hα : G.indepNum ≤ 1) : G = ⊤ := by
  classical
  ext u v
  simp only [top_adj]
  refine ⟨fun h ↦ h.ne, fun hne ↦ ?_⟩
  by_contra hna
  have hind : G.IsIndepSet (({u, v} : Finset V) : Set V) := by
    intro a ha b hb hab hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hab rfl
    · exact hna hadj
    · exact hna hadj.symm
    · exact hab rfl
  have h2 : 2 ≤ G.indepNum := by
    simpa [Finset.card_pair hne] using hind.card_le_indepNum
  omega

private lemma card_ge_of_indepNum_eq_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hα : G.indepNum = 2) : 2 ≤ Fintype.card V := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hcard : s.card = 2 := by rw [hs.card_eq, hα]
  exact hcard ▸ Finset.card_le_univ s

end PrivateHelpers

section ConjectureDefs

/-- **The Seagull Problem (Duchet–Meyniel / Plummer–Stiebitz–Toft)**: every finite simple graph
$G$ on $n$ vertices with independence number $\alpha(G) = 2$ contains a
$K_{\lceil n/2 \rceil}$-minor, i.e. $\eta(G) \ge n/2$. -/
def SeagullProblem : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.indepNum = 2 → G.HasCliqueMinor ((n + 1) / 2)

lemma seagullProblem_def :
    SeagullProblem =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.indepNum = 2 → G.HasCliqueMinor ((n + 1) / 2) := by
  rfl

@[grind =]
lemma seagullProblem_iff_fin :
    SeagullProblem ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.indepNum = 2 → G.HasCliqueMinor ((n + 1) / 2) :=
  Iff.rfl

/-- Universe-polymorphic characterization of `PaperLib.SimpleGraph.SeagullProblem` over arbitrary
`Fintype` vertex types. -/
theorem seagullProblem_iff.{u} :
    SeagullProblem ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.indepNum = 2 → G.HasCliqueMinor ((Fintype.card V + 1) / 2) := by
  refine ⟨fun h V _ G hα ↦ ?_, fun h n G hα ↦ ?_⟩
  · let e := Fintype.equivFin V
    let iso : G.comap e.symm ≃g G := _root_.SimpleGraph.Iso.comap e.symm G
    have hfin := h (Fintype.card V) (G.comap e.symm) ((indepNum_eq_of_iso iso).trans hα)
    exact (Iso.hasCliqueMinor_iff iso).mp hfin
  · let iso : G.comap Equiv.ulift.{u} ≃g G := _root_.SimpleGraph.Iso.comap Equiv.ulift.{u} G
    have hu := h (ULift.{u} (Fin n)) (G.comap Equiv.ulift.{u}) ((indepNum_eq_of_iso iso).trans hα)
    simpa using (Iso.hasCliqueMinor_iff iso).mp hu

/-- Universe-polymorphic elimination of `PaperLib.SimpleGraph.SeagullProblem`. -/
theorem SeagullProblem.hasCliqueMinor.{u} (h : SeagullProblem)
    {V : Type u} [Finite V] {G : SimpleGraph V} (hα : G.indepNum = 2) :
    G.HasCliqueMinor ((Nat.card V + 1) / 2) := by
  obtain ⟨hfin⟩ := nonempty_fintype V
  simpa [Nat.card_eq_fintype_card] using seagullProblem_iff.{u}.mp h V G hα

/-- Hadwiger-number characterization of `PaperLib.SimpleGraph.SeagullProblem`: $\lceil |V|/2 \rceil
\le \eta(G)$ for every finite graph $G$ with $\alpha(G) = 2$. -/
theorem seagullProblem_iff_hadwigerNumber.{u} :
    SeagullProblem ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.indepNum = 2 → (Fintype.card V + 1) / 2 ≤ hadwigerNumber G := by
  rw [seagullProblem_iff.{u}]
  refine ⟨fun h V _ G hα ↦ HasCliqueMinor.le_hadwigerNumber (h V G hα), fun h V _ G hα ↦ ?_⟩
  exact hasCliqueMinor_iff_le_hadwigerNumber.mpr (h V G hα)

/-- Integer inequality form $\eta(G) \ge |V|/2$ (i.e. $|V| \le 2\,\eta(G)$) of
`PaperLib.SimpleGraph.SeagullProblem`. -/
theorem seagullProblem_iff_two_mul_hadwigerNumber.{u} :
    SeagullProblem ↔
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V),
        G.indepNum = 2 → Fintype.card V ≤ 2 * hadwigerNumber G := by
  rw [seagullProblem_iff_hadwigerNumber.{u}]
  constructor
  · intro h V _ G hα
    have := h V G hα
    omega
  · intro h V _ G hα
    have := h V G hα
    omega

/-- **Füredi–Gyárfás–Simonyi Conjecture**: every finite graph $G$ of order $n = 4t - 1$ with
independence number $\alpha(G) = 2$ satisfies $\mathrm{cm}(G) \ge t$. -/
def FurediGyarfasSimonyiConjecture : Prop :=
  ∀ (t : ℕ) (G : SimpleGraph (Fin (4 * t - 1))),
    G.indepNum = 2 → t ≤ connectedMatchingNum G

lemma furediGyarfasSimonyiConjecture_def :
    FurediGyarfasSimonyiConjecture =
      ∀ (t : ℕ) (G : SimpleGraph (Fin (4 * t - 1))),
        G.indepNum = 2 → t ≤ connectedMatchingNum G := by
  rfl

@[grind =]
lemma furediGyarfasSimonyiConjecture_iff_fin :
    FurediGyarfasSimonyiConjecture ↔
      ∀ (t : ℕ) (G : SimpleGraph (Fin (4 * t - 1))),
        G.indepNum = 2 → t ≤ connectedMatchingNum G :=
  Iff.rfl

/-- Universe-polymorphic characterization of `PaperLib.SimpleGraph.FurediGyarfasSimonyiConjecture`
over arbitrary `Fintype` vertex types. -/
theorem furediGyarfasSimonyiConjecture_iff.{u} :
    FurediGyarfasSimonyiConjecture ↔
      ∀ (t : ℕ) (V : Type u) [Fintype V] (G : SimpleGraph V),
        Fintype.card V = 4 * t - 1 → G.indepNum = 2 → t ≤ connectedMatchingNum G := by
  refine ⟨fun h t V _ G hcard hα ↦ ?_, fun h t G hα ↦ ?_⟩
  · let e := Fintype.equivFinOfCardEq hcard
    let iso : G.comap e.symm ≃g G := _root_.SimpleGraph.Iso.comap e.symm G
    have hfin := h t (G.comap e.symm) ((indepNum_eq_of_iso iso).trans hα)
    rwa [Iso.connectedMatchingNum_eq iso] at hfin
  · let iso : G.comap Equiv.ulift.{u} ≃g G := _root_.SimpleGraph.Iso.comap Equiv.ulift.{u} G
    have hu := h t (ULift.{u} (Fin (4 * t - 1))) (G.comap Equiv.ulift.{u})
      (by simp) ((indepNum_eq_of_iso iso).trans hα)
    rwa [Iso.connectedMatchingNum_eq iso] at hu

/-- Universe-polymorphic elimination of `PaperLib.SimpleGraph.FurediGyarfasSimonyiConjecture`. -/
theorem FurediGyarfasSimonyiConjecture.le_connectedMatchingNum.{u}
    (h : FurediGyarfasSimonyiConjecture) {t : ℕ} {V : Type u} [Finite V] {G : SimpleGraph V}
    (hcard : Nat.card V = 4 * t - 1) (hα : G.indepNum = 2) :
    t ≤ connectedMatchingNum G := by
  obtain ⟨hfin⟩ := nonempty_fintype V
  rw [Nat.card_eq_fintype_card] at hcard
  exact furediGyarfasSimonyiConjecture_iff.{u}.mp h t V G hcard hα

end ConjectureDefs

section ConditionalImplications

/-- Hadwiger's Conjecture implies the Seagull Problem (since $\lceil n/2 \rceil \le \chi(G)$
whenever $\alpha(G) = 2$). -/
theorem HadwigerConjecture.seagullProblem (h : HadwigerConjecture) : SeagullProblem := by
  intro n G hα
  have h2 : 2 ≤ n := by simpa using card_ge_of_indepNum_eq_two hα
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hm := h.hasCliqueMinor_ceilDiv_indepNum G
  simpa [hα] using hm

/-- Extending `PaperLib.SimpleGraph.SeagullProblem` from $\alpha(G) = 2$ to $\alpha(G) \le 2$
(graphs with $\alpha(G) \le 1$ are complete and trivially satisfy $\eta(G) = |V| \ge \lceil |V|/2
\rceil$). -/
theorem SeagullProblem.hasCliqueMinor_of_indepNum_le_two.{u} (h : SeagullProblem)
    {V : Type u} [Finite V] {G : SimpleGraph V} (hα : G.indepNum ≤ 2) :
    G.HasCliqueMinor ((Nat.card V + 1) / 2) := by
  by_cases h2 : G.indepNum = 2
  · exact h.hasCliqueMinor h2
  · have htop : G = ⊤ := eq_top_of_indepNum_le_one (by omega)
    subst htop
    obtain ⟨hfin⟩ := nonempty_fintype V
    rw [Nat.card_eq_fintype_card, hasCliqueMinor_iff_le_hadwigerNumber, hadwigerNumber_top]
    omega

end ConditionalImplications

section BaseAndSharpness

/-- For any two nonempty finite types $V$ and $W$, the disjoint union of complete graphs
$K_{|V|} \oplus_g K_{|W|}$ has independence number `2`. -/
theorem indepNum_top_sum_top {V W : Type*} [Finite V] [Finite W] [Nonempty V] [Nonempty W] :
    ((⊤ : SimpleGraph V) ⊕g (⊤ : SimpleGraph W)).indepNum = 2 := by
  classical
  let G := (⊤ : SimpleGraph V) ⊕g (⊤ : SimpleGraph W)
  apply le_antisymm
  · rw [indepNum]
    refine csSup_le ⟨0, ∅, by simp [isNIndepSet_iff]⟩ ?_
    rintro n ⟨s, hs⟩
    by_contra hgt
    have h3 : 3 ≤ s.card := by have := hs.card_eq; omega
    let sL : Finset (V ⊕ W) := s.filter fun x ↦ x.isLeft
    let sR : Finset (V ⊕ W) := s.filter fun x ↦ !x.isLeft
    have hsplit : sL.card + sR.card = s.card :=
      Finset.card_filter_add_card_filter_not (p := fun x : V ⊕ W ↦ x.isLeft)
    have hLle : sL.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      simp only [sL, Finset.mem_filter] at hx hy
      cases x with
      | inr _ => simp at hx
      | inl vx =>
        cases y with
        | inr _ => simp at hy
        | inl vy =>
          by_contra hne
          have hne_v : vx ≠ vy := fun h ↦ hne (congrArg Sum.inl h)
          exact hs.isIndepSet hx.1 hy.1 hne hne_v
    have hRle : sR.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x hx y hy
      simp only [sR, Finset.mem_filter] at hx hy
      cases x with
      | inl _ => simp at hx
      | inr wx =>
        cases y with
        | inl _ => simp at hy
        | inr wy =>
          by_contra hne
          have hne_w : wx ≠ wy := fun h ↦ hne (congrArg Sum.inr h)
          exact hs.isIndepSet hx.1 hy.1 hne hne_w
    omega
  · let v₀ : V := Classical.arbitrary V
    let w₀ : W := Classical.arbitrary W
    have hind : G.IsIndepSet (({Sum.inl v₀, Sum.inr w₀} : Finset (V ⊕ W)) : Set (V ⊕ W)) := by
      intro x hx y hy hne hadj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hne rfl
      · simp [G] at hadj
      · simp [G] at hadj
      · exact hne rfl
    have hne : (Sum.inl v₀ : V ⊕ W) ≠ Sum.inr w₀ := fun h ↦ by cases h
    have hle := hind.card_le_indepNum
    rwa [Finset.card_pair hne] at hle

/-- Sharpness witness for the Füredi–Gyárfás–Simonyi Conjecture at $n = 4t - 2$: for every
$t \ge 1$, the disjoint union $G = K_{2t-1} \oplus_g K_{2t-1}$ has $4t - 2$ vertices, independence
number $\alpha(G) = 2$, and connected matching number $\mathrm{cm}(G) = t - 1$. -/
theorem furediGyarfasSimonyi_sharpness_top_sum_top {t : ℕ} (ht : 1 ≤ t) :
    let G := (⊤ : SimpleGraph (Fin (2 * t - 1))) ⊕g (⊤ : SimpleGraph (Fin (2 * t - 1)))
    Fintype.card (Fin (2 * t - 1) ⊕ Fin (2 * t - 1)) = 4 * t - 2 ∧
      G.indepNum = 2 ∧ connectedMatchingNum G = t - 1 := by
  have : Nonempty (Fin (2 * t - 1)) := ⟨⟨0, by omega⟩⟩
  refine ⟨by simp; omega, indepNum_top_sum_top, ?_⟩
  rw [connectedMatchingNum_sum, connectedMatchingNum_top]
  simp only [Fintype.card_fin, max_self]
  omega

/-- Unconditional $t = 1$ base case of the Füredi–Gyárfás–Simonyi Conjecture: every $3$-vertex
graph with $\alpha(G) = 2$ has $\mathrm{cm}(G) \ge 1$. -/
theorem furediGyarfasSimonyi_base_one (G : SimpleGraph (Fin 3)) (hα : G.indepNum = 2) :
    1 ≤ connectedMatchingNum G := by
  by_contra hlt
  have h0 : connectedMatchingNum G = 0 := by omega
  have hbot : G = ⊥ := by
    ext u v
    simp only [bot_adj, iff_false]
    intro hadj
    have he : s(u, v) ∈ G.edgeSet := hadj
    have hm : IsConnectedMatching G (({s(u, v)} : Finset (Sym2 (Fin 3))) : Set (Sym2 (Fin 3))) := by
      simpa using isConnectedMatching_singleton he
    have h1 : 1 ≤ connectedMatchingNum G := by
      simpa using IsConnectedMatching.card_le_connectedMatchingNum hm
    omega
  subst hbot
  have h3 : (⊥ : SimpleGraph (Fin 3)).indepNum = 3 := by
    apply le_antisymm
    · obtain ⟨s, hs⟩ := (⊥ : SimpleGraph (Fin 3)).exists_isNIndepSet_indepNum
      simpa [hs.card_eq] using Finset.card_le_univ s
    · have hind : (⊥ : SimpleGraph (Fin 3)).IsIndepSet
          ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := by
        intro a _ b _ _ hadj
        exact hadj
      simpa using hind.card_le_indepNum
  omega

end BaseAndSharpness

end PaperLib.SimpleGraph

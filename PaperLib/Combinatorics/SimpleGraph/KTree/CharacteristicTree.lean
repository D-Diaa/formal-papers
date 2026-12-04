module

public import PaperLib.Combinatorics.SimpleGraph.KTree.Decomposition
import Mathlib.Data.Set.Card.Arithmetic

/-!
# 1-Characteristic Trees of k-Trees

Rooting a $k$-tree $G$ at a $k$-clique $C$ produces a $1$-characteristic tree
`G.characteristicTree C` whose vertex type is `Option {v : V // v ∉ C}`: the root `none`
represents $C$ and each `some v` represents $v \in V \setminus C$ together with its unique parent
$k$-clique separating $v$ from $C$.

## Main declarations

- `SimpleGraph.CharacteristicVertex`, `SimpleGraph.BranchCharVertex`, `SimpleGraph.branchEmbed`,
  `SimpleGraph.branchEmbed_none`, `SimpleGraph.branchEmbed_some`,
  `SimpleGraph.characteristicTreeAux`, `SimpleGraph.characteristicTree`,
  `SimpleGraph.characteristicTree_def`.
- `SimpleGraph.IsInductiveKTree.isTree_characteristicTree`,
  `SimpleGraph.IsInductiveKTree.ncard_neighborSet_characteristicTree_none`,
  `SimpleGraph.IsInductiveKTree.ncard_neighborSet_characteristicTree_some_ne_two`.
- `SimpleGraph.isSubKTree_fromChar`, `SimpleGraph.isSubtree_toCharAux`,
  `SimpleGraph.IsTree.adj_of_subgraph_adj`, `SimpleGraph.IsInductiveKTree.subKTreeContainingEquiv`,
  `SimpleGraph.IsInductiveKTree.subKTreeContainingEquiv_verts`,
  `SimpleGraph.IsInductiveKTree.subKTreeContainingEquiv_symm_verts`,
  `SimpleGraph.IsInductiveKTree.card_subKTreeContainingEquiv`,
  `SimpleGraph.IsInductiveKTree.isSubKTree_inf_of_clique_subset`.
-/

@[expose] public section

namespace SimpleGraph

universe u

section CharacteristicTree

variable {k : ℕ} {V : Type u} {G : SimpleGraph V}

private lemma ncard_preimage_val {U : Type*} {S C : Set U} (hCS : C ⊆ S) :
    (Subtype.val ⁻¹' C : Set S).ncard = C.ncard := by
  have h1 := congrArg Set.ncard (Set.image_preimage_eq_of_subset
    (fun a ha ↦ ⟨⟨a, hCS ha⟩, rfl⟩ : C ⊆ Set.range (Subtype.val : S → U)))
  rwa [Set.ncard_image_of_injective _ Subtype.val_injective] at h1

/-- The vertex set of the $1$-characteristic tree of a graph rooted at a $k$-clique `C`: `none`
represents the root $k$-clique `C`, while `some v` represents a vertex `v ∉ C` (and its unique
parent $k$-clique in `G` separating `v` from `C`). -/
abbrev CharacteristicVertex {V : Type u} (C : Set V) : Type u := Option {v : V // v ∉ C}

private abbrev BranchAdj {U : Type u} (G : SimpleGraph U) (C : Set U) (w c : U) :
    Set ↥(G.kCliqueBranch C w c).verts :=
  Subtype.val ⁻¹' adjKClique C w c

/-- Characteristic vertex type of a clique branch `G.kCliqueBranch C w c` rooted at
`adjKClique C w c`. -/
abbrev BranchCharVertex {U : Type u} (G : SimpleGraph U) (C : Set U) (w c : U) : Type u :=
  CharacteristicVertex (Subtype.val ⁻¹' adjKClique C w c : Set ↥(G.kCliqueBranch C w c).verts)

private lemma notMem_of_notMem_preimage_adjKClique {U : Type*} {G : SimpleGraph U} {k : ℕ}
    {C : Set U} (hG : G.IsInductiveKTree k) (hCcard : C.ncard = k) {w c : U}
    (hw : w ∈ G.kCliqueNeighbors C) (hc : c ∈ C) {y : (G.kCliqueBranch C w c).verts}
    (hy : y ∉ (Subtype.val ⁻¹' adjKClique C w c : Set (G.kCliqueBranch C w c).verts)) :
    y.1 ∉ C := fun hyC ↦ hy (Or.inr ⟨hyC, fun hyc ↦
  (hG.kCliqueBranch_sdiff_spec hCcard hw hc).1 (by have h := y.2; rwa [hyc] at h)⟩)

/-- Canonical embedding of the characteristic tree vertices of a branch `G.kCliqueBranch C w c`
rooted at `adjKClique C w c` into `CharacteristicVertex C`. -/
def branchEmbed {U : Type u} (G : SimpleGraph U) (C : Set U)
    (w c : U) (hw : w ∈ G.kCliqueNeighbors C) : BranchCharVertex G C w c → CharacteristicVertex C
  | none => some ⟨w, hw.1⟩
  | some u' => some ⟨u'.1.1, fun huC ↦ u'.2
      (u'.1.2.elim id fun ⟨huS, _⟩ ↦ absurd (Set.mem_insert_of_mem w huC) huS)⟩

@[simp] lemma branchEmbed_none {U : Type u} (G : SimpleGraph U) (C : Set U)
    (w c : U) (hw : w ∈ G.kCliqueNeighbors C) :
    branchEmbed G C w c hw none = some ⟨w, hw.1⟩ := rfl

@[simp] lemma branchEmbed_some {U : Type u} (G : SimpleGraph U) (C : Set U)
    (w c : U) (hw : w ∈ G.kCliqueNeighbors C)
    (u' : {u : ↥(G.kCliqueBranch C w c).verts //
      u ∉ (Subtype.val ⁻¹' adjKClique C w c : Set ↥(G.kCliqueBranch C w c).verts)}) :
    branchEmbed G C w c hw (some u') = some ⟨u'.1.1, fun huC ↦ u'.2
      (u'.1.2.elim id fun ⟨huS, _⟩ ↦ absurd (Set.mem_insert_of_mem w huC) huS)⟩ := rfl

private lemma branchEmbed_isSome {U : Type u} {G : SimpleGraph U} {C : Set U} {w c : U}
    {hw : w ∈ G.kCliqueNeighbors C} (z' : BranchCharVertex G C w c) :
    ∃ z : {v : U // v ∉ C}, branchEmbed G C w c hw z' = some z := by
  cases z' <;> exact ⟨_, rfl⟩

private lemma branchEmbed_injective {U : Type u} (G : SimpleGraph U) (C : Set U) (w c : U)
    (hw : w ∈ G.kCliqueNeighbors C) : Function.Injective (branchEmbed G C w c hw) := by
  rintro (a' | a') (b' | b') h
  · rfl
  · injection h with h'; exact absurd (Or.inl (congrArg Subtype.val h'.symm)) b'.2
  · injection h with h'; exact absurd (Or.inl (congrArg Subtype.val h')) a'.2
  · injection h with h'
    exact congrArg some (Subtype.ext (Subtype.ext (congrArg (fun x : {v : U // v ∉ C} ↦ x.1) h')))

/-- Auxiliary $n$-step recursion defining `SimpleGraph.characteristicTree`. -/
def characteristicTreeAux : (n : ℕ) → {U : Type u} → (G : SimpleGraph U) →
    (C : Set U) → SimpleGraph (CharacteristicVertex C)
  | 0, _, _, _ => ⊥
  | n + 1, _, G, C =>
      { Adj := fun a b ↦ match a, b with
          | none, some v => v.1 ∈ G.kCliqueNeighbors C
          | some u, none => u.1 ∈ G.kCliqueNeighbors C
          | some u, some v => ∃ (w : _) (hw : w ∈ G.kCliqueNeighbors C) (c : _) (_ : c ∈ C)
              (a' b' : BranchCharVertex G C w c),
              branchEmbed G C w c hw a' = some u ∧ branchEmbed G C w c hw b' = some v ∧
              (characteristicTreeAux n (G.kCliqueBranch C w c).coe
                (Subtype.val ⁻¹' adjKClique C w c)).Adj a' b'
          | none, none => False
        symm := ⟨by
          rintro (a | a) (b | b) h <;> try exact h
          obtain ⟨w, hw, c, hc, a', b', ha, hb, hadj⟩ := h
          exact ⟨w, hw, c, hc, b', a', hb, ha, hadj.symm⟩⟩
        loopless := ⟨by
          rintro (a | a) h
          · exact h
          · obtain ⟨w, hw, c, hc, a', b', ha, hb, hadj⟩ := h
            exact hadj.ne (branchEmbed_injective G C w c hw (ha.trans hb.symm))⟩ }

/-- The **$1$-characteristic tree** `G.characteristicTree C` of a graph `G` rooted at `C`. -/
noncomputable def characteristicTree {V : Type u} (G : SimpleGraph V) (C : Set V) :
    SimpleGraph (CharacteristicVertex C) :=
  characteristicTreeAux (Nat.card V) G C

/-- Definitional expansion of `SimpleGraph.characteristicTree`. -/
lemma characteristicTree_def (G : SimpleGraph V) (C : Set V) :
    G.characteristicTree C = characteristicTreeAux (Nat.card V) G C := rfl

private lemma eq_of_branchEmbed_eq_some {U : Type u} {G : SimpleGraph U} (hG : G.IsInductiveKTree k)
    {C : Set U} (hCcard : C.ncard = k) {w₁ c₁ w₂ c₂ : U}
    (hw₁ : w₁ ∈ G.kCliqueNeighbors C) (hc₁ : c₁ ∈ C)
    (hw₂ : w₂ ∈ G.kCliqueNeighbors C) (hc₂ : c₂ ∈ C)
    (u₁' : {u : ↥(G.kCliqueBranch C w₁ c₁).verts //
      u ∉ (Subtype.val ⁻¹' adjKClique C w₁ c₁ : Set ↥(G.kCliqueBranch C w₁ c₁).verts)})
    (a₂' : BranchCharVertex G C w₂ c₂)
    (heq : branchEmbed G C w₁ c₁ hw₁ (some u₁') = branchEmbed G C w₂ c₂ hw₂ a₂') :
    w₂ = w₁ ∧ c₂ = c₁ := by
  have := hG.finite
  have hu₁_tail : u₁'.1.1 ∈ (G.kCliqueBranch C w₁ c₁).verts \ adjKClique C w₁ c₁ :=
    ⟨u₁'.1.2, u₁'.2⟩
  have hmem2 : u₁'.1.1 ∈ G.kCliqueArm C w₂ := by
    cases a₂' with
    | none => injection heq with h'; exact Or.inl (congrArg Subtype.val h')
    | some z₂' =>
      injection heq with h'
      exact mem_kCliqueArm_of_mem_sdiff hc₂
        ((congrArg Subtype.val h' : u₁'.1.1 = z₂'.1.1) ▸ ⟨z₂'.1.2, z₂'.2⟩)
  have hw₂_eq : w₂ = w₁ := by_contra fun hne ↦ by
    have hdisj := hG.kCliqueArm_pairwiseDisjoint hCcard hw₂ hw₁ hne
    rw [Function.onFun, Set.disjoint_left] at hdisj
    exact hdisj hmem2 (mem_kCliqueArm_of_mem_sdiff hc₁ hu₁_tail)
  subst hw₂_eq; refine ⟨rfl, ?_⟩
  cases a₂' with
  | none => injection heq with h'; exact absurd (Or.inl (congrArg Subtype.val h')) u₁'.2
  | some z₂' =>
    injection heq with h'
    exact hG.eq_of_mem_kCliqueBranch_sdiff hCcard hw₂ hc₂ hc₁
      ((congrArg Subtype.val h' : u₁'.1.1 = z₂'.1.1) ▸ ⟨z₂'.1.2, z₂'.2⟩) hu₁_tail

private lemma eq_of_branchEmbed_none_eq {U : Type u} {G : SimpleGraph U} (hG : G.IsInductiveKTree k)
    {C : Set U} (hCcard : C.ncard = k) {w₁ c₁ w₂ c₂ : U}
    (hw₁ : w₁ ∈ G.kCliqueNeighbors C) (hw₂ : w₂ ∈ G.kCliqueNeighbors C) (hc₂ : c₂ ∈ C)
    (a₂' : BranchCharVertex G C w₂ c₂)
    (heq : branchEmbed G C w₁ c₁ hw₁ none = branchEmbed G C w₂ c₂ hw₂ a₂') :
    w₂ = w₁ ∧ a₂' = none := by
  have := hG.finite
  cases a₂' with
  | none => injection heq with h'; exact ⟨(congrArg Subtype.val h').symm, rfl⟩
  | some z₂' =>
    injection heq with h'; have hval : w₁ = z₂'.1.1 := congrArg Subtype.val h'
    exfalso; by_cases hne : w₂ = w₁
    · subst hne; exact z₂'.2 (Or.inl hval.symm)
    · have hdisj := hG.kCliqueArm_pairwiseDisjoint hCcard hw₂ hw₁ hne
      rw [Function.onFun, Set.disjoint_left] at hdisj
      exact hdisj (mem_kCliqueArm_of_mem_sdiff hc₂ (hval ▸ ⟨z₂'.1.2, z₂'.2⟩)) (Or.inl rfl)

private lemma branchEmbed_adj_iff (hG : G.IsInductiveKTree k) {C : Set V} (hCcard : C.ncard = k)
    {w c : V} (hw : w ∈ G.kCliqueNeighbors C) (hc : c ∈ C) (n : ℕ)
    (a' b' : BranchCharVertex G C w c) : (characteristicTreeAux (n + 1) G C).Adj
      (branchEmbed G C w c hw a') (branchEmbed G C w c hw b') ↔
      (characteristicTreeAux n (G.kCliqueBranch C w c).coe
        (Subtype.val ⁻¹' adjKClique C w c)).Adj a' b' := by
  obtain ⟨a, ha⟩ := branchEmbed_isSome a'; obtain ⟨b, hb⟩ := branchEmbed_isSome b'
  rw [ha, hb]; refine ⟨fun h ↦ ?_, fun h ↦ ⟨w, hw, c, hc, a', b', ha, hb, h⟩⟩
  obtain ⟨w₂, hw₂, c₂, hc₂, a₂', b₂', ha₂, hb₂, hadj₂⟩ := h
  have hex : w₂ = w ∧ c₂ = c := by
    cases a' with
    | some u' => exact eq_of_branchEmbed_eq_some hG hCcard hw hc hw₂ hc₂ u' a₂' (ha.trans ha₂.symm)
    | none => cases b' with
      | none =>
        have h1 := ha.symm.trans hb; injection h1 with hab; rw [hab] at ha₂
        exact False.elim (hadj₂.ne (branchEmbed_injective G C _ _ hw₂ (ha₂.trans hb₂.symm)))
      | some v' =>
        exact eq_of_branchEmbed_eq_some hG hCcard hw hc hw₂ hc₂ v' b₂' (hb.trans hb₂.symm)
  obtain ⟨rfl, rfl⟩ := hex
  rw [branchEmbed_injective G C _ _ hw₂ (ha.trans ha₂.symm),
    branchEmbed_injective G C _ _ hw₂ (hb.trans hb₂.symm)]; exact hadj₂

private def branchEmbedHom (hG : G.IsInductiveKTree k) {C : Set V} (hCcard : C.ncard = k)
    {w c : V} (hw : w ∈ G.kCliqueNeighbors C) (hc : c ∈ C) (n : ℕ) :
    (characteristicTreeAux n (G.kCliqueBranch C w c).coe
      (Subtype.val ⁻¹' adjKClique C w c)) →g characteristicTreeAux (n + 1) G C where
  toFun := branchEmbed G C w c hw
  map_rel' h := (branchEmbed_adj_iff hG hCcard hw hc n _ _).mpr h

private lemma adj_some_branchEmbed_some_iff {U : Type u} {G : SimpleGraph U}
    (hG : G.IsInductiveKTree k)
    {C : Set U} (hCcard : C.ncard = k) {w c : U}
    (hw : w ∈ G.kCliqueNeighbors C) (hc : c ∈ C) (n : ℕ)
    (u' : {u : ↥(G.kCliqueBranch C w c).verts //
      u ∉ (Subtype.val ⁻¹' adjKClique C w c : Set ↥(G.kCliqueBranch C w c).verts)})
    (v : {v : U // v ∉ C}) :
    (characteristicTreeAux (n + 1) G C).Adj (branchEmbed G C w c hw (some u')) (some v) ↔
      ∃ b' : BranchCharVertex G C w c, branchEmbed G C w c hw b' = some v ∧
        (characteristicTreeAux n (G.kCliqueBranch C w c).coe
          (Subtype.val ⁻¹' adjKClique C w c)).Adj (some u') b' := by
  refine ⟨fun h ↦ ?_,
    fun ⟨b', hb', hadj'⟩ ↦ hb' ▸ (branchEmbed_adj_iff hG hCcard hw hc n _ _).mpr hadj'⟩
  obtain ⟨w₂, hw₂, c₂, hc₂, a₂', b₂', ha₂, hb₂, hadj₂⟩ := h
  obtain ⟨rfl, rfl⟩ := eq_of_branchEmbed_eq_some hG hCcard hw hc hw₂ hc₂ u' a₂' ha₂.symm
  obtain h_eq := branchEmbed_injective G C w₂ c₂ hw₂ (ha₂.trans rfl :
    branchEmbed G C w₂ c₂ hw₂ a₂' = branchEmbed G C w₂ c₂ hw₂ (some u'))
  subst h_eq; exact ⟨b₂', hb₂, hadj₂⟩

private lemma liftWalk_branchEmbed {U : Type u} {G₀ : SimpleGraph U} (hG₀ : G₀.IsInductiveKTree k)
    {C₀ : Set U} (hC₀card : C₀.ncard = k) {w c : U}
    (hw : w ∈ G₀.kCliqueNeighbors C₀) (hc : c ∈ C₀) (n : ℕ)
    {x y : CharacteristicVertex C₀} (r : (characteristicTreeAux (n + 1) G₀ C₀).Walk x y)
    (hr_nd : r.support.Nodup) (hr_nn : ∀ z ∈ r.support, z ≠ none)
    {a' b' : BranchCharVertex G₀ C₀ w c}
    (ha' : branchEmbed G₀ C₀ w c hw a' = x) (hb' : branchEmbed G₀ C₀ w c hw b' = y) :
    ∃ r' : (characteristicTreeAux n (G₀.kCliqueBranch C₀ w c).coe
      (Subtype.val ⁻¹' adjKClique C₀ w c)).Walk a' b',
      (r'.map (branchEmbedHom hG₀ hC₀card hw hc n)).support = r.support ∧
      (r'.map (branchEmbedHom hG₀ hC₀card hw hc n)).edges = r.edges := by
  let T := characteristicTreeAux (n + 1) G₀ C₀; let fHom := branchEmbedHom hG₀ hC₀card hw hc n
  have hadj_cut : ∀ {x y : CharacteristicVertex C₀},
      x ∈ Set.range fHom → y ∉ Set.range fHom → y ≠ none → T.Adj x y → x = fHom none := by
    rintro x y ⟨a₁', rfl⟩ hy_out hy_nn hadj; cases y with
    | none => exact absurd rfl hy_nn
    | some y' => cases a₁' with
      | none => rfl
      | some z' =>
        obtain ⟨b₁', hb₁', _⟩ := (adj_some_branchEmbed_some_iff hG₀ hC₀card hw hc n z' y').mp hadj
        exact absurd ⟨b₁', hb₁'⟩ hy_out
  have hret : ∀ {x y : CharacteristicVertex C₀} (q : T.Walk x y),
      (∀ z ∈ q.support, z ≠ none) → x ∉ Set.range fHom → y ∈ Set.range fHom →
      fHom none ∈ q.support := by
    intro x y q; induction q with
    | nil => intro _ hx hy; exact absurd hy hx
    | @cons e₁ e₂ _ hadj_q q' ihq =>
      intro hq_nn hx hy; by_cases he₂ : e₂ ∈ Set.range fHom
      · exact (hadj_cut he₂ hx (hq_nn e₁ (Walk.start_mem_support _)) hadj_q.symm) ▸
          List.mem_cons_of_mem _ (Walk.start_mem_support _)
      · exact List.mem_cons_of_mem _ (ihq (fun z hz ↦ hq_nn z (List.mem_cons_of_mem _ hz)) he₂ hy)
  have hno_out : ∀ {x y : CharacteristicVertex C₀} (q : T.Walk x y), q.support.Nodup →
      (∀ z ∈ q.support, z ≠ none) → x ∈ Set.range fHom → y ∈ Set.range fHom →
      ∀ z ∈ q.support, z ∈ Set.range fHom := by
    intro x y q; induction q with
    | nil =>
      intro _ _ hx _ z hz
      simp only [Walk.support_nil, List.mem_singleton] at hz
      exact hz ▸ hx
    | @cons u₁ u₂ _ hadj_q q' ihq =>
      intro hnd hq_nn hu₁ hy z hz; rw [Walk.support_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hz with rfl | hz'; · exact hu₁
      · by_cases hu₂ : u₂ ∈ Set.range fHom
        · exact ihq hnd.2 (fun w' hw' ↦ hq_nn w' (List.mem_cons_of_mem _ hw')) hu₂ hy z hz'
        · exact absurd ((hadj_cut hu₁ hu₂ (hq_nn u₂ (List.mem_cons_of_mem _
            (Walk.start_mem_support _))) hadj_q) ▸
            hret q' (fun w' hw' ↦ hq_nn w' (List.mem_cons_of_mem _ hw')) hu₂ hy) hnd.1
  have hall_in := hno_out r hr_nd hr_nn ⟨a', ha'⟩ ⟨b', hb'⟩
  clear hno_out hret hadj_cut hr_nd hr_nn; change fHom a' = x at ha'; change fHom b' = y at hb'
  induction r generalizing a' b' with
  | nil =>
    have hab' : a' = b' := branchEmbed_injective G₀ C₀ w c hw (ha'.trans hb'.symm)
    subst hab'; subst ha'; exact ⟨.nil, rfl, rfl⟩
  | @cons u₁ u₂ _ hadj_r r' ihr =>
    obtain ⟨c', hc'⟩ := hall_in u₂ (List.mem_cons_of_mem _ (Walk.start_mem_support _))
    obtain ⟨r_br, hsupp, hedges⟩ := ihr (fun z hz ↦ hall_in z (List.mem_cons_of_mem _ hz)) hc' hb'
    have hadj_ac : T.Adj (fHom a') (fHom c') := by rw [ha', hc']; exact hadj_r
    refine ⟨.cons ((branchEmbed_adj_iff hG₀ hC₀card hw hc n a' c').mp hadj_ac) r_br,
      by simp only [fHom, Walk.map_cons, Walk.support_cons, hsupp, ha'], ?_⟩
    simp only [Walk.map_cons, Walk.edges_cons, hedges, List.cons.injEq, and_true]
    change Sym2.map fHom s(a', c') = s(u₁, u₂); rw [Sym2.map_mk]; simp only [Sym2.eq_iff]
    exact Or.inl ⟨ha', hc'⟩

private lemma branch_ind_data {U : Type u} {G : SimpleGraph U} (hG : G.IsInductiveKTree k)
    {C : Set U} (hC : G.IsClique C) (hCcard : C.ncard = k)
    {w c : U} (hw : w ∈ G.kCliqueNeighbors C) (hc : c ∈ C) :
    (G.kCliqueBranch C w c).coe.IsInductiveKTree k ∧
      (G.kCliqueBranch C w c).coe.IsClique (Subtype.val ⁻¹' adjKClique C w c) ∧
      (Subtype.val ⁻¹' adjKClique C w c : Set ↥(G.kCliqueBranch C w c).verts).ncard = k ∧
      Nat.card (G.kCliqueBranch C w c).verts < Nat.card U := by
  have := hG.finite; have hB := hG.isSubKTree_kCliqueBranch hC hCcard hw hc
  refine ⟨hB, fun a ha b hb hab ↦ (hB.isInduced hG) a.2 b.2
      (isClique_adjKClique hw c ha hb (Subtype.val_injective.ne_iff.mpr hab)),
    (ncard_preimage_val (adjKClique_subset_verts_kCliqueBranch G C w c)).trans
      (ncard_adjKClique (Set.toFinite C) hCcard hw hc), ?_⟩
  have hlt := Set.ncard_lt_ncard
    (ssubset_of_subset_of_ne (Set.subset_univ (G.kCliqueBranch C w c).verts) fun heq ↦
      (hG.kCliqueBranch_sdiff_spec hCcard hw hc).1 (heq.symm ▸ Set.mem_univ c))
    Set.finite_univ
  rwa [← Nat.card_coe_set_eq, Set.ncard_univ] at hlt

private lemma isSubtree_top_induce_of_reachable {U : Type*} {T : SimpleGraph U}
    (hT : T.IsTree) {S : Set U} {r : U} (hr : r ∈ S)
    (hreach : ∀ x : ((⊤ : T.Subgraph).induce S).verts,
      ((⊤ : T.Subgraph).induce S).coe.Reachable ⟨r, hr⟩ x) :
    ((⊤ : T.Subgraph).induce S).IsSubtree := by
  have : Nonempty ((⊤ : T.Subgraph).induce S).verts := ⟨⟨r, hr⟩⟩; rw [Subgraph.isSubtree_iff]
  exact ⟨⟨⟨fun x y ↦ (hreach x).symm.trans (hreach y)⟩⟩, fun _ p hp ↦
    hT.isAcyclic (p.map ((⊤ : T.Subgraph).induce S).hom) (hp.map Subtype.val_injective)⟩

private def liftWalk_top_induce {U : Type*} {T : SimpleGraph U} {S : Set U}
    {a b : U} (q : T.Walk a b) (hq : ∀ z ∈ q.support, z ∈ S) :
    Σ' (ha : a ∈ S) (hb : b ∈ S), ((⊤ : T.Subgraph).induce S).coe.Walk ⟨a, ha⟩ ⟨b, hb⟩ :=
  match q with
  | .nil => have ha := hq _ (Walk.start_mem_support _); ⟨ha, ha, .nil⟩
  | .cons hadj r =>
    have ha := hq _ (Walk.start_mem_support _)
    have ⟨hb, hc, r'⟩ := liftWalk_top_induce r fun z hz ↦ hq z (List.mem_cons_of_mem _ hz)
    ⟨ha, hc, .cons ⟨ha, hb, hadj⟩ r'⟩

private lemma IsTree.mem_verts_of_mem_uniquePath {U : Type*} {T : SimpleGraph U}
    (hT : T.IsTree) {S : T.Subgraph} (hS : S.IsSubtree)
    {a b : U} (ha : a ∈ S.verts) (hb : b ∈ S.verts)
    {z : U} (hz : z ∈ (hT.uniquePath a b).support) : z ∈ S.verts := by
  classical
  obtain ⟨p⟩ := hS.connected ⟨a, ha⟩ ⟨b, hb⟩
  have huniq := hT.uniquePath_eq_of_isPath (p.bypass_isPath.map (f := S.hom) Subtype.val_injective)
  change z ∈ (hT.uniquePath (S.hom ⟨a, ha⟩) (S.hom ⟨b, hb⟩)).support at hz
  rw [← huniq, Walk.support_map, List.mem_map] at hz; obtain ⟨w, _, rfl⟩ := hz; exact w.2

private lemma mem_kCliqueArm_of_branchEmbed {U : Type u} {G₀ : SimpleGraph U}
    {C₀ : Set U} {w c : U} (hw : w ∈ G₀.kCliqueNeighbors C₀) (hc : c ∈ C₀)
    {b' : BranchCharVertex G₀ C₀ w c} {u : {u : U // u ∉ C₀}}
    (hb : branchEmbed G₀ C₀ w c hw b' = some u) : u.1 ∈ G₀.kCliqueArm C₀ w := by
  cases b' with
  | none => injection hb with h; exact Or.inl (congrArg Subtype.val h).symm
  | some z' => injection hb with h
               exact mem_kCliqueArm_of_mem_sdiff hc ((congrArg Subtype.val h).symm ▸ ⟨z'.1.2, z'.2⟩)

private lemma step_kCliqueArm_of_adj {U : Type u} {G₀ : SimpleGraph U} (hG₀ : G₀.IsInductiveKTree k)
    {C₀ : Set U} (hC₀card : C₀.ncard = k) {w : U} (hw : w ∈ G₀.kCliqueNeighbors C₀) (n : ℕ)
    {u₁ u₂ : {u : U // u ∉ C₀}}
    (hadj : (characteristicTreeAux (n + 1) G₀ C₀).Adj (some u₁) (some u₂))
    (hu₁ : u₁.1 ∈ G₀.kCliqueArm C₀ w) : u₂.1 ∈ G₀.kCliqueArm C₀ w := by
  rcases hu₁ with hu₁w | hu₁u
  · obtain ⟨w₂, hw₂, c₂, hc₂, a₂', b₂', ha₂, hb₂, _⟩ := hadj
    obtain ⟨rfl, _⟩ := eq_of_branchEmbed_none_eq hG₀ hC₀card (c₁ := c₂) hw hw₂ hc₂ a₂'
      ((congrArg some (Subtype.ext hu₁w.symm) : (some ⟨w, hw.1⟩ : CharacteristicVertex C₀) =
        some u₁).trans ha₂.symm)
    exact mem_kCliqueArm_of_branchEmbed hw₂ hc₂ hb₂
  · simp only [Set.mem_iUnion] at hu₁u; obtain ⟨c, hc, hu₁_tail⟩ := hu₁u
    obtain ⟨b', hb', _⟩ := (adj_some_branchEmbed_some_iff hG₀ hC₀card hw hc n
      ⟨⟨u₁.1, hu₁_tail.1⟩, hu₁_tail.2⟩ u₂).mp hadj
    exact mem_kCliqueArm_of_branchEmbed hw hc hb'

private lemma not_adj_none_of_mem_branchTail {U : Type u} {G₀ : SimpleGraph U}
    (hG₀ : G₀.IsInductiveKTree k)
    {C₀ : Set U} (hC₀card : C₀.ncard = k) {w c : U} (hw : w ∈ G₀.kCliqueNeighbors C₀)
    (hc : c ∈ C₀) (n : ℕ) {v : {v : U // v ∉ C₀}}
    (hv_tail : v.1 ∈ (G₀.kCliqueBranch C₀ w c).verts \ adjKClique C₀ w c) :
    ¬ (characteristicTreeAux (n + 1) G₀ C₀).Adj (some v) none := fun hadj ↦ by
  have hdisj := hG₀.kCliqueArm_pairwiseDisjoint hC₀card (hadj : v.1 ∈ G₀.kCliqueNeighbors C₀) hw
    (fun hvw ↦ notMem_insert_of_mem_kCliqueBranch_sdiff hv_tail (hvw ▸ Set.mem_insert v.1 C₀))
  rw [Function.onFun, Set.disjoint_left] at hdisj
  exact hdisj (Or.inl rfl) (mem_kCliqueArm_of_mem_sdiff hc hv_tail)

private lemma walk_none_free_kCliqueArm {U : Type u} {G₀ : SimpleGraph U}
    (hG₀ : G₀.IsInductiveKTree k)
    {C₀ : Set U} (hC₀card : C₀.ncard = k) {w : U} (hw : w ∈ G₀.kCliqueNeighbors C₀) (n : ℕ)
    {a b : CharacteristicVertex C₀} (q : (characteristicTreeAux (n + 1) G₀ C₀).Walk a b)
    (hq_nn : ∀ z ∈ q.support, z ≠ none) {u₁ u₂ : {u : U // u ∉ C₀}}
    (ha : a = some u₁) (hb : b = some u₂) (hu₁ : u₁.1 ∈ G₀.kCliqueArm C₀ w) :
    u₂.1 ∈ G₀.kCliqueArm C₀ w := by
  induction q generalizing u₁ with
  | nil => subst ha; injection hb with h; exact h ▸ hu₁
  | @cons e₁ e₂ _ hadj q' ihq =>
    subst ha; cases e₂ with
    | none => exact absurd rfl (hq_nn none (List.mem_cons_of_mem _ (Walk.start_mem_support _)))
    | some u' =>
      exact ihq (u₁ := u') (fun z hz ↦ hq_nn z (List.mem_cons_of_mem _ hz))
        rfl hb (step_kCliqueArm_of_adj hG₀ hC₀card hw n hadj hu₁)

private lemma uniquePath_none_some_first_step {U : Type u} {G₀ : SimpleGraph U}
    (hG₀ : G₀.IsInductiveKTree k) {C₀ : Set U} (hC₀card : C₀.ncard = k) (n : ℕ)
    (hT : (characteristicTreeAux (n + 1) G₀ C₀).IsTree) {w : U} (hw : w ∈ G₀.kCliqueNeighbors C₀)
    {u : {u : U // u ∉ C₀}} (hu : u.1 ∈ G₀.kCliqueArm C₀ w) :
    ∃ q₁ : (characteristicTreeAux (n + 1) G₀ C₀).Walk (some ⟨w, hw.1⟩) (some u),
      hT.uniquePath none (some u) =
        Walk.cons (show (characteristicTreeAux (n + 1) G₀ C₀).Adj none (some ⟨w, hw.1⟩) from hw)
          q₁ := by
  have hq_path := hT.uniquePath_isPath none (some u)
  cases hq : hT.uniquePath none (some u) with
  | @cons _ y₁ _ hadj₁ q₁ =>
    cases y₁ with
    | none => exact False.elim hadj₁
    | some w₁ =>
      have hw₁_nb : w₁.1 ∈ G₀.kCliqueNeighbors C₀ := hadj₁
      have hu_w₁ := walk_none_free_kCliqueArm hG₀ hC₀card hw₁_nb n q₁
        (fun z hz hzn ↦ ((Walk.cons_isPath_iff _ _).mp (hq ▸ hq_path)).2 (hzn ▸ hz))
        rfl rfl (Or.inl rfl)
      have hw₁_eq : w₁ = ⟨w, hw.1⟩ := Subtype.ext (by_contra fun hne ↦ by
        have hdisj := hG₀.kCliqueArm_pairwiseDisjoint hC₀card hw₁_nb hw hne
        rw [Function.onFun, Set.disjoint_left] at hdisj; exact @hdisj u.1 hu_w₁ hu)
      subst hw₁_eq; exact ⟨q₁, rfl⟩

private theorem isTree_characteristicTreeAux :
    ∀ (n : ℕ) {U : Type u} (G₀ : SimpleGraph U), G₀.IsInductiveKTree k →
      ∀ {C₀ : Set U}, G₀.IsClique C₀ → C₀.ncard = k →
      Nat.card U ≤ n → (characteristicTreeAux n G₀ C₀).IsTree
  | 0, _, _, hG₀, _, _, _, _ => by have := hG₀.one_le; have := hG₀.le_card; omega
  | n + 1, U, G₀, hG₀, C₀, hC₀, hC₀card, hlen => by
    classical
    have := hG₀.finite; let T := characteristicTreeAux (n + 1) G₀ C₀
    have hconn : T.Preconnected := by
      suffices h0 : ∀ x : CharacteristicVertex C₀, T.Reachable none x from
        fun x y ↦ (h0 x).symm.trans (h0 y)
      rintro (rfl | v); · exact Reachable.refl none
      · obtain ⟨w, hw, c, hc, hvw | hv_tail⟩ :=
          hG₀.exists_kCliqueBranch_of_notMem hC₀ hC₀card v.2
        · exact (show T.Adj none (some v) from by
            change v.1 ∈ G₀.kCliqueNeighbors C₀; rwa [hvw]).reachable
        · obtain ⟨hGBr, hCBr, hCBr_card, _⟩ := branch_ind_data hG₀ hC₀ hC₀card hw hc
          obtain ⟨p'⟩ := (isTree_characteristicTreeAux n _ hGBr hCBr hCBr_card (by omega)).1
            none (some ⟨⟨v.1, hv_tail.1⟩, hv_tail.2⟩)
          exact (show T.Adj none (some ⟨w, hw.1⟩) from hw).reachable.trans
            ⟨p'.map (branchEmbedHom hG₀ hC₀card hw hc n)⟩
    refine ⟨⟨hconn⟩, fun v p hp ↦ ?_⟩
    by_cases hnone : none ∈ p.support
    · have hp' : (p.rotate none hnone).IsCycle := hp.rotate hnone
      generalize hp'_eq : p.rotate none hnone = p' at hp'
      have hlen3 : 3 ≤ p'.length := hp'.three_le_length
      cases p' with
      | nil => simp at hlen3
      | @cons _ x₁ _ hadj₁ p₁ =>
        cases x₁ with
        | none => exact T.loopless.irrefl none hadj₁
        | some w =>
          have hw_nb : w.1 ∈ G₀.kCliqueNeighbors C₀ := hadj₁
          have hreach_w : ∀ {a b : CharacteristicVertex C₀} (q : T.Walk a b), b = none →
              ∀ u : {u : U // u ∉ C₀}, a = some u → u.1 ∈ G₀.kCliqueArm C₀ w.1 →
              some w ∈ q.support := by
            intro a b q hb u ha hu; induction q generalizing u with
            | nil => subst hb; cases ha
            | @cons _ y _ hadj q' ih_q =>
              subst hb; subst ha; cases y with
              | none =>
                have huw : u = w := Subtype.ext (hu.resolve_right fun huu ↦ by
                  simp only [Set.mem_iUnion] at huu; obtain ⟨c, hc, hu_tail⟩ := huu
                  exact not_adj_none_of_mem_branchTail hG₀ hC₀card hw_nb hc n hu_tail hadj)
                exact huw ▸ Walk.start_mem_support _
              | some u₂ =>
                exact List.mem_cons_of_mem _
                  (ih_q (u := u₂) rfl rfl (step_kCliqueArm_of_adj hG₀ hC₀card hw_nb n hadj hu))
          have hnd := hp'.support_nodup; rw [Walk.support_cons, List.tail_cons] at hnd
          cases p₁ with
          | @cons _ y₁ _ hadj₁₂ p₂ =>
            rw [Walk.support_cons, List.nodup_cons] at hnd
            cases y₁ with
            | none => cases p₂ with
              | nil => simp at hlen3
              | cons _ _ => exact (List.nodup_cons.mp hnd.2).1 (Walk.end_mem_support _)
            | some u₁ => exact hnd.1 (hreach_w p₂ rfl u₁ rfl
                (step_kCliqueArm_of_adj hG₀ hC₀card hw_nb n hadj₁₂ (Or.inl rfl)))
    · cases hp_eq : p with
      | nil => exact absurd hp.three_le_length (by rw [hp_eq]; simp)
      | @cons _ b _ hadj₀ q₀ =>
        cases v with
        | none => rw [hp_eq] at hnone; exact hnone (Walk.start_mem_support _)
        | some u₀ => cases b with
          | none =>
            rw [hp_eq] at hnone; exact hnone (List.mem_cons_of_mem _ (Walk.start_mem_support _))
          | some v₀ =>
            obtain ⟨w, hw, c, hc, a₀', b₀', ha₀, hb₀, hadj_ab⟩ :=
              (hadj₀ : T.Adj (some u₀) (some v₀))
            obtain ⟨hGBr, hCBr, hCBr_card, _⟩ := branch_ind_data hG₀ hC₀ hC₀card hw hc
            have hTBr := isTree_characteristicTreeAux n _ hGBr hCBr hCBr_card (by omega)
            let fHom := branchEmbedHom hG₀ hC₀card hw hc n
            obtain ⟨q_br, hsupp_q, hedges_q⟩ := liftWalk_branchEmbed hG₀ hC₀card hw hc n q₀
              (by have h1 := hp.support_nodup; rw [hp_eq] at h1; exact h1)
              (fun z hz hzn ↦ hnone (hp_eq ▸ List.mem_cons_of_mem _ (hzn ▸ hz))) hb₀ ha₀
            let p_br := Walk.cons hadj_ab q_br
            have hp_edges : (p_br.map fHom).edges = p.edges := by
              rw [show p.edges = s(some u₀, some v₀) :: q₀.edges by rw [hp_eq]; rfl]
              simp only [fHom, p_br, Walk.map_cons, Walk.edges_cons, hedges_q, List.cons.injEq,
                and_true]
              change Sym2.map fHom s(a₀', b₀') = s(some u₀, some v₀)
              rw [Sym2.map_mk]; simp only [Sym2.eq_iff]; exact Or.inl ⟨ha₀, hb₀⟩
            have hp_supp : (p_br.map fHom).support = p.support := by
              rw [show p.support = some u₀ :: q₀.support by rw [hp_eq]; rfl]
              change G₀.branchEmbed C₀ w c hw a₀' :: (Walk.map fHom q_br).support = _
              rw [hsupp_q, ha₀]
            refine hTBr.2 p_br ?_; rw [Walk.isCycle_def]
            refine ⟨⟨(Walk.edges_map fHom p_br ▸ hp_edges ▸ hp.edges_nodup).of_map _⟩,
              fun h ↦ by simp [p_br] at h,
              (List.map_tail ▸ Walk.support_map fHom p_br ▸ hp_supp ▸ hp.support_nodup).of_map _⟩

/-- **Tree structure of `G.characteristicTree C`**: for any $k$-tree `G` and $k$-clique `C`,
`G.characteristicTree C` is a tree. -/
theorem IsInductiveKTree.isTree_characteristicTree (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k) : (G.characteristicTree C).IsTree :=
  isTree_characteristicTreeAux (Nat.card V) G hG hC hCcard le_rfl

/-- The degree of the root `none` in `G.characteristicTree C` equals `G.kCliqueDegree C`. -/
theorem IsInductiveKTree.ncard_neighborSet_characteristicTree_none (hG : G.IsInductiveKTree k)
    (C : Set V) :
    ((G.characteristicTree C).neighborSet none).ncard = G.kCliqueDegree C := by
  have := hG.finite; have hk1 := hG.one_le; have hcard := hG.le_card
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.card V ≠ 0)
  rw [characteristicTree_def, hm]
  have heq : (characteristicTreeAux (m + 1) G C).neighborSet none =
      (fun v : {v : V // v ∉ C} ↦ (some v : CharacteristicVertex C)) ''
        {v : {v : V // v ∉ C} | v.1 ∈ G.kCliqueNeighbors C} := by
    ext x; cases x <;> simp [mem_neighborSet, characteristicTreeAux]
  have himg : Subtype.val '' {v : {v : V // v ∉ C} | v.1 ∈ G.kCliqueNeighbors C} =
      G.kCliqueNeighbors C := by
    ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.1, h⟩⟩
  rw [heq, Set.ncard_image_of_injective _ (Option.some_injective _),
    ← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
    ncard_kCliqueNeighbors_eq_kCliqueDegree]

private lemma kCliqueNeighbors_preimage_eq_filter {U : Type*} {G : SimpleGraph U}
    (B : G.Subgraph) (hBind : B.IsInduced) (S : Set U) (hSB : S ⊆ B.verts) :
    Subtype.val '' (B.coe.kCliqueNeighbors (Subtype.val ⁻¹' S : Set B.verts)) =
      {y ∈ G.kCliqueNeighbors S | y ∈ B.verts} := by
  ext y; simp only [mem_kCliqueNeighbors_iff, Set.mem_image, Subtype.exists, Set.mem_preimage,
    Set.mem_ofPred]
  refine ⟨fun ⟨w, hwB, ⟨hwS, hcl⟩, hwy⟩ ↦ ⟨⟨hwy ▸ hwS, fun a ha b hb hab ↦ ?_⟩, hwy ▸ hwB⟩,
    fun ⟨⟨hyS, hcl⟩, hyB⟩ ↦ ⟨y, hyB, ⟨hyS, fun a ha b hb hab ↦
      hBind a.2 b.2 (hcl (ha.elim (fun h ↦ h ▸ Or.inl rfl) Or.inr)
        (hb.elim (fun h ↦ h ▸ Or.inl rfl) Or.inr) (Subtype.val_injective.ne hab))⟩, rfl⟩⟩
  subst hwy
  have ha' : (⟨a, ha.elim (fun h ↦ h ▸ hwB) (fun h ↦ hSB h)⟩ : ↥B.verts) ∈
      insert ⟨w, hwB⟩ (Subtype.val ⁻¹' S) := ha.elim (fun h ↦ Or.inl (Subtype.ext h)) Or.inr
  have hb' : (⟨b, hb.elim (fun h ↦ h ▸ hwB) (fun h ↦ hSB h)⟩ : ↥B.verts) ∈
      insert ⟨w, hwB⟩ (Subtype.val ⁻¹' S) := hb.elim (fun h ↦ Or.inl (Subtype.ext h)) Or.inr
  exact B.adj_sub (hcl ha' hb' (fun h ↦ hab (congrArg Subtype.val h)))

private lemma exists_clique_of_neighborSet_ncard_eq_two :
    ∀ (n : ℕ) {U : Type u} (G₀ : SimpleGraph U), G₀.IsInductiveKTree k →
      ∀ {C₀ : Set U}, G₀.IsClique C₀ → C₀.ncard = k → Nat.card U ≤ n →
      ∀ (v : {v : U // v ∉ C₀}), ((characteristicTreeAux n G₀ C₀).neighborSet (some v)).ncard = 2 →
      ∃ K : Set U, G₀.IsClique K ∧ K.ncard = k ∧ v.1 ∈ K ∧ G₀.kCliqueDegree K = 2
  | 0, _, _, hG₀, _, _, _, _, _, _ => by have := hG₀.one_le; have := hG₀.le_card; omega
  | n + 1, U, G₀, hG₀, C₀, hC₀, hC₀card, hlen, v, hdeg2 => by
    classical
    have := hG₀.finite; let T := characteristicTreeAux (n + 1) G₀ C₀
    obtain ⟨w, hw, c, hc, hvw | hv_tail⟩ := hG₀.exists_kCliqueBranch_of_notMem hC₀ hC₀card v.2
    · have hv_nb : v.1 ∈ G₀.kCliqueNeighbors C₀ := hvw ▸ hw
      have hn_ne : n ≠ 0 := by
        have := hG₀.one_le
        have hlt := Set.ncard_lt_ncard (ssubset_of_subset_of_ne (Set.subset_univ C₀) fun heq ↦
          v.2 (heq ▸ Set.mem_univ v.1)) Set.finite_univ
        rw [hC₀card, Set.ncard_univ] at hlt; omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
      have hdiff1 : (T.neighborSet (some v) \ {none}).ncard = 1 := by
        have := Set.ncard_sdiff_singleton_add_one
          (show none ∈ T.neighborSet (some v) from hv_nb) (Set.toFinite _)
        change (T.neighborSet (some v)).ncard = 2 at hdeg2; omega
      obtain ⟨u₀, hu₀_eq⟩ := Set.ncard_eq_one.mp hdiff1
      have hu₀_mem : u₀ ∈ T.neighborSet (some v) \ {none} := hu₀_eq ▸ Set.mem_singleton u₀
      obtain ⟨z₀, rfl⟩ : ∃ z₀ : {v : U // v ∉ C₀}, u₀ = some z₀ := by
        cases h : u₀ with | none => exact absurd h hu₀_mem.2 | some z₀ => exact ⟨z₀, rfl⟩
      obtain ⟨w₂, hw₂, d₀, hd₀, a', b', ha', hb', hadj'⟩ := (hu₀_mem.1 : T.Adj (some v) (some z₀))
      obtain ⟨rfl, rfl⟩ := eq_of_branchEmbed_none_eq hG₀ hC₀card (c₁ := d₀) hv_nb hw₂ hd₀ a'
        ha'.symm
      let B := G₀.kCliqueBranch C₀ v.1 d₀; let S := adjKClique C₀ v.1 d₀
      have hsub_card : (B.coe.kCliqueNeighbors (Subtype.val ⁻¹' S)).ncard = 1 := by
        refine (Set.ncard_eq_one (s := B.coe.kCliqueNeighbors _)).mpr ?_
        cases b' with
        | none => exact False.elim hadj'
        | some z₀' =>
          refine ⟨z₀', Set.eq_singleton_iff_unique_mem.mpr ⟨hadj', fun y' hy' ↦ ?_⟩⟩
          have hym : branchEmbed G₀ C₀ v.1 d₀ hv_nb (some ⟨y', hy'.1⟩) ∈
              T.neighborSet (some v) \ {none} := by
            refine ⟨?_, by intro h; cases h⟩
            have hnv : branchEmbed G₀ C₀ v.1 d₀ hv_nb none = some v :=
              congrArg some (Subtype.ext rfl)
            rw [mem_neighborSet, ← hnv]
            exact (branchEmbed_adj_iff hG₀ hC₀card hv_nb hd₀ (m + 1) _ _).mpr hy'
          have h1 := branchEmbed_injective G₀ C₀ v.1 d₀ hv_nb
            ((Set.mem_singleton_iff.mp (hu₀_eq ▸ hym)).trans hb'.symm)
          injection h1 with h2; exact congrArg Subtype.val h2
      have himg : Subtype.val '' (B.coe.kCliqueNeighbors (Subtype.val ⁻¹' S)) =
          G₀.kCliqueNeighbors S \ {d₀} := by
        rw [kCliqueNeighbors_preimage_eq_filter B
          ((hG₀.isSubKTree_kCliqueBranch hC₀ hC₀card hv_nb hd₀).isInduced hG₀) S
          (adjKClique_subset_verts_kCliqueBranch _ _ _ _)]
        ext y; simp only [Set.mem_ofPred, Set.mem_sdiff, Set.mem_singleton_iff]
        refine ⟨fun ⟨hyS, hyB⟩ ↦ ⟨hyS, fun hyd ↦
            (hG₀.kCliqueBranch_sdiff_spec hC₀card hv_nb hd₀).1 (by subst hyd; exact hyB)⟩,
          fun ⟨hyS, hyd⟩ ↦ ⟨hyS, ?_⟩⟩
        have hyS' : y ∈ (insert v.1 C₀)ᶜ := fun h ↦
          h.elim (fun hy ↦ hyS.1 (Or.inl hy)) fun hyC ↦ hyS.1 (Or.inr ⟨hyC, hyd⟩)
        exact Or.inr ⟨hyS', fun z hz ↦ ⟨y, hyS', Reachable.refl _,
          hyS.2 (Or.inl rfl) (Or.inr hz) (fun hyz ↦ hyS.1 (hyz ▸ hz))⟩⟩
      have hd_mem : d₀ ∈ G₀.kCliqueNeighbors S := by
        refine ⟨fun hdS ↦ hdS.elim (fun hdv ↦ hv_nb.1 (hdv ▸ hd₀)) fun h ↦ h.2 rfl, ?_⟩
        have hins : insert d₀ S = insert v.1 C₀ := by
          ext a; simp only [S, adjKClique_def, Set.mem_insert_iff, Set.mem_sdiff,
            Set.mem_singleton_iff]
          by_cases had : a = d₀ <;> by_cases hav : a = v.1 <;> by_cases haC : a ∈ C₀ <;>
            simp [had, hav, haC, hd₀]
        rw [hins]; exact hv_nb.2
      have h1 := Set.ncard_sdiff_singleton_add_one hd_mem (Set.toFinite _)
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, hsub_card,
        ncard_kCliqueNeighbors_eq_kCliqueDegree] at h1
      exact ⟨S, isClique_adjKClique hv_nb d₀,
        ncard_adjKClique (Set.toFinite C₀) hC₀card hv_nb hd₀, Or.inl rfl, by omega⟩
    · obtain ⟨hGBr, hCBr, hCBr_card, hlt⟩ := branch_ind_data hG₀ hC₀ hC₀card hw hc
      let GBr := G₀.kCliqueBranch C₀ w c; let CBr := BranchAdj G₀ C₀ w c
      let v' : {u : ↥GBr.verts // u ∉ CBr} := ⟨⟨v.1, hv_tail.1⟩, hv_tail.2⟩
      have hnb_img : T.neighborSet (some v) = branchEmbed G₀ C₀ w c hw ''
          ((characteristicTreeAux n GBr.coe CBr).neighborSet (some v')) := by
        ext x; simp only [mem_neighborSet, Set.mem_image]
        refine ⟨fun hadj ↦ ?_, fun ⟨y', hy', hyx⟩ ↦ hyx ▸
          (branchEmbed_adj_iff hG₀ hC₀card hw hc n (some v') y').mpr hy'⟩
        cases x with
        | none =>
          exact False.elim (not_adj_none_of_mem_branchTail hG₀ hC₀card hw hc n hv_tail hadj)
        | some u =>
          obtain ⟨b', hb', hadj'⟩ :=
            (adj_some_branchEmbed_some_iff hG₀ hC₀card hw hc n v' u).mp hadj
          exact ⟨b', hadj', hb'⟩
      rw [hnb_img, Set.ncard_image_of_injective _ (branchEmbed_injective G₀ C₀ w c hw)] at hdeg2
      obtain ⟨K', hK', hK'card, hv'K', hdegK'⟩ := exists_clique_of_neighborSet_ncard_eq_two
        n GBr.coe hGBr hCBr hCBr_card (by dsimp only [GBr]; omega) v' hdeg2
      have hnb_K : Subtype.val '' (GBr.coe.kCliqueNeighbors (Subtype.val ⁻¹' (Subtype.val ''
          K'))) = G₀.kCliqueNeighbors (Subtype.val '' K') := by
        rw [kCliqueNeighbors_preimage_eq_filter GBr
          ((hG₀.isSubKTree_kCliqueBranch hC₀ hC₀card hw hc).isInduced hG₀)
          (Subtype.val '' K') (Subtype.coe_image_subset _ _)]
        ext y; simp only [Set.mem_ofPred, and_iff_left_iff_imp]; exact fun ⟨hyK, hcl⟩ ↦
          ((hG₀.kCliqueBranch_sdiff_spec hC₀card hw hc).2 v.1 hv_tail).2
            (hcl (Or.inl rfl) (Or.inr ⟨v', hv'K', rfl⟩)
              (fun hyv ↦ hyK (hyv ▸ ⟨v', hv'K', rfl⟩))).symm
      rw [Set.preimage_image_eq _ Subtype.val_injective] at hnb_K
      refine ⟨Subtype.val '' K',
        fun _ ⟨a, ha, hax⟩ _ ⟨b, hb, hbx⟩ hab ↦ by
          subst hax hbx; exact GBr.adj_sub (hK' ha hb (Subtype.val_injective.ne_iff.mp hab)),
        (Set.ncard_image_of_injective _ Subtype.val_injective).trans hK'card, ⟨v', hv'K', rfl⟩, ?_⟩
      rw [← ncard_kCliqueNeighbors_eq_kCliqueDegree, ← hnb_K,
        Set.ncard_image_of_injective _ Subtype.val_injective,
        ncard_kCliqueNeighbors_eq_kCliqueDegree, hdegK']

/-- If `G` has no $k$-clique of $k$-clique degree `2`, then `G.characteristicTree C` is
series-reduced: no non-root vertex has degree `2`. -/
theorem IsInductiveKTree.ncard_neighborSet_characteristicTree_some_ne_two
    (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k)
    (hdeg : ∀ K : Set V, G.IsClique K → K.ncard = k → G.kCliqueDegree K ≠ 2)
    (v : {v : V // v ∉ C}) :
    ((G.characteristicTree C).neighborSet (some v)).ncard ≠ 2 := fun h2 ↦ by
  rw [characteristicTree_def] at h2; obtain ⟨K, hK, hKcard, _, hdegK⟩ :=
    exists_clique_of_neighborSet_ncard_eq_two (Nat.card V) G hG hC hCcard le_rfl v h2
  exact hdeg K hK hKcard hdegK

private abbrev vertsToChar {U : Type u} (C S : Set U) : Set (CharacteristicVertex C) :=
  insert none (some '' {v : {v : U // v ∉ C} | v.1 ∈ S})

private abbrev vertsFromChar {U : Type u} (C : Set U) (S' : Set (CharacteristicVertex C)) :
    Set U :=
  C ∪ {v : U | ∃ hv : v ∉ C, some ⟨v, hv⟩ ∈ S'}

private lemma isSubKTree_induce_biUnion {U : Type*} {G : SimpleGraph U} {k : ℕ}
    (hG : G.IsInductiveKTree k) {I : Set U} (hIfin : I.Finite) {A₀ : Set U} (F K : U → Set U)
    (hA₀ : ((⊤ : G.Subgraph).induce A₀).IsSubKTree k)
    (hK : ∀ i ∈ I, G.IsClique (K i) ∧ (K i).ncard = k ∧ K i ⊆ A₀)
    (hF : ∀ i ∈ I, ((⊤ : G.Subgraph).induce (K i ∪ F i)).IsSubKTree k)
    (hcl : ∀ i ∈ I, ∀ x ∈ F i \ K i, ∀ y ∈ A₀ ∪ ⋃ j ∈ I \ {i}, F j, G.Adj x y → y ∈ K i) :
    ((⊤ : G.Subgraph).induce (A₀ ∪ ⋃ i ∈ I, F i)).IsSubKTree k := by
  classical
  suffices h : ∀ (m : ℕ) (J : Set U), J ⊆ I → J.ncard ≤ m →
      ((⊤ : G.Subgraph).induce (A₀ ∪ ⋃ i ∈ J, F i)).IsSubKTree k from
    h I.ncard I Set.Subset.rfl le_rfl
  intro m; induction m with
  | zero => intro J hJI hlen
            have hJ : J = ∅ := (Set.ncard_eq_zero (hs := hIfin.subset hJI)).mp (by omega)
            subst hJ; simpa using hA₀
  | succ m ih =>
    intro J hJI hlen; by_cases hJ : J = ∅; · subst hJ; simpa using hA₀
    obtain ⟨i, hiJ⟩ := Set.nonempty_iff_ne_empty.mpr hJ
    obtain ⟨hKi, hKicard, hKiA⟩ := hK i (hJI hiJ)
    have hlen' : (J \ {i}).ncard ≤ m := by
      have := Set.ncard_sdiff_singleton_add_one hiJ (hIfin.subset hJI); omega
    have hunion : A₀ ∪ ⋃ j ∈ J, F j = (A₀ ∪ ⋃ j ∈ J \ {i}, F j) ∪ (K i ∪ F i) := by
      ext x; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun hx ↦ hx.elim (Or.inl ∘ Or.inl) fun ⟨j, hj, hxF⟩ ↦
          if hji : j = i then Or.inr (Or.inr (hji ▸ hxF)) else Or.inl (Or.inr ⟨j, ⟨hj, hji⟩, hxF⟩),
        fun hx ↦ hx.elim (fun hx ↦ hx.elim Or.inl fun ⟨j, hj, hxF⟩ ↦ Or.inr ⟨j, hj.1, hxF⟩)
          fun hx ↦ hx.elim (fun hxK ↦ Or.inl (hKiA hxK)) fun hxF ↦ Or.inr ⟨i, hiJ, hxF⟩⟩
    rw [hunion]; refine isSubKTree_induce_union_of_closed hG hKi hKicard
      (hKiA.trans Set.subset_union_left) Set.subset_union_left
      (ih (J \ {i}) (Set.sdiff_subset.trans hJI) hlen') (hF i (hJI hiJ))
      fun x hx y hy hadj ↦ hcl i (hJI hiJ) x ⟨hx.1.resolve_left hx.2, hx.2⟩ y (by
        simp only [Set.mem_union, Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff] at hy ⊢
        exact hy.elim Or.inl fun ⟨j, ⟨hjJ, hji⟩, hyF⟩ ↦ Or.inr ⟨j, ⟨hJI hjJ, hji⟩, hyF⟩) hadj

private lemma isSubKTree_fromCharAux : ∀ (n : ℕ) {U : Type u} (G₀ : SimpleGraph U),
    G₀.IsInductiveKTree k →
      ∀ {C₀ : Set U}, G₀.IsClique C₀ → C₀.ncard = k → Nat.card U ≤ n →
      ∀ {H₀' : (characteristicTreeAux n G₀ C₀).Subgraph}, H₀'.IsSubtree → none ∈ H₀'.verts →
      ((⊤ : G₀.Subgraph).induce (vertsFromChar C₀ H₀'.verts)).IsSubKTree k
  | 0, _, _, hG₀, _, _, _, _, _, _, _ => by have := hG₀.one_le; have := hG₀.le_card; omega
  | n + 1, U, G₀, hG₀, C₀, hC₀, hC₀card, hlen, H₀', hH₀', hnone => by
    classical
    have := hG₀.finite; let T := characteristicTreeAux (n + 1) G₀ C₀
    have hT := isTree_characteristicTreeAux (n + 1) G₀ hG₀ hC₀ hC₀card hlen
    let I : Set U := {w ∈ G₀.kCliqueNeighbors C₀ | ∃ hw : w ∉ C₀, some ⟨w, hw⟩ ∈ H₀'.verts}
    let B_wc : U → U → Set U := fun w c ↦
      vertsFromChar C₀ H₀'.verts ∩ (G₀.kCliqueBranch C₀ w c).verts
    let armH : U → Set U := fun w ↦ insert w (⋃ c ∈ C₀, B_wc w c \ adjKClique C₀ w c)
    have hverts_eq : vertsFromChar C₀ H₀'.verts = C₀ ∪ ⋃ w ∈ I, armH w := by
      ext x; simp only [vertsFromChar, armH, B_wc, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_iUnion, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_inter_iff]
      refine ⟨?_, fun h ↦ h.elim Or.inl fun ⟨w, hwI, hxw⟩ ↦
        hxw.elim (fun h ↦ h ▸ Or.inr ⟨hwI.1.1, hwI.2.2⟩) fun ⟨_, _, ⟨hxV, _⟩, _⟩ ↦ hxV⟩
      rintro (hxC | ⟨hxC, hxH'⟩); · exact Or.inl hxC
      · right; obtain ⟨w, hw, c, hc, rfl | hx_tail⟩ :=
          hG₀.exists_kCliqueBranch_of_notMem hC₀ hC₀card hxC
        · exact ⟨x, ⟨hw, hxC, hxH'⟩, Or.inl rfl⟩
        · obtain ⟨q₁, hq⟩ := uniquePath_none_some_first_step hG₀ hC₀card n hT hw (u := ⟨x, hxC⟩)
            (mem_kCliqueArm_of_mem_sdiff hc hx_tail)
          exact ⟨w, ⟨hw, hw.1, hT.mem_verts_of_mem_uniquePath hH₀' hnone hxH'
            (hq ▸ List.mem_cons_of_mem _ (Walk.start_mem_support _))⟩,
            Or.inr ⟨c, hc, ⟨Or.inr ⟨hxC, hxH'⟩, hx_tail.1⟩, hx_tail.2⟩⟩
    have hB_wc_tree : ∀ w ∈ I, ∀ c ∈ C₀, ((⊤ : G₀.Subgraph).induce (B_wc w c)).IsSubKTree k := by
      intro w hwI c hcC; have hw := hwI.1
      obtain ⟨hGBr, hCBr, hCBr_card, hlt⟩ := branch_ind_data hG₀ hC₀ hC₀card hw hcC
      let GBr := G₀.kCliqueBranch C₀ w c; let CBr := BranchAdj G₀ C₀ w c
      have hTBr := isTree_characteristicTreeAux n GBr.coe hGBr hCBr hCBr_card
        (by dsimp only [GBr]; omega)
      let H'Br : (characteristicTreeAux n GBr.coe CBr).Subgraph :=
        (⊤ : (characteristicTreeAux n GBr.coe CBr).Subgraph).induce
          {z' : BranchCharVertex G₀ C₀ w c | branchEmbed G₀ C₀ w c hw z' ∈ H₀'.verts}
      have hnone_Br : none ∈ H'Br.verts := hwI.2.2
      have hH'Br_sub : H'Br.IsSubtree := by
        refine isSubtree_top_induce_of_reachable hTBr hnone_Br fun ⟨z', hz'⟩ ↦ ?_
        obtain ⟨uz, huz⟩ := branchEmbed_isSome z'
        obtain ⟨q₁, hq⟩ := uniquePath_none_some_first_step hG₀ hC₀card n hT hw
          (mem_kCliqueArm_of_branchEmbed hw hcC huz)
        have hq_path := hT.uniquePath_isPath none (some uz); rw [hq] at hq_path
        obtain ⟨r', hsupp_r', _⟩ := liftWalk_branchEmbed hG₀ hC₀card hw hcC n q₁
          ((Walk.cons_isPath_iff _ _).mp hq_path).1.support_nodup
          (fun z hz hzn ↦ ((Walk.cons_isPath_iff _ _).mp hq_path).2 (hzn ▸ hz))
          (rfl : branchEmbed G₀ C₀ w c hw none = _) huz
        refine ⟨(liftWalk_top_induce (S := H'Br.verts) r' fun z'' hzr' ↦ ?_).2.2⟩
        change G₀.branchEmbed C₀ w c hw z'' ∈ H₀'.verts
        have hz_mem : (some uz : CharacteristicVertex C₀) ∈ H₀'.verts := by rw [← huz]; exact hz'
        refine hT.mem_verts_of_mem_uniquePath hH₀' hnone hz_mem ?_
        rw [hq]; apply List.mem_cons_of_mem; rw [← hsupp_r', Walk.support_map, List.mem_map]
        exact ⟨z'', hzr', rfl⟩
      have hIH := isSubKTree_fromCharAux n GBr.coe hGBr hCBr hCBr_card
        (by dsimp only [GBr]; omega) hH'Br_sub hnone_Br
      have himg_eq : Subtype.val '' (vertsFromChar CBr H'Br.verts) = B_wc w c := by
        ext x; simp only [vertsFromChar, H'Br, B_wc, Subgraph.induce_verts, Set.mem_image,
          Set.mem_union, Set.mem_ofPred_eq, Set.mem_inter_iff]
        refine ⟨?_, fun ⟨hxV, hxB⟩ ↦ ?_⟩
        · rintro ⟨x_sub, hxCBr | ⟨hxCBr, hxH'⟩, rfl⟩
          · exact ⟨hxCBr.elim (fun (h : x_sub.1 = w) ↦ by simp [h, hw.1, hwI.2.2])
              (fun h ↦ Or.inl h.1), x_sub.2⟩
          · exact ⟨Or.inr ⟨notMem_of_notMem_preimage_adjKClique hG₀ hC₀card hw hcC hxCBr, hxH'⟩,
              x_sub.2⟩
        · by_cases hxCBr : (⟨x, hxB⟩ : ↥GBr.verts) ∈ CBr; · exact ⟨⟨x, hxB⟩, Or.inl hxCBr, rfl⟩
          · have hxC₀ := notMem_of_notMem_preimage_adjKClique hG₀ hC₀card hw hcC hxCBr
            exact ⟨⟨x, hxB⟩, Or.inr ⟨hxCBr, (hxV.resolve_left hxC₀).2⟩, rfl⟩
      rw [← himg_eq]; refine (subgraph_induce_coe_isSubKTree GBr
        (fun _ _ hx hy h ↦ (((hG₀.isSubKTree_kCliqueBranch hC₀ hC₀card hw hcC).isInduced hG₀).adj
          (a := ⟨_, hx⟩) (b := ⟨_, hy⟩)).mpr h) _ (Subtype.coe_image_subset _ _)).mp ?_
      rwa [Set.preimage_image_eq _ Subtype.val_injective]
    have harm_tree : ∀ w ∈ I, ((⊤ : G₀.Subgraph).induce (C₀ ∪ armH w)).IsSubKTree k := by
      intro w hwI; have hw := hwI.1
      have hunion_w : C₀ ∪ armH w = insert w C₀ ∪ ⋃ c ∈ C₀, B_wc w c := by
        ext x; simp only [armH, B_wc, Set.mem_union, Set.mem_insert_iff, Set.mem_iUnion,
          Set.mem_sdiff, Set.mem_inter_iff]
        refine ⟨fun h ↦ h.elim (Or.inl ∘ Or.inr)
            (fun h ↦ h.elim (fun h ↦ Or.inl (Or.inl h)) fun ⟨c, hc, h1, _⟩ ↦ Or.inr ⟨c, hc, h1⟩),
          fun h ↦ h.elim (fun h ↦ h.elim (fun h ↦ Or.inr (Or.inl h)) Or.inl) fun ⟨c, hc, h1⟩ ↦
            if hK : x ∈ adjKClique C₀ w c then hK.elim (fun h ↦ Or.inr (Or.inl h))
              (fun h ↦ Or.inl h.1) else Or.inr (Or.inr ⟨c, hc, h1, hK⟩)⟩
      rw [hunion_w]; refine isSubKTree_induce_biUnion hG₀ (Set.toFinite C₀) (B_wc w)
        (adjKClique C₀ w) (isSubKTree_induce_insert_of_clique_nb hw.1 hC₀ (Set.toFinite C₀)
          hC₀card Set.Subset.rfl (fun a ha ↦ ⟨fun _ ↦ ha, fun haC ↦ hw.2 (Set.mem_insert w C₀)
            (Set.mem_insert_of_mem w haC) (fun hwa ↦ hw.1 (hwa ▸ haC))⟩)
          (isSubKTree_top_induce_clique hG₀.one_le hC₀ hC₀card))
        (fun c hc ↦ ⟨isClique_adjKClique hw c, ncard_adjKClique (Set.toFinite C₀) hC₀card hw hc,
          Set.insert_subset_insert Set.sdiff_subset⟩) (fun c hc ↦ by
          rw [(Set.union_eq_right (s := adjKClique C₀ w c) (t := B_wc w c)).mpr fun _ hx ↦
            ⟨hx.elim (fun h ↦ h ▸ Or.inr ⟨hw.1, hwI.2.2⟩) (fun h ↦ Or.inl h.1),
             adjKClique_subset_verts_kCliqueBranch G₀ C₀ w c hx⟩]; exact hB_wc_tree w hwI c hc)
        fun c hc x hx y hy hadj ↦ ?_
      have hyB := ((hG₀.kCliqueBranch_sdiff_spec hC₀card hw hc).2 x ⟨hx.1.2, hx.2⟩).2 hadj
      rcases hy with (rfl | hyC) | hyU
      · exact Or.inl rfl
      · exact Or.inr ⟨hyC, fun hyc ↦
          (hG₀.kCliqueBranch_sdiff_spec hC₀card hw hc).1 (hyc ▸ hyB)⟩
      · simp only [Set.mem_iUnion] at hyU; obtain ⟨d, hd, _, hyBd⟩ := hyU
        by_cases hyd_adj : y ∈ adjKClique C₀ w d
        · exact hyd_adj.elim Or.inl fun h ↦ Or.inr ⟨h.1, fun hyc ↦
            (hG₀.kCliqueBranch_sdiff_spec hC₀card hw hc).1 (hyc ▸ hyB)⟩
        · by_cases hyK_c : y ∈ adjKClique C₀ w c; · exact hyK_c
          · exact False.elim (hd.2 (Set.mem_singleton_iff.mpr
              (hG₀.eq_of_mem_kCliqueBranch_sdiff hC₀card hw hd.1 hc
                ⟨hyBd, hyd_adj⟩ ⟨hyB, hyK_c⟩)))
    have harm_sub : ∀ {w z : U}, z ∈ armH w → z ∈ G₀.kCliqueArm C₀ w := by
      rintro w z (rfl | hzU); · exact Or.inl rfl
      · simp only [Set.mem_iUnion] at hzU; obtain ⟨c, hc, hzB, hzK⟩ := hzU
        exact mem_kCliqueArm_of_mem_sdiff hc ⟨hzB.2, hzK⟩
    rw [hverts_eq]; refine isSubKTree_induce_biUnion hG₀ (Set.toFinite I)
      armH (fun _ ↦ C₀) (isSubKTree_top_induce_clique hG₀.one_le hC₀ hC₀card)
      (fun _ _ ↦ ⟨hC₀, hC₀card, Set.Subset.rfl⟩) harm_tree fun w hwI x hx y hy hadj ↦ ?_
    rcases hy with hyC | hyU; · exact hyC
    · simp only [Set.mem_iUnion] at hyU; obtain ⟨w', hw', hy_arm'⟩ := hyU
      exact False.elim (hG₀.not_adj_kCliqueArm hC₀card hwI.1 hw'.1.1 (Ne.symm hw'.2)
        (harm_sub hx.1) (harm_sub hy_arm') hadj)

/-- Pulling back a rooted subtree of `G.characteristicTree C` yields a sub-$k$-tree of `G`
containing `C`. -/
theorem isSubKTree_fromChar (hG : G.IsInductiveKTree k) {C : Set V} (hC : G.IsClique C)
    (hCcard : C.ncard = k) {H' : (G.characteristicTree C).Subgraph} (hH' : H'.IsSubtree)
    (hnone : none ∈ H'.verts) :
    ((⊤ : G.Subgraph).induce (C ∪ {v : V | ∃ hv : v ∉ C, some ⟨v, hv⟩ ∈ H'.verts})).IsSubKTree
      k :=
  isSubKTree_fromCharAux (Nat.card V) G hG hC hCcard le_rfl hH' hnone

/-- Pushing forward a sub-$k$-tree of `G` containing `C` yields a rooted subtree of
`characteristicTreeAux n G₀ C₀`. -/
theorem isSubtree_toCharAux : ∀ (n : ℕ) {U : Type u} (G₀ : SimpleGraph U), G₀.IsInductiveKTree k →
      ∀ {C₀ : Set U}, G₀.IsClique C₀ → C₀.ncard = k →
      Nat.card U ≤ n → ∀ {H₀ : G₀.Subgraph}, H₀.IsSubKTree k → C₀ ⊆ H₀.verts →
      ((⊤ : (characteristicTreeAux n G₀ C₀).Subgraph).induce
        (insert none (some '' {v : {v : U // v ∉ C₀} | v.1 ∈ H₀.verts}))).IsSubtree
  | 0, _, _, hG₀, _, _, _, _, _, _, _ => by have := hG₀.one_le; have := hG₀.le_card; omega
  | n + 1, U, G₀, hG₀, C₀, hC₀, hC₀card, hlen, H₀, hH₀, hCH₀ => by
    have := hG₀.finite; have hT := isTree_characteristicTreeAux (n + 1) G₀ hG₀ hC₀ hC₀card hlen
    let H' := (⊤ : (characteristicTreeAux (n + 1) G₀ C₀).Subgraph).induce
      (vertsToChar C₀ H₀.verts)
    have hnone : none ∈ H'.verts := Set.mem_insert none _
    refine isSubtree_top_induce_of_reachable hT hnone ?_; rintro ⟨none | v, hv⟩
    · exact Reachable.refl _
    · have hvH : v.1 ∈ H₀.verts := by
        obtain ⟨u, hu, heq⟩ := hv.resolve_left (by simp); injection heq with hu'; exact hu' ▸ hu
      obtain ⟨w, hw, c, hc, hvw | hv_tail⟩ :=
        hG₀.exists_kCliqueBranch_of_notMem hC₀ hC₀card v.2
      · exact (show H'.coe.Adj ⟨none, hnone⟩ ⟨some v, hv⟩ from
          ⟨hnone, hv, show v.1 ∈ G₀.kCliqueNeighbors C₀ from hvw ▸ hw⟩).reachable
      · have hwH := hG₀.mem_kCliqueNeighbors_of_mem_kCliqueBranch_sdiff
          hC₀ hC₀card hH₀ hCH₀ hw hc hv_tail hvH
        obtain ⟨hGBr, hCBr, hCBr_card, hlt⟩ := branch_ind_data hG₀ hC₀ hC₀card hw hc
        let GBr := G₀.kCliqueBranch C₀ w c; let CBr := BranchAdj G₀ C₀ w c
        obtain ⟨hInf, hadjInf⟩ := hG₀.isSubKTree_inf_kCliqueBranch hC₀ hC₀card hH₀ hCH₀ ⟨hwH, hw⟩ hc
        let HBr : GBr.coe.Subgraph :=
          (⊤ : GBr.coe.Subgraph).induce (Subtype.val ⁻¹' (H₀ ⊓ GBr).verts)
        have hHBr : HBr.IsSubKTree k := by
          have h1 := top_induce_eq_of_isInduced hG₀ hInf
          change (⊤ : G₀.Subgraph).induce (H₀.verts ∩ GBr.verts) = H₀ ⊓ GBr at h1
          exact (subgraph_induce_coe_isSubKTree GBr (fun _ _ hx hy h ↦ ⟨hx, hy, h⟩)
            _ Set.inter_subset_right).mpr (by rwa [h1])
        have hIH := isSubtree_toCharAux n GBr.coe hGBr hCBr hCBr_card (by dsimp only [GBr]; omega)
          hHBr (fun _ ha ↦ hadjInf ha)
        let H'Br := (⊤ : (characteristicTreeAux n GBr.coe CBr).Subgraph).induce
          (vertsToChar CBr HBr.verts)
        have hmem_H' : ∀ z' : H'Br.verts, branchEmbed G₀ C₀ w c hw z'.1 ∈ H'.verts := by
          rintro ⟨none | z', hz'⟩
          · exact Or.inr ⟨⟨w, hw.1⟩, hwH, rfl⟩
          · rcases hz'.resolve_left (by simp) with ⟨u, hu, heq⟩; injection heq with hu'; subst hu'
            exact Or.inr ⟨⟨u.1.1, notMem_of_notMem_preimage_adjKClique hG₀ hC₀card hw hc u.2⟩,
              hu.1, rfl⟩
        let fSub : H'Br.coe →g H'.coe :=
          { toFun := fun z' ↦ ⟨branchEmbed G₀ C₀ w c hw z'.1, hmem_H' z'⟩
            map_rel' := fun hadj ↦ ⟨hmem_H' _, hmem_H' _,
              (branchEmbed_adj_iff hG₀ hC₀card hw hc n _ _).mpr hadj.2.2⟩ }
        let v' : {u : ↥GBr.verts // u ∉ CBr} := ⟨⟨v.1, hv_tail.1⟩, hv_tail.2⟩
        obtain ⟨q_br⟩ := hIH.connected ⟨none, Set.mem_insert none _⟩
          ⟨some v', Or.inr ⟨v', ⟨hvH, hv_tail.1⟩, rfl⟩⟩
        have hw_mem : some ⟨w, hw.1⟩ ∈ H'.verts := Or.inr ⟨⟨w, hw.1⟩, hwH, rfl⟩
        exact (show H'.coe.Adj ⟨none, hnone⟩ ⟨some ⟨w, hw.1⟩, hw_mem⟩ from
          ⟨hnone, hw_mem, hw⟩).reachable.trans
          (by have h0 : fSub ⟨none, Set.mem_insert none _⟩ = ⟨some ⟨w, hw.1⟩, hw_mem⟩ :=
                Subtype.ext rfl
              have h1 : fSub ⟨some v', Or.inr ⟨v', ⟨hvH, hv_tail.1⟩, rfl⟩⟩ = ⟨some v, hv⟩ :=
                Subtype.ext rfl
              exact h0 ▸ h1 ▸ ⟨q_br.map fSub⟩)

/-- Every subtree of a tree is an induced subgraph. -/
theorem IsTree.adj_of_subgraph_adj {U : Type*} {T : SimpleGraph U} (hT : T.IsTree)
    {S : T.Subgraph} (hS : S.IsSubtree) {a b : S.verts} (hadj : T.Adj a.1 b.1) : S.Adj a b := by
  classical
  obtain ⟨q⟩ := hS.connected a b
  have hlen := congrArg Walk.length
    ((hT.uniquePath_eq_of_isPath (q.bypass_isPath.map (f := S.hom) Subtype.val_injective)).trans
     (hT.uniquePath_eq_of_isPath (Walk.IsPath.cons Walk.IsPath.nil (by simp [hadj.ne])
       (h := hadj))).symm)
  simp only [Walk.length_map] at hlen; generalize hq_eq : q.bypass = q' at hlen
  cases q' with | nil => simp at hlen | @cons _ _ _ h q'' =>
    cases q'' with | nil => exact h | cons _ _ => simp at hlen

/-- **Sub-$k$-tree / rooted subtree bijection**: for any $k$-tree `G` and $k$-clique `C`,
sub-$k$-trees of `G` containing `C` are in explicit equivalence with subtrees of
`G.characteristicTree C` containing the root `none`. -/
noncomputable def IsInductiveKTree.subKTreeContainingEquiv (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k) :
    {H : G.Subgraph // H.IsSubKTree k ∧ C ⊆ H.verts} ≃
      {H' : (G.characteristicTree C).Subgraph // H'.IsSubtree ∧ none ∈ H'.verts} where
  toFun H := ⟨(⊤ : (G.characteristicTree C).Subgraph).induce
      (insert none (some '' {v : {v : V // v ∉ C} | v.1 ∈ H.1.verts})),
    by rw [characteristicTree_def]
       exact isSubtree_toCharAux (Nat.card V) G hG hC hCcard le_rfl H.2.1 H.2.2,
    Set.mem_insert none _⟩
  invFun H' := ⟨(⊤ : G.Subgraph).induce (C ∪ {v : V | ∃ hv : v ∉ C, some ⟨v, hv⟩ ∈ H'.1.verts}),
    isSubKTree_fromChar hG hC hCcard H'.2.1 H'.2.2, fun _ hx ↦ Or.inl hx⟩
  left_inv H := by
    classical
    apply Subtype.ext; symm
    have hsub' : ((⊤ : (G.characteristicTree C).Subgraph).induce
        (insert none (some '' {v : {v : V // v ∉ C} | v.1 ∈ H.1.verts}))).IsSubtree := by
      rw [characteristicTree_def]
      exact isSubtree_toCharAux (Nat.card V) G hG hC hCcard le_rfl H.2.1 H.2.2
    refine H.2.1.eq_of_verts_eq hG
      (isSubKTree_fromChar hG hC hCcard hsub' (Set.mem_insert none _)) ?_
    ext x; simp only [Subgraph.induce_verts, Set.mem_union, Set.mem_ofPred_eq,
      Set.mem_insert_iff, Set.mem_image, reduceCtorEq, false_or]
    refine ⟨fun hx ↦ if hxC : x ∈ C then Or.inl hxC else Or.inr ⟨hxC, ⟨x, hxC⟩, hx, rfl⟩,
      fun h ↦ h.elim (fun hxC ↦ H.2.2 hxC) fun ⟨_, u, huH, heq⟩ ↦ ?_⟩
    injection heq with hu'; subst hu'; exact huH
  right_inv H' := by
    classical
    apply Subtype.ext; have hT := hG.isTree_characteristicTree hC hCcard
    have hv : insert none (some '' {v : {v : V // v ∉ C} |
        v.1 ∈ C ∪ {v : V | ∃ hv : v ∉ C, some ⟨v, hv⟩ ∈ H'.1.verts}}) = H'.1.verts := by
      ext (rfl | v); · simp [H'.2.2]
      · simp only [Set.mem_insert_iff, reduceCtorEq, false_or, Set.mem_image, Set.mem_ofPred_eq,
          Set.mem_union, Option.some.injEq]
        exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ hu.elim (fun huC ↦ absurd huC u.2) fun ⟨_, h⟩ ↦ h,
          fun hv ↦ ⟨v, Or.inr ⟨v.2, hv⟩, rfl⟩⟩
    ext a b; · exact Set.ext_iff.mp hv a
    · simp only [Subgraph.induce_adj, Subgraph.top_adj, Subgraph.induce_verts]; rw [hv]
      exact ⟨fun ⟨ha, hb, hadj⟩ ↦ hT.adj_of_subgraph_adj H'.2.1 (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hadj,
        fun h ↦ ⟨H'.1.edge_vert h, H'.1.edge_vert ((H'.1.adj_comm _ _).mp h), H'.1.adj_sub h⟩⟩

@[simp] theorem IsInductiveKTree.subKTreeContainingEquiv_verts (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k)
    (H : {H : G.Subgraph // H.IsSubKTree k ∧ C ⊆ H.verts}) :
    (hG.subKTreeContainingEquiv hC hCcard H).1.verts =
      insert none (some '' {v : {v : V // v ∉ C} | v.1 ∈ H.1.verts}) := rfl

@[simp] theorem IsInductiveKTree.subKTreeContainingEquiv_symm_verts (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k)
    (H' : {H' : (G.characteristicTree C).Subgraph // H'.IsSubtree ∧ none ∈ H'.verts}) :
    ((hG.subKTreeContainingEquiv hC hCcard).symm H').1.verts =
      C ∪ {v : V | ∃ hv : v ∉ C, some ⟨v, hv⟩ ∈ H'.1.verts} := rfl

/-- **Vertex-cardinality shift under `IsInductiveKTree.subKTreeContainingEquiv`**: for every
sub-$k$-tree `H` of `G` containing `C`,
`Nat.card H.1.verts = Nat.card (hG.subKTreeContainingEquiv hC hCcard H).1.verts + (k - 1)`. -/
theorem IsInductiveKTree.card_subKTreeContainingEquiv (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k)
    (H : {H : G.Subgraph // H.IsSubKTree k ∧ C ⊆ H.verts}) :
    Nat.card H.1.verts = Nat.card (hG.subKTreeContainingEquiv hC hCcard H).1.verts + (k - 1) := by
  classical
  have := hG.finite; have hk1 := hG.one_le; rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
  change H.1.verts.ncard = (vertsToChar C H.1.verts).ncard + (k - 1)
  have hsplit : H.1.verts = C ∪ Subtype.val '' {v : {v : V // v ∉ C} | v.1 ∈ H.1.verts} := by
    ext x; simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun hxH ↦ if hxC : x ∈ C then Or.inl hxC else Or.inr ⟨hxC, hxH⟩,
      fun h ↦ h.elim (fun hxC ↦ H.2.2 hxC) fun ⟨_, h⟩ ↦ h⟩
  have hsub_eq : {v : {v : V // v ∉ C} |
      v.1 ∈ C ∪ Subtype.val '' {v : {v : V // v ∉ C} | v.1 ∈ H.1.verts}} =
      {v : {v : V // v ∉ C} | v.1 ∈ H.1.verts} := by ext v; simp [v.2]
  rw [Set.ncard_insert_of_notMem (by rintro ⟨_, _, h⟩; cases h) (Set.toFinite _),
    Set.ncard_image_of_injective _ (Option.some_injective _), hsplit, hsub_eq,
    Set.ncard_union_eq (s := C) (t := Subtype.val '' {v : {v : V // v ∉ C} | v.1 ∈ H.1.verts})
      (Set.disjoint_left.mpr fun _ hxC ⟨u, _, hu⟩ ↦ u.2 (hu ▸ hxC))
      (Set.toFinite C) (Set.toFinite _), hCcard,
    Set.ncard_image_of_injective _ Subtype.val_injective]; omega

/-- The intersection of two sub-$k$-trees of a $k$-tree whose vertex sets share a $k$-clique is a
sub-$k$-tree. -/
theorem IsInductiveKTree.isSubKTree_inf_of_clique_subset (hG : G.IsInductiveKTree k)
    {C : Set V} (hC : G.IsClique C) (hCcard : C.ncard = k)
    {H₁ H₂ : G.Subgraph} (hH₁ : H₁.IsSubKTree k) (hH₂ : H₂.IsSubKTree k)
    (hCH₁ : C ⊆ H₁.verts) (hCH₂ : C ⊆ H₂.verts) : (H₁ ⊓ H₂).IsSubKTree k := by
  classical
  have hT := hG.isTree_characteristicTree hC hCcard
  have hH₁' := (hG.subKTreeContainingEquiv hC hCcard ⟨H₁, hH₁, hCH₁⟩).2.1
  have hH₂' := (hG.subKTreeContainingEquiv hC hCcard ⟨H₂, hH₂, hCH₂⟩).2.1
  let S' := vertsToChar C H₁.verts ∩ vertsToChar C H₂.verts
  have hnone : none ∈ ((⊤ : (G.characteristicTree C).Subgraph).induce S').verts :=
    ⟨Set.mem_insert none _, Set.mem_insert none _⟩
  have hS_from : vertsFromChar C S' = H₁.verts ∩ H₂.verts := by
    ext x; simp only [vertsFromChar, S', vertsToChar, Set.mem_union, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image, reduceCtorEq, false_or]
    refine ⟨fun h ↦ h.elim (fun hxC ↦ ⟨hCH₁ hxC, hCH₂ hxC⟩) fun ⟨_, ⟨u₁, hu₁, e1⟩, ⟨u₂, hu₂, e2⟩⟩ ↦
      by injection e1 with h1; injection e2 with h2; subst h1 h2; exact ⟨hu₁, hu₂⟩,
      fun ⟨hx₁, hx₂⟩ ↦ if hxC : x ∈ C then Or.inl hxC else
        Or.inr ⟨hxC, ⟨⟨x, hxC⟩, hx₁, rfl⟩, ⟨⟨x, hxC⟩, hx₂, rfl⟩⟩⟩
  rw [inf_eq_top_induce (hH₁.isInduced hG) (hH₂.isInduced hG), ← hS_from]
  refine isSubKTree_fromChar hG hC hCcard
    (isSubtree_top_induce_of_reachable hT hnone fun ⟨x, hx⟩ ↦
      ⟨(liftWalk_top_induce (S := S') (hT.uniquePath none x) fun z hz ↦
        ⟨hT.mem_verts_of_mem_uniquePath hH₁' (Set.mem_insert none _) hx.1 hz,
         hT.mem_verts_of_mem_uniquePath hH₂' (Set.mem_insert none _) hx.2 hz⟩).2.2⟩) hnone

end CharacteristicTree

end SimpleGraph

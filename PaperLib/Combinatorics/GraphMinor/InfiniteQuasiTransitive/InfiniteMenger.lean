module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger

/-!
# Infinite Set-to-Set Menger Theorem, Contraction Graphs, and König Ray Extraction

Under standard Lean axioms, vertex Menger theorem between arbitrary finite vertex subsets `A` and
`B` of an arbitrary
(not necessarily locally finite) simple graph `H`, the canonical minimum-reach minimum separator
obtained by submodular uncrossing, the contraction graph `contractGraph` with the One-Step Drop
Lemma (`oneStepDrop_sep_in_G`), and König diagonal extraction of disjoint rays from finite-base
unbounded path families.

## Main declarations

* `SimpleGraph.IsSetSeparator`, `SimpleGraph.HasDisjointPaths`, `SimpleGraph.minSepCard`,
  `SimpleGraph.leftReach`
* `SimpleGraph.card_le_ncard_of_isSetSeparator`,
  `SimpleGraph.subset_iUnion_support_of_ncard_eq`
* `SimpleGraph.exists_disjointPaths_and_setSeparator_of_finite`
* `SimpleGraph.exists_setSeparator_ncard_eq_minSepCard`,
  `SimpleGraph.minSepCard_le_ncard`, `SimpleGraph.hasDisjointPaths_minSepCard`,
  `SimpleGraph.hasDisjointPaths_iff_le_minSepCard`
* `SimpleGraph.exists_minLeftReach_minSeparator`,
  `SimpleGraph.inter_subset_of_minLeftReach`
* `SimpleGraph.OrdVert`, `SimpleGraph.ContractVert`, `SimpleGraph.contractGraph`,
  `SimpleGraph.contractBase`, `SimpleGraph.liftSet`,
  `SimpleGraph.nonempty_locallyFinite_contractGraph`, `SimpleGraph.oneStepDrop_sep_in_G`,
  `SimpleGraph.extract_ord_walk_of_contract_path`
* `SimpleGraph.exists_disjoint_rays_from_finite_base`

## Source correspondence

Under standard Lean axioms, graph connectivity infrastructure supporting infinite clique minor
lifting in
`PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.InfiniteCliqueLift`.
-/

@[expose] public section

namespace SimpleGraph

universe u

variable {W : Type u}

/-! ### 1. Separators, Disjoint Path Families, and Weak Duality -/

section BasicDefs

/-- A set `S` separates `A` from `B` in `H` if every `H`-walk from `a ∈ A` to `b ∈ B` meets `S`. -/
def IsSetSeparator (H : SimpleGraph W) (A B S : Set W) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∀ p : H.Walk a b, ∃ v ∈ p.support, v ∈ S

/-- Definitional expansion of `SimpleGraph.IsSetSeparator`. -/
lemma isSetSeparator_def (H : SimpleGraph W) (A B S : Set W) :
    H.IsSetSeparator A B S =
      (∀ a ∈ A, ∀ b ∈ B, ∀ p : H.Walk a b, ∃ v ∈ p.support, v ∈ S) := rfl

/-- Unfolding characterization of `SimpleGraph.IsSetSeparator`. -/
@[simp, grind =]
lemma isSetSeparator_iff {H : SimpleGraph W} {A B S : Set W} :
    H.IsSetSeparator A B S ↔
      ∀ a ∈ A, ∀ b ∈ B, ∀ p : H.Walk a b, ∃ v ∈ p.support, v ∈ S := Iff.rfl

/-- `H` admits `k` pairwise vertex-disjoint `A`–`B` paths whose internal vertices avoid `A ∪ B`. -/
def HasDisjointPaths (H : SimpleGraph W) (A B : Set W) (k : ℕ) : Prop :=
  ∃ (a b : Fin k → W) (P : ∀ i, H.Walk (a i) (b i)),
    (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (P i).IsPath) ∧
    (∀ i, ∀ v ∈ (P i).support, v ≠ a i → v ≠ b i → v ∉ A ∧ v ∉ B) ∧
    Pairwise fun i j ↦ (P i).support.Disjoint (P j).support

/-- Definitional expansion of `SimpleGraph.HasDisjointPaths`. -/
lemma hasDisjointPaths_def (H : SimpleGraph W) (A B : Set W) (k : ℕ) :
    H.HasDisjointPaths A B k =
      (∃ (a b : Fin k → W) (P : ∀ i, H.Walk (a i) (b i)),
        (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (P i).IsPath) ∧
        (∀ i, ∀ v ∈ (P i).support, v ≠ a i → v ≠ b i → v ∉ A ∧ v ∉ B) ∧
        Pairwise fun i j ↦ (P i).support.Disjoint (P j).support) := rfl

/-- Unfolding characterization of `SimpleGraph.HasDisjointPaths`. -/
@[simp, grind =]
lemma hasDisjointPaths_iff {H : SimpleGraph W} {A B : Set W} {k : ℕ} :
    H.HasDisjointPaths A B k ↔
      ∃ (a b : Fin k → W) (P : ∀ i, H.Walk (a i) (b i)),
        (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (P i).IsPath) ∧
        (∀ i, ∀ v ∈ (P i).support, v ≠ a i → v ≠ b i → v ∉ A ∧ v ∉ B) ∧
        Pairwise fun i j ↦ (P i).support.Disjoint (P j).support := Iff.rfl

/-- The minimum cardinality of a finite `A`–`B` vertex separator in `H`. -/
noncomputable def minSepCard (H : SimpleGraph W) (A B : Set W) : ℕ :=
  sInf {n : ℕ | ∃ S : Set W, S.Finite ∧ S.ncard = n ∧ H.IsSetSeparator A B S}

/-- Definitional expansion of `SimpleGraph.minSepCard`. -/
lemma minSepCard_def (H : SimpleGraph W) (A B : Set W) :
    H.minSepCard A B =
      sInf {n : ℕ | ∃ S : Set W, S.Finite ∧ S.ncard = n ∧ H.IsSetSeparator A B S} := rfl

/-- The set of vertices reachable from `B` in `H` by walks avoiding `S`. -/
def leftReach (H : SimpleGraph W) (B S : Set W) : Set W :=
  {v : W | ∃ b ∈ B, ∃ p : H.Walk b v, ∀ x ∈ p.support, x ∉ S}

/-- Definitional expansion of `SimpleGraph.leftReach`. -/
lemma leftReach_def (H : SimpleGraph W) (B S : Set W) :
    H.leftReach B S = {v : W | ∃ b ∈ B, ∃ p : H.Walk b v, ∀ x ∈ p.support, x ∉ S} := rfl

/-- Membership characterization of `SimpleGraph.leftReach`. -/
@[simp, grind =]
lemma mem_leftReach_iff {H : SimpleGraph W} {B S : Set W} {v : W} :
    v ∈ H.leftReach B S ↔ ∃ b ∈ B, ∃ p : H.Walk b v, ∀ x ∈ p.support, x ∉ S := Iff.rfl

/-- Every vertex set `A` separates itself from any set `B`. -/
theorem isSetSeparator_self_left (H : SimpleGraph W) (A B : Set W) :
    H.IsSetSeparator A B A :=
  fun a ha _ _ p ↦ ⟨a, p.start_mem_support, ha⟩

/-- Weak duality: `k` pairwise disjoint `A`–`B` walks cannot be separated by fewer than `k`
vertices. -/
theorem card_le_ncard_of_isSetSeparator {H : SimpleGraph W} {A B S : Set W} {k : ℕ}
    {a b : Fin k → W} {P : ∀ i, H.Walk (a i) (b i)}
    (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B)
    (hdisj : Pairwise fun i j ↦ (P i).support.Disjoint (P j).support)
    (hS_fin : S.Finite) (hS_sep : H.IsSetSeparator A B S) :
    k ≤ S.ncard := by
  classical
  have hhit : ∀ i : Fin k, ∃ v, v ∈ (P i).support ∧ v ∈ S :=
    fun i ↦ hS_sep (a i) (ha i) (b i) (hb i) (P i)
  let f : Fin k → hS_fin.toFinset := fun i ↦
    ⟨(hhit i).choose, hS_fin.mem_toFinset.mpr (hhit i).choose_spec.2⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hval : (hhit i).choose = (hhit j).choose := congrArg Subtype.val hij
    exact List.disjoint_left.mp (hdisj hne) (hhit i).choose_spec.1
      (hval ▸ (hhit j).choose_spec.1)
  have hle := Fintype.card_le_of_injective f hf_inj
  simpa [Set.ncard_eq_toFinset_card S hS_fin] using hle

/-- Pigeonhole tightness: any separator of size `k` against `k` pairwise disjoint `A`–`B` walks
must be contained in the union of their supports. -/
theorem subset_iUnion_support_of_ncard_eq {H : SimpleGraph W} {A B S : Set W} {k : ℕ}
    {a b : Fin k → W} {P : ∀ i, H.Walk (a i) (b i)}
    (ha : ∀ i, a i ∈ A) (hb : ∀ i, b i ∈ B)
    (hdisj : Pairwise fun i j ↦ (P i).support.Disjoint (P j).support)
    (hS_fin : S.Finite) (hS_card : S.ncard ≤ k) (hS_sep : H.IsSetSeparator A B S) :
    S.ncard = k ∧ S ⊆ ⋃ i : Fin k, {v : W | v ∈ (P i).support} := by
  classical
  have hge := card_le_ncard_of_isSetSeparator ha hb hdisj hS_fin hS_sep
  have heq : S.ncard = k := le_antisymm hS_card hge
  refine ⟨heq, fun s hs ↦ ?_⟩
  have hhit : ∀ i : Fin k, ∃ v, v ∈ (P i).support ∧ v ∈ S :=
    fun i ↦ hS_sep (a i) (ha i) (b i) (hb i) (P i)
  let f : Fin k → hS_fin.toFinset := fun i ↦
    ⟨(hhit i).choose, hS_fin.mem_toFinset.mpr (hhit i).choose_spec.2⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hval : (hhit i).choose = (hhit j).choose := congrArg Subtype.val hij
    exact List.disjoint_left.mp (hdisj hne) (hhit i).choose_spec.1
      (hval ▸ (hhit j).choose_spec.1)
  have hcard_eq : Fintype.card (Fin k) = Fintype.card hS_fin.toFinset := by
    rw [Fintype.card_fin, Fintype.card_coe, ← Set.ncard_eq_toFinset_card S hS_fin, heq]
  have hf_surj : Function.Surjective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩ |>.2
  obtain ⟨i, hi⟩ := hf_surj ⟨s, hS_fin.mem_toFinset.mpr hs⟩
  have hval : (hhit i).choose = s := congrArg Subtype.val hi
  exact Set.mem_iUnion.mpr ⟨i, hval ▸ (hhit i).choose_spec.1⟩

/-- Monotonicity of `HasDisjointPaths` downwards in the number of paths. -/
theorem HasDisjointPaths.mono {H : SimpleGraph W} {A B : Set W} {k₁ k₂ : ℕ}
    (h : H.HasDisjointPaths A B k₂) (hle : k₁ ≤ k₂) :
    H.HasDisjointPaths A B k₁ := by
  obtain ⟨a, b, P, ha, hb, hP, hint, hdisj⟩ := h
  let emb : Fin k₁ → Fin k₂ := Fin.castLE hle
  refine ⟨fun i ↦ a (emb i), fun i ↦ b (emb i), fun i ↦ P (emb i),
    fun i ↦ ha (emb i), fun i ↦ hb (emb i), fun i ↦ hP (emb i),
    fun i ↦ hint (emb i), fun i j hij ↦ hdisj (fun h' ↦ hij (Fin.castLE_injective hle h'))⟩

/-- Zero disjoint paths always exist. -/
theorem hasDisjointPaths_zero (H : SimpleGraph W) (A B : Set W) :
    H.HasDisjointPaths A B 0 :=
  ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0,
    fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

end BasicDefs

/-! ### 2. Infinite Set-to-Set Menger Theorem -/

section InfiniteMenger

private lemma mem_support_of_mem_support_induce {H : SimpleGraph W} {U : Set W}
    {x y : W} (w : H.Walk x y) (hw : ∀ z ∈ w.support, z ∈ U)
    {u : U} (hu : u ∈ (w.induce U hw).support) : u.1 ∈ w.support := by
  induction w with
  | nil =>
    simp only [Walk.induce_nil, Walk.support_nil, List.mem_singleton] at hu
    subst hu
    exact Walk.start_mem_support _
  | cons hadj tail ih =>
    simp only [Walk.induce_cons, Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact Walk.start_mem_support _
    · exact List.mem_cons_of_mem _ (ih _ hu')

/-- **Infinite set-to-set Menger theorem (witness form)**: for any finite subsets `A` and `B` of
an arbitrary simple graph `H`, there exist `k : ℕ`, a family of `k` pairwise vertex-disjoint
`A`–`B` paths (with internal vertices outside `A ∪ B`), and an `A`–`B` separator of cardinality
`k`. -/
theorem exists_disjointPaths_and_setSeparator_of_finite
    {H : SimpleGraph W} {A B : Set W} (hA : A.Finite) (hB : B.Finite) :
    ∃ (k : ℕ) (S : Set W),
      H.HasDisjointPaths A B k ∧ S.Finite ∧ S.ncard = k ∧ H.IsSetSeparator A B S := by
  classical
  have hnot_big : ¬ H.HasDisjointPaths A B (A.ncard + 1) := by
    rintro ⟨a, b, P, ha, hb, -, -, hdisj⟩
    have hle := card_le_ncard_of_isSetSeparator ha hb hdisj hA (H.isSetSeparator_self_left A B)
    omega
  have hex_not : ∃ n : ℕ, ¬ H.HasDisjointPaths A B n := ⟨A.ncard + 1, hnot_big⟩
  let m : ℕ := Nat.find hex_not
  have hm_not : ¬ H.HasDisjointPaths A B m := Nat.find_spec hex_not
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    exact hm_not (hm0 ▸ H.hasDisjointPaths_zero A B)
  let t : ℕ := m - 1
  have ht_succ : t + 1 = m := by omega
  have ht_paths : H.HasDisjointPaths A B t :=
    not_not.mp (Nat.find_min hex_not (by omega))
  have ht_not : ¬ H.HasDisjointPaths A B (t + 1) := ht_succ.symm ▸ hm_not
  obtain ⟨a, b, P, ha, hb, hP, hint, hdisj⟩ := ht_paths
  let K : Set W := ⋃ i : Fin t, {v : W | v ∈ (P i).support}
  have hK_fin : K.Finite := Set.finite_iUnion fun i ↦ (P i).support.finite_toSet
  let powK : Finset (Finset W) := hK_fin.toFinset.powerset
  have hwalk_of_not_sep : ∀ S : Finset W, ¬ H.IsSetSeparator A B (S : Set W) →
      ∃ x ∈ A, ∃ y ∈ B, ∃ q : H.Walk x y, ∀ v ∈ q.support, v ∉ (S : Set W) := by
    intro S hnot
    rw [isSetSeparator_iff] at hnot
    push Not at hnot
    exact hnot
  let walkVerts : Finset W → Set W := fun S ↦
    if h : H.IsSetSeparator A B (S : Set W) then ∅
    else {v : W | v ∈ (hwalk_of_not_sep S h).choose_spec.2.choose_spec.2.choose.support}
  have hwalkVerts_fin : ∀ S : Finset W, (walkVerts S).Finite := by
    intro S
    dsimp only [walkVerts]
    split_ifs with h
    · exact Set.finite_empty
    · exact (hwalk_of_not_sep S h).choose_spec.2.choose_spec.2.choose.support.finite_toSet
  let W₀ : Set W := A ∪ B ∪ K ∪ ⋃ S ∈ powK, walkVerts S
  have hW₀_fin : W₀.Finite :=
    ((hA.union hB).union hK_fin).union (powK.finite_toSet.biUnion fun S _ ↦ hwalkVerts_fin S)
  let _ : Finite W₀ := hW₀_fin.to_subtype
  have hA_sub : A ⊆ W₀ := fun x hx ↦ .inl (.inl (.inl hx))
  have hB_sub : B ⊆ W₀ := fun x hx ↦ .inl (.inl (.inr hx))
  have hK_sub : K ⊆ W₀ := fun x hx ↦ .inl (.inr hx)
  let Afin : Finset W₀ := (hA.preimage Subtype.val_injective.injOn).toFinset
  let Bfin : Finset W₀ := (hB.preimage Subtype.val_injective.injOn).toFinset
  have hmemA : ∀ x : W₀, x ∈ Afin ↔ x.1 ∈ A := fun x ↦ by
    simp [Afin, Set.Finite.mem_toFinset]
  have hmemB : ∀ x : W₀, x ∈ Bfin ↔ x.1 ∈ B := fun x ↦ by
    simp [Bfin, Set.Finite.mem_toFinset]
  have hno_W₀ : ¬ (∀ X : Finset W₀, X.card < t + 1 →
      ∃ x ∈ Afin, ∃ y ∈ Bfin, ∃ q : (H.induce W₀).Walk x y, ∀ v ∈ q.support, v ∉ X) := by
    intro hall
    obtain ⟨aW, bW, PW, haW, hbW, hPW_path, hPW_int, hPW_disj⟩ :=
      (forall_exists_walk_iff_exists_paths (G := H.induce W₀) Afin Bfin (t + 1)).mp hall
    let ι : H.induce W₀ →g H := { toFun := Subtype.val, map_rel' := id }
    refine ht_not ⟨fun i ↦ (aW i).1, fun i ↦ (bW i).1, fun i ↦ (PW i).map ι,
      fun i ↦ (hmemA _).mp (haW i), fun i ↦ (hmemB _).mp (hbW i),
      fun i ↦ (hPW_path i).map Subtype.val_injective, fun i v hv hva hvb ↦ ?_,
      fun i j hij ↦ ?_⟩
    · dsimp only at hv
      rw [Walk.support_map] at hv
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
      have huA : u ≠ aW i := fun h ↦ hva (congrArg Subtype.val h)
      have huB : u ≠ bW i := fun h ↦ hvb (congrArg Subtype.val h)
      have hni := hPW_int i u hu huA huB
      exact ⟨fun h ↦ hni.1 ((hmemA u).mpr h), fun h ↦ hni.2 ((hmemB u).mpr h)⟩
    · dsimp only
      rw [List.disjoint_left]
      intro z hz₁ hz₂
      rw [Walk.support_map] at hz₁ hz₂
      obtain ⟨u₁, hu₁, rfl⟩ := List.mem_map.mp hz₁
      obtain ⟨u₂, hu₂, heq⟩ := List.mem_map.mp hz₂
      exact List.disjoint_left.mp (hPW_disj hij) hu₁ (Subtype.ext heq ▸ hu₂)
  push Not at hno_W₀
  obtain ⟨X, hX_lt, hX_sep⟩ := hno_W₀
  let S : Set W := Subtype.val '' (X : Set W₀)
  have hS_fin : S.Finite := X.finite_toSet.image Subtype.val
  have hS_card_le : S.ncard ≤ t := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    omega
  have hS_hits_P : ∀ i : Fin t, ∃ v ∈ (P i).support, v ∈ S := by
    intro i
    have hPi_W₀ : ∀ z ∈ (P i).support, z ∈ W₀ :=
      fun z hz ↦ hK_sub (Set.mem_iUnion.mpr ⟨i, hz⟩)
    let q : (H.induce W₀).Walk ⟨a i, hA_sub (ha i)⟩ ⟨b i, hB_sub (hb i)⟩ :=
      (P i).induce W₀ hPi_W₀
    obtain ⟨u, hu_supp, hu_X⟩ :=
      hX_sep ⟨a i, hA_sub (ha i)⟩ ((hmemA _).mpr (ha i))
        ⟨b i, hB_sub (hb i)⟩ ((hmemB _).mpr (hb i)) q
    exact ⟨u.1, mem_support_of_mem_support_induce (P i) hPi_W₀ hu_supp, ⟨u, hu_X, rfl⟩⟩
  have hhit_inj : ∀ i j : Fin t, (hS_hits_P i).choose = (hS_hits_P j).choose → i = j := by
    intro i j hij
    by_contra hne
    exact List.disjoint_left.mp (hdisj hne) (hS_hits_P i).choose_spec.1
      (hij ▸ (hS_hits_P j).choose_spec.1)
  let f : Fin t → hS_fin.toFinset := fun i ↦
    ⟨(hS_hits_P i).choose, hS_fin.mem_toFinset.mpr (hS_hits_P i).choose_spec.2⟩
  have hf_inj : Function.Injective f := fun i j hij ↦ hhit_inj i j (congrArg Subtype.val hij)
  have hS_card_ge : t ≤ S.ncard := by
    have hle := Fintype.card_le_of_injective f hf_inj
    simpa [Set.ncard_eq_toFinset_card S hS_fin] using hle
  have hS_card : S.ncard = t := le_antisymm hS_card_le hS_card_ge
  have hS_sub_K : S ⊆ K := by
    intro s hs
    have hcard_eq : Fintype.card (Fin t) = Fintype.card hS_fin.toFinset := by
      rw [Fintype.card_fin, Fintype.card_coe, ← Set.ncard_eq_toFinset_card S hS_fin, hS_card]
    have hf_surj : Function.Surjective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩ |>.2
    obtain ⟨i, hi⟩ := hf_surj ⟨s, hS_fin.mem_toFinset.mpr hs⟩
    have hval : (hS_hits_P i).choose = s := congrArg Subtype.val hi
    exact Set.mem_iUnion.mpr ⟨i, hval ▸ (hS_hits_P i).choose_spec.1⟩
  have hS_sep : H.IsSetSeparator A B S := by
    by_contra hnot
    let Sfin : Finset W := hS_fin.toFinset
    have hSfin_coe : (Sfin : Set W) = S := Set.Finite.coe_toFinset hS_fin
    have hSfin_not : ¬ H.IsSetSeparator A B (Sfin : Set W) := hSfin_coe.symm ▸ hnot
    have hSfin_mem : Sfin ∈ powK := by
      rw [Finset.mem_powerset]
      intro z hz
      exact hK_fin.mem_toFinset.mpr (hS_sub_K (hS_fin.mem_toFinset.mp hz))
    have hex := hwalk_of_not_sep Sfin hSfin_not
    let x := hex.choose
    have hxA : x ∈ A := hex.choose_spec.1
    let y := hex.choose_spec.2.choose
    have hyB : y ∈ B := hex.choose_spec.2.choose_spec.1
    let q : H.Walk x y := hex.choose_spec.2.choose_spec.2.choose
    have hq_avoids : ∀ v ∈ q.support, v ∉ S := fun v hv ↦
      hSfin_coe ▸ hex.choose_spec.2.choose_spec.2.choose_spec v hv
    have hq_W₀ : ∀ v ∈ q.support, v ∈ W₀ := by
      intro v hv
      refine .inr (Set.mem_biUnion hSfin_mem ?_)
      dsimp only [walkVerts]
      rw [dite_eq_right hSfin_not]
      exact hv
    obtain ⟨u, hu_supp, hu_X⟩ :=
      hX_sep ⟨x, hA_sub hxA⟩ ((hmemA _).mpr hxA)
        ⟨y, hB_sub hyB⟩ ((hmemB _).mpr hyB) (q.induce W₀ hq_W₀)
    exact hq_avoids u.1 (mem_support_of_mem_support_induce q hq_W₀ hu_supp) ⟨u, hu_X, rfl⟩
  exact ⟨t, S, ⟨a, b, P, ha, hb, hP, hint, hdisj⟩, hS_fin, hS_card, hS_sep⟩

/-- Lower bound on `minSepCard` by any finite separator. -/
theorem minSepCard_le_ncard {H : SimpleGraph W} {A B S : Set W}
    (hS_fin : S.Finite) (hS_sep : H.IsSetSeparator A B S) :
    H.minSepCard A B ≤ S.ncard :=
  Nat.sInf_le ⟨S, hS_fin, rfl, hS_sep⟩

/-- Every pair of finite vertex sets admits a finite separator achieving `minSepCard`. -/
theorem exists_setSeparator_ncard_eq_minSepCard {H : SimpleGraph W} {A B : Set W} (hA : A.Finite) :
    ∃ S : Set W, S.Finite ∧ S.ncard = H.minSepCard A B ∧ H.IsSetSeparator A B S := by
  have hmem := Nat.sInf_mem
    (s := {n : ℕ | ∃ S : Set W, S.Finite ∧ S.ncard = n ∧ H.IsSetSeparator A B S})
    ⟨A.ncard, A, hA, rfl, H.isSetSeparator_self_left A B⟩
  simpa only [Set.mem_ofPred_eq, minSepCard_def] using hmem

/-- `H` admits `minSepCard H A B` pairwise vertex-disjoint `A`–`B` paths. -/
theorem hasDisjointPaths_minSepCard {H : SimpleGraph W} {A B : Set W}
    (hA : A.Finite) (hB : B.Finite) :
    H.HasDisjointPaths A B (H.minSepCard A B) := by
  obtain ⟨k, S, hpaths, hS_fin, hS_card, hS_sep⟩ :=
    exists_disjointPaths_and_setSeparator_of_finite (H := H) hA hB
  obtain ⟨S', hS'_fin, hS'_card, hS'_sep⟩ :=
    exists_setSeparator_ncard_eq_minSepCard (H := H) (B := B) hA
  have hpaths_copy := hpaths
  obtain ⟨a, b, P, ha, hb, -, -, hdisj⟩ := hpaths_copy
  have hle1 : H.minSepCard A B ≤ k := hS_card ▸ minSepCard_le_ncard hS_fin hS_sep
  have hle2 : k ≤ H.minSepCard A B :=
    hS'_card ▸ card_le_ncard_of_isSetSeparator ha hb hdisj hS'_fin hS'_sep
  have heq : k = H.minSepCard A B := le_antisymm hle2 hle1
  exact heq ▸ hpaths

/-- Predicate characterization of `HasDisjointPaths` via `minSepCard`. -/
theorem hasDisjointPaths_iff_le_minSepCard {H : SimpleGraph W} {A B : Set W}
    (hA : A.Finite) (hB : B.Finite) (k : ℕ) :
    H.HasDisjointPaths A B k ↔ k ≤ H.minSepCard A B := by
  constructor
  · rintro ⟨a, b, P, ha, hb, -, -, hdisj⟩
    obtain ⟨S, hS_fin, hS_card, hS_sep⟩ :=
      exists_setSeparator_ncard_eq_minSepCard (H := H) (B := B) hA
    exact hS_card ▸ card_le_ncard_of_isSetSeparator ha hb hdisj hS_fin hS_sep
  · intro hle
    exact (hasDisjointPaths_minSepCard hA hB).mono hle

end InfiniteMenger

/-! ### 3. Submodular Uncrossing and Canonical Minimum-Reach Separator -/

section MinLeftReach

private lemma notMem_of_mem_leftReach {H : SimpleGraph W} {B S : Set W} {v : W}
    (hv : v ∈ H.leftReach B S) : v ∉ S := by
  obtain ⟨_, _, p, hp⟩ := hv
  exact hp v p.end_mem_support

private lemma sdiff_subset_leftReach (H : SimpleGraph W) (B S : Set W) :
    B \ S ⊆ H.leftReach B S := by
  intro b ⟨hbB, hbS⟩
  refine ⟨b, hbB, .nil, fun x hx ↦ ?_⟩
  simp only [Walk.support_nil, List.mem_singleton] at hx
  exact hx ▸ hbS

private lemma disjoint_of_isSetSeparator_leftReach {H : SimpleGraph W} {B A S : Set W}
    (hsep : H.IsSetSeparator B A S) : Disjoint A (H.leftReach B S) := by
  rw [Set.disjoint_left]
  intro a haA ⟨b, hbB, p, hp⟩
  obtain ⟨v, hv_supp, hvS⟩ := hsep b hbB a haA p
  exact hp v hv_supp hvS

private lemma adj_mem_leftReach_or_sep {H : SimpleGraph W} {B S : Set W} {u v : W}
    (hu : u ∈ H.leftReach B S) (huv : H.Adj u v) :
    v ∈ H.leftReach B S ∨ v ∈ S := by
  by_cases hvS : v ∈ S
  · exact .inr hvS
  · left
    obtain ⟨b, hbB, p, hp⟩ := hu
    refine ⟨b, hbB, p.concat huv, fun x hx ↦ ?_⟩
    simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx' | rfl
    · exact hp x hx'
    · exact hvS

/-- Uncrossing of two finite `B`–`A` separators `S₁` and `S₂`. -/
private lemma uncross_separators {H : SimpleGraph W} {B A S₁ S₂ : Set W}
    (hS₁_fin : S₁.Finite) (hS₂_fin : S₂.Finite)
    (hS₁_sep : H.IsSetSeparator B A S₁) (hS₂_sep : H.IsSetSeparator B A S₂) :
    let L₁ := H.leftReach B S₁
    let L₂ := H.leftReach B S₂
    let R₁ := (L₁ ∪ S₁)ᶜ
    let R₂ := (L₂ ∪ S₂)ᶜ
    let S_cap := (S₁ \ R₂) ∪ (S₂ \ R₁)
    let S_cup := (S₁ \ L₂) ∪ (S₂ \ L₁)
    S_cap.Finite ∧ S_cup.Finite ∧
    S_cap.ncard + S_cup.ncard = S₁.ncard + S₂.ncard ∧
    H.IsSetSeparator B A S_cap ∧ H.IsSetSeparator B A S_cup ∧
    H.leftReach B S_cap ⊆ L₁ ∩ L₂ := by
  intro L₁ L₂ R₁ R₂ S_cap S_cup
  have hScap_fin : S_cap.Finite := hS₁_fin.sdiff.union hS₂_fin.sdiff
  have hScup_fin : S_cup.Finite := hS₁_fin.sdiff.union hS₂_fin.sdiff
  have hunion : S_cap ∪ S_cup = S₁ ∪ S₂ := by
    ext x
    simp only [S_cap, S_cup, R₁, R₂, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff]
    tauto
  have hinter : S_cap ∩ S_cup = S₁ ∩ S₂ := by
    ext x
    simp only [S_cap, S_cup, R₁, R₂, Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff,
      Set.mem_compl_iff]
    constructor
    · rintro ⟨(⟨hx1, hnr2⟩ | ⟨hx2, hnr1⟩), (⟨hx1', hnl2⟩ | ⟨hx2', hnl1⟩)⟩
      · exact ⟨hx1, by tauto⟩
      · exact ⟨hx1, hx2'⟩
      · exact ⟨hx1', hx2⟩
      · exact ⟨by tauto, hx2⟩
    · rintro ⟨hx1, hx2⟩
      exact ⟨.inl ⟨hx1, fun h ↦ h (.inr hx2)⟩,
        .inl ⟨hx1, fun h ↦ notMem_of_mem_leftReach h hx2⟩⟩
  have hcard : S_cap.ncard + S_cup.ncard = S₁.ncard + S₂.ncard := by
    rw [← Set.ncard_union_add_ncard_inter S_cap S_cup hScap_fin hScup_fin,
      hunion, hinter, Set.ncard_union_add_ncard_inter S₁ S₂ hS₁_fin hS₂_fin]
  have hLcap_sub : H.leftReach B S_cap ⊆ L₁ ∩ L₂ := by
    rintro v ⟨b, hbB, p, hp⟩
    have hstay : ∀ {u w : W} (q : H.Walk u w),
        u ∈ L₁ ∩ L₂ → (∀ x ∈ q.support, x ∉ S_cap) → w ∈ L₁ ∩ L₂ := by
      intro u w q
      induction q with
      | nil => intro hu _; exact hu
      | @cons u c w huc tail ih =>
        intro hu hq
        have hc_not : c ∉ S_cap :=
          hq c (List.mem_cons_of_mem u (Walk.start_mem_support tail))
        have hc1 : c ∈ L₁ ∨ c ∈ S₁ := adj_mem_leftReach_or_sep hu.1 huc
        have hc2 : c ∈ L₂ ∨ c ∈ S₂ := adj_mem_leftReach_or_sep hu.2 huc
        have hc_nr1 : c ∉ R₁ := fun h ↦ h hc1
        have hc_nr2 : c ∉ R₂ := fun h ↦ h hc2
        have hcL1 : c ∈ L₁ := hc1.resolve_right fun hcS1 ↦ hc_not (.inl ⟨hcS1, hc_nr2⟩)
        have hcL2 : c ∈ L₂ := hc2.resolve_right fun hcS2 ↦ hc_not (.inr ⟨hcS2, hc_nr1⟩)
        exact ih ⟨hcL1, hcL2⟩ fun x hx ↦ hq x (List.mem_cons_of_mem u hx)
    have hb_not : b ∉ S_cap := hp b p.start_mem_support
    have hb1 : b ∈ L₁ ∨ b ∈ S₁ := by
      by_cases h : b ∈ S₁
      · exact .inr h
      · exact .inl (sdiff_subset_leftReach H B S₁ ⟨hbB, h⟩)
    have hb2 : b ∈ L₂ ∨ b ∈ S₂ := by
      by_cases h : b ∈ S₂
      · exact .inr h
      · exact .inl (sdiff_subset_leftReach H B S₂ ⟨hbB, h⟩)
    have hbL1 : b ∈ L₁ := hb1.resolve_right fun hbS1 ↦ hb_not (.inl ⟨hbS1, fun h ↦ h hb2⟩)
    have hbL2 : b ∈ L₂ := hb2.resolve_right fun hbS2 ↦ hb_not (.inr ⟨hbS2, fun h ↦ h hb1⟩)
    exact hstay p ⟨hbL1, hbL2⟩ hp
  have hScap_sep : H.IsSetSeparator B A S_cap := by
    intro b hbB a haA p
    by_contra hnot
    push Not at hnot
    have haL : a ∈ L₁ ∩ L₂ := hLcap_sub ⟨b, hbB, p, hnot⟩
    exact Set.disjoint_left.mp (disjoint_of_isSetSeparator_leftReach hS₁_sep) haA haL.1
  have hScup_sep : H.IsSetSeparator B A S_cup := by
    intro b hbB a haA p
    by_contra hnot
    push Not at hnot
    have hstay : ∀ {u w : W} (q : H.Walk u w),
        u ∈ L₁ ∪ L₂ → (∀ x ∈ q.support, x ∉ S_cup) → w ∈ L₁ ∪ L₂ := by
      intro u w q
      induction q with
      | nil => intro hu _; exact hu
      | @cons u c w huc tail ih =>
        intro hu hq
        have hc_not : c ∉ S_cup :=
          hq c (List.mem_cons_of_mem u (Walk.start_mem_support tail))
        have hcU : c ∈ L₁ ∪ L₂ := by
          rcases hu with hu1 | hu2
          · rcases adj_mem_leftReach_or_sep hu1 huc with hcL1 | hcS1
            · exact .inl hcL1
            · refine .inr (by_contra fun hnl2 ↦ hc_not (.inl ⟨hcS1, hnl2⟩))
          · rcases adj_mem_leftReach_or_sep hu2 huc with hcL2 | hcS2
            · exact .inr hcL2
            · refine .inl (by_contra fun hnl1 ↦ hc_not (.inr ⟨hcS2, hnl1⟩))
        exact ih hcU fun x hx ↦ hq x (List.mem_cons_of_mem u hx)
    have hb_not : b ∉ S_cup := hnot b p.start_mem_support
    have hbU : b ∈ L₁ ∪ L₂ := by
      by_cases hbS1 : b ∈ S₁
      · exact .inr (by_contra fun hnl2 ↦ hb_not (.inl ⟨hbS1, hnl2⟩))
      · exact .inl (sdiff_subset_leftReach H B S₁ ⟨hbB, hbS1⟩)
    rcases hstay p hbU hnot with haL1 | haL2
    · exact Set.disjoint_left.mp (disjoint_of_isSetSeparator_leftReach hS₁_sep) haA haL1
    · exact Set.disjoint_left.mp (disjoint_of_isSetSeparator_leftReach hS₂_sep) haA haL2
  exact ⟨hScap_fin, hScup_fin, hcard, hScap_sep, hScup_sep, hLcap_sub⟩

/-- **Canonical minimum-reach minimum separator**: for any finite `B, A : Set W` in any simple
graph `H`, there exists a minimum `B`–`A` separator `X*` whose `B`-reachable side `leftReach H B X*`
is contained in `leftReach H B S` for every minimum `B`–`A` separator `S`. -/
theorem exists_minLeftReach_minSeparator {H : SimpleGraph W} {B A : Set W}
    (hB : B.Finite) (hA : A.Finite) :
    ∃ Xstar : Set W,
      Xstar.Finite ∧ Xstar.ncard = H.minSepCard B A ∧ H.IsSetSeparator B A Xstar ∧
      ∀ S : Set W, S.Finite → S.ncard = H.minSepCard B A → H.IsSetSeparator B A S →
        H.leftReach B Xstar ⊆ H.leftReach B S := by
  classical
  let κ := H.minSepCard B A
  obtain ⟨b, a, P, hb, ha, -, -, hdisj⟩ := hasDisjointPaths_minSepCard (H := H) hB hA
  let K : Set W := ⋃ i : Fin κ, {v : W | v ∈ (P i).support}
  have hK_fin : K.Finite := Set.finite_iUnion fun i ↦ (P i).support.finite_toSet
  let ℳ : Finset (Finset W) :=
    hK_fin.toFinset.powerset.filter fun S ↦ S.card = κ ∧ H.IsSetSeparator B A (S : Set W)
  have hmem_ℳ : ∀ S : Set W, S.Finite → S.ncard = κ → H.IsSetSeparator B A S →
      ∃ T ∈ ℳ, (T : Set W) = S := by
    intro S hS_fin hS_card hS_sep
    have hsub := (subset_iUnion_support_of_ncard_eq hb ha hdisj hS_fin hS_card.le hS_sep).2
    refine ⟨hS_fin.toFinset, ?_, Set.Finite.coe_toFinset hS_fin⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun x hx ↦ hK_fin.mem_toFinset.mpr (hsub (hS_fin.mem_toFinset.mp hx)),
      ?_, by simpa [Set.Finite.coe_toFinset] using hS_sep⟩
    rw [← Set.ncard_eq_toFinset_card S hS_fin]
    exact hS_card
  obtain ⟨S₀, hS₀_fin, hS₀_card, hS₀_sep⟩ :=
    exists_setSeparator_ncard_eq_minSepCard (H := H) (B := A) hB
  obtain ⟨T₀, hT₀_mem, -⟩ := hmem_ℳ S₀ hS₀_fin hS₀_card hS₀_sep
  have hℳ_ne : ℳ.Nonempty := ⟨T₀, hT₀_mem⟩
  have hfold : ∀ 𝒯 : Finset (Finset W), 𝒯 ⊆ ℳ → 𝒯.Nonempty →
      ∃ X : Set W, X.Finite ∧ X.ncard = κ ∧ H.IsSetSeparator B A X ∧
        ∀ T ∈ 𝒯, H.leftReach B X ⊆ H.leftReach B (T : Set W) := by
    intro 𝒯
    induction 𝒯 using Finset.induction_on with
    | empty => intro _ hne; exact (Finset.not_nonempty_empty hne).elim
    | @insert T 𝒯' hTnot ih =>
      intro hsub _
      have hT_ℳ : T ∈ ℳ := hsub (Finset.mem_insert_self T 𝒯')
      have hT_spec := (Finset.mem_filter.mp hT_ℳ).2
      have hT_card : (T : Set W).ncard = κ := by rw [Set.ncard_coe_finset]; exact hT_spec.1
      by_cases hne' : 𝒯'.Nonempty
      · obtain ⟨X', hX'_fin, hX'_card, hX'_sep, hX'_min⟩ :=
          ih (fun U hU ↦ hsub (Finset.mem_insert_of_mem hU)) hne'
        have hunc := uncross_separators hX'_fin T.finite_toSet hX'_sep hT_spec.2
        dsimp only at hunc
        obtain ⟨hScap_fin, hScup_fin, hsum, hScap_sep, hScup_sep, hLsub⟩ := hunc
        have hle_cap : κ ≤ (((X' \ (H.leftReach B (T : Set W) ∪ (T : Set W))ᶜ) ∪
            ((T : Set W) \ (H.leftReach B X' ∪ X')ᶜ))).ncard :=
          minSepCard_le_ncard hScap_fin hScap_sep
        have hle_cup : κ ≤ (((X' \ H.leftReach B (T : Set W)) ∪
            ((T : Set W) \ H.leftReach B X'))).ncard :=
          minSepCard_le_ncard hScup_fin hScup_sep
        have hcap_eq : (((X' \ (H.leftReach B (T : Set W) ∪ (T : Set W))ᶜ) ∪
            ((T : Set W) \ (H.leftReach B X' ∪ X')ᶜ))).ncard = κ := by
          omega
        refine ⟨_, hScap_fin, hcap_eq, hScap_sep, fun U hU ↦ ?_⟩
        rcases Finset.mem_insert.mp hU with rfl | hU'
        · exact hLsub.trans Set.inter_subset_right
        · exact hLsub.trans (Set.inter_subset_left.trans (hX'_min U hU'))
      · rw [Finset.not_nonempty_iff_eq_empty] at hne'
        subst hne'
        refine ⟨(T : Set W), T.finite_toSet, hT_card, hT_spec.2, fun U hU ↦ ?_⟩
        rw [Finset.mem_singleton.mp hU]
  obtain ⟨Xstar, hX_fin, hX_card, hX_sep, hX_min⟩ := hfold ℳ Finset.Subset.rfl hℳ_ne
  refine ⟨Xstar, hX_fin, hX_card, hX_sep, fun S hS_fin hS_card hS_sep ↦ ?_⟩
  obtain ⟨T, hT_ℳ, hT_eq⟩ := hmem_ℳ S hS_fin hS_card hS_sep
  exact hT_eq ▸ hX_min T hT_ℳ

/-- **Crucial boundary corollary**: if `X*` minimizes `leftReach H B ·` over minimum `B`–`A`
separators, then every minimum `B`–`A` separator `S` satisfies `S ∩ B ⊆ X* ∩ B`. -/
theorem inter_subset_of_minLeftReach {H : SimpleGraph W} {B Xstar S : Set W}
    (hmin : H.leftReach B Xstar ⊆ H.leftReach B S) :
    S ∩ B ⊆ Xstar ∩ B := by
  intro b ⟨hbS, hbB⟩
  refine ⟨?_, hbB⟩
  by_contra hbX
  have hbLX : b ∈ H.leftReach B Xstar := sdiff_subset_leftReach H B Xstar ⟨hbB, hbX⟩
  exact notMem_of_mem_leftReach (hmin hbLX) hbS

end MinLeftReach

/-! ### 4. Contraction Graph, Walk Lifting, and the One-Step Drop Lemma -/

section ContractionDrop

/-- Ordinary vertices outside `F` and outside `⋃ r ∈ J, C r`. -/
abbrev OrdVert {V ι : Type*} (F : Set V) (C : ι → Set V) (J : Finset ι) :=
  {v : V // v ∉ F ∧ ∀ r ∈ J, v ∉ C r}

/-- Vertex type of the contraction graph `H_J`: ordinary vertices plus contracted indices `J`. -/
abbrev ContractVert {V ι : Type*} (F : Set V) (C : ι → Set V) (J : Finset ι) :=
  OrdVert F C J ⊕ {r : ι // r ∈ J}

/-- The contraction graph `H_J` obtained from `G - F` by contracting each pairwise adjacent branch
set `C r` (`r ∈ J`) to a single vertex `Sum.inr ⟨r, hr⟩`. -/
def contractGraph {V ι : Type*} (G : SimpleGraph V) (F : Set V)
    (C : ι → Set V) (J : Finset ι) : SimpleGraph (ContractVert F C J) where
  Adj u v := match u, v with
    | .inl x, .inl y => G.Adj x.1 y.1
    | .inl x, .inr r => ∃ z ∈ C r.1, G.Adj x.1 z
    | .inr r, .inl y => ∃ z ∈ C r.1, G.Adj z y.1
    | .inr r, .inr s => r ≠ s
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · exact h.symm
    · rcases h with ⟨z, hz, hxz⟩; exact ⟨z, hz, hxz.symm⟩
    · rcases h with ⟨z, hz, hzy⟩; exact ⟨z, hz, hzy.symm⟩
    · exact h.symm⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | inl x => exact h.ne rfl
    | inr r => exact h rfl⟩

@[simp] lemma contractGraph_adj_inl_inl {V ι : Type*} {G : SimpleGraph V} {F : Set V}
    {C : ι → Set V} {J : Finset ι} (x y : OrdVert F C J) :
    (contractGraph G F C J).Adj (.inl x) (.inl y) ↔ G.Adj x.1 y.1 := Iff.rfl

@[simp] lemma contractGraph_adj_inl_inr {V ι : Type*} {G : SimpleGraph V} {F : Set V}
    {C : ι → Set V} {J : Finset ι} (x : OrdVert F C J) (r : {r : ι // r ∈ J}) :
    (contractGraph G F C J).Adj (.inl x) (.inr r) ↔ ∃ z ∈ C r.1, G.Adj x.1 z := Iff.rfl

@[simp] lemma contractGraph_adj_inr_inl {V ι : Type*} {G : SimpleGraph V} {F : Set V}
    {C : ι → Set V} {J : Finset ι} (r : {r : ι // r ∈ J}) (y : OrdVert F C J) :
    (contractGraph G F C J).Adj (.inr r) (.inl y) ↔ ∃ z ∈ C r.1, G.Adj z y.1 := Iff.rfl

@[simp] lemma contractGraph_adj_inr_inr {V ι : Type*} {G : SimpleGraph V} {F : Set V}
    {C : ι → Set V} {J : Finset ι} (r s : {r : ι // r ∈ J}) :
    (contractGraph G F C J).Adj (.inr r) (.inr s) ↔ r ≠ s := Iff.rfl

/-- The finite set of contracted vertices `B_J = range Sum.inr` in `contractGraph G F C J`. -/
def contractBase {V ι : Type*} (F : Set V) (C : ι → Set V) (J : Finset ι) :
    Set (ContractVert F C J) :=
  Set.range Sum.inr

@[simp] lemma mem_contractBase_iff {V ι : Type*} {F : Set V} {C : ι → Set V} {J : Finset ι}
    {v : ContractVert F C J} :
    v ∈ contractBase F C J ↔ ∃ r : {r : ι // r ∈ J}, Sum.inr r = v := Iff.rfl

/-- Lift a vertex subset `A ⊆ V` into the ordinary vertices of `contractGraph G F C J`. -/
def liftSet {V ι : Type*} (F : Set V) (C : ι → Set V) (J : Finset ι) (A : Set V) :
    Set (ContractVert F C J) :=
  {v | ∃ x : OrdVert F C J, v = Sum.inl x ∧ x.1 ∈ A}

@[simp] lemma mem_liftSet_iff {V ι : Type*} {F : Set V} {C : ι → Set V} {J : Finset ι}
    {A : Set V} {v : ContractVert F C J} :
    v ∈ liftSet F C J A ↔ ∃ x : OrdVert F C J, v = Sum.inl x ∧ x.1 ∈ A := Iff.rfl

/-- `contractBase` is finite. -/
theorem contractBase_finite {V ι : Type*} (F : Set V) (C : ι → Set V) (J : Finset ι) :
    (contractBase F C J).Finite :=
  Set.finite_range Sum.inr

/-- `liftSet` preserves finiteness. -/
theorem liftSet_finite {V ι : Type*} (F : Set V) (C : ι → Set V) (J : Finset ι)
    {A : Set V} (hA : A.Finite) : (liftSet F C J A).Finite := by
  have hsub : liftSet F C J A ⊆ (fun x : OrdVert F C J ↦ Sum.inl x) '' {x | x.1 ∈ A} := by
    rintro _ ⟨x, rfl, hxA⟩
    exact ⟨x, hxA, rfl⟩
  have hpre : ({x : OrdVert F C J | x.1 ∈ A}).Finite :=
    hA.preimage Subtype.val_injective.injOn
  exact (hpre.image _).subset hsub

/-- When `G` is locally finite and every `C r` (`r ∈ J`) is finite, `contractGraph G F C J` admits
a `LocallyFinite` instance. -/
theorem nonempty_locallyFinite_contractGraph {V ι : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] (F : Set V) (C : ι → Set V) (J : Finset ι)
    (hC_fin : ∀ r ∈ J, (C r).Finite) :
    Nonempty (contractGraph G F C J).LocallyFinite := by
  classical
  refine ⟨fun v ↦ ?_⟩
  have hfin_nbr : ((contractGraph G F C J).neighborSet v).Finite := by
    cases v with
    | inl x =>
      have hsub : (contractGraph G F C J).neighborSet (.inl x) ⊆
          liftSet F C J (G.neighborSet x.1) ∪ contractBase F C J := by
        rintro (y | s) h
        · exact .inl ⟨y, rfl, h⟩
        · exact .inr ⟨s, rfl⟩
      have hG : (G.neighborSet x.1).Finite := by
        rw [← coe_neighborFinset]; exact (G.neighborFinset x.1).finite_toSet
      exact ((liftSet_finite F C J hG).union (contractBase_finite F C J)).subset hsub
    | inr r =>
      let nbrC : Set V := ⋃ z ∈ C r.1, G.neighborSet z
      have hnbrC_fin : nbrC.Finite := (hC_fin r.1 r.2).biUnion fun z _ ↦ by
        rw [← coe_neighborFinset]; exact (G.neighborFinset z).finite_toSet
      have hsub : (contractGraph G F C J).neighborSet (.inr r) ⊆
          liftSet F C J nbrC ∪ contractBase F C J := by
        rintro (y | s) h
        · rcases h with ⟨z, hz, hzy⟩
          exact .inl ⟨y, rfl, Set.mem_biUnion hz hzy⟩
        · exact .inr ⟨s, rfl⟩
      exact ((liftSet_finite F C J hnbrC_fin).union (contractBase_finite F C J)).subset hsub
  let _ : Finite ((contractGraph G F C J).neighborSet v) := hfin_nbr.to_subtype
  exact Fintype.ofFinite _

/-- Bound the number of indices `r ∈ I` whose contracted vertex `Sum.inr ⟨r, _⟩` lies in a finite
set `X`. -/
theorem card_le_ncard_of_mem_inr {V ι : Type*} {F : Set V} {C : ι → Set V} {J I : Finset ι}
    {X : Set (ContractVert F C J)} (hX : X.Finite)
    (hI : ∀ r ∈ I, ∃ hr : r ∈ J, (Sum.inr ⟨r, hr⟩ : ContractVert F C J) ∈ X) :
    I.card ≤ X.ncard := by
  classical
  let f : I → hX.toFinset := fun r ↦
    ⟨Sum.inr ⟨r.1, (hI r.1 r.2).choose⟩, hX.mem_toFinset.mpr (hI r.1 r.2).choose_spec⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hval : (Sum.inr ⟨a.1, (hI a.1 a.2).choose⟩ : ContractVert F C J) =
        Sum.inr ⟨b.1, (hI b.1 b.2).choose⟩ := congrArg Subtype.val hab
    have hinr := Sum.inr.inj hval
    exact Subtype.ext (by simpa using congrArg (Subtype.val : {r : ι // r ∈ J} → ι) hinr)
  have hle := Fintype.card_le_of_injective f hf_inj
  simpa [Set.ncard_eq_toFinset_card X hX] using hle

/-- Walk contraction: if `f` maps every edge of `G₁` either to equality or to an edge of `G₂`,
any walk in `G₁` whose image avoids `Y` yields a walk in `G₂` avoiding `Y`. -/
private lemma exists_walk_avoiding_of_collapse {α β : Type*} {G₁ : SimpleGraph α}
    {G₂ : SimpleGraph β} {f : α → β} {Y : Set β}
    (hf : ∀ u v, G₁.Adj u v → f u = f v ∨ G₂.Adj (f u) (f v))
    {a b : α} (p : G₁.Walk a b) (hp : ∀ x ∈ p.support, f x ∉ Y) :
    ∃ q : G₂.Walk (f a) (f b), ∀ y ∈ q.support, y ∉ Y := by
  induction p with
  | @nil u =>
    refine ⟨.nil, fun y hy ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton] at hy
    exact hy ▸ hp u (Walk.start_mem_support _)
  | @cons u c v huc tail ih =>
    obtain ⟨q, hq⟩ := ih fun x hx ↦ hp x (List.mem_cons_of_mem u hx)
    rcases hf u c huc with heq | hadj
    · refine ⟨q.copy heq.symm rfl, fun y hy ↦ hq y ?_⟩
      simpa [Walk.support_copy] using hy
    · refine ⟨Walk.cons hadj q, fun y hy ↦ ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hp u (Walk.start_mem_support _)
      · exact hq y hy'

/-- Collapse map `H_{J'} → H_J` for `J' ⊆ J`, sending every `inl x` with `x ∈ C r` (`r ∈ J \ J'`)
to `inr r`. -/
private noncomputable def collapseVert {V ι : Type*} {F : Set V} {C : ι → Set V}
    {J' J : Finset ι} (hsub : J' ⊆ J) : ContractVert F C J' → ContractVert F C J := fun u ↦ by
  classical
  exact match u with
  | .inr r => .inr ⟨r.1, hsub r.2⟩
  | .inl x =>
      if h : ∃ r ∈ J, x.1 ∈ C r then
        .inr ⟨h.choose, h.choose_spec.1⟩
      else
        .inl ⟨x.1, x.2.1, fun r hr hmem ↦ h ⟨r, hr, hmem⟩⟩

private lemma collapseVert_inr {V ι : Type*} {F : Set V} {C : ι → Set V}
    {J' J : Finset ι} (hsub : J' ⊆ J) (r : {r : ι // r ∈ J'}) :
    collapseVert (F := F) (C := C) hsub (.inr r) = .inr ⟨r.1, hsub r.2⟩ := rfl

private lemma collapseVert_inl_mem {V ι : Type*} {F : Set V} {C : ι → Set V}
    (hC_pair : Pairwise fun r s ↦ Disjoint (C r) (C s))
    {J' J : Finset ι} (hsub : J' ⊆ J) (x : OrdVert F C J') {r : ι} (hr : r ∈ J)
    (hx : x.1 ∈ C r) :
    collapseVert (F := F) (C := C) hsub (.inl x) = .inr ⟨r, hr⟩ := by
  classical
  dsimp only [collapseVert]
  have hex : ∃ s ∈ J, x.1 ∈ C s := ⟨r, hr, hx⟩
  rw [dite_eq_left hex]
  congr 1
  apply Subtype.ext
  by_contra hne
  exact Set.disjoint_left.mp (hC_pair hne) hex.choose_spec.2 hx

private lemma collapseVert_inl_notMem {V ι : Type*} {F : Set V} {C : ι → Set V}
    {J' J : Finset ι} (hsub : J' ⊆ J) (x : OrdVert F C J')
    (hx : ∀ r ∈ J, x.1 ∉ C r) :
    collapseVert (F := F) (C := C) hsub (.inl x) = .inl ⟨x.1, x.2.1, hx⟩ := by
  classical
  dsimp only [collapseVert]
  have hnot : ¬ ∃ r ∈ J, x.1 ∈ C r := fun ⟨r, hr, hmem⟩ ↦ hx r hr hmem
  rw [dite_eq_right hnot]

/-- **One-Step Drop Lemma**: if `X*` minimizes `leftReach` among minimum `(B_J, liftSet A)`
separators in `H_J` (of size `κ`), `J' ⊆ J` avoids all indices `r` with `Sum.inr r ∈ X*` and
satisfies `κ < J'.card`, and `Y` is any finite separator of `(B_{J'}, liftSet A)` in `H_{J'}` of
size `≤ κ`, then `Y` avoids `B_{J'}` and its ordinary vertices `YV` separate `⋃ r ∈ J', C r` from
`A` in `G - F`. -/
theorem oneStepDrop_sep_in_G {V ι : Type*} {G : SimpleGraph V}
    {F : Set V} {C : ι → Set V}
    (hC_conn : ∀ r, (G.induce (C r)).Connected)
    (hC_disjF : ∀ r, Disjoint (C r) F)
    (hC_pair : Pairwise fun r s ↦ Disjoint (C r) (C s))
    (hC_adj : ∀ r s, r ≠ s → ∃ x ∈ C r, ∃ y ∈ C s, G.Adj x y)
    {J J' : Finset ι} {A : Set V}
    (hA_sub : ∀ a ∈ A, a ∉ F ∧ ∀ r ∈ J, a ∉ C r)
    {Xstar : Set (ContractVert F C J)}
    (hX_min : ∀ S : Set (ContractVert F C J), S.Finite →
      S.ncard = (contractGraph G F C J).minSepCard (contractBase F C J) (liftSet F C J A) →
      (contractGraph G F C J).IsSetSeparator (contractBase F C J) (liftSet F C J A) S →
      (contractGraph G F C J).leftReach (contractBase F C J) Xstar ⊆
        (contractGraph G F C J).leftReach (contractBase F C J) S)
    (hsub : J' ⊆ J)
    (hJ'_notX : ∀ r ∈ J', ∀ hr : r ∈ J, (Sum.inr ⟨r, hr⟩ : ContractVert F C J) ∉ Xstar)
    (hJ'_gt : (contractGraph G F C J).minSepCard (contractBase F C J) (liftSet F C J A) < J'.card)
    {Y : Set (ContractVert F C J')} (hY_fin : Y.Finite)
    (hY_card : Y.ncard ≤
      (contractGraph G F C J).minSepCard (contractBase F C J) (liftSet F C J A))
    (hY_sep : (contractGraph G F C J').IsSetSeparator (contractBase F C J') (liftSet F C J' A) Y) :
    ∃ YV : Set V, YV.Finite ∧
      YV.ncard ≤ (contractGraph G F C J).minSepCard (contractBase F C J) (liftSet F C J A) ∧
      Disjoint YV F ∧ (∀ r ∈ J', Disjoint YV (C r)) ∧
      ∀ r ∈ J', ∀ x ∈ C r, ∀ a ∈ A, ∀ q : G.Walk x a, ∃ z ∈ q.support, z ∈ F ∪ YV := by
  classical
  let κ := (contractGraph G F C J).minSepCard (contractBase F C J) (liftSet F C J A)
  let φ : ContractVert F C J' → ContractVert F C J := collapseVert hsub
  let Ytilde : Set (ContractVert F C J) := φ '' Y
  have hYtilde_fin : Ytilde.Finite := hY_fin.image φ
  have hYtilde_card_le : Ytilde.ncard ≤ κ := (Set.ncard_image_le hY_fin).trans hY_card
  have hmk_ord : ∀ {r : ι} (_ : r ∉ J') {x : V} (_ : x ∈ C r),
      x ∉ F ∧ ∀ s ∈ J', x ∉ C s := by
    intro r hrJ' x hx
    refine ⟨Set.disjoint_left.mp (hC_disjF r) hx, fun s hsJ' hxs ↦ ?_⟩
    have hne : r ≠ s := fun h ↦ hrJ' (h ▸ hsJ')
    exact Set.disjoint_left.mp (hC_pair hne) hx hxs
  have hfiber_reach : ∀ {u₁ u₂ : ContractVert F C J'} {z : ContractVert F C J},
      φ u₁ = z → φ u₂ = z → z ∉ Ytilde →
      ∃ q : (contractGraph G F C J').Walk u₁ u₂, ∀ v ∈ q.support, v ∉ Y := by
    intro u₁ u₂ z h1 h2 hz
    have hu₁_notY : u₁ ∉ Y := fun h ↦ hz ⟨u₁, h, h1⟩
    cases z with
    | inl x =>
      have hforce_inl : ∀ u : ContractVert F C J', φ u = .inl x →
          ∃ y : OrdVert F C J', u = .inl y ∧ y.1 = x.1 := by
        intro u hu
        cases u with
        | inr r => simp [φ, collapseVert_inr] at hu
        | inl y =>
          dsimp only [φ, collapseVert] at hu
          split_ifs at hu with h
          · exact ⟨y, rfl, congrArg Subtype.val (Sum.inl.inj hu)⟩
      obtain ⟨x₁, rfl, hx₁_eq⟩ := hforce_inl u₁ h1
      obtain ⟨x₂, rfl, hx₂_eq⟩ := hforce_inl u₂ h2
      have hxeq : x₁ = x₂ := Subtype.ext (hx₁_eq.trans hx₂_eq.symm)
      subst hxeq
      refine ⟨.nil, fun v hv ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hv
      exact hv ▸ hu₁_notY
    | inr r =>
      by_cases hrJ' : r.1 ∈ J'
      · have hforce : ∀ u : ContractVert F C J', φ u = .inr r → u = .inr ⟨r.1, hrJ'⟩ := by
          intro u hu
          cases u with
          | inr s =>
            simp only [φ, collapseVert_inr, Sum.inr.injEq] at hu
            have hs_eq : s.1 = r.1 := congrArg Subtype.val hu
            exact congrArg Sum.inr (Subtype.ext hs_eq)
          | inl x =>
            dsimp only [φ, collapseVert] at hu
            split_ifs at hu with h
            have hr_eq : h.choose = r.1 := congrArg Subtype.val (Sum.inr.inj hu)
            exact (x.2.2 r.1 hrJ' (hr_eq ▸ h.choose_spec.2)).elim
        have heq : u₁ = u₂ := (hforce u₁ h1).trans (hforce u₂ h2).symm
        subst heq
        refine ⟨.nil, fun v hv ↦ ?_⟩
        simp only [Walk.support_nil, List.mem_singleton] at hv
        exact hv ▸ hu₁_notY
      · have hforce : ∀ u : ContractVert F C J', φ u = .inr r →
            ∃ x : OrdVert F C J', u = .inl x ∧ x.1 ∈ C r.1 := by
          intro u hu
          cases u with
          | inr s =>
            simp only [φ, collapseVert_inr, Sum.inr.injEq] at hu
            have hs_eq : s.1 = r.1 := congrArg Subtype.val hu
            exact (hrJ' (hs_eq ▸ s.2)).elim
          | inl x =>
            dsimp only [φ, collapseVert] at hu
            split_ifs at hu with h
            have hr_eq : h.choose = r.1 := congrArg Subtype.val (Sum.inr.inj hu)
            exact ⟨x, rfl, hr_eq ▸ h.choose_spec.2⟩
        obtain ⟨x₁, rfl, hx₁C⟩ := hforce u₁ h1
        obtain ⟨x₂, rfl, hx₂C⟩ := hforce u₂ h2
        obtain ⟨p⟩ := (hC_conn r.1).preconnected ⟨x₁.1, hx₁C⟩ ⟨x₂.1, hx₂C⟩
        let ι : G.induce (C r.1) →g contractGraph G F C J' :=
          { toFun := fun y ↦ .inl ⟨y.1, hmk_ord hrJ' y.2⟩
            map_rel' := id }
        refine ⟨p.map ι, fun v hv hvY ↦ ?_⟩
        rw [Walk.support_map] at hv
        rcases List.mem_map.mp hv with ⟨y, -, rfl⟩
        have hφy : φ (ι y) = .inr r :=
          collapseVert_inl_mem hC_pair hsub ⟨y.1, hmk_ord hrJ' y.2⟩ r.2 y.2
        exact hz ⟨ι y, hvY, hφy⟩
  have hedge_lift : ∀ {z₁ z₂ : ContractVert F C J}, (contractGraph G F C J).Adj z₁ z₂ →
      ∃ v₁ v₂ : ContractVert F C J',
        φ v₁ = z₁ ∧ φ v₂ = z₂ ∧ (contractGraph G F C J').Adj v₁ v₂ := by
    intro z₁ z₂ hadj
    rcases z₁ with x₁ | ⟨r₁, hr₁⟩ <;> rcases z₂ with x₂ | ⟨r₂, hr₂⟩
    · let v₁ : OrdVert F C J' := ⟨x₁.1, x₁.2.1, fun s hs ↦ x₁.2.2 s (hsub hs)⟩
      let v₂ : OrdVert F C J' := ⟨x₂.1, x₂.2.1, fun s hs ↦ x₂.2.2 s (hsub hs)⟩
      exact ⟨.inl v₁, .inl v₂, collapseVert_inl_notMem hsub v₁ x₁.2.2,
        collapseVert_inl_notMem hsub v₂ x₂.2.2, hadj⟩
    · rcases hadj with ⟨y, hyC, hxy⟩
      let v₁ : OrdVert F C J' := ⟨x₁.1, x₁.2.1, fun s hs ↦ x₁.2.2 s (hsub hs)⟩
      by_cases hr₂J' : r₂ ∈ J'
      · exact ⟨.inl v₁, .inr ⟨r₂, hr₂J'⟩, collapseVert_inl_notMem hsub v₁ x₁.2.2, rfl,
          ⟨y, hyC, hxy⟩⟩
      · let v₂ : OrdVert F C J' := ⟨y, hmk_ord hr₂J' hyC⟩
        exact ⟨.inl v₁, .inl v₂, collapseVert_inl_notMem hsub v₁ x₁.2.2,
          collapseVert_inl_mem hC_pair hsub v₂ hr₂ hyC, hxy⟩
    · rcases hadj with ⟨y, hyC, hyx⟩
      let v₂ : OrdVert F C J' := ⟨x₂.1, x₂.2.1, fun s hs ↦ x₂.2.2 s (hsub hs)⟩
      by_cases hr₁J' : r₁ ∈ J'
      · exact ⟨.inr ⟨r₁, hr₁J'⟩, .inl v₂, rfl, collapseVert_inl_notMem hsub v₂ x₂.2.2,
          ⟨y, hyC, hyx⟩⟩
      · let v₁ : OrdVert F C J' := ⟨y, hmk_ord hr₁J' hyC⟩
        exact ⟨.inl v₁, .inl v₂, collapseVert_inl_mem hC_pair hsub v₁ hr₁ hyC,
          collapseVert_inl_notMem hsub v₂ x₂.2.2, hyx⟩
    · have hne : r₁ ≠ r₂ := fun h ↦ hadj (Subtype.ext h)
      by_cases hr₁J' : r₁ ∈ J' <;> by_cases hr₂J' : r₂ ∈ J'
      · exact ⟨.inr ⟨r₁, hr₁J'⟩, .inr ⟨r₂, hr₂J'⟩, rfl, rfl, fun h ↦ hne (congrArg Subtype.val h)⟩
      · obtain ⟨x, hxC, y, hyC, hxy⟩ := hC_adj r₁ r₂ hne
        let v₂ : OrdVert F C J' := ⟨y, hmk_ord hr₂J' hyC⟩
        exact ⟨.inr ⟨r₁, hr₁J'⟩, .inl v₂, rfl,
          collapseVert_inl_mem hC_pair hsub v₂ hr₂ hyC, ⟨x, hxC, hxy⟩⟩
      · obtain ⟨x, hxC, y, hyC, hxy⟩ := hC_adj r₁ r₂ hne
        let v₁ : OrdVert F C J' := ⟨x, hmk_ord hr₁J' hxC⟩
        exact ⟨.inl v₁, .inr ⟨r₂, hr₂J'⟩, collapseVert_inl_mem hC_pair hsub v₁ hr₁ hxC, rfl,
          ⟨y, hyC, hxy⟩⟩
      · obtain ⟨x, hxC, y, hyC, hxy⟩ := hC_adj r₁ r₂ hne
        let v₁ : OrdVert F C J' := ⟨x, hmk_ord hr₁J' hxC⟩
        let v₂ : OrdVert F C J' := ⟨y, hmk_ord hr₂J' hyC⟩
        exact ⟨.inl v₁, .inl v₂, collapseVert_inl_mem hC_pair hsub v₁ hr₁ hxC,
          collapseVert_inl_mem hC_pair hsub v₂ hr₂ hyC, hxy⟩
  have hwalk_lift : ∀ {z₁ z₂ : ContractVert F C J} (p : (contractGraph G F C J).Walk z₁ z₂),
      (∀ z ∈ p.support, z ∉ Ytilde) →
      ∀ u₁ u₂ : ContractVert F C J', φ u₁ = z₁ → φ u₂ = z₂ →
      ∃ q : (contractGraph G F C J').Walk u₁ u₂, ∀ v ∈ q.support, v ∉ Y := by
    intro z₁ z₂ p
    induction p with
    | @nil z =>
      intro hp u₁ u₂ h1 h2
      exact hfiber_reach h1 h2 (hp z (Walk.start_mem_support _))
    | @cons z c w hzc tail ih =>
      intro hp u₁ u₂ h1 h2
      obtain ⟨v₁, v₂, hv₁, hv₂, hadj'⟩ := hedge_lift hzc
      obtain ⟨q₁, hq₁⟩ := hfiber_reach h1 hv₁ (hp z (Walk.start_mem_support _))
      obtain ⟨q₂, hq₂⟩ := ih (fun x hx ↦ hp x (List.mem_cons_of_mem z hx)) v₂ u₂ hv₂ h2
      refine ⟨q₁.append (Walk.cons hadj' q₂), fun v hv ↦ ?_⟩
      rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.mem_append] at hv
      rcases hv with hv1 | hv2
      · exact hq₁ v hv1
      · exact hq₂ v hv2
  have hYtilde_sep :
      (contractGraph G F C J).IsSetSeparator (contractBase F C J) (liftSet F C J A) Ytilde := by
    rw [isSetSeparator_iff]
    intro b hb a ha p
    by_contra hnot
    push Not at hnot
    rcases hb with ⟨⟨r₀, hr₀⟩, rfl⟩
    rcases ha with ⟨x_a, rfl, hxaA⟩
    let a' : OrdVert F C J' := ⟨x_a.1, x_a.2.1, fun s hs ↦ x_a.2.2 s (hsub hs)⟩
    have ha'_lift : Sum.inl a' ∈ liftSet F C J' A := ⟨a', rfl, hxaA⟩
    have hφa' : φ (.inl a') = .inl x_a := collapseVert_inl_notMem hsub a' x_a.2.2
    by_cases hr₀J' : r₀ ∈ J'
    · obtain ⟨q, hq⟩ := hwalk_lift p hnot (.inr ⟨r₀, hr₀J'⟩) (.inl a') rfl hφa'
      obtain ⟨v, hv_supp, hvY⟩ := hY_sep _ ⟨⟨r₀, hr₀J'⟩, rfl⟩ _ ha'_lift q
      exact hq v hv_supp hvY
    · have hex_s : ∃ s : {s : ι // s ∈ J'}, Sum.inr s ∉ Y := by
        by_contra hall
        push Not at hall
        have hcard_le : J'.card ≤ Y.ncard := by
          let f : J' → hY_fin.toFinset := fun s ↦ ⟨.inr s, hY_fin.mem_toFinset.mpr (hall s)⟩
          have hf_inj : Function.Injective f := fun s₁ s₂ h ↦
            Sum.inr.inj (congrArg Subtype.val h)
          have hle := Fintype.card_le_of_injective f hf_inj
          simpa [Set.ncard_eq_toFinset_card Y hY_fin] using hle
        omega
      obtain ⟨⟨s, hsJ'⟩, hs_notY⟩ := hex_s
      have hne : r₀ ≠ s := fun h ↦ hr₀J' (h ▸ hsJ')
      obtain ⟨x₀, hx₀C, y₀, hy₀C, hx₀y₀⟩ := hC_adj r₀ s hne
      let u₀ : OrdVert F C J' := ⟨x₀, hmk_ord hr₀J' hx₀C⟩
      have hφu₀ : φ (.inl u₀) = .inr ⟨r₀, hr₀⟩ :=
        collapseVert_inl_mem hC_pair hsub u₀ hr₀ hx₀C
      obtain ⟨q, hq⟩ := hwalk_lift p hnot (.inl u₀) (.inl a') hφu₀ hφa'
      have hadj_su : (contractGraph G F C J').Adj (.inr ⟨s, hsJ'⟩) (.inl u₀) :=
        ⟨y₀, hy₀C, hx₀y₀.symm⟩
      obtain ⟨v, hv_supp, hvY⟩ :=
        hY_sep _ ⟨⟨s, hsJ'⟩, rfl⟩ _ ha'_lift (Walk.cons hadj_su q)
      rcases List.mem_cons.mp hv_supp with rfl | hv_q
      · exact hs_notY hvY
      · exact hq v hv_q hvY
  have hYtilde_card : Ytilde.ncard = κ :=
    le_antisymm hYtilde_card_le (minSepCard_le_ncard hYtilde_fin hYtilde_sep)
  have hY_no_inr : ∀ r : {r : ι // r ∈ J'}, Sum.inr r ∉ Y := by
    intro r hrY
    have hmem : Sum.inr ⟨r.1, hsub r.2⟩ ∈ Ytilde ∩ contractBase F C J :=
      ⟨⟨.inr r, hrY, rfl⟩, ⟨⟨r.1, hsub r.2⟩, rfl⟩⟩
    have hinX : Sum.inr ⟨r.1, hsub r.2⟩ ∈ Xstar :=
      (inter_subset_of_minLeftReach (hX_min Ytilde hYtilde_fin hYtilde_card hYtilde_sep) hmem).1
    exact hJ'_notX r.1 r.2 (hsub r.2) hinX
  let YV : Set V := {v : V | ∃ u : OrdVert F C J', Sum.inl u ∈ Y ∧ u.1 = v}
  have hYV_pre : ({u : OrdVert F C J' | Sum.inl u ∈ Y}).Finite :=
    hY_fin.preimage Sum.inl_injective.injOn
  have hYV_eq : YV = Subtype.val '' {u : OrdVert F C J' | Sum.inl u ∈ Y} := by
    ext v; simp [YV]
  have hYV_fin : YV.Finite := hYV_eq ▸ hYV_pre.image Subtype.val
  have hYV_card : YV.ncard ≤ κ := by
    have hsubY : Sum.inl '' {u : OrdVert F C J' | Sum.inl u ∈ Y} ⊆ Y := by
      rintro _ ⟨u, hu, rfl⟩; exact hu
    calc YV.ncard = ({u : OrdVert F C J' | Sum.inl u ∈ Y}).ncard := by
          rw [hYV_eq, Set.ncard_image_of_injective _ Subtype.val_injective]
      _ = (Sum.inl '' {u : OrdVert F C J' | Sum.inl u ∈ Y}).ncard := by
          rw [Set.ncard_image_of_injective _ Sum.inl_injective]
      _ ≤ Y.ncard := Set.ncard_le_ncard hsubY hY_fin
      _ ≤ κ := hY_card
  refine ⟨YV, hYV_fin, hYV_card, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro v ⟨u, -, rfl⟩ hvF
    exact u.2.1 hvF
  · intro r hrJ'
    rw [Set.disjoint_left]
    rintro v ⟨u, -, rfl⟩ hvC
    exact u.2.2 r hrJ' hvC
  · intro r hrJ' x hxC a haA q
    by_contra hnot
    push Not at hnot
    have hq_notF : ∀ z ∈ q.support, z ∉ F := fun z hz hzF ↦ hnot z hz (.inl hzF)
    let ψ : (Fᶜ : Set V) → ContractVert F C J' := fun v ↦
      if h : ∃ s ∈ J', v.1 ∈ C s then
        .inr ⟨h.choose, h.choose_spec.1⟩
      else
        .inl ⟨v.1, v.2, fun s hs hmem ↦ h ⟨s, hs, hmem⟩⟩
    have hψ_adj : ∀ u v : (Fᶜ : Set V), (G.induce Fᶜ).Adj u v →
        ψ u = ψ v ∨ (contractGraph G F C J').Adj (ψ u) (ψ v) := by
      intro u v huv
      dsimp only [ψ]
      split_ifs with hu hv hv
      · by_cases heq : hu.choose = hv.choose
        · left; congr 1; exact Subtype.ext heq
        · right; intro h; exact heq (congrArg Subtype.val h)
      · right; exact ⟨u.1, hu.choose_spec.2, huv⟩
      · right; exact ⟨v.1, hv.choose_spec.2, huv⟩
      · right; exact huv
    let qF : (G.induce Fᶜ).Walk ⟨x, hq_notF x q.start_mem_support⟩
        ⟨a, hq_notF a q.end_mem_support⟩ := q.induce Fᶜ hq_notF
    have hψ_avoids : ∀ w ∈ qF.support, ψ w ∉ Y := by
      intro w hw
      dsimp only [ψ]
      split_ifs with h
      · exact hY_no_inr ⟨h.choose, h.choose_spec.1⟩
      · intro hmemY
        exact hnot w.1 (mem_support_of_mem_support_induce q hq_notF hw)
          (.inr ⟨⟨w.1, w.2, fun s hs hm ↦ h ⟨s, hs, hm⟩⟩, hmemY, rfl⟩)
    obtain ⟨qH, hqH⟩ := exists_walk_avoiding_of_collapse hψ_adj qF hψ_avoids
    have hstart : ψ ⟨x, hq_notF x q.start_mem_support⟩ ∈ contractBase F C J' := by
      dsimp only [ψ]
      have hex : ∃ s ∈ J', x ∈ C s := ⟨r, hrJ', hxC⟩
      rw [dite_eq_left hex]
      exact ⟨⟨hex.choose, hex.choose_spec.1⟩, rfl⟩
    have hend : ψ ⟨a, hq_notF a q.end_mem_support⟩ ∈ liftSet F C J' A := by
      dsimp only [ψ]
      have hno : ¬ ∃ s ∈ J', a ∈ C s := fun ⟨s, hs, hmem⟩ ↦
        (hA_sub a haA).2 s (hsub hs) hmem
      rw [dite_eq_right hno]
      exact ⟨⟨a, hq_notF a q.end_mem_support, fun s hs hm ↦ hno ⟨s, hs, hm⟩⟩, rfl, haA⟩
    obtain ⟨v, hv_supp, hvY⟩ := hY_sep _ hstart _ hend qH
    exact hqH v hv_supp hvY

/-- Extract an ordinary-vertex `G`-walk from a simple path in `contractGraph` starting at a
contracted vertex and ending at an ordinary vertex without revisiting `contractBase`. -/
theorem extract_ord_walk_of_contract_path {V ι : Type*} {G : SimpleGraph V} {F : Set V}
    {C : ι → Set V} {J : Finset ι} {r₀ : {r : ι // r ∈ J}} {u₀ : OrdVert F C J}
    {b₀ a₀ : ContractVert F C J} (q : (contractGraph G F C J).Walk b₀ a₀)
    (hq_path : q.IsPath) (hb : b₀ = .inr r₀) (ha : a₀ = .inl u₀)
    (hnoB : ∀ v ∈ q.support, v ≠ b₀ → v ∉ contractBase F C J) :
    ∃ (x w : V) (W : G.Walk x u₀.1),
      w ∈ C r₀.1 ∧ G.Adj w x ∧
      ∀ z ∈ W.support, ∃ u : OrdVert F C J, u.1 = z ∧ Sum.inl u ∈ q.support := by
  subst hb
  subst ha
  cases q with
  | @cons _ v _ hadj tail =>
    have hv_notB : v ∉ contractBase F C J :=
      hnoB v (List.mem_cons_of_mem _ (Walk.start_mem_support tail)) hadj.ne.symm
    cases v with
    | inr s => exact (hv_notB ⟨s, rfl⟩).elim
    | inl x₀ =>
      obtain ⟨w, hwC, hwx⟩ := hadj
      have htail_inl : ∀ y ∈ tail.support, y ∉ contractBase F C J := by
        intro y hy
        refine hnoB y (List.mem_cons_of_mem _ hy) ?_
        intro heq
        subst heq
        exact (Walk.cons_isPath_iff _ _).mp hq_path |>.2 hy
      have hlift : ∀ {s₁ s₂ : ContractVert F C J} (t : (contractGraph G F C J).Walk s₁ s₂)
          (u₁ u₂ : OrdVert F C J), s₁ = .inl u₁ → s₂ = .inl u₂ →
          (∀ y ∈ t.support, y ∉ contractBase F C J) →
          ∃ W : G.Walk u₁.1 u₂.1,
            ∀ z ∈ W.support, ∃ u : OrdVert F C J, u.1 = z ∧ Sum.inl u ∈ t.support := by
        intro s₁ s₂ t
        induction t with
        | @nil s =>
          intro u₁ u₂ hs he _
          have hu : u₁ = u₂ := Sum.inl.inj (hs.symm.trans he)
          subst hu
          refine ⟨.nil, fun z hz ↦ ?_⟩
          simp only [Walk.support_nil, List.mem_singleton] at hz
          exact ⟨u₁, hz.symm, hs ▸ Walk.start_mem_support _⟩
        | @cons s c e' hsc rest ih =>
          intro u₁ u₂ hs he ht
          subst hs
          have hc_notB : c ∉ contractBase F C J :=
            ht c (List.mem_cons_of_mem _ (Walk.start_mem_support rest))
          cases c with
          | inr r' => exact (hc_notB ⟨r', rfl⟩).elim
          | inl u_mid =>
            obtain ⟨W, hW⟩ :=
              ih u_mid u₂ rfl he fun y hy ↦ ht y (List.mem_cons_of_mem _ hy)
            refine ⟨Walk.cons hsc W, fun z hz ↦ ?_⟩
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact ⟨u₁, rfl, Walk.start_mem_support _⟩
            · obtain ⟨u, hu_eq, hu_supp⟩ := hW z hz'
              exact ⟨u, hu_eq, List.mem_cons_of_mem _ hu_supp⟩
      obtain ⟨W, hW⟩ := hlift tail x₀ u₀ rfl rfl htail_inl
      exact ⟨x₀.1, w, W, hwC, hwx, fun z hz ↦
        let ⟨u, hu_eq, hu_supp⟩ := hW z hz
        ⟨u, hu_eq, List.mem_cons_of_mem _ hu_supp⟩⟩

end ContractionDrop

/-! ### 5. König Diagonal Extraction of Disjoint Rays -/

section KonigRays

private lemma exists_strictMono_of_infinite_nat {S : Set ℕ} (hS : S.Infinite) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ n, g n ∈ S := by
  classical
  have h0 : ∃ m, m ∈ S := hS.nonempty
  have hnext : ∀ m, ∃ k, k ∈ S ∧ m < k := fun m ↦ hS.exists_gt m
  let g : ℕ → ℕ := Nat.rec h0.choose fun _ prev ↦ (hnext prev).choose
  refine ⟨g, strictMono_nat_of_lt_succ fun n ↦ (hnext (g n)).choose_spec.2, fun n ↦ ?_⟩
  cases n with
  | zero => exact h0.choose_spec
  | succ k => exact (hnext (g k)).choose_spec.1

private lemma exists_const_subseq_of_finite_set {α : Type*} {S : Set α} (hS : S.Finite)
    (f : ℕ → α) (hf : ∀ n, f n ∈ S) :
    ∃ (c : α) (g : ℕ → ℕ), StrictMono g ∧ ∀ j, f (g j) = c := by
  classical
  have hex : ∃ c ∈ S, {n : ℕ | f n = c}.Infinite := by
    by_contra hnot
    push Not at hnot
    have hcov : (Set.univ : Set ℕ) ⊆ ⋃ c ∈ S, {n : ℕ | f n = c} :=
      fun n _ ↦ Set.mem_biUnion (hf n) rfl
    exact Set.infinite_univ ((hS.biUnion hnot).subset hcov)
  obtain ⟨c, -, hc_inf⟩ := hex
  obtain ⟨g, hg_mono, hg_mem⟩ := exists_strictMono_of_infinite_nat hc_inf
  exact ⟨c, g, hg_mono, hg_mem⟩

/-- König diagonal extraction of `q` pairwise vertex-disjoint rays in any locally finite graph `H`
from families of `q` pairwise disjoint paths of unbounded length starting in a finite set `B` and
leaving `B` after step `0`. -/
theorem exists_disjoint_rays_from_finite_base {H : SimpleGraph W}
    [H.LocallyFinite] {B : Set W} (hB_fin : B.Finite) (q : ℕ)
    (a b : ℕ → Fin q → W) (P : ∀ m j, H.Walk (a m j) (b m j))
    (ha : ∀ m j, a m j ∈ B)
    (hpath : ∀ m j, (P m j).IsPath)
    (hlen : ∀ m j, m + 1 ≤ (P m j).length)
    (hnoB : ∀ m j, ∀ v ∈ (P m j).support, v ≠ a m j → v ∉ B)
    (hdisj : ∀ m, Pairwise fun i j ↦ (P m i).support.Disjoint (P m j).support) :
    ∃ Q : Fin q → H.Ray,
      (∀ j, (Q j).1 0 ∈ B) ∧
      (∀ j, ∀ t ≥ 1, (Q j).1 t ∉ B) ∧
      Pairwise fun i j ↦ Disjoint (Set.range (Q i).1) (Set.range (Q j).1) := by
  classical
  let State (t : ℕ) :=
    { d : (Fin (t + 1) → Fin q → W) × Set ℕ //
      d.2.Infinite ∧
      ∀ m ∈ d.2, t ≤ m ∧ ∀ k : Fin (t + 1), ∀ j : Fin q, (P m j).getVert k.1 = d.1 k j }
  have hBq_fin : ({f : Fin q → W | ∀ j, f j ∈ B} : Set (Fin q → W)).Finite := by
    simpa [Set.pi] using Set.Finite.pi fun (_ : Fin q) ↦ hB_fin
  have h0 : State 0 := by
    have hex0 := exists_const_subseq_of_finite_set hBq_fin
      (fun m j ↦ (P m j).getVert 0) (fun m j ↦ by simpa using ha m j)
    let f₀ := hex0.choose
    let g := hex0.choose_spec.choose
    have hg_mono := hex0.choose_spec.choose_spec.1
    have hg_eq := hex0.choose_spec.choose_spec.2
    refine ⟨(fun _ ↦ f₀, Set.range g), Set.infinite_range_of_injective hg_mono.injective, ?_⟩
    rintro _ ⟨idx, rfl⟩
    refine ⟨Nat.zero_le _, fun k j ↦ ?_⟩
    have hk : k.1 = 0 := by omega
    rw [hk]
    exact congrFun (hg_eq idx) j
  have hstep : ∀ t (s : State t),
      { s' : State (t + 1) // ∀ k : Fin (t + 1), s'.1.1 k.castSucc = s.1.1 k } := by
    intro t s
    let S' : Set ℕ := {m ∈ s.1.2 | t + 1 ≤ m}
    have hS'_inf : S'.Infinite := by
      have hsub : s.1.2 \ Set.Iio (t + 1) ⊆ S' := fun m ⟨hm, hge⟩ ↦ ⟨hm, not_lt.mp hge⟩
      exact (s.2.1.sdiff (Set.finite_Iio (t + 1))).mono hsub
    have hexg := exists_strictMono_of_infinite_nat hS'_inf
    let g := hexg.choose
    have hg_mono := hexg.choose_spec.1
    have hg_mem := hexg.choose_spec.2
    let nbrs : Set (Fin q → W) := {f | ∀ j, f j ∈ H.neighborSet (s.1.1 (Fin.last t) j)}
    have hnbrs_fin : nbrs.Finite := by
      have hfin : ∀ j : Fin q, (H.neighborSet (s.1.1 (Fin.last t) j)).Finite := fun j ↦ by
        rw [← coe_neighborFinset]; exact (H.neighborFinset _).finite_toSet
      simpa [nbrs, Set.pi] using Set.Finite.pi hfin
    have hstep_mem : ∀ idx, (fun j ↦ (P (g idx) j).getVert (t + 1)) ∈ nbrs := by
      intro idx j
      have hmS := (hg_mem idx).1
      have htm : t + 1 ≤ g idx := (hg_mem idx).2
      have hprev : (P (g idx) j).getVert t = s.1.1 (Fin.last t) j :=
        (s.2.2 (g idx) hmS).2 (Fin.last t) j
      rw [← hprev]
      exact (P (g idx) j).adj_getVert_succ (lt_of_lt_of_le (by omega) (hlen (g idx) j))
    have hex := exists_const_subseq_of_finite_set hnbrs_fin
      (fun idx j ↦ (P (g idx) j).getVert (t + 1)) hstep_mem
    let fnext := hex.choose
    let g₂ := hex.choose_spec.choose
    have hg₂_mono := hex.choose_spec.choose_spec.1
    have hg₂_eq := hex.choose_spec.choose_spec.2
    let r' : Fin (t + 2) → Fin q → W := Fin.snoc s.1.1 fnext
    refine ⟨⟨(r', Set.range (g ∘ g₂)),
      Set.infinite_range_of_injective (hg_mono.comp hg₂_mono).injective, ?_⟩,
      fun k ↦ by simp [r']⟩
    rintro _ ⟨idx, rfl⟩
    have hmS : g (g₂ idx) ∈ s.1.2 := (hg_mem (g₂ idx)).1
    refine ⟨(hg_mem (g₂ idx)).2, fun k j ↦ ?_⟩
    induction k using Fin.lastCases with
    | last =>
      simp only [r', Fin.snoc_last, Fin.val_last]
      exact congrFun (hg₂_eq idx) j
    | cast k' =>
      simp only [r', Fin.snoc_castSucc, Fin.val_castSucc]
      exact (s.2.2 (g (g₂ idx)) hmS).2 k' j
  let seq : ∀ t, State t := Nat.rec h0 fun t s ↦ (hstep t s).1
  have hcompat : ∀ t (k : Fin (t + 1)), (seq (t + 1)).1.1 k.castSucc = (seq t).1.1 k :=
    fun t k ↦ (hstep t (seq t)).2 k
  have hcompat_le : ∀ {s t : ℕ} (h : s ≤ t) (k : Fin (s + 1)),
      (seq t).1.1 (Fin.castLE (Nat.add_le_add_right h 1) k) = (seq s).1.1 k := by
    intro s t h
    induction h with
    | refl => intro k; rfl
    | @step u hsu ih =>
      intro k
      have hc := hcompat u (Fin.castLE (Nat.add_le_add_right hsu 1) k)
      simpa using hc.trans (ih k)
  let rfun (j : Fin q) (t : ℕ) : W := (seq t).1.1 (Fin.last t) j
  have hmatch : ∀ {s t : ℕ} (hst : s ≤ t) (m : ℕ), m ∈ (seq t).1.2 →
      ∀ j : Fin q, (P m j).getVert s = rfun j s := by
    intro s t hst m hm j
    let k : Fin (t + 1) := Fin.castLE (Nat.add_le_add_right hst 1) (Fin.last s)
    have h1' : (P m j).getVert s = (seq t).1.1 k j := (seq t).2.2 m hm |>.2 k j
    have h2' : (seq t).1.1 k j = rfun j s := congrFun (hcompat_le hst (Fin.last s)) j
    exact h1'.trans h2'
  refine ⟨fun j ↦ ⟨rfun j, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro s t hst
    wlog hle : s ≤ t generalizing s t
    · exact (this hst.symm (le_of_not_ge hle)).symm
    obtain ⟨m, hm⟩ := (seq t).2.1.nonempty
    have htm : t ≤ m := ((seq t).2.2 m hm).1
    have hlt : t < (P m j).length := lt_of_le_of_lt htm (hlen m j)
    rw [← hmatch hle m hm j, ← hmatch le_rfl m hm j] at hst
    have hnodup : (P m j).support.Nodup := (hpath m j).support_nodup
    have hget : ∀ (u : ℕ) (hu : u ≤ (P m j).length),
        (P m j).support[u]'(by rw [Walk.length_support]; exact Nat.lt_succ_of_le hu) =
          (P m j).getVert u :=
      fun u hu ↦ (Walk.getVert_eq_support_getElem (P m j) hu).symm
    exact (List.Nodup.getElem_inj_iff hnodup).mp
      (show (P m j).support[s]'(by rw [Walk.length_support]; omega) =
          (P m j).support[t]'(by rw [Walk.length_support]; omega) by
        rw [hget s (by omega), hget t (by omega)]; exact hst)
  · intro t
    obtain ⟨m, hm⟩ := (seq (t + 1)).2.1.nonempty
    have htm : t + 1 ≤ m := ((seq (t + 1)).2.2 m hm).1
    rw [← hmatch (Nat.le_succ t) m hm j, ← hmatch (t := t + 1) le_rfl m hm j]
    exact (P m j).adj_getVert_succ (lt_of_lt_of_le (by omega) (hlen m j))
  · intro j
    obtain ⟨m, hm⟩ := (seq 0).2.1.nonempty
    change rfun j 0 ∈ B
    rw [← hmatch le_rfl m hm j, Walk.getVert_zero]
    exact ha m j
  · intro j t ht
    obtain ⟨m, hm⟩ := (seq t).2.1.nonempty
    have htm : t ≤ m := ((seq t).2.2 m hm).1
    have hlt : t < (P m j).length := lt_of_le_of_lt htm (hlen m j)
    change rfun j t ∉ B
    rw [← hmatch le_rfl m hm j]
    refine hnoB m j _ (Walk.getVert_mem_support (P m j) t) ?_
    intro heq
    have h0 : (P m j).getVert 0 = (P m j).getVert t := by
      rw [Walk.getVert_zero]; exact heq.symm
    have hnodup : (P m j).support.Nodup := (hpath m j).support_nodup
    have hget : ∀ (u : ℕ) (hu : u ≤ (P m j).length),
        (P m j).support[u]'(by rw [Walk.length_support]; exact Nat.lt_succ_of_le hu) =
          (P m j).getVert u :=
      fun u hu ↦ (Walk.getVert_eq_support_getElem (P m j) hu).symm
    have hidx : (0 : ℕ) = t := (List.Nodup.getElem_inj_iff hnodup).mp
      (show (P m j).support[0]'(by rw [Walk.length_support]; omega) =
          (P m j).support[t]'(by rw [Walk.length_support]; omega) by
        rw [hget 0 (Nat.zero_le _), hget t (by omega)]; exact h0)
    omega
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨s, rfl⟩ ⟨t, heq⟩
    change rfun j t = rfun i s at heq
    let u := max s t
    obtain ⟨m, hm⟩ := (seq u).2.1.nonempty
    have hs : rfun i s ∈ (P m i).support := by
      rw [← hmatch (le_max_left s t) m hm i]
      exact Walk.getVert_mem_support (P m i) s
    have ht : rfun j t ∈ (P m j).support := by
      rw [← hmatch (le_max_right s t) m hm j]
      exact Walk.getVert_mem_support (P m j) t
    exact List.disjoint_left.mp (hdisj m hij) hs (heq ▸ ht)

end KonigRays

end SimpleGraph

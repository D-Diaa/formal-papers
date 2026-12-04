module

public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.CanonicalTree
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Rays
public import PaperLib.Combinatorics.GraphMinor.InfiniteEnds.Tangles
public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.Basic
import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.MirrorEmbed

/-!
# Closed-Walk Generation and Hamann's Planar Closed-Walk Theorem

This module builds on the combinatorial homotopy algebra of closed vertex-sequence walks and
invariant finite-orbit generating sets (re-exported from
`PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.Basic`) to establish unconditional
base cases under standard Lean axioms (finite graphs and the bi-infinite path `SimpleGraph.hasse
ℤ`), integer
winding-number sharpness obstructions (`SimpleGraph.cycleGraph 3` and the locally finite
Wagner-planar disjoint triangle union `SimpleGraph.disjointTrianglesGraph`), and a complete proof in
standard Lean axioms of Hamann's planar closed-walk generation theorem with its
universe-polymorphic and
automorphism-group consequences.

## Main declarations

* `SimpleGraph.WalkStep`, `SimpleGraph.IsSeqWalk`, `SimpleGraph.IsClosedSeqWalk`,
  `SimpleGraph.closedSeqWalks`: vertex-sequence walks and closed walks of a simple graph.
* `SimpleGraph.rotateSeqWalk`, `SimpleGraph.sumSeqWalk`, `SimpleGraph.ClosedWalkGenerated`,
  `SimpleGraph.GeneratesClosedWalks`: elementary closed-walk operations and inductive generation.
* `SimpleGraph.IsInvariantWalkSet`, `SimpleGraph.HasFiniteWalkOrbits`,
  `SimpleGraph.HasFiniteOrbitClosedWalkGenerator`,
  `SimpleGraph.hasFiniteOrbitClosedWalkGenerator_iff_exists_invariant`: finite-orbit closed-walk
  generating sets under group actions.
* `SimpleGraph.generatesClosedWalks_length_le_of_finite`,
  `SimpleGraph.hasFiniteOrbitClosedWalkGenerator_of_finite`,
  `SimpleGraph.generatesClosedWalks_singletons_hasse_int`,
  `SimpleGraph.hasFiniteOrbitClosedWalkGenerator_hasse_int`: base cases in Lean with standard
  axioms.
* `SimpleGraph.c3StepWind`, `SimpleGraph.c3ChainWind`, `SimpleGraph.c3CyclicWind`,
  `SimpleGraph.c3CyclicWind_eq_zero_of_closedWalkGenerated`,
  `SimpleGraph.not_closedWalkGenerated_cycleGraph_three`,
  `SimpleGraph.not_generatesClosedWalks_cycleGraph_three`,
  `SimpleGraph.disjointTrianglesGraph`, `SimpleGraph.isWagnerPlanar_disjointTrianglesGraph`,
  `SimpleGraph.compCyclicWind`,
  `SimpleGraph.not_hasFiniteOrbitClosedWalkGenerator_disjointTriangles`: winding-number
  obstructions and quasi-transitivity sharpness.
* `SimpleGraph.hamann_hasFiniteOrbitClosedWalkGenerator_of_isWagnerPlanar`:
  Hamann's planar closed-walk finite-orbit generation theorem (Hamann 2018).
* `SimpleGraph.hasFiniteOrbitClosedWalkGenerator_of_isWagnerPlanar_general`,
  `SimpleGraph.hasFiniteOrbitClosedWalkGenerator_aut_of_isWagnerPlanar`:
  universe-polymorphic and automorphism-group corollaries.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 3. Base Cases (under standard Lean axioms) and Winding-Number Sharpness Counterexamples -/

section BaseCasesAndSharpness

variable {V : Type*}

private lemma head_mid_eq (A B : List V) {M₁ M₂ : List V} (hm₁ : M₁ ≠ []) (hm₂ : M₂ ≠ [])
    (hhd : M₁.head hm₁ = M₂.head hm₂) :
    (A ++ M₁ ++ B).head (by simp [hm₁]) = (A ++ M₂ ++ B).head (by simp [hm₂]) := by
  cases A with
  | nil => simp only [List.nil_append]; rw [List.head_append_of_ne_nil hm₁,
      List.head_append_of_ne_nil hm₂, hhd]
  | cons _ _ => rfl

private lemma getLast_mid_eq (A B : List V) {M₁ M₂ : List V} (hm₁ : M₁ ≠ []) (hm₂ : M₂ ≠ [])
    (hlst : M₁.getLast hm₁ = M₂.getLast hm₂) :
    (A ++ M₁ ++ B).getLast (by simp [hm₁]) = (A ++ M₂ ++ B).getLast (by simp [hm₂]) := by
  cases B with
  | nil => simp only [List.append_nil]; rw [List.getLast_append_of_ne_nil _ hm₁,
      List.getLast_append_of_ne_nil _ hm₂, hlst]
  | cons b bs => rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil b bs),
      List.getLast_append_of_ne_nil _ (List.cons_ne_nil b bs)]

private lemma finite_lists_length_le [Finite V] (B : ℕ) :
    ({L : List V | L.length ≤ B} : Set (List V)).Finite := by
  let enc : {L : List V | L.length ≤ B} → (Fin B → Option V) := fun L i ↦ L.1[i.1]?
  have hinj : Function.Injective enc := by
    rintro ⟨L₁, h₁⟩ ⟨L₂, h₂⟩ heq
    refine Subtype.ext (List.ext_getElem? fun i ↦ ?_)
    by_cases hi : i < B
    · exact congrFun heq ⟨i, hi⟩
    · dsimp at h₁ h₂ ⊢
      rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  exact Set.finite_coe_iff.mp (Finite.of_injective enc hinj)

/-- **Base case (under standard Lean axioms) 1 (finite graphs)**: on any finite vertex set $V$,
closed walks of length
at most $|V| + 1$ generate `SimpleGraph.closedSeqWalks`. -/
theorem generatesClosedWalks_length_le_of_finite [Finite V] (G : SimpleGraph V) :
    G.GeneratesClosedWalks {L ∈ G.closedSeqWalks | L.length ≤ Nat.card V + 1}
      G.closedSeqWalks := by
  let ℬ : Set (List V) := {L ∈ G.closedSeqWalks | L.length ≤ Nat.card V + 1}
  suffices hstrong : ∀ (r : ℕ) (L : List V), L.length = r → G.IsClosedSeqWalk L →
      G.ClosedWalkGenerated ℬ L from fun L hL ↦ hstrong L.length L rfl hL
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro L hr hcl
    by_cases hle : r ≤ Nat.card V + 1
    · exact .base ⟨hcl, hr.symm ▸ hle⟩ hcl
    · let f : Fin (Nat.card V + 1) → V := fun idx ↦ L[idx.1]'(by omega)
      have hnotinj : ¬ Function.Injective f := fun hinj ↦ by
        have hcard := Nat.card_le_card_of_injective f hinj
        simp only [Nat.card_fin] at hcard; omega
      obtain ⟨a, b, hfab, hab⟩ := Function.not_injective_iff.mp hnotinj
      have hij_ex : ∃ (i j : ℕ) (_ : i < j) (_ : j ≤ Nat.card V),
          L[i]'(by omega) = L[j]'(by omega) := by
        rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
        · exact ⟨a.1, b.1, hlt, Nat.lt_succ_iff.mp b.2, hfab⟩
        · exact (hab (Fin.ext heq)).elim
        · exact ⟨b.1, a.1, hgt, Nat.lt_succ_iff.mp a.2, hfab.symm⟩
      obtain ⟨i, j, hij, hj_le, hLij⟩ := hij_ex
      set x : V := L[i]'(by omega)
      let A : List V := L.take i
      let R : List V := L.drop i
      have hLA : A ++ R = L := List.take_append_drop i L
      have hW'_cl : G.IsClosedSeqWalk (R ++ A) := (hLA.symm ▸ hcl).append_comm
      let k : ℕ := j - i
      have hR_len : R.length = r - i := by simp [R, hr]
      have hk_lt_R : k < R.length := by omega
      have hR0 : R[0]'(by omega) = x := by simp [R, x]
      have hRk : R[k]'hk_lt_R = x := by
        have hidx : i + k = j := by omega
        simp only [R, List.getElem_drop, hidx]; exact hLij.symm
      generalize hP_def : (R.take k).tail = P
      have htake_k : R.take k = x :: P := by
        have htk_pos : 0 < (R.take k).length := by rw [List.length_take]; omega
        have hne_tk : R.take k ≠ [] := List.ne_nil_of_length_pos htk_pos
        have hhd : (R.take k).head hne_tk = x := by
          rw [← List.getElem_zero htk_pos, List.getElem_take, hR0]
        rw [← hP_def, ← hhd]; exact (List.cons_head_tail hne_tk).symm
      generalize hQ_def : (R.drop k).tail ++ A = Q
      have hdrop_k : R.drop k ++ A = x :: Q := by
        have hcons : R.drop k = R[k]'hk_lt_R :: R.drop (k + 1) := List.drop_eq_getElem_cons hk_lt_R
        rw [← hQ_def, hcons, hRk]; rfl
      have hRA_eq : R ++ A = (x :: P) ++ (x :: Q) := by
        rw [← List.take_append_drop k R, List.append_assoc, htake_k, hdrop_k]
      have hlen_XP : (x :: P).length = k := by
        rw [← htake_k, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk_lt_R)]
      have hlen_RA : (R ++ A).length = r := by
        have hLA_len := congrArg List.length hLA
        simp only [List.length_append, hr] at hLA_len ⊢; omega
      have hlen_XQ : (x :: Q).length = r - k := by
        have htot : ((x :: P) ++ (x :: Q)).length = r := hRA_eq ▸ hlen_RA
        rw [List.length_append, hlen_XP] at htot; omega
      suffices hgen_RA : G.ClosedWalkGenerated ℬ (R ++ A) by rw [← hLA]; exact hgen_RA.append_comm
      rw [hRA_eq] at hW'_cl ⊢
      cases P with
      | nil =>
        have hk1 : k = 1 := by simp only [List.length_singleton] at hlen_XP; exact hlen_XP.symm
        have hXQ_cl : G.IsClosedSeqWalk (x :: Q) :=
          (isClosedSeqWalk_addRep_iff [] x Q).mp (by simpa using hW'_cl)
        have hXQ_gen := ih (r - 1) (by omega) (x :: Q) (by omega) hXQ_cl
        simpa using ClosedWalkGenerated.addRep [] x Q (by simpa using hXQ_gen)
      | cons p ps =>
        have hk2 : 2 ≤ k := by simp only [List.length_cons] at hlen_XP; omega
        cases Q with
        | nil => simp only [List.length_singleton] at hlen_XQ; omega
        | cons q qs =>
          let W₁ : List V := (x :: p :: ps) ++ [x]
          let W₂ : List V := (x :: q :: qs) ++ [x]
          obtain ⟨hneW', hcW', hclW'⟩ := hW'_cl
          have hW₁_ne : W₁ ≠ [] := by simp [W₁]
          have hW₂_ne : W₂ ≠ [] := by simp [W₂]
          have hh₁ : W₁.head hW₁_ne = x := rfl
          have hl₁ : W₁.getLast hW₁_ne = x := by
            dsimp only [W₁]; rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil x [])]; rfl
          have hh₂ : W₂.head hW₂_ne = x := rfl
          have hl₂ : W₂.getLast hW₂_ne = x := by
            dsimp only [W₂]; rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil x [])]; rfl
          have hW₁_cl : G.IsClosedSeqWalk W₁ := by
            have hpre : W₁ ++ (q :: qs) = (x :: p :: ps) ++ (x :: q :: qs) := by simp [W₁]
            exact ⟨hW₁_ne, (List.isChain_append.mp (hpre.symm ▸ hcW')).1,
              hh₁ ▸ hl₁ ▸ WalkStep.refl G x⟩
          have hW₂_cl : G.IsClosedSeqWalk W₂ := by
            refine ⟨hW₂_ne, List.isChain_append.mpr
              ⟨(List.isChain_append.mp hcW').2.1, List.isChain_singleton x, ?_⟩,
              hh₂ ▸ hl₂ ▸ WalkStep.refl G x⟩
            intro u hu v hv
            rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x (q :: qs)),
              Option.mem_def, Option.some.injEq] at hu
            have hv' : x = v := by simpa using hv
            subst hu hv'
            have hhW' : ((x :: p :: ps) ++ (x :: q :: qs)).head hneW' = x := rfl
            have hlW' : ((x :: p :: ps) ++ (x :: q :: qs)).getLast hneW' =
                (x :: q :: qs).getLast (List.cons_ne_nil x (q :: qs)) :=
              List.getLast_append_of_ne_nil _ (List.cons_ne_nil x (q :: qs))
            rw [hhW', hlW'] at hclW'; exact hclW'.symm
          have hgen₁ := ih (k + 1) (by omega) W₁
            (by rw [List.length_append]; simpa using hlen_XP) hW₁_cl
          have hgen₂ := ih (r - k + 1) (by omega) W₂
            (by rw [List.length_append]; simpa using hlen_XQ) hW₂_cl
          have hsum : G.ClosedWalkGenerated ℬ (sumSeqWalk W₁ W₂) :=
            .sum hW₁_ne hW₂_ne (hh₁.trans hl₁.symm) (hh₂.trans hl₂.symm) (hl₁.trans hh₂.symm)
              hgen₁ hgen₂
          have hsum_eq : sumSeqWalk W₁ W₂ = ((x :: p :: ps) ++ (x :: q :: qs)) ++ [x] := by
            simp [sumSeqWalk_def, W₁, W₂]
          rw [hsum_eq] at hsum
          exact ClosedWalkGenerated.of_append_head (by simp) hsum

/-- **Under standard Lean axioms, finite-graph orbit generation**: on any finite vertex set $V$,
every simple graph
$G$ satisfies `SimpleGraph.HasFiniteOrbitClosedWalkGenerator` for every group $\Gamma$ acting on
$V$. -/
theorem hasFiniteOrbitClosedWalkGenerator_of_finite [Finite V] (G : SimpleGraph V)
    (Γ : Type*) [Group Γ] [MulAction Γ V] : G.HasFiniteOrbitClosedWalkGenerator Γ := by
  let 𝒲₀ : Set (List V) := {L ∈ G.closedSeqWalks | L.length ≤ Nat.card V + 1}
  refine ⟨𝒲₀, (finite_lists_length_le (V := V) (Nat.card V + 1)).subset fun _ hL ↦ hL.2,
    fun _ hL ↦ hL.1, GeneratesClosedWalks.trans ?_ (generatesClosedWalks_length_le_of_finite G)⟩
  exact fun L hL ↦ .base ⟨1, L, hL, by simp [one_smul]⟩ hL.1

/-- **Base case (under standard Lean axioms) 2 (infinite planar graph `SimpleGraph.hasse ℤ`)**:
  every
closed walk in
`SimpleGraph.hasse ℤ` is generated by the singleton walks $\{[z] \mid z \in \mathbb{Z}\}$. -/
theorem generatesClosedWalks_singletons_hasse_int :
    (hasse ℤ).GeneratesClosedWalks {[z] | z : ℤ} (hasse ℤ).closedSeqWalks := by
  let 𝒮₀ : Set (List ℤ) := {[z] | z : ℤ}
  suffices hstrong : ∀ (r : ℕ) (L : List ℤ), L.length = r → (hasse ℤ).IsClosedSeqWalk L →
      (hasse ℤ).ClosedWalkGenerated 𝒮₀ L from fun L hL ↦ hstrong L.length L rfl hL
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro L hr hcl
    rcases L with _ | ⟨u, _ | ⟨v, _ | ⟨w, tail⟩⟩⟩
    · exact (hcl.1 rfl).elim
    · exact .base ⟨u, rfl⟩ hcl
    · rcases (List.isChain_cons_cons.mp hcl.isSeqWalk.2).1 with rfl | hadj
      · have h1 : (hasse ℤ).ClosedWalkGenerated 𝒮₀ [u] :=
          .base ⟨u, rfl⟩ (isClosedSeqWalk_singleton (hasse ℤ) u)
        simpa using ClosedWalkGenerated.addRep [] u [] h1
      · exact closedWalkGenerated_pair_of_adj ⟨u, rfl⟩ hadj
    · let L₀ : List ℤ := u :: v :: w :: tail
      have hne_fin : L₀.toFinset.Nonempty := ⟨u, List.mem_toFinset.mpr (List.mem_cons_self ..)⟩
      let m : ℤ := L₀.toFinset.max' hne_fin
      have hm_mem : m ∈ L₀ := List.mem_toFinset.mp (Finset.max'_mem _ _)
      have hm_max : ∀ z ∈ L₀, z ≤ m := fun z hz ↦ Finset.le_max' _ z (List.mem_toFinset.mpr hz)
      obtain ⟨P, S, hPS⟩ := List.append_of_mem hm_mem
      have hPS_cl : (hasse ℤ).IsClosedSeqWalk (P ++ (m :: S)) := hPS ▸ hcl
      have hSP_cl : (hasse ℤ).IsClosedSeqWalk ((m :: S) ++ P) := hPS_cl.append_comm
      have hSP_len : ((m :: S) ++ P).length = r := by
        have hlen := congrArg List.length hPS
        simp only [List.length_append, List.length_cons, L₀] at hlen hr ⊢; omega
      have hSP_max : ∀ z ∈ (m :: S) ++ P, z ≤ m := fun z hz ↦
        hm_max z (hPS.symm ▸ (List.mem_append.mpr (List.mem_append.mp hz).symm))
      have hSP_rest : 2 ≤ (S ++ P).length := by
        simp only [List.cons_append, List.length_cons] at hSP_len hr; omega
      have hSP_ne : S ++ P ≠ [] := fun he ↦ by simp [he] at hSP_rest
      let a : ℤ := (S ++ P).getLast hSP_ne
      have hmid_app : (S ++ P).dropLast ++ [a] = S ++ P := List.dropLast_append_getLast hSP_ne
      have hmid_ne : (S ++ P).dropLast ≠ [] := fun he ↦ by
        have hlen := congrArg List.length hmid_app
        simp only [he, List.nil_append, List.length_singleton] at hlen; omega
      generalize hmid_eq : (S ++ P).dropLast = M
      cases M with
      | nil => exact (hmid_ne hmid_eq).elim
      | cons b tl =>
        have hW_eq : (m :: S) ++ P = (m :: b :: tl) ++ [a] := by
          simp only [List.cons_append]; rw [← hmid_app, hmid_eq]; rfl
        have hW'_cl : (hasse ℤ).IsClosedSeqWalk (a :: m :: b :: tl) :=
          IsClosedSeqWalk.append_comm (L₁ := m :: b :: tl) (L₂ := [a]) (hW_eq ▸ hSP_cl)
        have hW'_len : (a :: m :: b :: tl).length = r := by
          have := congrArg List.length hW_eq
          simp only [List.length_append, List.length_cons, List.length_nil] at this hSP_len ⊢; omega
        have ha_le : a ≤ m := hSP_max a (by simp [hW_eq])
        have hb_le : b ≤ m := hSP_max b (by simp [hW_eq])
        suffices hgenW' : (hasse ℤ).ClosedWalkGenerated 𝒮₀ (a :: m :: b :: tl) by
          have h1 : (hasse ℤ).ClosedWalkGenerated 𝒮₀ ((m :: b :: tl) ++ [a]) :=
            ClosedWalkGenerated.append_comm (L₁ := [a]) (L₂ := m :: b :: tl) hgenW'
          rw [← hW_eq] at h1
          simpa [L₀, ← hPS] using h1.append_comm
        obtain ⟨ham, hmb_chain⟩ := List.isChain_cons_cons.mp hW'_cl.isSeqWalk.2
        obtain ⟨hmb, _⟩ := List.isChain_cons_cons.mp hmb_chain
        have hr_ge : 3 ≤ r := by simp only [List.length_cons] at hr; omega
        rcases ham with ham_eq | hadj_am
        · rw [← ham_eq] at hW'_cl ⊢
          have hsub_cl : (hasse ℤ).IsClosedSeqWalk (a :: b :: tl) :=
            (isClosedSeqWalk_addRep_iff [] a (b :: tl)).mp (by simpa using hW'_cl)
          have hsub_gen := ih (r - 1) (by omega) (a :: b :: tl)
            (by simp only [List.length_cons] at hW'_len ⊢; omega) hsub_cl
          simpa using ClosedWalkGenerated.addRep [] a (b :: tl) (by simpa using hsub_gen)
        · rcases hmb with hmb_eq | hadj_mb
          · rw [← hmb_eq] at hW'_cl ⊢
            have hsub_cl : (hasse ℤ).IsClosedSeqWalk (a :: m :: tl) :=
              (isClosedSeqWalk_addRep_iff [a] m tl).mp (by simpa using hW'_cl)
            have hsub_gen := ih (r - 1) (by omega) (a :: m :: tl)
              (by simp only [List.length_cons] at hW'_len ⊢; omega) hsub_cl
            simpa using ClosedWalkGenerated.addRep [a] m tl (by simpa using hsub_gen)
          · rw [adj_hasse_int_iff] at hadj_am hadj_mb
            have hab : b = a := by omega
            subst hab
            have hsub_cl : (hasse ℤ).IsClosedSeqWalk (a :: a :: tl) :=
              IsClosedSeqWalk.delSpur (A := []) (B := tl) (by simpa using hW'_cl)
            have hsub_gen := ih (r - 1) (by omega) (a :: a :: tl)
              (by simp only [List.length_cons] at hW'_len ⊢; omega) hsub_cl
            simpa using ClosedWalkGenerated.addSpur [] tl (adj_hasse_int_iff.mpr hadj_am)
              (by simpa using hsub_gen)

/-- **Under standard Lean axioms, witness on the infinite quasi-transitive Wagner-planar graph
`SimpleGraph.hasse ℤ`**:
`SimpleGraph.closedSeqWalks` is generated by the single-element orbit family `{[0]}` under
`hasse ℤ ≃g hasse ℤ` (which is Wagner-planar via `SimpleGraph.isWagnerPlanar_hasse_int` and
quasi-transitive via `SimpleGraph.isQuasiTransitive_hasse_int`). -/
theorem hasFiniteOrbitClosedWalkGenerator_hasse_int :
    (hasse ℤ).HasFiniteOrbitClosedWalkGenerator (hasse ℤ ≃g hasse ℤ) := by
  refine ⟨{[0]}, Set.finite_singleton [0],
    fun _ h ↦ h ▸ isClosedSeqWalk_singleton (hasse ℤ) 0,
    GeneratesClosedWalks.trans ?_ generatesClosedWalks_singletons_hasse_int⟩
  rintro _ ⟨z, rfl⟩
  obtain ⟨e, he⟩ := isVertexTransitive_hasse_int 0 z
  exact .base ⟨e, [0], rfl, congrArg (· :: []) he.symm⟩ (isClosedSeqWalk_singleton (hasse ℤ) z)

/-- Directed unit step winding number on `Fin 3`: `+1` for `a ↦ a + 1`, `-1` for `a + 1 ↦ a`, and
`0` when `a = b`. -/
def c3StepWind (a b : Fin 3) : ℤ :=
  if b = a + 1 then 1 else if a = b + 1 then -1 else 0

/-- `SimpleGraph.c3StepWind` vanishes on equal vertices. -/
@[simp] lemma c3StepWind_self (a : Fin 3) : c3StepWind a a = 0 := by fin_cases a <;> decide

/-- `SimpleGraph.c3StepWind` is skew-symmetric under swapping its arguments. -/
lemma c3StepWind_symm (a b : Fin 3) : c3StepWind b a = -c3StepWind a b := by
  fin_cases a <;> fin_cases b <;> decide

/-- Open chain winding sum of consecutive pairs along a list in `Fin 3`. -/
def c3ChainWind : List (Fin 3) → ℤ
  | [] | [_] => 0
  | a :: b :: rest => c3StepWind a b + c3ChainWind (b :: rest)

/-- `SimpleGraph.c3ChainWind` vanishes on the empty list. -/
@[simp] lemma c3ChainWind_nil : c3ChainWind [] = 0 := rfl

/-- `SimpleGraph.c3ChainWind` vanishes on a singleton list. -/
@[simp] lemma c3ChainWind_singleton (a : Fin 3) : c3ChainWind [a] = 0 := rfl

/-- Step recurrence for `SimpleGraph.c3ChainWind` on a list of length at least $2$. -/
@[simp] lemma c3ChainWind_cons_cons (a b : Fin 3) (rest : List (Fin 3)) :
    c3ChainWind (a :: b :: rest) = c3StepWind a b + c3ChainWind (b :: rest) := rfl

/-- `SimpleGraph.c3ChainWind` splits across nonempty list concatenation via the boundary step. -/
lemma c3ChainWind_append {L₁ L₂ : List (Fin 3)} (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ []) :
    c3ChainWind (L₁ ++ L₂) =
      c3ChainWind L₁ + c3StepWind (L₁.getLast h₁) (L₂.head h₂) + c3ChainWind L₂ := by
  induction L₁ with
  | nil => exact (h₁ rfl).elim
  | cons a rest ih =>
    cases rest with
    | nil => cases L₂ <;> [exact (h₂ rfl).elim; simp]
    | cons b bs =>
      have hbs : b :: bs ≠ [] := List.cons_ne_nil b bs
      change c3StepWind a b + c3ChainWind ((b :: bs) ++ L₂) = _
      rw [ih hbs]
      have hlast : (a :: b :: bs).getLast h₁ = (b :: bs).getLast hbs := rfl
      rw [hlast, c3ChainWind_cons_cons]; omega

/-- Integer cyclic winding number of a vertex list in `Fin 3`. -/
def c3CyclicWind : List (Fin 3) → ℤ
  | [] => 0
  | a :: rest => c3ChainWind (a :: rest) + c3StepWind ((a :: rest).getLast (by simp)) a

/-- `SimpleGraph.c3CyclicWind` vanishes on the empty list. -/
@[simp] lemma c3CyclicWind_nil : c3CyclicWind [] = 0 := rfl

/-- `SimpleGraph.c3CyclicWind` vanishes on a singleton list. -/
@[simp] lemma c3CyclicWind_singleton (a : Fin 3) : c3CyclicWind [a] = 0 := by simp [c3CyclicWind]

/-- Unfolding of `SimpleGraph.c3CyclicWind` on a nonempty vertex list. -/
lemma c3CyclicWind_eq_of_ne_nil {L : List (Fin 3)} (hL : L ≠ []) :
    c3CyclicWind L = c3ChainWind L + c3StepWind (L.getLast hL) (L.head hL) := by
  cases L <;> [exact (hL rfl).elim; rfl]

/-- `SimpleGraph.c3CyclicWind` is invariant under `SimpleGraph.rotateSeqWalk`. -/
@[simp] lemma c3CyclicWind_rotate (L : List (Fin 3)) :
    c3CyclicWind (rotateSeqWalk L) = c3CyclicWind L := by
  rcases L with _ | ⟨v, _ | ⟨u, tail⟩⟩
  · rfl
  · rfl
  · have hne₁ : (u :: tail) ++ [v] ≠ [] := List.cons_ne_nil _ _
    have hne₂ : v :: u :: tail ≠ [] := List.cons_ne_nil _ _
    rw [rotateSeqWalk_cons, c3CyclicWind_eq_of_ne_nil hne₁, c3CyclicWind_eq_of_ne_nil hne₂,
      c3ChainWind_append (List.cons_ne_nil u tail) (List.cons_ne_nil v [])]
    have hl₁ : ((u :: tail) ++ [v]).getLast hne₁ = v := by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil v [])]; rfl
    have hh₁ : ((u :: tail) ++ [v]).head hne₁ = u := rfl
    have hh₂ : (v :: u :: tail).head hne₂ = v := rfl
    have hl₂ : (v :: u :: tail).getLast hne₂ = (u :: tail).getLast (List.cons_ne_nil u tail) := rfl
    rw [hl₁, hh₁, hh₂, hl₂, List.head_cons, c3ChainWind_cons_cons, c3ChainWind_singleton]; omega

/-- `SimpleGraph.c3CyclicWind` negates under `List.reverse`. -/
@[simp] lemma c3CyclicWind_reverse (L : List (Fin 3)) :
    c3CyclicWind L.reverse = -c3CyclicWind L := by
  have hchain : ∀ M : List (Fin 3), c3ChainWind M.reverse = -c3ChainWind M := fun M ↦ by
    induction M with
    | nil => rfl
    | cons a rest ih =>
      rcases rest with _ | ⟨b, bs⟩
      · rfl
      · have hne : (b :: bs).reverse ≠ [] := by simp
        rw [List.reverse_cons, c3ChainWind_append hne (List.cons_ne_nil a []), ih]
        have hlast : (b :: bs).reverse.getLast hne = b := by simp
        rw [hlast, List.head_cons, c3StepWind_symm a b, c3ChainWind_cons_cons,
          c3ChainWind_singleton]; omega
  by_cases hL : L = []
  · subst hL; rfl
  · rw [c3CyclicWind_eq_of_ne_nil (List.reverse_ne_nil_iff.mpr hL), c3CyclicWind_eq_of_ne_nil hL,
      hchain, List.getLast_reverse, List.head_reverse, c3StepWind_symm]; omega

private lemma c3CyclicWind_mid_eq {A B M₁ M₂ : List (Fin 3)} (hm₁ : M₁ ≠ []) (hm₂ : M₂ ≠ [])
    (hhead : M₁.head hm₁ = M₂.head hm₂) (hlast : M₁.getLast hm₁ = M₂.getLast hm₂)
    (hwind : c3ChainWind M₁ = c3ChainWind M₂) :
    c3CyclicWind (A ++ M₁ ++ B) = c3CyclicWind (A ++ M₂ ++ B) := by
  have hcw_AM : c3ChainWind (A ++ M₁) = c3ChainWind (A ++ M₂) := by
    cases A with
    | nil => simpa using hwind
    | cons a as => rw [c3ChainWind_append (List.cons_ne_nil a as) hm₁,
        c3ChainWind_append (List.cons_ne_nil a as) hm₂, hhead, hwind]
  have hcw_all : c3ChainWind (A ++ M₁ ++ B) = c3ChainWind (A ++ M₂ ++ B) := by
    cases B with
    | nil => simpa using hcw_AM
    | cons b bs =>
      rw [c3ChainWind_append (by simp [hm₁]) (List.cons_ne_nil b bs),
        c3ChainWind_append (by simp [hm₂]) (List.cons_ne_nil b bs), hcw_AM,
        List.getLast_append_of_ne_nil _ hm₁, List.getLast_append_of_ne_nil _ hm₂, hlast]
  rw [c3CyclicWind_eq_of_ne_nil (by simp [hm₁]), c3CyclicWind_eq_of_ne_nil (by simp [hm₂]),
    hcw_all, getLast_mid_eq A B hm₁ hm₂ hlast, head_mid_eq A B hm₁ hm₂ hhead]

/-- `SimpleGraph.c3CyclicWind` is invariant under duplicating a vertex. -/
lemma c3CyclicWind_addRep (A : List (Fin 3)) (v : Fin 3) (B : List (Fin 3)) :
    c3CyclicWind (A ++ [v, v] ++ B) = c3CyclicWind (A ++ [v] ++ B) :=
  c3CyclicWind_mid_eq (by simp) (by simp) rfl rfl (by simp)

/-- `SimpleGraph.c3CyclicWind` is invariant under inserting a spur `[v, w, v]`. -/
lemma c3CyclicWind_addSpur (A : List (Fin 3)) (v w : Fin 3) (B : List (Fin 3)) :
    c3CyclicWind (A ++ [v, w, v] ++ B) = c3CyclicWind (A ++ [v, v] ++ B) :=
  c3CyclicWind_mid_eq (by simp) (by simp) rfl rfl (by
    have hsym := c3StepWind_symm v w
    simp only [c3ChainWind_cons_cons, c3ChainWind_singleton, c3StepWind_self, hsym]; omega)

/-- `SimpleGraph.c3CyclicWind` is additive under based `SimpleGraph.sumSeqWalk`. -/
lemma c3CyclicWind_sum {W₁ W₂ : List (Fin 3)} (h₁ : W₁ ≠ []) (h₂ : W₂ ≠ [])
    (hb₁ : W₁.head h₁ = W₁.getLast h₁) (hb₂ : W₂.head h₂ = W₂.getLast h₂)
    (hglue : W₁.getLast h₁ = W₂.head h₂) :
    c3CyclicWind (sumSeqWalk W₁ W₂) = c3CyclicWind W₁ + c3CyclicWind W₂ := by
  rcases W₂ with _ | ⟨v, _ | ⟨u, tail⟩⟩
  · exact (h₂ rfl).elim
  · simp
  · rw [sumSeqWalk_cons]
    have hne : W₁ ++ (u :: tail) ≠ [] := List.append_ne_nil_of_left_ne_nil h₁ _
    rw [c3CyclicWind_eq_of_ne_nil hne, c3CyclicWind_eq_of_ne_nil h₁,
      c3CyclicWind_eq_of_ne_nil h₂, c3ChainWind_append h₁ (List.cons_ne_nil u tail)]
    have hh : (W₁ ++ (u :: tail)).head hne = W₁.head h₁ := List.head_append_of_ne_nil _
    have hl : (W₁ ++ (u :: tail)).getLast hne = (v :: u :: tail).getLast h₂ := by
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil u tail)]; rfl
    have hhv : W₁.head h₁ = v := hb₁.trans hglue
    have hlast₂ : (v :: u :: tail).getLast h₂ = v := hb₂.symm
    have hh₂ : (v :: u :: tail).head h₂ = v := rfl
    rw [hh, hl, ← hb₁, hhv, hlast₂, hh₂, List.head_cons, c3ChainWind_cons_cons]
    simp only [c3StepWind_self]; omega

/-- Homotopy invariance of `SimpleGraph.c3CyclicWind` along `SimpleGraph.ClosedWalkGenerated`. -/
theorem c3CyclicWind_eq_zero_of_closedWalkGenerated {G : SimpleGraph (Fin 3)}
    {𝒲 : Set (List (Fin 3))} (hzero : ∀ L ∈ 𝒲, c3CyclicWind L = 0) {L : List (Fin 3)}
    (h : G.ClosedWalkGenerated 𝒲 L) : c3CyclicWind L = 0 := by
  induction h with
  | base hm _ => exact hzero _ hm
  | rotate _ ih => rw [c3CyclicWind_rotate, ih]
  | reflect _ ih => rw [c3CyclicWind_reverse, ih, neg_zero]
  | addRep A v B _ ih => rw [c3CyclicWind_addRep, ih]
  | delRep A v B _ ih => rw [← c3CyclicWind_addRep A v B, ih]
  | addSpur A B _ _ ih => rw [c3CyclicWind_addSpur, ih]
  | delSpur A v w B _ ih => rw [← c3CyclicWind_addSpur A v w B, ih]
  | sum h₁ h₂ hb₁ hb₂ hglue _ _ ih₁ ih₂ =>
    rw [c3CyclicWind_sum h₁ h₂ hb₁ hb₂ hglue, ih₁, ih₂, add_zero]

/-- **Sharpness 1 (`cycleGraph 3`)**: the singletons `{[0], [1], [2]}` do not generate the
$3$-cycle `[0, 1, 2]` in `SimpleGraph.cycleGraph 3`. -/
theorem not_closedWalkGenerated_cycleGraph_three :
    ¬ (cycleGraph 3).ClosedWalkGenerated {[0], [1], [2]} [0, 1, 2] := fun hgen ↦
  absurd (c3CyclicWind_eq_zero_of_closedWalkGenerated
    (by rintro L (rfl | rfl | rfl) <;> decide) hgen) (by decide)

/-- Negative witness for `SimpleGraph.GeneratesClosedWalks` on `SimpleGraph.cycleGraph 3`. -/
theorem not_generatesClosedWalks_cycleGraph_three :
    ¬ (cycleGraph 3).GeneratesClosedWalks {[0], [1], [2]} (cycleGraph 3).closedSeqWalks :=
  fun h ↦ not_closedWalkGenerated_cycleGraph_three (h isClosedSeqWalk_cycleGraph_three)

/-- Countably infinite disjoint union $\bigsqcup_{n \in \mathbb{N}} K_3$ on `ℕ × Fin 3`. -/
def disjointTrianglesGraph : SimpleGraph (ℕ × Fin 3) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2 rfl⟩

/-- Adjacency unfolding of `SimpleGraph.disjointTrianglesGraph`. -/
@[simp, grind =] theorem disjointTrianglesGraph_adj (x y : ℕ × Fin 3) :
    disjointTrianglesGraph.Adj x y ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := Iff.rfl

/-- `SimpleGraph.disjointTrianglesGraph` is locally finite (every vertex has degree $2$). -/
instance instLocallyFiniteDisjointTrianglesGraph : disjointTrianglesGraph.LocallyFinite :=
  fun x ↦ Fintype.ofEquiv {j : Fin 3 // x.2 ≠ j}
    { toFun := fun j ↦ ⟨(x.1, j.1), rfl, j.2⟩
      invFun := fun y ↦ ⟨y.1.2, y.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, h1, _⟩ ↦ Subtype.ext (Prod.ext h1 rfl) }

private lemma disjointTrianglesGraph_fst_eq_of_reachable {p q : ℕ × Fin 3}
    (h : disjointTrianglesGraph.Reachable p q) : p.1 = q.1 := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact hadj.1.trans ih

private lemma not_isMinor_disjointTriangles_of_connected_card_gt_three {W : Type*} [Fintype W]
    {H : SimpleGraph W} (hconn : H.Connected) (hcard : 3 < Fintype.card W) :
    ¬ IsMinor H disjointTrianglesGraph := by
  rintro ⟨B, hB⟩
  have hbag : ∀ (w : W) {p q : ℕ × Fin 3}, p ∈ B w → q ∈ B w → p.1 = q.1 := fun w {p q} hp hq ↦ by
    obtain ⟨walk⟩ := (hB.connected w).preconnected ⟨p, hp⟩ ⟨q, hq⟩
    exact disjointTrianglesGraph_fst_eq_of_reachable
      ⟨walk.map (Embedding.induce (B w)).toHom⟩
  let rep : W → ℕ × Fin 3 := fun w ↦ (hB.nonempty w).some
  have hrep_mem : ∀ w : W, rep w ∈ B w := fun w ↦ (hB.nonempty w).some_mem
  have hadj_fst : ∀ {w₁ w₂ : W}, H.Adj w₁ w₂ → (rep w₁).1 = (rep w₂).1 := fun hadj ↦ by
    obtain ⟨u, hu, v, hv, huv⟩ := hB.exists_adj hadj
    exact (hbag _ (hrep_mem _) hu).trans (huv.1.trans (hbag _ hv (hrep_mem _)))
  obtain ⟨w₀⟩ := hconn.nonempty
  have hsame : ∀ w : W, (rep w).1 = (rep w₀).1 := fun w ↦ by
    obtain ⟨p⟩ := hconn.preconnected w w₀
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hadj_fst hadj).trans ih
  have hinj : Function.Injective (fun w : W ↦ (rep w).2) := fun w₁ w₂ heq ↦ by
    by_contra hne
    have hpeq : rep w₁ = rep w₂ := Prod.ext ((hsame w₁).trans (hsame w₂).symm) heq
    exact Set.disjoint_left.mp (hB.disjoint hne) (hrep_mem w₁) (hpeq ▸ hrep_mem w₂)
  have hle := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hle; omega

/-- `SimpleGraph.disjointTrianglesGraph` is Wagner-planar (every connected minor embeds inside a
single $3$-vertex component). -/
theorem isWagnerPlanar_disjointTrianglesGraph : disjointTrianglesGraph.IsWagnerPlanar := by
  refine ⟨not_isMinor_disjointTriangles_of_connected_card_gt_three ?_ (by simp),
    not_isMinor_disjointTriangles_of_connected_card_gt_three ?_ (by simp)⟩
  · refine (connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨0⟩⟩
    by_cases h : u = v
    · exact h ▸ .refl _
    · exact Adj.reachable h
  · refine (connected_iff _).mpr ⟨?_, ⟨Sum.inl 0⟩⟩
    have h0 : ∀ x : Fin 3 ⊕ Fin 3,
        (completeBipartiteGraph (Fin 3) (Fin 3)).Reachable (Sum.inl 0) x := by
      rintro (a | b)
      · exact (Adj.reachable (Or.inl ⟨rfl, rfl⟩ :
            (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inl 0) (Sum.inr 0))).trans
          (Adj.reachable (Or.inr ⟨rfl, rfl⟩ :
            (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (Sum.inr 0) (Sum.inl a)))
      · exact Adj.reachable (Or.inl ⟨rfl, rfl⟩)
    exact fun u v ↦ (h0 u).symm.trans (h0 v)

/-- Componentwise symmetric-group action of $\mathfrak{S}_3$ on `ℕ × Fin 3`. -/
scoped instance instMulActionPermDisjointTriangles :
    MulAction (Equiv.Perm (Fin 3)) (ℕ × Fin 3) where
  smul σ p := (p.1, σ p.2)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The $\mathfrak{S}_3$-action on `ℕ × Fin 3` fixes the component index. -/
@[simp] lemma perm_smul_fst (σ : Equiv.Perm (Fin 3)) (p : ℕ × Fin 3) : (σ • p).1 = p.1 := rfl

/-- The $\mathfrak{S}_3$-action on `ℕ × Fin 3` permutes the second coordinate. -/
@[simp] lemma perm_smul_snd (σ : Equiv.Perm (Fin 3)) (p : ℕ × Fin 3) : (σ • p).2 = σ p.2 := rfl

/-- $\mathfrak{S}_3$ acts isometrically by graph automorphisms on
`SimpleGraph.disjointTrianglesGraph`. -/
scoped instance instIsIsometricActionPermDisjointTriangles :
    disjointTrianglesGraph.IsIsometricAction (Equiv.Perm (Fin 3)) where
  adj_smul_iff σ _ _ := and_congr_right fun _ ↦ σ.injective.ne_iff

/-- The componentwise $\mathfrak{S}_3$-action on `SimpleGraph.disjointTrianglesGraph` is not
quasi-transitive (it has infinitely many vertex orbits). -/
theorem not_isQuasiTransitiveAction_perm_disjointTriangles :
    ¬ disjointTrianglesGraph.IsQuasiTransitiveAction (Equiv.Perm (Fin 3)) := by
  rintro ⟨hfin, -⟩
  have : Finite ℕ := Finite.of_injective
    (fun n : ℕ ↦ Quotient.mk (MulAction.orbitRel (Equiv.Perm (Fin 3)) (ℕ × Fin 3)) (n, 0))
    fun m n h ↦ by
      obtain ⟨σ, hσ⟩ := Quotient.exact h
      exact (congrArg Prod.fst hσ).symm
  exact not_finite ℕ

/-- Every vertex of a closed walk in `SimpleGraph.disjointTrianglesGraph` lies in the initial
component. -/
lemma fst_eq_head_of_isClosedSeqWalk_disjointTriangles {L : List (ℕ × Fin 3)}
    (hcl : disjointTrianglesGraph.IsClosedSeqWalk L) {p : ℕ × Fin 3} (hp : p ∈ L) :
    p.1 = (L.head hcl.1).1 := by
  obtain ⟨hL, hc, -⟩ := hcl
  have hall : ∀ M : List (ℕ × Fin 3), (hM : M ≠ []) →
      M.IsChain disjointTrianglesGraph.WalkStep → ∀ q ∈ M, q.1 = (M.head hM).1 := by
    intro M
    induction M with
    | nil => intro hM; exact (hM rfl).elim
    | cons x rest ih =>
      intro _ hcm q hq
      rcases List.mem_cons.mp hq with rfl | hq_rest
      · rfl
      · cases rest with
        | nil => simp at hq_rest
        | cons y ys =>
          obtain ⟨hxy, hys⟩ := List.isChain_cons_cons.mp hcm
          exact (ih (List.cons_ne_nil y ys) hys q hq_rest).trans
            (hxy.elim (congrArg Prod.fst) And.left).symm
  exact hall L hL hc p hp

/-- Winding number of a walk in `SimpleGraph.disjointTrianglesGraph` supported on component `n`. -/
def compCyclicWind (n : ℕ) : List (ℕ × Fin 3) → ℤ
  | [] => 0
  | p :: rest => if p.1 = n then c3CyclicWind ((p :: rest).map Prod.snd) else 0

/-- `SimpleGraph.compCyclicWind` vanishes on the empty list. -/
@[simp] lemma compCyclicWind_nil (n : ℕ) : compCyclicWind n [] = 0 := rfl

/-- Unfolding of `SimpleGraph.compCyclicWind` on a nonempty `List.cons`. -/
@[simp] lemma compCyclicWind_cons (n : ℕ) (p : ℕ × Fin 3) (rest : List (ℕ × Fin 3)) :
    compCyclicWind n (p :: rest) =
      if p.1 = n then c3CyclicWind (p.2 :: rest.map Prod.snd) else 0 := rfl

/-- Unfolding of `SimpleGraph.compCyclicWind` on a nonempty walk. -/
lemma compCyclicWind_eq_of_ne_nil (n : ℕ) {L : List (ℕ × Fin 3)} (hL : L ≠ []) :
    compCyclicWind n L = if (L.head hL).1 = n then c3CyclicWind (L.map Prod.snd) else 0 := by
  cases L <;> [exact (hL rfl).elim; rfl]

private lemma compCyclicWind_mid_eq (n : ℕ) (A B : List (ℕ × Fin 3))
    {M₁ M₂ : List (ℕ × Fin 3)} (hm₁ : M₁ ≠ []) (hm₂ : M₂ ≠ [])
    (hhd : (M₁.head hm₁).1 = (M₂.head hm₂).1)
    (hc3 : c3CyclicWind ((A.map Prod.snd) ++ (M₁.map Prod.snd) ++ (B.map Prod.snd)) =
      c3CyclicWind ((A.map Prod.snd) ++ (M₂.map Prod.snd) ++ (B.map Prod.snd))) :
    compCyclicWind n (A ++ M₁ ++ B) = compCyclicWind n (A ++ M₂ ++ B) := by
  have hne₁ : A ++ M₁ ++ B ≠ [] := by simp [hm₁]
  have hne₂ : A ++ M₂ ++ B ≠ [] := by simp [hm₂]
  have hhh : ((A ++ M₁ ++ B).head hne₁).1 = ((A ++ M₂ ++ B).head hne₂).1 := by
    cases A with
    | nil => simp only [List.nil_append]; rw [List.head_append_of_ne_nil hm₁,
        List.head_append_of_ne_nil hm₂, hhd]
    | cons _ _ => rfl
  rw [compCyclicWind_eq_of_ne_nil n hne₁, compCyclicWind_eq_of_ne_nil n hne₂, hhh]
  simpa only [List.map_append] using
    congrArg (if ((A ++ M₂ ++ B).head hne₂).1 = n then · else 0) hc3

/-- Homotopy invariance of `SimpleGraph.compCyclicWind` along `SimpleGraph.ClosedWalkGenerated`. -/
theorem compCyclicWind_eq_zero_of_closedWalkGenerated (n : ℕ) {𝒲 : Set (List (ℕ × Fin 3))}
    (hzero : ∀ L ∈ 𝒲, disjointTrianglesGraph.IsClosedSeqWalk L → compCyclicWind n L = 0)
    {L : List (ℕ × Fin 3)} (h : disjointTrianglesGraph.ClosedWalkGenerated 𝒲 L) :
    compCyclicWind n L = 0 := by
  induction h with
  | base hm hcl => exact hzero _ hm hcl
  | @rotate L₀ h₀ ih =>
    have hcl₀ := h₀.isClosedSeqWalk
    have hcl₁ := hcl₀.rotate
    have hfst : ((rotateSeqWalk L₀).head hcl₁.1).1 = (L₀.head hcl₀.1).1 := by
      rcases L₀ with _ | ⟨x, _ | ⟨y, ys⟩⟩
      · exact (hcl₀.1 rfl).elim
      · rfl
      · exact fst_eq_head_of_isClosedSeqWalk_disjointTriangles hcl₀
          (List.mem_cons_of_mem x (List.mem_cons_self ..))
    rw [compCyclicWind_eq_of_ne_nil n hcl₁.1, hfst, ← rotateSeqWalk_map, c3CyclicWind_rotate,
      ← compCyclicWind_eq_of_ne_nil n hcl₀.1, ih]
  | @reflect L₀ h₀ ih =>
    have hcl₀ := h₀.isClosedSeqWalk
    have hcl₁ := hcl₀.reverse
    have hfst : (L₀.reverse.head hcl₁.1).1 = (L₀.head hcl₀.1).1 := by
      rw [List.head_reverse]
      exact fst_eq_head_of_isClosedSeqWalk_disjointTriangles hcl₀ (List.getLast_mem hcl₀.1)
    rw [compCyclicWind_eq_of_ne_nil n hcl₁.1, hfst, List.map_reverse, c3CyclicWind_reverse]
    rw [compCyclicWind_eq_of_ne_nil n hcl₀.1] at ih
    split_ifs at ih ⊢ <;> [omega; rfl]
  | addRep A v B _ ih =>
    rw [compCyclicWind_mid_eq n A B (M₁ := [v, v]) (M₂ := [v]) (by simp) (by simp) rfl
      (c3CyclicWind_addRep _ _ _), ih]
  | delRep A v B _ ih =>
    rw [← compCyclicWind_mid_eq n A B (M₁ := [v, v]) (M₂ := [v]) (by simp) (by simp) rfl
      (c3CyclicWind_addRep _ _ _), ih]
  | @addSpur A v w B _ _ ih =>
    rw [compCyclicWind_mid_eq n A B (M₁ := [v, w, v]) (M₂ := [v, v]) (by simp) (by simp) rfl
      (c3CyclicWind_addSpur _ _ _ _), ih]
  | delSpur A v w B _ ih =>
    rw [← compCyclicWind_mid_eq n A B (M₁ := [v, w, v]) (M₂ := [v, v]) (by simp) (by simp) rfl
      (c3CyclicWind_addSpur _ _ _ _), ih]
  | @sum W₁ W₂ h₁ h₂ hb₁ hb₂ hglue _ _ ih₁ ih₂ =>
    have hsum_ne : sumSeqWalk W₁ W₂ ≠ [] := List.append_ne_nil_of_left_ne_nil h₁ _
    have hh_sum : (sumSeqWalk W₁ W₂).head hsum_ne = W₁.head h₁ := List.head_append_of_ne_nil _
    have hh₂₁ : (W₂.head h₂).1 = (W₁.head h₁).1 := by rw [← hglue, ← hb₁]
    rw [compCyclicWind_eq_of_ne_nil n hsum_ne, hh_sum]
    rw [compCyclicWind_eq_of_ne_nil n h₁] at ih₁
    rw [compCyclicWind_eq_of_ne_nil n h₂, hh₂₁] at ih₂
    split_ifs at ih₁ ih₂ ⊢
    · rw [map_sumSeqWalk,
        c3CyclicWind_sum (List.map_eq_nil_iff.not.mpr h₁) (List.map_eq_nil_iff.not.mpr h₂)
          (by simp [List.head_map, List.getLast_map, hb₁])
          (by simp [List.head_map, List.getLast_map, hb₂])
          (by simp [List.head_map, List.getLast_map, hglue]),
        ih₁, ih₂, add_zero]
    · rfl

/-- **Stronger sharpness 2 (even with all singletons adjoined)**: on the locally finite
Wagner-planar graph $\bigsqcup_{n \in \mathbb{N}} K_3$ (`SimpleGraph.disjointTrianglesGraph`),
even adjoining all length-$1$ singleton closed walks `{[p] | p : ℕ × Fin 3}` to the
$\mathfrak{S}_3$-orbits of any finite set $\mathcal{W}_0$ fails to generate all closed walks
(since the componentwise winding number on any component untouched by $\mathcal{W}_0$ vanishes on
singletons as well as on $\mathfrak{S}_3 \cdot \mathcal{W}_0$, while taking value $3 \ne 0$ on
that component's fundamental $3$-cycle). -/
theorem not_generatesClosedWalks_orbits_union_singletons_disjointTriangles
    (𝒲₀ : Set (List (ℕ × Fin 3))) (hfin : 𝒲₀.Finite) :
    ¬ disjointTrianglesGraph.GeneratesClosedWalks
      ({L | ∃ σ : Equiv.Perm (Fin 3), ∃ L₀ ∈ 𝒲₀, L = L₀.map (σ • ·)} ∪
        {L | ∃ p : ℕ × Fin 3, L = [p]})
      disjointTrianglesGraph.closedSeqWalks := by
  intro hgen
  let compOf : List (ℕ × Fin 3) → ℕ := fun L ↦ match L with | [] => 0 | p :: _ => p.1
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset (hfin.image compOf).toFinset
  have hN_not : N ∉ compOf '' 𝒲₀ := by simpa using hN
  let T_N : List (ℕ × Fin 3) := [(N, 0), (N, 1), (N, 2)]
  have hTN_cl : disjointTrianglesGraph.IsClosedSeqWalk T_N := by
    refine ⟨List.cons_ne_nil _ _, ?_, Or.inr ⟨rfl, (by decide : (0 : Fin 3) ≠ 2)⟩⟩
    rw [List.isChain_cons_cons, List.isChain_cons_cons]
    exact ⟨Or.inr ⟨rfl, (by decide : (0 : Fin 3) ≠ 1)⟩,
      Or.inr ⟨rfl, (by decide : (1 : Fin 3) ≠ 2)⟩, List.isChain_singleton _⟩
  have hzero : compCyclicWind N T_N = 0 := by
    refine compCyclicWind_eq_zero_of_closedWalkGenerated N ?_ (hgen hTN_cl)
    rintro _ (⟨σ, L₀, hL₀, rfl⟩ | ⟨p, rfl⟩) hclL
    · cases L₀ with
      | nil => simp at hclL
      | cons p ps =>
        have hpN : p.1 ≠ N := fun heq ↦ hN_not ⟨p :: ps, hL₀, heq⟩
        simp [hpN]
    · simp only [compCyclicWind_cons, List.map_nil, c3CyclicWind_singleton, ite_self]
  have hthree : compCyclicWind N T_N = 3 := by
    simp only [T_N, compCyclicWind_cons, List.map_cons, List.map_nil, ↓reduceIte]; decide
  omega

/-- **Sharpness 2 (quasi-transitivity is sharp)**: on the locally finite Wagner-planar graph
$\bigsqcup_{n \in \mathbb{N}} K_3$ (`SimpleGraph.disjointTrianglesGraph`) equipped with the
componentwise $\mathfrak{S}_3$-action (which has infinitely many vertex orbits),
`SimpleGraph.closedSeqWalks` admits no finite-orbit generating set. -/
theorem not_hasFiniteOrbitClosedWalkGenerator_disjointTriangles :
    ¬ disjointTrianglesGraph.HasFiniteOrbitClosedWalkGenerator (Equiv.Perm (Fin 3)) := by
  rintro ⟨𝒲₀, hfin, _, hgen⟩
  exact not_generatesClosedWalks_orbits_union_singletons_disjointTriangles 𝒲₀ hfin
    (fun _ hL ↦ (hgen hL).mono Set.subset_union_left)

end BaseCasesAndSharpness

/-! ### 4. Hamann's Planar Closed-Walk Generation Theorem and Corollaries -/

section HamannPlanarClosedWalkTheorem

universe u v

/-- **Hamann's Planar Closed-Walk Generation Theorem** (Hamann 2018, *Combinatorica* 38,
847–859, Theorem 25): every locally finite Wagner-planar simple graph `G` equipped with a
quasi-transitive isometric action of a group `Γ` admits a finite-orbit `Γ`-generating set for all
closed vertex-sequence walks (`SimpleGraph.HasFiniteOrbitClosedWalkGenerator`). -/
theorem hamann_hasFiniteOrbitClosedWalkGenerator_of_isWagnerPlanar {V : Type u}
    (G : SimpleGraph V) [G.LocallyFinite] (hplan : G.IsWagnerPlanar)
    (Γ : Type u) [Group Γ] [MulAction Γ V] (hqt : G.IsQuasiTransitiveAction Γ) :
    G.HasFiniteOrbitClosedWalkGenerator Γ :=
  hamann_hasFiniteOrbitClosedWalkGenerator_of_isWagnerPlanar_proved G hplan Γ hqt

/-- Universe-polymorphic Hamann planar closed-walk generation theorem: removes the same-universe
constraint between the vertex type `V : Type u` and the acting group `Γ : Type v` by descending
to the image subgroup of `Γ` inside `G ≃g G`. -/
theorem hasFiniteOrbitClosedWalkGenerator_of_isWagnerPlanar_general {V : Type u}
    (G : SimpleGraph V) [G.LocallyFinite] (hplan : G.IsWagnerPlanar)
    {Γ : Type v} [Group Γ] [MulAction Γ V] (hqt : G.IsQuasiTransitiveAction Γ) :
    G.HasFiniteOrbitClosedWalkGenerator Γ := by
  have : Finite (MulAction.orbitRel.Quotient Γ V) := hqt.1
  have : G.IsIsometricAction Γ := hqt.2
  let φ : Γ →* (G ≃g G) :=
    { toFun := fun g ↦ G.mulActionIso g
      map_one' := by ext v; exact one_smul Γ v
      map_mul' := fun g h ↦ by ext v; exact mul_smul g h v }
  let H : Subgroup (G ≃g G) := φ.range
  have hH_iso : G.IsIsometricAction H := ⟨fun h ↦ h.1.map_rel_iff⟩
  let qmap : MulAction.orbitRel.Quotient Γ V → MulAction.orbitRel.Quotient H V :=
    Quotient.map' id fun _ _ ⟨g, hg⟩ ↦ ⟨⟨φ g, g, rfl⟩, hg⟩
  have hqsurj : Function.Surjective qmap := fun q ↦
    let ⟨w, hw⟩ := Quotient.exists_rep q; ⟨⟦w⟧, hw⟩
  have hH_qt : G.IsQuasiTransitiveAction H := ⟨Finite.of_surjective qmap hqsurj, hH_iso⟩
  obtain ⟨𝒲₀, hfin, hsub, hgenH⟩ :=
    hamann_hasFiniteOrbitClosedWalkGenerator_of_isWagnerPlanar G hplan H hH_qt
  refine ⟨𝒲₀, hfin, hsub, GeneratesClosedWalks.trans ?_ hgenH⟩
  rintro L ⟨⟨_, g, rfl⟩, L₀, hL₀, rfl⟩
  have heq : L₀.map (fun w ↦ (⟨φ g, g, rfl⟩ : H) • w) = L₀.map (g • ·) := rfl
  rw [heq]
  exact .base ⟨g, L₀, hL₀, rfl⟩ ((hsub hL₀).map_smul g)

/-- Automorphism-group specialization of Hamann's planar closed-walk generation theorem: every
locally finite, quasi-transitive, Wagner-planar simple graph `G` admits a finite-orbit
`(G ≃g G)`-generating set for `SimpleGraph.closedSeqWalks`. -/
theorem hasFiniteOrbitClosedWalkGenerator_aut_of_isWagnerPlanar {V : Type u}
    (G : SimpleGraph V) [G.LocallyFinite] (hplan : G.IsWagnerPlanar) (hqt : G.IsQuasiTransitive) :
    G.HasFiniteOrbitClosedWalkGenerator (G ≃g G) :=
  hamann_hasFiniteOrbitClosedWalkGenerator_of_isWagnerPlanar G hplan (G ≃g G) ⟨hqt, inferInstance⟩

end HamannPlanarClosedWalkTheorem

end SimpleGraph

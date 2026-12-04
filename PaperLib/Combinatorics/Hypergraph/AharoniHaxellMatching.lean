module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic
public import PaperLib.Combinatorics.Hypergraph.AharoniHaxellMatchingCore1

@[expose] public section

namespace PaperLib.Combinatorics.Hypergraph.AharoniHaxellMatching

/-!
# Hypergraph Matching Criteria

This module develops finite hypergraph matchings, vertex covers (pinning sets),
and rainbow matchings (systems of pairwise disjoint representatives) for a finite
family of bounded-rank hypergraphs.

Main results:
1. Alternating-tree vertex-cover criterion: if every nonempty subfamily `J` has no
   pinning set of cardinality at most `(2r - 1)(|J| - 1)`, then a rainbow matching
   exists.
2. Homological rainbow simplex criterion over `ZMod 2` and matching-complex
   acyclicity: if every nonempty subfamily `J` satisfies `ν(⋃_{i ∈ J} H_i) > r(|J| - 1)`,
   then a rainbow matching exists.
3. Recovery of classical Hall's marriage theorem at rank `r = 1`.
-/

/-!
## Part 2: Mod-2 Simplicial Homology and Rainbow Simplex Theorem
-/

section ModTwoSimplicialHomology

variable {W I : Type*} [DecidableEq W]

/-- A finite abstract simplicial complex on vertex type `W`. -/
structure FinSimplicialComplex (W : Type*) [DecidableEq W] where
  /-- The finite family of faces of the simplicial complex. -/
  faces : Finset (Finset W)
  empty_mem : ∅ ∈ faces
  down_closed : ∀ ⦃σ τ : Finset W⦄, σ ∈ faces → τ ⊆ σ → τ ∈ faces

/-- A `ZMod 2`-valued function `z` is an `n`-chain in `K` if its support consists of
faces of `K` of cardinality `n`. -/
def IsChain (K : FinSimplicialComplex W) (n : ℕ) (z : Finset W → ZMod 2) : Prop :=
  ∀ σ, z σ ≠ 0 → σ ∈ K.faces ∧ σ.card = n

lemma isChain_zero (K : FinSimplicialComplex W) (n : ℕ) :
    IsChain K n (0 : Finset W → ZMod 2) := by
  intro σ h; simp at h

lemma isChain_add {K : FinSimplicialComplex W} {n : ℕ} {z₁ z₂ : Finset W → ZMod 2}
    (h₁ : IsChain K n z₁) (h₂ : IsChain K n z₂) : IsChain K n (z₁ + z₂) := by
  intro σ h
  by_cases h1 : z₁ σ = 0
  · apply h₂; simpa [h1] using h
  · exact h₁ σ h1

lemma isChain_sum {α : Type*} (s : Finset α) (K : FinSimplicialComplex W) (n : ℕ)
    (f : α → Finset W → ZMod 2) (hf : ∀ a ∈ s, IsChain K n (f a)) :
    IsChain K n (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using isChain_zero K n
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isChain_add (hf a (Finset.mem_insert_self a s))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

/-- The mod-2 simplicial boundary operator on chains. -/
def bdry [Fintype W] (z : Finset W → ZMod 2) (τ : Finset W) : ZMod 2 :=
  ∑ w : W, if w ∈ τ then 0 else z (insert w τ)

lemma bdry_zero [Fintype W] : bdry (0 : Finset W → ZMod 2) = 0 := by
  ext τ; simp [bdry]

lemma bdry_add [Fintype W] (z₁ z₂ : Finset W → ZMod 2) :
    bdry (z₁ + z₂) = bdry z₁ + bdry z₂ := by
  ext τ
  simp only [bdry, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp

lemma bdry_sum [Fintype W] {α : Type*} (s : Finset α) (f : α → Finset W → ZMod 2) :
    bdry (∑ a ∈ s, f a) = ∑ a ∈ s, bdry (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bdry_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, bdry_add, ih]

lemma isChain_bdry [Fintype W] (K : FinSimplicialComplex W) (n : ℕ)
    (b : Finset W → ZMod 2) (hb : IsChain K (n + 1) b) :
    IsChain K n (bdry b) := by
  intro τ hτ
  obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hτ
  split_ifs at hw with hwτ
  · contradiction
  · obtain ⟨hmem, hcard⟩ := hb (insert w τ) hw
    refine ⟨K.down_closed hmem (Finset.subset_insert w τ), ?_⟩
    simp [hwτ] at hcard
    omega

lemma bdry_eq_zero_of_isChain_zero [Fintype W] (K : FinSimplicialComplex W)
    (z : Finset W → ZMod 2) (hz : IsChain K 0 z) : bdry z = 0 := by
  ext τ
  simp only [bdry, Pi.zero_apply]
  refine Finset.sum_eq_zero fun w _ => ?_
  split_ifs with hw
  · rfl
  · by_contra hne
    have hcard := (hz (insert w τ) hne).2
    simp at hcard

lemma bdry_bdry [Fintype W] (z : Finset W → ZMod 2) : bdry (bdry z) = 0 := by
  ext ρ
  simp only [bdry, Pi.zero_apply]
  have h1 : (∑ w₁ : W, if w₁ ∈ ρ then (0 : ZMod 2) else
      ∑ w₂ : W, if w₂ ∈ insert w₁ ρ then 0 else z (insert w₂ (insert w₁ ρ))) =
    ∑ p : W × W, if p.1 ∈ ρ ∨ p.2 ∈ ρ ∨ p.1 = p.2 then (0 : ZMod 2) else
      z (insert p.2 (insert p.1 ρ)) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w₁ _ => ?_
    by_cases hw₁ : w₁ ∈ ρ
    · simp [hw₁]
    · simp only [hw₁, false_or, ↓reduceIte]
      refine Finset.sum_congr rfl fun w₂ _ => ?_
      by_cases hw₂ : w₂ ∈ ρ
      · simp [hw₂]
      · by_cases heq : w₁ = w₂
        · subst heq; simp
        · have hne : w₂ ≠ w₁ := Ne.symm heq
          simp [hw₂, heq, hne]
  rw [h1]
  refine Finset.sum_involution (fun p _ => (p.2, p.1)) ?_ ?_
    (fun _ _ => Finset.mem_univ _) (fun _ _ => rfl)
  · intro ⟨w₁, w₂⟩ _
    have hsym : (if w₂ ∈ ρ ∨ w₁ ∈ ρ ∨ w₂ = w₁ then (0 : ZMod 2) else z (insert w₁ (insert w₂ ρ))) =
        (if w₁ ∈ ρ ∨ w₂ ∈ ρ ∨ w₁ = w₂ then (0 : ZMod 2) else z (insert w₂ (insert w₁ ρ))) := by
      have hcond : (w₂ ∈ ρ ∨ w₁ ∈ ρ ∨ w₂ = w₁) ↔ (w₁ ∈ ρ ∨ w₂ ∈ ρ ∨ w₁ = w₂) := by
        rw [eq_comm (a := w₂) (b := w₁)]
        tauto
      rw [if_congr hcond rfl (by rw [Finset.insert_comm])]
    rw [hsym]
    generalize (if w₁ ∈ ρ ∨ w₂ ∈ ρ ∨ w₁ = w₂ then (0 : ZMod 2) else z (insert w₂ (insert w₁ ρ))) = x
    fin_cases x <;> rfl
  · intro ⟨w₁, w₂⟩ _ hne hEq
    have : w₁ = w₂ := (Prod.mk.inj hEq).1.symm
    exact hne (by simp [this])

/-- Reduced mod-2 acyclicity at cardinality `n` (corresponding to `H̃_{n-1}(K; 𝔽₂) = 0`). -/
def IsAcyclicAt [Fintype W] (K : FinSimplicialComplex W) (n : ℕ) : Prop :=
  ∀ z : Finset W → ZMod 2, IsChain K n z → bdry z = 0 →
    ∃ b : Finset W → ZMod 2, IsChain K (n + 1) b ∧ bdry b = z

lemma isAcyclicAt_zero_iff [Fintype W] (K : FinSimplicialComplex W) :
    IsAcyclicAt K 0 ↔ ∃ w : W, {w} ∈ K.faces := by
  constructor
  · intro h
    let z : Finset W → ZMod 2 := fun σ => if σ = ∅ then 1 else 0
    have hz : IsChain K 0 z := by
      intro σ hσ
      dsimp only [z] at hσ
      split_ifs at hσ with h0
      · subst h0
        exact ⟨K.empty_mem, Finset.card_empty⟩
      · exact absurd rfl hσ
    obtain ⟨b, hb, hbdry⟩ := h z hz (bdry_eq_zero_of_isChain_zero K z hz)
    have hsum : ∑ w : W, b {w} = 1 := by
      have h0 : bdry b ∅ = 1 := by
        rw [hbdry]
        simp [z]
      simpa [bdry] using h0
    by_contra hne
    push Not at hne
    have hzero : ∑ w : W, b {w} = 0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      by_contra hbw
      exact hne w (hb {w} hbw).1
    rw [hzero] at hsum
    exact zero_ne_one hsum
  · rintro ⟨w, hw⟩ z hz _
    refine ⟨fun σ => if σ = {w} then z ∅ else 0, ?_, ?_⟩
    · intro σ hσ
      dsimp only at hσ
      split_ifs at hσ with h1
      · subst h1
        exact ⟨hw, Finset.card_singleton w⟩
      · exact absurd rfl hσ
    · ext τ
      by_cases hτ : τ = ∅
      · subst hτ
        simp [bdry]
      · have hzτ : z τ = 0 := by
          by_contra hne
          exact hτ (Finset.card_eq_zero.mp (hz τ hne).2)
        rw [hzτ]
        simp only [bdry]
        refine Finset.sum_eq_zero fun x _ => ?_
        split_ifs with hx hEq
        · rfl
        · exfalso
          have hcard : (insert x τ).card = 1 := by
            rw [hEq, Finset.card_singleton]
          rw [Finset.card_insert_of_notMem hx] at hcard
          have hpos : 0 < τ.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hτ)
          omega
        · rfl

/-- Every cone simplicial complex is acyclic in every dimension. -/
lemma isAcyclicAt_cone [Fintype W] (K : FinSimplicialComplex W) (v : W)
    (hcone : ∀ σ ∈ K.faces, insert v σ ∈ K.faces) (n : ℕ) :
    IsAcyclicAt K n := by
  intro z hz hbdry
  refine ⟨fun σ => if v ∈ σ then z (σ.erase v) else 0, ?_, ?_⟩
  · intro σ hσ
    by_cases hv : v ∈ σ
    · simp only [hv, ↓reduceIte] at hσ
      obtain ⟨hmem, hcard⟩ := hz (σ.erase v) hσ
      refine ⟨?_, ?_⟩
      · simpa [Finset.insert_erase hv] using hcone _ hmem
      · have := Finset.card_erase_add_one hv
        omega
    · simp [hv] at hσ
  · ext τ
    by_cases hv : v ∈ τ
    · have h0 : bdry z (τ.erase v) = 0 := congr_fun hbdry (τ.erase v)
      rw [bdry, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)] at h0
      simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
        Finset.insert_erase hv] at h0
      have hsum :
          bdry (fun σ => if v ∈ σ then z (σ.erase v) else 0) τ =
            ∑ w ∈ Finset.univ.erase v, if ¬w = v ∧ w ∈ τ then 0 else z (insert w (τ.erase v)) := by
        rw [bdry, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
        simp only [hv, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun w hw => ?_
        have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
        by_cases hwt : w ∈ τ
        · simp [hwt, hwv]
        · have herase : (insert w τ).erase v = insert w (τ.erase v) := by
            ext x
            simp only [Finset.mem_erase, Finset.mem_insert]
            aesop
          simp [hwt, hwv, hv, herase]
      rw [← hsum] at h0
      exact (by decide : ∀ a b : ZMod 2, a + b = 0 → b = a) _ _ h0
    · rw [bdry, Finset.sum_eq_single v]
      · simp [hv, Finset.erase_insert hv]
      · intro w _ hwv
        by_cases hwt : w ∈ τ
        · simp [hwt]
        · simp [hwt, hv, Ne.symm hwv]
      · intro hv'
        exact absurd (Finset.mem_univ v) hv'

/-- Vertex deletion subcomplex `K \ v`. -/
def delVertex (K : FinSimplicialComplex W) (v : W) : FinSimplicialComplex W where
  faces := K.faces.filter (fun σ => v ∉ σ)
  empty_mem := by simp [K.empty_mem]
  down_closed := by
    intro σ τ hσ hτσ
    simp only [Finset.mem_filter] at hσ ⊢
    exact ⟨K.down_closed hσ.1 hτσ, fun hv => hσ.2 (hτσ hv)⟩

/-- Vertex link subcomplex `lk_K(v)` when `{v} ∈ K`. -/
def linkVertexOfMem (K : FinSimplicialComplex W) (v : W) (hv : {v} ∈ K.faces) :
    FinSimplicialComplex W where
  faces := K.faces.filter (fun τ => v ∉ τ ∧ insert v τ ∈ K.faces)
  empty_mem := by simp [K.empty_mem, hv]
  down_closed := by
    intro σ τ hσ hτσ
    simp only [Finset.mem_filter] at hσ ⊢
    refine ⟨K.down_closed hσ.1 hτσ, fun hv' => hσ.2.1 (hτσ hv'), ?_⟩
    exact K.down_closed hσ.2.2 (Finset.insert_subset_insert v hτσ)

/-- Mayer-Vietoris acyclicity step: if `K \ v` is acyclic at `m + 1` and `lk_K(v)`
is acyclic at `m`, then `K` is acyclic at `m + 1`. -/
lemma meshulam_homological_step [Fintype W] (K : FinSimplicialComplex W) (v : W)
    (hv : {v} ∈ K.faces) (m : ℕ)
    (hdel : IsAcyclicAt (delVertex K v) (m + 1))
    (hlk : IsAcyclicAt (linkVertexOfMem K v hv) m) :
    IsAcyclicAt K (m + 1) := by
  intro z hz hbz
  let z_lk : Finset W → ZMod 2 := fun τ => if v ∈ τ then 0 else z (insert v τ)
  have hz_lk : IsChain (linkVertexOfMem K v hv) m z_lk := by
    intro τ hτ
    have hvτ : v ∉ τ := by
      intro h
      simp [z_lk, h] at hτ
    have hzins : z (insert v τ) ≠ 0 := by
      simpa [z_lk, hvτ] using hτ
    obtain ⟨hmem, hcard⟩ := hz (insert v τ) hzins
    refine ⟨?_, ?_⟩
    · simp only [linkVertexOfMem, Finset.mem_filter]
      exact ⟨K.down_closed hmem (Finset.subset_insert v τ), hvτ, hmem⟩
    simp only [hvτ, not_false_eq_true, Finset.card_insert_of_notMem,
        Nat.add_right_cancel_iff] at hcard
    exact hcard
  have hbz_lk : bdry z_lk = 0 := by
    ext τ
    simp only [bdry, Pi.zero_apply, z_lk]
    by_cases hvτ : v ∈ τ
    · refine Finset.sum_eq_zero fun w _ => ?_
      by_cases hwτ : w ∈ τ
      · simp [hwτ]
      · simp [hwτ, hvτ]
    · trans bdry z (insert v τ)
      · simp only [bdry]
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hwv : w = v
        · subst hwv
          simp [hvτ]
        · by_cases hwτ : w ∈ τ
          · simp [hwτ]
          · simp [hwτ, hwv, Ne.symm hwv, hvτ, Finset.insert_comm]
      · rw [hbz]; rfl
  obtain ⟨b_lk, hb_lk, hbdry_lk⟩ := hlk z_lk hz_lk hbz_lk
  let b_cone : Finset W → ZMod 2 := fun σ => if v ∈ σ then b_lk (σ.erase v) else 0
  have hb_cone : IsChain K (m + 2) b_cone := by
    intro σ hσ
    have hvσ : v ∈ σ := by
      by_contra h
      simp [b_cone, h] at hσ
    have hblk : b_lk (σ.erase v) ≠ 0 := by
      simpa [b_cone, hvσ] using hσ
    obtain ⟨hmem, hcard⟩ := hb_lk (σ.erase v) hblk
    simp only [linkVertexOfMem, Finset.mem_filter] at hmem
    refine ⟨?_, ?_⟩
    · rw [← Finset.insert_erase hvσ]
      exact hmem.2.2
    · have hce := Finset.card_erase_add_one hvσ
      omega
  let z' : Finset W → ZMod 2 := z + bdry b_cone
  have hz'_K : IsChain K (m + 1) z' :=
    isChain_add hz (isChain_bdry K (m + 1) b_cone hb_cone)
  have h2 : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> rfl
  have hz' : IsChain (delVertex K v) (m + 1) z' := by
    intro σ hσ
    obtain ⟨hmem, hcard⟩ := hz'_K σ hσ
    refine ⟨?_, hcard⟩
    simp only [delVertex, Finset.mem_filter]
    refine ⟨hmem, ?_⟩
    intro hvσ
    have hbdry_cone : bdry b_cone σ = bdry b_lk (σ.erase v) := by
      simp only [bdry, b_cone]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hwv : w = v
      · subst hwv
        have hblks : b_lk σ = 0 := by
          by_contra hne
          have hm := (hb_lk σ hne).1
          simp only [linkVertexOfMem, Finset.mem_filter] at hm
          exact hm.2.1 hvσ
        simp [hvσ, Finset.insert_erase hvσ, hblks]
      · by_cases hwσ : w ∈ σ
        · simp [hwσ, hwv]
        · have herase : (insert w σ).erase v = insert w (σ.erase v) := by
            ext x
            simp only [Finset.mem_erase, Finset.mem_insert]
            constructor
            · rintro ⟨hxv, rfl | hxσ⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxv, hxσ⟩
            · rintro (rfl | ⟨hxv, hxσ⟩)
              · exact ⟨hwv, Or.inl rfl⟩
              · exact ⟨hxv, Or.inr hxσ⟩
          simp [hwσ, hwv, hvσ, herase]
    have hz'σ : z' σ = 0 := by
      simp only [z', Pi.add_apply, hbdry_cone, hbdry_lk, z_lk, Finset.mem_erase,
        ne_eq, not_true_eq_false, false_and, ↓reduceIte, Finset.insert_erase hvσ]
      exact h2 (z σ)
    exact hσ hz'σ
  have hbz' : bdry z' = 0 := by
    simp only [z', bdry_add, hbz, bdry_bdry, add_zero]
  obtain ⟨b_del, hb_del, hbdry_del⟩ := hdel z' hz' hbz'
  have hb_del_K : IsChain K (m + 2) b_del := by
    intro σ hσ
    obtain ⟨hmem, hcard⟩ := hb_del σ hσ
    exact ⟨(Finset.mem_filter.mp hmem).1, hcard⟩
  refine ⟨b_cone + b_del, isChain_add hb_cone hb_del_K, ?_⟩
  ext σ
  simp only [bdry_add, hbdry_del, z', Pi.add_apply]
  rw [add_left_comm, h2, add_zero]

/-- The induced subcomplex on vertices colored by `J`. -/
def inducedSubcomplex [DecidableEq I] (K : FinSimplicialComplex W) (c : W → I)
    (J : Finset I) : FinSimplicialComplex W where
  faces := K.faces.filter (fun σ => ∀ w ∈ σ, c w ∈ J)
  empty_mem := by simp [K.empty_mem]
  down_closed := by
    intro σ τ hσ hτσ
    simp only [Finset.mem_filter] at hσ ⊢
    exact ⟨K.down_closed hσ.1 hτσ, fun w hw => hσ.2 w (hτσ hw)⟩

/-- A simplex `σ` is rainbow for color set `J` if `|σ| = |J|` and `c(σ) = J`. -/
def IsRainbowSimplex [DecidableEq I] (c : W → I) (J : Finset I) (σ : Finset W) : Prop :=
  σ.card = J.card ∧ σ.image c = J

instance instDecidablePredIsRainbowSimplex [DecidableEq I] (c : W → I) (J : Finset I) :
    DecidablePred (IsRainbowSimplex c J) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Parity lemma for rainbow faces in the boundary of a simplex `σ` of cardinality `|J|`
with colors in `J`. -/
lemma rainbow_boundary_parity [DecidableEq I] (c : W → I) (J : Finset I) (i₀ : I)
    (hi₀ : i₀ ∈ J) (σ : Finset W) (hcard : σ.card = J.card) (himg : σ.image c ⊆ J) :
    (∑ w ∈ σ, if IsRainbowSimplex c (J.erase i₀) (σ.erase w) then (1 : ZMod 2) else 0) =
      if IsRainbowSimplex c J σ then 1 else 0 := by
  have hcard_erase : ∀ w ∈ σ, (σ.erase w).card = (J.erase i₀).card := by
    intro w hw
    rw [Finset.card_erase_of_mem hw, Finset.card_erase_of_mem hi₀, hcard]
  by_cases h1 : σ.image c = J
  · have hr : IsRainbowSimplex c J σ := ⟨hcard, h1⟩
    rw [ite_eq_left hr]
    have hinj : Set.InjOn c (σ : Set W) :=
      Finset.injOn_of_card_image_eq (by rw [h1, hcard])
    obtain ⟨w₀, hw₀, hcw₀⟩ := Finset.mem_image.mp (h1.symm ▸ hi₀)
    rw [Finset.sum_eq_single w₀]
    · rw [ite_eq_left]
      refine ⟨hcard_erase w₀ hw₀, ?_⟩
      ext j
      simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨w, ⟨hne, hw⟩, rfl⟩
        exact ⟨fun h => hne (hinj hw hw₀ (h.trans hcw₀.symm)),
          himg (Finset.mem_image_of_mem c hw)⟩
      · rintro ⟨hne, hj⟩
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (h1.symm ▸ hj)
        exact ⟨w, ⟨fun h => hne (h ▸ hcw₀), hw⟩, rfl⟩
    · intro w hw hne
      rw [ite_eq_right]
      rintro ⟨_, himg'⟩
      have hi₀_in : i₀ ∈ (σ.erase w).image c :=
        Finset.mem_image.mpr ⟨w₀, Finset.mem_erase.mpr ⟨hne.symm, hw₀⟩, hcw₀⟩
      rw [himg'] at hi₀_in
      exact Finset.notMem_erase i₀ J hi₀_in
    · intro h
      exact absurd hw₀ h
  · have hnr : ¬ IsRainbowSimplex c J σ := fun h => h1 h.2
    rw [ite_eq_right hnr]
    by_cases h2 : σ.image c = J.erase i₀
    · have hsum_fib : ∑ j ∈ J.erase i₀, (σ.filter (fun u => c u = j)).card = σ.card :=
        (Finset.card_eq_sum_card_fiberwise (f := c) (s := σ) (t := J.erase i₀)
          (fun w hw => h2 ▸ Finset.mem_image_of_mem c hw)).symm
      have hpos : ∀ j ∈ J.erase i₀, 1 ≤ (σ.filter (fun u => c u = j)).card := by
        intro j hj
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (h2.symm ▸ hj)
        exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, rfl⟩⟩
      let f : I → ℕ := fun j => (σ.filter (fun u => c u = j)).card - 1
      have hsum_f : ∑ j ∈ J.erase i₀, f j = 1 := by
        have h1' : ∑ j ∈ J.erase i₀, (f j + 1) =
            ∑ j ∈ J.erase i₀, (σ.filter (fun u => c u = j)).card :=
          Finset.sum_congr rfl fun j hj => Nat.sub_add_cancel (hpos j hj)
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
          hsum_fib, hcard, Finset.card_erase_of_mem hi₀] at h1'
        have hcard_pos : 1 ≤ J.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
        omega
      have hex : ∃ j₀ ∈ J.erase i₀, f j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        have := Finset.sum_eq_zero hall
        omega
      obtain ⟨j₀, hj₀, hfj₀⟩ := hex
      have hsplit := Finset.add_sum_erase (J.erase i₀) f hj₀
      rw [hsum_f] at hsplit
      have hfj₀_eq : f j₀ = 1 := by omega
      have hrest_zero : ∑ j ∈ (J.erase i₀).erase j₀, f j = 0 := by omega
      have hcard_j₀ : (σ.filter (fun u => c u = j₀)).card = 2 := by
        have := hpos j₀ hj₀
        dsimp only [f] at hfj₀_eq
        omega
      have hcard_other : ∀ j ∈ J.erase i₀, j ≠ j₀ → (σ.filter (fun u => c u = j)).card = 1 := by
        intro j hj hne
        have hfj : f j = 0 :=
          (Finset.sum_eq_zero_iff.mp hrest_zero) j (Finset.mem_erase.mpr ⟨hne, hj⟩)
        have := hpos j hj
        dsimp only [f] at hfj
        omega
      have hiff : ∀ w ∈ σ, IsRainbowSimplex c (J.erase i₀) (σ.erase w) ↔ c w = j₀ := by
        intro w hw
        constructor
        · rintro ⟨_, himg'⟩
          by_contra hne
          have hcw_mem : c w ∈ J.erase i₀ := h2 ▸ Finset.mem_image_of_mem c hw
          have hcard1 := hcard_other (c w) hcw_mem hne
          have hmem' : c w ∈ (σ.erase w).image c := himg'.symm ▸ hcw_mem
          obtain ⟨u, hu, hcu⟩ := Finset.mem_image.mp hmem'
          rw [Finset.mem_erase] at hu
          have hsub : ({w, u} : Finset W) ⊆ σ.filter (fun x => c x = c w) := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hw, rfl⟩
            · exact Finset.mem_filter.mpr ⟨hu.2, hcu⟩
          have h2le : 2 ≤ (σ.filter (fun x => c x = c w)).card := by
            calc 2 = ({w, u} : Finset W).card := (Finset.card_pair hu.1.symm).symm
              _ ≤ (σ.filter (fun x => c x = c w)).card := Finset.card_le_card hsub
          omega
        · intro hcw
          refine ⟨hcard_erase w hw, Finset.Subset.antisymm ?_ ?_⟩
          · exact (Finset.image_subset_image (Finset.erase_subset w σ)).trans h2.le
          · intro j hj
            by_cases hjj : j = j₀
            · subst hjj
              have hlt : 1 < (σ.filter (fun u => c u = j)).card := by omega
              obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hlt
              simp only [Finset.mem_filter] at hu hv
              by_cases huw : u = w
              · exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨huw ▸ huv.symm, hv.1⟩, hv.2⟩
              · exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨huw, hu.1⟩, hu.2⟩
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (h2.symm ▸ hj)
              have huw : u ≠ w := fun h => hjj (h ▸ hcw)
              exact Finset.mem_image.mpr ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, rfl⟩
      calc (∑ w ∈ σ, if IsRainbowSimplex c (J.erase i₀) (σ.erase w) then (1 : ZMod 2) else 0)
          = ∑ w ∈ σ, if c w = j₀ then (1 : ZMod 2) else 0 :=
            Finset.sum_congr rfl fun w hw => if_congr (hiff w hw) rfl rfl
        _ = ((σ.filter (fun u => c u = j₀)).card : ZMod 2) := by
            rw [Finset.sum_boole]
        _ = (2 : ZMod 2) := by rw [hcard_j₀]; norm_cast
        _ = 0 := by decide
    · apply Finset.sum_eq_zero
      intro w hw
      rw [ite_eq_right]
      rintro ⟨_, himg'⟩
      have hsub : J.erase i₀ ⊆ σ.image c :=
        himg'.symm.trans_subset (Finset.image_subset_image (Finset.erase_subset w σ))
      by_cases hi₀_mem : i₀ ∈ σ.image c
      · apply h1
        apply Finset.Subset.antisymm himg
        intro j hj
        by_cases hji : j = i₀
        · exact hji ▸ hi₀_mem
        · exact hsub (Finset.mem_erase.mpr ⟨hji, hj⟩)
      · apply h2
        apply Finset.Subset.antisymm _ hsub
        intro j hj
        exact Finset.mem_erase.mpr ⟨fun h => hi₀_mem (h ▸ hj), himg hj⟩

/-- Inductive construction of fundamental chains `ch J` on `inducedSubcomplex K c J`. -/
lemma exists_fundamental_chains [Fintype W] [DecidableEq I]
    (K : FinSimplicialComplex W) (c : W → I)
    (hacyc : ∀ J : Finset I, J.Nonempty →
      IsAcyclicAt (inducedSubcomplex K c J) (J.card - 1)) :
    ∃ ch : Finset I → Finset W → ZMod 2,
      ch ∅ = (fun σ => if σ = ∅ then 1 else 0) ∧
      (∀ J : Finset I, IsChain (inducedSubcomplex K c J) J.card (ch J)) ∧
      (∀ J : Finset I, J.Nonempty → bdry (ch J) = ∑ i ∈ J, ch (J.erase i)) := by
  have htwo : ∀ x : ZMod 2, x + x = 0 := by decide
  have hpair : ∀ (S : Finset I) (g : I → I → ZMod 2),
      (∀ i j, g i j = g j i) → (∑ i ∈ S, ∑ j ∈ S.erase i, g i j) = 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro g _; simp
    | @insert a S ha ih =>
      intro g hg
      rw [Finset.sum_insert ha, Finset.erase_insert ha]
      have hsub : ∑ i ∈ S, ∑ j ∈ (insert a S).erase i, g i j =
          (∑ i ∈ S, g i a) + ∑ i ∈ S, ∑ j ∈ S.erase i, g i j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        rw [Finset.erase_insert_of_ne hia.symm,
          Finset.sum_insert (fun h => ha (Finset.mem_of_mem_erase h))]
      rw [hsub, ih g hg, add_zero]
      have hsym : ∑ i ∈ S, g i a = ∑ j ∈ S, g a j :=
        Finset.sum_congr rfl fun i _ => hg i a
      rw [hsym]
      exact htwo _
  let P : ℕ → (Finset I → Finset W → ZMod 2) → Prop := fun n f =>
    f ∅ = (fun σ => if σ = ∅ then 1 else 0) ∧
    (∀ J : Finset I, J.card ≤ n → IsChain (inducedSubcomplex K c J) J.card (f J)) ∧
    (∀ J : Finset I, J.Nonempty → J.card ≤ n → bdry (f J) = ∑ i ∈ J, f (J.erase i))
  let f₀ : Finset I → Finset W → ZMod 2 :=
    fun J => if J = ∅ then (fun σ => if σ = ∅ then 1 else 0) else 0
  have hf₀ : P 0 f₀ := by
    refine ⟨by simp [f₀], ?_, ?_⟩
    · intro J hJ
      have hJ0 : J = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hJ)
      subst hJ0
      intro σ hσ
      simp only [f₀, ite_true] at hσ
      have hσ0 : σ = ∅ := by
        by_contra hne
        simp [hne] at hσ
      subst hσ0
      exact ⟨(inducedSubcomplex K c ∅).empty_mem, rfl⟩
    · intro J hJne hJ
      exact absurd (Finset.Nonempty.card_pos hJne) (by omega)
  have step : ∀ (n : ℕ) (f : Finset I → Finset W → ZMod 2), P n f →
      { g : Finset I → Finset W → ZMod 2 // P (n + 1) g ∧ ∀ J, J.card ≤ n → g J = f J } := by
    intro n f hf
    have hex : ∀ J : Finset I, J.card = n + 1 →
        ∃ b : Finset W → ZMod 2,
          IsChain (inducedSubcomplex K c J) J.card b ∧
          bdry b = ∑ i ∈ J, f (J.erase i) := by
      intro J hJcard
      have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
      have hz_chain : IsChain (inducedSubcomplex K c J) (J.card - 1) (∑ i ∈ J, f (J.erase i)) := by
        refine isChain_sum J (inducedSubcomplex K c J) (J.card - 1) (fun i => f (J.erase i)) ?_
        intro i hi
        have hcard : (J.erase i).card = J.card - 1 := Finset.card_erase_of_mem hi
        have hch := hf.2.1 (J.erase i) (by omega)
        intro σ hσ
        obtain ⟨hmem, hσcard⟩ := hch σ hσ
        simp only [inducedSubcomplex, Finset.mem_filter] at hmem ⊢
        exact ⟨⟨hmem.1, fun w hw => Finset.erase_subset i J (hmem.2 w hw)⟩, by omega⟩
      have hz_bdry : bdry (∑ i ∈ J, f (J.erase i)) = 0 := by
        rw [bdry_sum]
        by_cases hn : n = 0
        · refine Finset.sum_eq_zero fun i hi => ?_
          have hcard : (J.erase i).card = 0 := by
            rw [Finset.card_erase_of_mem hi]; omega
          have hch := hf.2.1 (J.erase i) (by omega)
          rw [hcard] at hch
          exact bdry_eq_zero_of_isChain_zero (inducedSubcomplex K c (J.erase i)) _ hch
        · ext σ
          simp only [Finset.sum_apply, Pi.zero_apply]
          have hrew : ∑ i ∈ J, bdry (f (J.erase i)) σ =
              ∑ i ∈ J, ∑ j ∈ J.erase i, f ((J.erase i).erase j) σ := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hcard : (J.erase i).card = n := by
              rw [Finset.card_erase_of_mem hi]; omega
            have hne : (J.erase i).Nonempty := Finset.card_pos.mp (by omega)
            rw [hf.2.2 (J.erase i) hne (by omega)]
            simp only [Finset.sum_apply]
          rw [hrew]
          exact hpair J (fun i j => f ((J.erase i).erase j) σ)
            (fun i j => by rw [Finset.erase_right_comm])
      obtain ⟨b, hb_chain, hb_bdry⟩ := hacyc J hJne (∑ i ∈ J, f (J.erase i)) hz_chain hz_bdry
      have hJeq : J.card - 1 + 1 = J.card := by omega
      rw [hJeq] at hb_chain
      exact ⟨b, hb_chain, hb_bdry⟩
    let g : Finset I → Finset W → ZMod 2 :=
      fun J => if h : J.card = n + 1 then Classical.choose (hex J h) else f J
    have hg_le : ∀ J : Finset I, J.card ≤ n → g J = f J := by
      intro J hJ
      simp only [g, show ¬ J.card = n + 1 by omega, ↓reduceDIte]
    refine ⟨g, ⟨?_, ?_, ?_⟩, hg_le⟩
    · rw [hg_le ∅ (by simp), hf.1]
    · intro J hJ
      by_cases hcard : J.card = n + 1
      · have hg_eq : g J = Classical.choose (hex J hcard) := dite_eq_left hcard
        rw [hg_eq]
        exact (Classical.choose_spec (hex J hcard)).1
      · rw [hg_le J (by omega)]
        exact hf.2.1 J (by omega)
    · intro J hJne hJ
      by_cases hcard : J.card = n + 1
      · have hg_eq : g J = Classical.choose (hex J hcard) := dite_eq_left hcard
        rw [hg_eq, (Classical.choose_spec (hex J hcard)).2]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hle : (J.erase i).card ≤ n := by
          rw [Finset.card_erase_of_mem hi]; omega
        exact (hg_le (J.erase i) hle).symm
      · rw [hg_le J (by omega), hf.2.2 J hJne (by omega)]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hle : (J.erase i).card ≤ n := by
          have := Finset.card_le_card (Finset.erase_subset i J); omega
        exact (hg_le (J.erase i) hle).symm
  let F : (n : ℕ) → { f : Finset I → Finset W → ZMod 2 // P n f } :=
    Nat.rec ⟨f₀, hf₀⟩ (fun n prev => ⟨(step n prev.1 prev.2).1, (step n prev.1 prev.2).2.1⟩)
  have hF_step : ∀ n J, J.card ≤ n → (F (n + 1)).1 J = (F n).1 J :=
    fun n J hJ => (step n (F n).1 (F n).2).2.2 J hJ
  have hF_eq : ∀ n m J, J.card ≤ n → n ≤ m → (F m).1 J = (F n).1 J := by
    intro n m J hJn hnm
    induction m with
    | zero =>
      have hn : n = 0 := by omega
      subst hn; rfl
    | succ m ih =>
      rcases eq_or_lt_of_le hnm with rfl | hlt
      · rfl
      · rw [hF_step m J (by omega), ih (by omega)]
  refine ⟨fun J => (F J.card).1 J, ?_, ?_, ?_⟩
  · exact (F 0).2.1
  · intro J
    exact (F J.card).2.2.1 J le_rfl
  · intro J hJ
    rw [(F J.card).2.2.2 J hJ le_rfl]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact hF_eq (J.erase i).card J.card (J.erase i) le_rfl
      (Finset.card_le_card (Finset.erase_subset i J))

/-- The mod-2 sum of coefficients of rainbow simplices in `ch J` equals `1`. -/
lemma rainbow_sum_eq_one [Fintype W] [DecidableEq I]
    (K : FinSimplicialComplex W) (c : W → I)
    (ch : Finset I → Finset W → ZMod 2)
    (h0 : ch ∅ = (fun σ => if σ = ∅ then 1 else 0))
    (hch : ∀ J : Finset I, IsChain (inducedSubcomplex K c J) J.card (ch J))
    (hbdry : ∀ J : Finset I, J.Nonempty → bdry (ch J) = ∑ i ∈ J, ch (J.erase i))
    (J : Finset I) :
    ∑ σ ∈ (inducedSubcomplex K c J).faces.filter (IsRainbowSimplex c J), ch J σ = 1 := by
  induction J using Finset.induction_on with
  | empty =>
    have hfilt : (inducedSubcomplex K c ∅).faces.filter (IsRainbowSimplex c ∅) = {∅} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_singleton, inducedSubcomplex, IsRainbowSimplex,
        Finset.card_empty, Finset.card_eq_zero]
      constructor
      · rintro ⟨_, hcard, _⟩
        exact hcard
      · rintro rfl
        exact ⟨⟨K.empty_mem, by simp⟩, rfl, by simp⟩
    rw [hfilt, Finset.sum_singleton, h0]
    simp
  | insert a s ha ih =>
    set J := insert a s
    have haJ : a ∈ J := Finset.mem_insert_self a s
    have hJne : J.Nonempty := ⟨a, haJ⟩
    have hJerase : J.erase a = s := Finset.erase_insert ha
    have hstep1 :
        ∑ τ ∈ (inducedSubcomplex K c s).faces.filter (IsRainbowSimplex c s), ch s τ =
        ∑ τ ∈ (inducedSubcomplex K c s).faces.filter (IsRainbowSimplex c s), bdry (ch J) τ := by
      refine Finset.sum_congr rfl fun τ hτ => ?_
      rw [hbdry J hJne, Finset.sum_apply]
      symm
      rw [Finset.sum_eq_single a]
      · rw [hJerase]
      · intro i hi hia
        by_contra hne
        have hmem := (hch (J.erase i) τ hne).1
        simp only [inducedSubcomplex, Finset.mem_filter] at hmem
        simp only [Finset.mem_filter, IsRainbowSimplex] at hτ
        have hi_in_s : i ∈ s := by
          rw [← hJerase]
          exact Finset.mem_erase.mpr ⟨hia, hi⟩
        rw [← hτ.2.2, Finset.mem_image] at hi_in_s
        obtain ⟨w, hw, hcw⟩ := hi_in_s
        have := hmem.2 w hw
        rw [hcw] at this
        exact (Finset.mem_erase.mp this).1 rfl
      · intro h
        exact absurd haJ h
    have hstep2 :
        ∑ τ ∈ (inducedSubcomplex K c s).faces.filter (IsRainbowSimplex c s), bdry (ch J) τ =
        ∑ τ : Finset W, if IsRainbowSimplex c s τ then bdry (ch J) τ else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_subset (fun τ hτ => ?_) (fun τ hτ hnot => ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        exact hτ.2
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        simp only [Finset.mem_filter, not_and] at hnot
        have hnot_face : τ ∉ (inducedSubcomplex K c s).faces := fun h => hnot h hτ
        simp only [bdry]
        refine Finset.sum_eq_zero fun w _ => ?_
        split_ifs with hw
        · rfl
        · by_contra hne
          have hmem := (hch J (insert w τ) hne).1
          simp only [inducedSubcomplex, Finset.mem_filter] at hmem
          apply hnot_face
          simp only [inducedSubcomplex, Finset.mem_filter]
          refine ⟨K.down_closed hmem.1 (Finset.subset_insert w τ), fun u hu => ?_⟩
          rw [← hτ.2]
          exact Finset.mem_image_of_mem c hu
    have hstep3 :
        ∑ τ : Finset W, (if IsRainbowSimplex c s τ then bdry (ch J) τ else 0) =
        ∑ σ : Finset W, ch J σ *
          (∑ w ∈ σ, if IsRainbowSimplex c s (σ.erase w) then (1 : ZMod 2) else 0) := by
      have h1 :
          ∑ τ : Finset W, (if IsRainbowSimplex c s τ then bdry (ch J) τ else 0) =
          ∑ w : W, ∑ τ : Finset W,
            if w ∈ τ then 0 else if IsRainbowSimplex c s τ then ch J (insert w τ) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => ?_
        by_cases hτ : IsRainbowSimplex c s τ <;> simp [bdry, hτ]
      rw [h1]
      have h2 : ∀ w : W,
          (∑ τ : Finset W,
            if w ∈ τ then 0 else if IsRainbowSimplex c s τ then ch J (insert w τ) else 0) =
          (∑ σ : Finset W,
            if w ∈ σ then if IsRainbowSimplex c s (σ.erase w) then ch J σ else 0 else 0) := by
        intro w
        have hL :
            (∑ τ : Finset W,
              if w ∈ τ then 0 else if IsRainbowSimplex c s τ then ch J (insert w τ) else 0) =
            ∑ τ ∈ Finset.univ.filter (fun τ : Finset W => w ∉ τ),
              if IsRainbowSimplex c s τ then ch J (insert w τ) else 0 := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun τ _ => ?_
          split_ifs <;> simp_all
        have hR :
            (∑ σ : Finset W,
              if w ∈ σ then if IsRainbowSimplex c s (σ.erase w) then ch J σ else 0 else 0) =
            ∑ σ ∈ Finset.univ.filter (fun σ : Finset W => w ∈ σ),
              if IsRainbowSimplex c s (σ.erase w) then ch J σ else 0 := by
          rw [Finset.sum_filter]
        rw [hL, hR]
        refine Finset.sum_nbij (fun τ => insert w τ) ?_ ?_ ?_ ?_
        · intro τ hτ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
          exact Finset.mem_insert_self w τ
        · intro τ₁ hτ₁ τ₂ hτ₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hτ₁ hτ₂
          have := congrArg (fun x => x.erase w) heq
          simpa [Finset.erase_insert hτ₁, Finset.erase_insert hτ₂] using this
        · intro σ hσ
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
          exact ⟨σ.erase w, by simp, Finset.insert_erase hσ⟩
        · intro τ hτ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
          rw [Finset.erase_insert hτ]
      simp_rw [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hfilt_w : Finset.univ.filter (fun w : W => w ∈ σ) = σ := by
        ext w; simp
      rw [hfilt_w]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs <;> simp
    have hstep4 :
        (∑ σ : Finset W, ch J σ *
          (∑ w ∈ σ, if IsRainbowSimplex c s (σ.erase w) then (1 : ZMod 2) else 0)) =
        ∑ σ ∈ (inducedSubcomplex K c J).faces.filter (IsRainbowSimplex c J), ch J σ := by
      rw [Finset.sum_filter]
      have hsub :
          (∑ σ ∈ (inducedSubcomplex K c J).faces, if IsRainbowSimplex c J σ then ch J σ else 0) =
          ∑ σ : Finset W, if IsRainbowSimplex c J σ then ch J σ else 0 := by
        refine Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot => ?_
        split_ifs with hσ
        · by_contra hne
          exact hnot (hch J σ hne).1
        · rfl
      rw [hsub]
      refine Finset.sum_congr rfl fun σ _ => ?_
      by_cases hne : ch J σ = 0
      · simp [hne]
      · obtain ⟨hface, hcard⟩ := hch J σ hne
        simp only [inducedSubcomplex, Finset.mem_filter] at hface
        have himg : σ.image c ⊆ J := by
          intro i hi
          rw [Finset.mem_image] at hi
          obtain ⟨w, hw, rfl⟩ := hi
          exact hface.2 w hw
        have hpar := rainbow_boundary_parity c J a haJ σ hcard himg
        rw [hJerase] at hpar
        rw [hpar]
        split_ifs <;> simp
    rw [← hstep4, ← hstep3, ← hstep2, ← hstep1, ih]

/-- Homological rainbow simplex theorem: if every nonempty induced subcomplex `K_J`
is mod-2 acyclic at cardinality `|J| - 1`, then `K` contains a rainbow simplex. -/
theorem meshulam_rainbow_simplex [Fintype W] [Fintype I] [DecidableEq I]
    (K : FinSimplicialComplex W) (c : W → I)
    (hacyc : ∀ J : Finset I, J.Nonempty →
      IsAcyclicAt (inducedSubcomplex K c J) (J.card - 1)) :
    ∃ σ ∈ K.faces, IsRainbowSimplex c Finset.univ σ := by
  obtain ⟨ch, h0, hch, hbdry⟩ := exists_fundamental_chains K c hacyc
  have hsum := rainbow_sum_eq_one K c ch h0 hch hbdry Finset.univ
  have hne : ∑ σ ∈ (inducedSubcomplex K c Finset.univ).faces.filter
      (IsRainbowSimplex c Finset.univ), ch Finset.univ σ ≠ 0 := by
    rw [hsum]
    decide
  obtain ⟨σ, hσ, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  simp only [inducedSubcomplex, Finset.mem_filter] at hσ
  exact ⟨σ, hσ.1.1, hσ.2⟩

end ModTwoSimplicialHomology

/-!
## Part 3: Matching-Complex Acyclicity and Matching-Number Criterion
-/

section AharoniHaxell

variable {V I W : Type*} [DecidableEq V] [DecidableEq W]

/-- The disjointness complex on a finite vertex set `U ⊆ W` with hyperedge map `edge`. -/
def disjointComplex (U : Finset W) (edge : W → Finset V) : FinSimplicialComplex W where
  faces := U.powerset.filter (fun σ => ∀ x ∈ σ, ∀ y ∈ σ, x ≠ y → Disjoint (edge x) (edge y))
  empty_mem := by simp
  down_closed := by
    intro σ τ hσ hτσ
    simp only [Finset.mem_filter, Finset.mem_powerset] at hσ ⊢
    exact ⟨hτσ.trans hσ.1, fun x hx y hy hxy => hσ.2 x (hτσ hx) y (hτσ hy) hxy⟩

lemma delVertex_disjointComplex (U : Finset W) (edge : W → Finset V) (v : W) :
    delVertex (disjointComplex U edge) v = disjointComplex (U.erase v) edge := by
  simp only [delVertex, disjointComplex, FinSimplicialComplex.mk.injEq]
  ext σ
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
  tauto

lemma linkVertexOfMem_disjointComplex (U : Finset W) (edge : W → Finset V) (v : W)
    (hv : {v} ∈ (disjointComplex U edge).faces) :
    linkVertexOfMem (disjointComplex U edge) v hv =
      disjointComplex (U.filter (fun w => w ≠ v ∧ Disjoint (edge w) (edge v))) edge := by
  have hvU : v ∈ U := by simpa [disjointComplex] using hv
  simp only [linkVertexOfMem, disjointComplex, FinSimplicialComplex.mk.injEq]
  ext σ
  simp only [Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨⟨hσU, hσd⟩, hvσ, _, hinsertd⟩
    refine ⟨?_, hσd⟩
    intro w hw
    simp only [Finset.mem_filter]
    refine ⟨hσU hw, fun h => hvσ (h ▸ hw), ?_⟩
    exact hinsertd w (Finset.mem_insert_of_mem hw) v (Finset.mem_insert_self v σ)
      (fun h => hvσ (h ▸ hw))
  · rintro ⟨hσU, hσd⟩
    have hvσ : v ∉ σ := fun hv' => (Finset.mem_filter.mp (hσU hv')).2.1 rfl
    refine ⟨⟨fun w hw => (Finset.mem_filter.mp (hσU hw)).1, hσd⟩, hvσ, ?_, ?_⟩
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact hvU
      · exact (Finset.mem_filter.mp (hσU hw')).1
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
        rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact (hxy rfl).elim
      · exact (Finset.mem_filter.mp (hσU hy')).2.2.symm
      · exact (Finset.mem_filter.mp (hσU hx')).2.2
      · exact hσd x hx' y hy' hxy

omit [DecidableEq W] in
/-- An `r`-bounded edge hits at most `r` elements of a pairwise disjoint simplex `M`. -/
lemma card_filter_not_disjoint_le (r : ℕ) (edge : W → Finset V)
    (M : Finset W) (hM : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → Disjoint (edge x) (edge y))
    (v : W) (hv : (edge v).card ≤ r) :
    (M.filter (fun w => ¬ Disjoint (edge w) (edge v))).card ≤ r := by
  classical
  rcases (edge v).eq_empty_or_nonempty with hempty | ⟨x₀, _⟩
  · simp [hempty]
  · let f : W → V := fun w =>
      if h : (edge w ∩ edge v).Nonempty then h.choose else x₀
    have hf_mem : ∀ w, ¬ Disjoint (edge w) (edge v) → f w ∈ edge w ∧ f w ∈ edge v := by
      intro w hw
      have hne : (edge w ∩ edge v).Nonempty := by
        rw [Finset.not_disjoint_iff] at hw
        obtain ⟨a, ha₁, ha₂⟩ := hw
        exact ⟨a, Finset.mem_inter.mpr ⟨ha₁, ha₂⟩⟩
      simpa [f, hne] using Finset.mem_inter.mp hne.choose_spec
    refine le_trans (Finset.card_le_card_of_injOn f ?_ ?_) hv
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter] at hw ⊢
      exact (hf_mem w hw.2).2
    · intro w₁ hw₁ w₂ hw₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hw₁ hw₂
      by_contra hne
      have hdisj := hM w₁ hw₁.1 w₂ hw₂.1 hne
      have h1 := (hf_mem w₁ hw₁.2).1
      have h2 := (hf_mem w₂ hw₂.2).1
      rw [← heq] at h2
      exact Finset.disjoint_left.mp hdisj h1 h2

/-- Acyclicity of the disjointness complex: if every edge in `U` has size at most `r`
and `U` contains a pairwise disjoint simplex `M` of size `> r * n`, then
`disjointComplex U edge` is mod-2 acyclic at cardinality `n`. -/
lemma isAcyclicAt_disjointComplex [Fintype W] (r : ℕ) (edge : W → Finset V) :
    ∀ (n : ℕ) (U : Finset W),
      (∀ w ∈ U, (edge w).card ≤ r) →
      (∃ M ∈ (disjointComplex U edge).faces, r * n < M.card) →
      IsAcyclicAt (disjointComplex U edge) n := by
  intro n
  induction n with
  | zero =>
    intro U _ ⟨M, hM, hcard⟩
    rw [isAcyclicAt_zero_iff]
    have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨v, hv⟩ := hMne
    exact ⟨v, (disjointComplex U edge).down_closed hM (Finset.singleton_subset_iff.mpr hv)⟩
  | succ m ihm =>
    intro U
    induction hUcard : U.card using Nat.strong_induction_on generalizing U with
    | _ k ihk =>
      intro hU ⟨M, hM, hcard⟩
      have hM' := hM
      simp only [disjointComplex, Finset.mem_filter, Finset.mem_powerset] at hM'
      obtain ⟨hMU, hMdisj⟩ := hM'
      by_cases hUM : U ⊆ M
      · have hMne : M.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨v, hvM⟩ := hMne
        refine isAcyclicAt_cone (disjointComplex U edge) v ?_ (m + 1)
        intro σ hσ
        simp only [disjointComplex, Finset.mem_filter, Finset.mem_powerset] at hσ ⊢
        have hsub : insert v σ ⊆ U := Finset.insert_subset (hMU hvM) hσ.1
        exact ⟨hsub, fun x hx y hy hxy => hMdisj x (hUM (hsub hx)) y (hUM (hsub hy)) hxy⟩
      · rw [Finset.not_subset] at hUM
        obtain ⟨v, hvU, hvM⟩ := hUM
        have hv_mem : {v} ∈ (disjointComplex U edge).faces := by
          simp only [disjointComplex, Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.singleton_subset_iff.mpr hvU, by simp⟩
        refine meshulam_homological_step (disjointComplex U edge) v hv_mem m ?_ ?_
        · rw [delVertex_disjointComplex]
          refine ihk (U.erase v).card (by rw [← hUcard]; exact Finset.card_erase_lt_of_mem hvU)
            (U.erase v) rfl (fun w hw => hU w (Finset.mem_of_mem_erase hw)) ?_
          refine ⟨M, ?_, hcard⟩
          simp only [disjointComplex, Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.subset_erase.mpr ⟨hMU, hvM⟩, hMdisj⟩
        · rw [linkVertexOfMem_disjointComplex]
          set U' := U.filter (fun w => w ≠ v ∧ Disjoint (edge w) (edge v))
          refine ihm U' (fun w hw => hU w (Finset.mem_of_mem_filter w hw)) ?_
          set M' := M.filter (fun w => Disjoint (edge w) (edge v))
          refine ⟨M', ?_, ?_⟩
          · simp only [disjointComplex, Finset.mem_filter, Finset.mem_powerset]
            refine ⟨?_, fun x hx y hy hxy =>
              hMdisj x (Finset.mem_of_mem_filter x hx) y (Finset.mem_of_mem_filter y hy) hxy⟩
            intro w hw
            simp only [M', U', Finset.mem_filter] at hw ⊢
            exact ⟨hMU hw.1, fun h => hvM (h ▸ hw.1), hw.2⟩
          · have hsplit :
                M'.card + (M.filter (fun w => ¬ Disjoint (edge w) (edge v))).card = M.card := by
              rw [← Finset.card_union_of_disjoint]
              · congr 1
                ext w
                simp only [M', Finset.mem_union, Finset.mem_filter]
                tauto
              · rw [Finset.disjoint_left]
                intro w hw1 hw2
                simp only [M', Finset.mem_filter] at hw1 hw2
                exact hw2.2 hw1.2
            have hhit : (M.filter (fun w => ¬ Disjoint (edge w) (edge v))).card ≤ r :=
              card_filter_not_disjoint_le r edge M hMdisj v (hU v hvU)
            have hmul : r * (m + 1) = r * m + r := Nat.mul_succ r m
            omega

/-- Tagged edges `Σ i : I, {e : Finset V // e ∈ H i}` for a family of hypergraphs `H`. -/
abbrev TaggedEdge (H : I → Finset (Finset V)) :=
  Σ i : I, { e : Finset V // e ∈ H i }

/-- The tagged matching complex of a finite family of hypergraphs. -/
def matchingComplex [Fintype I] [DecidableEq I] (H : I → Finset (Finset V)) :
    FinSimplicialComplex (TaggedEdge H) :=
  disjointComplex Finset.univ (fun w => w.2.1)

lemma inducedSubcomplex_matchingComplex [Fintype I] [DecidableEq I]
    (H : I → Finset (Finset V)) (J : Finset I) :
    inducedSubcomplex (matchingComplex H) Sigma.fst J =
      disjointComplex (Finset.univ.filter (fun w : TaggedEdge H => w.1 ∈ J))
        (fun w => w.2.1) := by
  simp only [inducedSubcomplex, matchingComplex, disjointComplex]
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff, Finset.mem_univ,
    true_and]
  tauto

/-- Lifting a matching `M₀ ⊆ J.biUnion H` to a simplex of the same cardinality
in the tagged matching complex restricted to `J`. -/
lemma exists_lifted_matching [Fintype I] [DecidableEq I]
    (H : I → Finset (Finset V)) (J : Finset I)
    (M₀ : Finset (Finset V)) (hsub : M₀ ⊆ J.biUnion H) (hM₀ : IsMatching M₀) :
    ∃ M ∈ (inducedSubcomplex (matchingComplex H) Sigma.fst J).faces,
      M.card = M₀.card := by
  have hex : ∀ e ∈ M₀, ∃ i ∈ J, e ∈ H i := fun e he => by
    simpa only [Finset.mem_biUnion] using hsub he
  let f : { e : Finset V // e ∈ M₀ } → TaggedEdge H := fun e =>
    ⟨(hex e.1 e.2).choose, ⟨e.1, (hex e.1 e.2).choose_spec.2⟩⟩
  have hf_inj : Function.Injective f := fun a b hab =>
    Subtype.ext (congrArg (fun w : TaggedEdge H => w.2.1) hab)
  refine ⟨M₀.attach.image f, ?_, ?_⟩
  · simp only [inducedSubcomplex, matchingComplex, disjointComplex, Finset.mem_filter,
      Finset.mem_powerset, Finset.subset_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
      have hab : a.1 ≠ b.1 := fun h => hxy (congrArg f (Subtype.ext h))
      exact hM₀ a.1 a.2 b.1 b.2 hab
    · intro w hw
      rcases Finset.mem_image.mp hw with ⟨a, _, rfl⟩
      exact (hex a.1 a.2).choose_spec.1
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach]

/-- Matching-number criterion for rainbow matchings in `r`-bounded hypergraphs:
if every nonempty subfamily `J ⊆ I` satisfies `ν(⋃_{i ∈ J} H_i) > r(|J| - 1)`,
then `H` admits a rainbow matching. -/
theorem aharoni_haxell_matching_criterion [Finite I]
    (r : ℕ) (H : I → Finset (Finset V))
    (hr : ∀ i, IsBounded r (H i))
    (hmatch : ∀ J : Finset I, J.Nonempty → r * (J.card - 1) < matchingNum (J.biUnion H)) :
    ∃ e : I → Finset V, IsRainbowMatching H e := by
  let := Classical.decEq I
  have : Fintype I := Fintype.ofFinite I
  have hacyc : ∀ J : Finset I, J.Nonempty →
      IsAcyclicAt (inducedSubcomplex (matchingComplex H) Sigma.fst J) (J.card - 1) := by
    intro J hJ
    obtain ⟨M₀, hsub, hM₀, hcard⟩ := exists_max_matching (J.biUnion H)
    obtain ⟨M, hM, hMcard⟩ := exists_lifted_matching H J M₀ hsub hM₀
    rw [inducedSubcomplex_matchingComplex] at hM ⊢
    apply isAcyclicAt_disjointComplex r (fun w : TaggedEdge H => w.2.1) (J.card - 1)
    · intro w _
      exact hr w.1 w.2.1 w.2.2
    · refine ⟨M, hM, ?_⟩
      rw [hMcard, hcard]
      exact hmatch J hJ
  obtain ⟨σ, hσ, hrain⟩ := meshulam_rainbow_simplex (matchingComplex H) Sigma.fst hacyc
  simp only [matchingComplex, disjointComplex, Finset.mem_filter, Finset.mem_powerset] at hσ
  have hex : ∀ i : I, ∃ w ∈ σ, w.1 = i := by
    intro i
    have hi : i ∈ σ.image Sigma.fst := by
      rw [hrain.2]
      exact Finset.mem_univ i
    simpa using hi
  let f : I → TaggedEdge H := fun i => (hex i).choose
  have hf_mem : ∀ i, f i ∈ σ := fun i => (hex i).choose_spec.1
  have hf_fst : ∀ i, (f i).1 = i := fun i => (hex i).choose_spec.2
  refine ⟨fun i => (f i).2.1, ?_, ?_⟩
  · intro i
    exact Eq.mp (congrArg (fun j => (f i).2.1 ∈ H j) (hf_fst i)) (f i).2.2
  · intro i j hij
    have hne : f i ≠ f j := by
      intro h
      exact hij (by rw [← hf_fst i, ← hf_fst j, h])
    exact hσ.2 (f i) (hf_mem i) (f j) (hf_mem j) hne

end AharoniHaxell

/-!
## Part 4: Recovery of Classical Hall's Marriage Theorem at `r = 1`
-/

section HallRecovery

variable {V I : Type*} [DecidableEq V] [DecidableEq I] [Fintype I]

/-- The matching number of a 1-uniform hypergraph of singletons equals its cardinality. -/
lemma matchingNum_image_singleton (s : Finset V) :
    matchingNum (s.image (fun v => ({v} : Finset V))) = s.card := by
  have hcard_img : (s.image (fun v => ({v} : Finset V))).card = s.card :=
    Finset.card_image_of_injective s Finset.singleton_injective
  apply le_antisymm
  · obtain ⟨M, hMH, _, hMcard⟩ := exists_max_matching (s.image (fun v => ({v} : Finset V)))
    rw [← hMcard, ← hcard_img]
    exact Finset.card_le_card hMH
  · rw [← hcard_img]
    apply card_le_matchingNum Finset.Subset.rfl
    intro e₁ he₁ e₂ he₂ hne
    simp only [Finset.mem_image] at he₁ he₂
    obtain ⟨v₁, _, rfl⟩ := he₁
    obtain ⟨v₂, _, rfl⟩ := he₂
    simp only [Finset.disjoint_singleton]
    intro h
    exact hne (by rw [h])

omit [DecidableEq I] [Fintype I] in
/-- Classical Hall's marriage theorem recovered from the matching-number criterion at `r = 1`. -/
theorem hall_marriage_of_aharoni_haxell [Finite I] (t : I → Finset V)
    (hhall : ∀ J : Finset I, J.card ≤ (J.biUnion t).card) :
    ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ t i := by
  let H : I → Finset (Finset V) := fun i => (t i).image (fun v => ({v} : Finset V))
  have hr : ∀ i, IsBounded 1 (H i) := by
    intro i e he
    simp only [H, Finset.mem_image] at he
    obtain ⟨v, _, rfl⟩ := he
    simp
  have hmatch : ∀ J : Finset I, J.Nonempty → 1 * (J.card - 1) < matchingNum (J.biUnion H) := by
    intro J hJ
    have hbiUnion : J.biUnion H = (J.biUnion t).image (fun v => ({v} : Finset V)) := by
      ext e
      simp only [H, Finset.mem_biUnion, Finset.mem_image]
      aesop
    rw [hbiUnion, matchingNum_image_singleton]
    have hpos : 0 < J.card := Finset.Nonempty.card_pos hJ
    have hle : J.card ≤ (J.biUnion t).card := hhall J
    omega
  obtain ⟨e, he_mem, he_disj⟩ := aharoni_haxell_matching_criterion 1 H hr hmatch
  have hex : ∀ i, ∃ v ∈ t i, ({v} : Finset V) = e i := by
    intro i
    simpa [H] using he_mem i
  choose f hf_mem hf_eq using hex
  refine ⟨f, ?_, hf_mem⟩
  intro i j hfij
  by_contra hij
  have hdisj : Disjoint (e i) (e j) := he_disj hij
  rw [← hf_eq i, ← hf_eq j, hfij] at hdisj
  simp at hdisj

omit [DecidableEq I] [Fintype I] in
/-- Classical Hall's marriage theorem recovered from the alternating-tree vertex-cover
criterion at `r = 1`. -/
theorem hall_marriage_of_haxell [Finite I] (t : I → Finset V)
    (hhall : ∀ J : Finset I, J.card ≤ (J.biUnion t).card) :
    ∃ f : I → V, Function.Injective f ∧ ∀ i, f i ∈ t i := by
  exact hall_marriage_of_aharoni_haxell t hhall

end HallRecovery

end PaperLib.Combinatorics.Hypergraph.AharoniHaxellMatching

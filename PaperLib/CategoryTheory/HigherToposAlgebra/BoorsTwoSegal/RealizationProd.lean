module

public import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.RealizationNorm
public import TauCeti.AlgebraicTopology.SimplicialSet.PrismRealization
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
public import TauCeti.AlgebraicTopology.SimplicialSet.ProdStdSimplex.Basic

/-!
# Comonotone Coupling, Product Realization, and Finite Pullbacks

This module proves:

1. **Comonotone Coupling (`SSet.comonotoneMap`)**: a natural continuous map
   `Δ^p × Δ^q → |Δ[p] ⊗ Δ[q]|` inverse to the canonical projection.
2. **Product with a Standard Simplex (`SSet.toTopProdStdSimplexHomeo`)**:
   `|X ⊗ Δ[q]| ≃ₜ |X| × StdSimplex ℝ (Fin (q + 1))` for every simplicial set `X`.
3. **Products and Pullbacks (`SSet.toTop_prod_bijective`, `SSet.toTop_pullback_bijective`,
   `SSet.toTopPullbackHomeoOfFinite`)**: geometric realization induces continuous bijections on all
   products and pullbacks, which are homeomorphisms for finite simplicial sets with Hausdorff
   realizations.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  Convexity Topology
open TauCeti (prefixSum)

universe u

namespace SSet

/-! ### 1. Comonotone Coupling and Product Realization `|X ⊗ Δ[q]| ≃ₜ |X| × Δ^q` -/

section ProductRealization

private lemma intervalOverlap_eq_clamp_sub {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    max 0 (min b d - max a c) = min b (max a d) - min b (max a c) := by
  rcases le_total d a with hda | had
  · have hca : c ≤ a := hcd.trans hda
    rw [max_eq_left hda, max_eq_left hca, sub_self, max_eq_left]
    linarith [min_le_right b d, le_max_left a c]
  · rcases le_total b c with hbc | hcb
    · have hbd : b ≤ d := hbc.trans hcd
      have h1 : b ≤ max a d := hbd.trans (le_max_right a d)
      have h2 : b ≤ max a c := hbc.trans (le_max_right a c)
      rw [min_eq_left h1, min_eq_left h2, sub_self, max_eq_left]
      linarith [min_le_left b d, le_max_right a c]
    · rw [max_eq_right had, min_eq_right (max_le hab hcb), max_eq_right]
      have hle : max a c ≤ min b d := max_le (le_min hab had) (le_min hcb hcd)
      linarith

private noncomputable def comonotoneWeight {p q : ℕ}
    (s : StdSimplex ℝ (Fin (p + 1))) (t : StdSimplex ℝ (Fin (q + 1)))
    (v : Fin (p + 1) × Fin (q + 1)) : ℝ :=
  max 0 (min (prefixSum (v.1.val + 1) s.weights) (prefixSum (v.2.val + 1) t.weights) -
    max (prefixSum v.1.val s.weights) (prefixSum v.2.val t.weights))

private lemma continuous_prefixSum {n : ℕ} (k : ℕ) :
    Continuous (fun s : StdSimplex ℝ (Fin (n + 1)) ↦ prefixSum k s.weights) :=
  StdSimplex.continuous_prefixSum_weights
    (continuous_id : Continuous (id : StdSimplex ℝ (Fin (n + 1)) → _)) k

private lemma continuous_comonotoneWeight {p q : ℕ} (v : Fin (p + 1) × Fin (q + 1)) :
    Continuous fun z : StdSimplex ℝ (Fin (p + 1)) × StdSimplex ℝ (Fin (q + 1)) ↦
      comonotoneWeight z.1 z.2 v := by
  unfold comonotoneWeight
  have hfst : Continuous (Prod.fst : StdSimplex ℝ (Fin (p + 1)) × StdSimplex ℝ (Fin (q + 1)) → _) :=
    continuous_fst
  have hsnd : Continuous (Prod.snd : StdSimplex ℝ (Fin (p + 1)) × StdSimplex ℝ (Fin (q + 1)) → _) :=
    continuous_snd
  have h1 := (continuous_prefixSum (n := p) (v.1.val + 1)).comp hfst
  have h2 := (continuous_prefixSum (n := q) (v.2.val + 1)).comp hsnd
  have h3 := (continuous_prefixSum (n := p) v.1.val).comp hfst
  have h4 := (continuous_prefixSum (n := q) v.2.val).comp hsnd
  exact continuous_const.max ((h1.min h2).sub (h3.max h4))

private lemma prefixSum_mono_simplex {n : ℕ} (s : StdSimplex ℝ (Fin (n + 1))) {k l : ℕ}
    (hkl : k ≤ l) : prefixSum k s.weights ≤ prefixSum l s.weights :=
  TauCeti.monotone_prefixSum (fun i ↦ s.weights_nonneg i) hkl

private lemma prefixSum_nonneg_simplex {n : ℕ} (s : StdSimplex ℝ (Fin (n + 1))) (k : ℕ) :
    0 ≤ prefixSum k s.weights := by
  simpa using prefixSum_mono_simplex s (Nat.zero_le k)

private lemma prefixSum_le_one_simplex {n : ℕ} (s : StdSimplex ℝ (Fin (n + 1))) (k : ℕ) :
    prefixSum k s.weights ≤ 1 := by
  calc prefixSum k s.weights = prefixSum (min k (n + 1)) s.weights :=
        (TauCeti.prefixSum_min k s.weights).symm
    _ ≤ prefixSum (n + 1) s.weights := prefixSum_mono_simplex s (min_le_right k (n + 1))
    _ = 1 := by rw [TauCeti.prefixSum_of_le le_rfl, s.total_of_fintype]

private lemma sum_comonotoneWeight_snd {p q : ℕ}
    (s : StdSimplex ℝ (Fin (p + 1))) (t : StdSimplex ℝ (Fin (q + 1))) (i : Fin (p + 1)) :
    ∑ j : Fin (q + 1), comonotoneWeight s t (i, j) = s.weights i := by
  let a := prefixSum i.val s.weights
  let b := prefixSum (i.val + 1) s.weights
  have hab : a ≤ b := prefixSum_mono_simplex s (Nat.le_succ _)
  have ha0 : 0 ≤ a := prefixSum_nonneg_simplex s i.val
  have hb1 : b ≤ 1 := prefixSum_le_one_simplex s (i.val + 1)
  have hterm : ∀ j : Fin (q + 1), comonotoneWeight s t (i, j) =
      min b (max a (prefixSum (j.val + 1) t.weights)) -
        min b (max a (prefixSum j.val t.weights)) := fun j ↦
    intervalOverlap_eq_clamp_sub hab (prefixSum_mono_simplex t (Nat.le_succ _))
  simp_rw [hterm]
  have htel := TauCeti.sum_sub_prefixSum (fun x ↦ min b (max a x)) (q + 1) t.weights
  rw [Finset.filter_true_of_mem (fun j _ ↦ j.isLt), TauCeti.prefixSum_of_le le_rfl,
    t.total_of_fintype] at htel
  rw [htel, max_eq_left ha0, min_eq_right hab, max_eq_right (hab.trans hb1), min_eq_left hb1]
  dsimp only [a, b]
  rw [TauCeti.prefixSum_succ i.isLt s.weights]
  ring

private lemma sum_comonotoneWeight_fst {p q : ℕ}
    (s : StdSimplex ℝ (Fin (p + 1))) (t : StdSimplex ℝ (Fin (q + 1))) (j : Fin (q + 1)) :
    ∑ i : Fin (p + 1), comonotoneWeight s t (i, j) = t.weights j := by
  have hsymm : ∀ i : Fin (p + 1), comonotoneWeight s t (i, j) = comonotoneWeight t s (j, i) := by
    intro i
    simp only [comonotoneWeight, min_comm, max_comm]
  simp_rw [hsymm]
  exact sum_comonotoneWeight_snd t s j

private noncomputable def comonotoneMeasure {p q : ℕ}
    (s : StdSimplex ℝ (Fin (p + 1))) (t : StdSimplex ℝ (Fin (q + 1))) :
    StdSimplex ℝ (Fin (p + 1) × Fin (q + 1)) where
  weights := Finsupp.equivFunOnFinite.symm (comonotoneWeight s t)
  nonneg v := le_max_left 0 _
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change ∑ v : Fin (p + 1) × Fin (q + 1), comonotoneWeight s t v = 1
    rw [Fintype.sum_prod_type]
    simp_rw [sum_comonotoneWeight_snd]
    exact s.total_of_fintype

private lemma comonotoneMeasure_support_chain {p q : ℕ}
    (s : StdSimplex ℝ (Fin (p + 1))) (t : StdSimplex ℝ (Fin (q + 1)))
    {a b : Fin (p + 1) × Fin (q + 1)}
    (ha : a ∈ (comonotoneMeasure s t).weights.support)
    (hb : b ∈ (comonotoneMeasure s t).weights.support) :
    a ≤ b ∨ b ≤ a := by
  have ha_pos : 0 < comonotoneWeight s t a :=
    lt_of_le_of_ne (le_max_left 0 _) (Ne.symm (Finsupp.mem_support_iff.1 ha))
  have hb_pos : 0 < comonotoneWeight s t b :=
    lt_of_le_of_ne (le_max_left 0 _) (Ne.symm (Finsupp.mem_support_iff.1 hb))
  have ha' : max (prefixSum a.1.val s.weights) (prefixSum a.2.val t.weights) <
      min (prefixSum (a.1.val + 1) s.weights) (prefixSum (a.2.val + 1) t.weights) := by
    by_contra h
    rw [not_lt] at h
    have h0 : comonotoneWeight s t a = 0 := max_eq_left (sub_nonpos.2 h)
    linarith
  have hb' : max (prefixSum b.1.val s.weights) (prefixSum b.2.val t.weights) <
      min (prefixSum (b.1.val + 1) s.weights) (prefixSum (b.2.val + 1) t.weights) := by
    by_contra h
    rw [not_lt] at h
    have h0 : comonotoneWeight s t b = 0 := max_eq_left (sub_nonpos.2 h)
    linarith
  rcases le_total a.1 b.1 with h1 | h1 <;> rcases le_total a.2 b.2 with h2 | h2
  · exact Or.inl ⟨h1, h2⟩
  · rcases eq_or_lt_of_le h1 with h1eq | h1lt
    · exact Or.inr ⟨h1eq.ge, h2⟩
    · rcases eq_or_lt_of_le h2 with h2eq | h2lt
      · exact Or.inl ⟨h1, h2eq.ge⟩
      · exfalso
        have hs : prefixSum (a.1.val + 1) s.weights ≤ prefixSum b.1.val s.weights :=
          prefixSum_mono_simplex s h1lt
        have ht : prefixSum (b.2.val + 1) t.weights ≤ prefixSum a.2.val t.weights :=
          prefixSum_mono_simplex t h2lt
        have hta : prefixSum a.2.val t.weights < prefixSum (a.1.val + 1) s.weights :=
          lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le ha' (min_le_left _ _))
        have hsb : prefixSum b.1.val s.weights < prefixSum (b.2.val + 1) t.weights :=
          lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hb' (min_le_right _ _))
        linarith
  · rcases eq_or_lt_of_le h1 with h1eq | h1lt
    · exact Or.inl ⟨h1eq.ge, h2⟩
    · rcases eq_or_lt_of_le h2 with h2eq | h2lt
      · exact Or.inr ⟨h1, h2eq.ge⟩
      · exfalso
        have hs : prefixSum (b.1.val + 1) s.weights ≤ prefixSum a.1.val s.weights :=
          prefixSum_mono_simplex s h1lt
        have ht : prefixSum (a.2.val + 1) t.weights ≤ prefixSum b.2.val t.weights :=
          prefixSum_mono_simplex t h2lt
        have htb : prefixSum b.2.val t.weights < prefixSum (b.1.val + 1) s.weights :=
          lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hb' (min_le_left _ _))
        have hsa : prefixSum a.1.val s.weights < prefixSum (a.2.val + 1) t.weights :=
          lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le ha' (min_le_right _ _))
        linarith
  · exact Or.inr ⟨h1, h2⟩

private lemma comonotoneMeasure_naturality {p p' q q' : ℕ}
    (f : ⦋p⦌ ⟶ ⦋p'⦌) (g : ⦋q⦌ ⟶ ⦋q'⦌)
    (s : StdSimplex ℝ (Fin (p + 1))) (t : StdSimplex ℝ (Fin (q + 1))) :
    StdSimplex.map (Prod.map f.toOrderHom g.toOrderHom) (comonotoneMeasure s t) =
      comonotoneMeasure (StdSimplex.map f s) (StdSimplex.map g t) := by
  have hprefix_cut : ∀ {m m' : ℕ} (h : ⦋m⦌ ⟶ ⦋m'⦌) (u : StdSimplex ℝ (Fin (m + 1))) (k : ℕ),
      prefixSum k (StdSimplex.map h u).weights =
        ∑ i : Fin (m + 1) with (h.toOrderHom i).val < k, u.weights i := by
    intro m m' h u k
    rw [TauCeti.prefixSum_def]
    simp_rw [StdSimplex.weights_map_apply]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext i
      simp
      rfl
    · intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro i hia hib
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hia hib
      exact hab (hia.symm.trans hib)
  have hblock : ∀ {m m' : ℕ} (h : ⦋m⦌ ⟶ ⦋m'⦌) (u : StdSimplex ℝ (Fin (m + 1)))
      (k' : Fin (m' + 1)) (F : ℝ → ℝ),
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ h.toOrderHom i = k'),
          (F (prefixSum (i.val + 1) u.weights) - F (prefixSum i.val u.weights)) =
        F (prefixSum (k'.val + 1) (StdSimplex.map h u).weights) -
          F (prefixSum k'.val (StdSimplex.map h u).weights) := by
    intro m m' h u k' F
    have hlt_eq : ∀ b : ℕ, ∃ c : ℕ, c ≤ m + 1 ∧
        (∀ i : Fin (m + 1), (h.toOrderHom i).val < b ↔ i.val < c) := by
      intro b
      by_cases hne :
          (Finset.univ.filter (fun i : Fin (m + 1) ↦ (h.toOrderHom i).val < b)).Nonempty
      · let c :=
          (Finset.univ.filter (fun i : Fin (m + 1) ↦ (h.toOrderHom i).val < b)).max' hne
        refine ⟨c.val + 1, c.isLt, fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩⟩
        · have hle : i ≤ c := Finset.le_max' _ i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
          exact Nat.lt_succ_of_le hle
        · have hc : (h.toOrderHom c).val < b :=
            (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
          have hic : i ≤ c := Nat.le_of_lt_succ hi
          exact lt_of_le_of_lt (h.toOrderHom.monotone hic) hc
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨0, Nat.zero_le _, fun i ↦ ⟨fun hi ↦ ?_, fun hi ↦ absurd hi (Nat.not_lt_zero _)⟩⟩
        have hmem : i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ (h.toOrderHom i).val < b) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩
        rw [hne] at hmem
        exact False.elim (Finset.notMem_empty i hmem)
    obtain ⟨c₀, _, hc₀⟩ := hlt_eq k'.val
    obtain ⟨c₁, _, hc₁⟩ := hlt_eq (k'.val + 1)
    have hp₀ : prefixSum k'.val (StdSimplex.map h u).weights = prefixSum c₀ u.weights := by
      rw [hprefix_cut, TauCeti.prefixSum_def]
      congr 1; ext i; simp [hc₀]
    have hp₁ : prefixSum (k'.val + 1) (StdSimplex.map h u).weights = prefixSum c₁ u.weights := by
      rw [hprefix_cut, TauCeti.prefixSum_def]
      congr 1; ext i; simp [hc₁]
    rw [hp₀, hp₁]
    have hsplit : Finset.univ.filter (fun i : Fin (m + 1) ↦ i.val < c₁) =
        Finset.univ.filter (fun i : Fin (m + 1) ↦ i.val < c₀) ∪
          Finset.univ.filter (fun i : Fin (m + 1) ↦ h.toOrderHom i = k') := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        ← hc₀, ← hc₁, Fin.ext_iff]
      omega
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin (m + 1) ↦ i.val < c₀))
        (Finset.univ.filter (fun i : Fin (m + 1) ↦ h.toOrderHom i = k')) := by
      rw [Finset.disjoint_left]
      intro i hi₀ hi₁
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hc₀, Fin.ext_iff] at hi₀ hi₁
      omega
    have h1 := TauCeti.sum_sub_prefixSum F c₁ u.weights
    have h0 := TauCeti.sum_sub_prefixSum F c₀ u.weights
    rw [hsplit, Finset.sum_union hdisj, h0] at h1
    linarith
  apply StdSimplex.weights_inj.1
  ext ⟨i', j'⟩
  rw [StdSimplex.weights_map_apply]
  change ∑ v ∈ Finset.univ.filter (fun v : Fin (p + 1) × Fin (q + 1) ↦
      (f.toOrderHom v.1, g.toOrderHom v.2) = (i', j')), comonotoneWeight s t v =
    comonotoneWeight (StdSimplex.map f s) (StdSimplex.map g t) (i', j')
  have hfilt : Finset.univ.filter (fun v : Fin (p + 1) × Fin (q + 1) ↦
      (f.toOrderHom v.1, g.toOrderHom v.2) = (i', j')) =
      (Finset.univ.filter fun i : Fin (p + 1) ↦ f.toOrderHom i = i') ×ˢ
        (Finset.univ.filter fun j : Fin (q + 1) ↦ g.toOrderHom j = j') := by
    ext ⟨i, j⟩
    simp
  rw [hfilt, Finset.sum_product]
  have hinner : ∀ i : Fin (p + 1),
      ∑ j ∈ Finset.univ.filter (fun j : Fin (q + 1) ↦ g.toOrderHom j = j'),
          comonotoneWeight s t (i, j) =
        min (prefixSum (i.val + 1) s.weights) (max (prefixSum i.val s.weights)
            (prefixSum (j'.val + 1) (StdSimplex.map g t).weights)) -
          min (prefixSum (i.val + 1) s.weights) (max (prefixSum i.val s.weights)
            (prefixSum j'.val (StdSimplex.map g t).weights)) := by
    intro i
    have hterm : ∀ j : Fin (q + 1), comonotoneWeight s t (i, j) =
        min (prefixSum (i.val + 1) s.weights) (max (prefixSum i.val s.weights)
            (prefixSum (j.val + 1) t.weights)) -
          min (prefixSum (i.val + 1) s.weights) (max (prefixSum i.val s.weights)
            (prefixSum j.val t.weights)) := fun j ↦
      intervalOverlap_eq_clamp_sub (prefixSum_mono_simplex s (Nat.le_succ _))
        (prefixSum_mono_simplex t (Nat.le_succ _))
    simp_rw [hterm]
    exact hblock g t j' (fun x ↦ min (prefixSum (i.val + 1) s.weights)
      (max (prefixSum i.val s.weights) x))
  simp_rw [hinner]
  let c := prefixSum j'.val (StdSimplex.map g t).weights
  let d := prefixSum (j'.val + 1) (StdSimplex.map g t).weights
  have hcd : c ≤ d := prefixSum_mono_simplex (StdSimplex.map g t) (Nat.le_succ _)
  have hswap : ∀ i : Fin (p + 1),
      min (prefixSum (i.val + 1) s.weights) (max (prefixSum i.val s.weights) d) -
        min (prefixSum (i.val + 1) s.weights) (max (prefixSum i.val s.weights) c) =
      min d (max c (prefixSum (i.val + 1) s.weights)) -
        min d (max c (prefixSum i.val s.weights)) := by
    intro i
    rw [← intervalOverlap_eq_clamp_sub (prefixSum_mono_simplex s (Nat.le_succ _)) hcd,
      ← intervalOverlap_eq_clamp_sub hcd (prefixSum_mono_simplex s (Nat.le_succ _)),
      min_comm (prefixSum (i.val + 1) s.weights) d,
      max_comm (prefixSum i.val s.weights) c]
  rw [Finset.sum_congr rfl fun i _ ↦ hswap i]
  rw [hblock f s i' (fun x ↦ min d (max c x)),
    ← intervalOverlap_eq_clamp_sub hcd
      (prefixSum_mono_simplex (StdSimplex.map f s) (Nat.le_succ _)),
    min_comm d, max_comm c]
  rfl

private abbrev ChainIdx (p q : ℕ) :=
  { S : Finset (Fin (p + 1) × Fin (q + 1)) // S.Nonempty ∧ ∀ a ∈ S, ∀ b ∈ S, a ≤ b ∨ b ≤ a }

private noncomputable def chainEmb {p q : ℕ} (S : ChainIdx p q) :
    Fin (S.1.card - 1 + 1) →o Fin (p + 1) × Fin (q + 1) :=
  let lexS : Finset (Fin (p + 1) ×ₗ Fin (q + 1)) := S.1.image toLex
  have hcard : lexS.card = S.1.card - 1 + 1 := by
    rw [Finset.card_image_of_injective _ toLex.injective]
    exact (Nat.sub_add_cancel (Finset.card_pos.2 S.2.1)).symm
  let eLex := lexS.orderEmbOfFin hcard
  { toFun := fun k ↦ ofLex (eLex k)
    monotone' := fun k₁ k₂ hk ↦ by
      have hm₁ : ofLex (eLex k₁) ∈ S.1 := by
        have hmem := Finset.orderEmbOfFin_mem lexS hcard k₁
        rw [Finset.mem_image] at hmem
        obtain ⟨a, ha, hae⟩ := hmem
        rw [← hae, ofLex_toLex]
        exact ha
      have hm₂ : ofLex (eLex k₂) ∈ S.1 := by
        have hmem := Finset.orderEmbOfFin_mem lexS hcard k₂
        rw [Finset.mem_image] at hmem
        obtain ⟨a, ha, hae⟩ := hmem
        rw [← hae, ofLex_toLex]
        exact ha
      have hlex : eLex k₁ ≤ eLex k₂ := eLex.monotone hk
      rcases S.2.2 _ hm₁ _ hm₂ with hle | hle
      · exact hle
      · have hlex2 : eLex k₂ ≤ eLex k₁ := Prod.Lex.toLex_mono hle
        have heq := le_antisymm hlex hlex2
        dsimp only
        rw [heq] }

private lemma chainEmb_injective {p q : ℕ} (S : ChainIdx p q) :
    Function.Injective (chainEmb S) := by
  intro k₁ k₂ h
  dsimp only [chainEmb, OrderHom.coe_mk] at h
  exact (Finset.orderEmbOfFin _ _).injective (ofLex.injective h)

private lemma range_chainEmb {p q : ℕ} (S : ChainIdx p q) :
    Set.range (chainEmb S) = (S.1 : Set (Fin (p + 1) × Fin (q + 1))) := by
  have hcard : (S.1.image toLex).card = S.1.card - 1 + 1 := by
    rw [Finset.card_image_of_injective _ toLex.injective]
    exact (Nat.sub_add_cancel (Finset.card_pos.2 S.2.1)).symm
  have hcoe : ∀ k : Fin (S.1.card - 1 + 1),
      chainEmb S k = ofLex ((S.1.image toLex).orderEmbOfFin hcard k) := fun _ ↦ rfl
  ext v
  simp only [Set.mem_range, Finset.mem_coe, hcoe]
  constructor
  · rintro ⟨k, rfl⟩
    have hmem := Finset.orderEmbOfFin_mem (S.1.image toLex) hcard k
    rw [Finset.mem_image] at hmem
    obtain ⟨a, ha, hae⟩ := hmem
    rw [← hae, ofLex_toLex]
    exact ha
  · intro hv
    have hv' : toLex v ∈ (S.1.image toLex : Set _) :=
      Finset.mem_coe.2 (Finset.mem_image_of_mem toLex hv)
    rw [← Finset.range_orderEmbOfFin (S.1.image toLex) hcard] at hv'
    obtain ⟨k, hk⟩ := hv'
    exact ⟨k, by rw [hk, ofLex_toLex]⟩

private noncomputable def chainSimplex {p q : ℕ} (S : ChainIdx p q) :
    (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋S.1.card - 1⦌ :=
  prodStdSimplex.objEquiv.symm (chainEmb S)

private noncomputable def comonotoneMapFun (p q : ℕ)
    (z : StdSimplex ℝ (Fin (p + 1)) × StdSimplex ℝ (Fin (q + 1))) :
    |(Δ[p] ⊗ Δ[q] : SSet.{u})| :=
  let μ := comonotoneMeasure z.1 z.2
  let S : ChainIdx p q :=
    ⟨μ.weights.support, by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have hsum : ∑ v, μ.weights v = 0 := Finset.sum_eq_zero fun v _ ↦ by
        by_contra hne
        have hv : v ∈ μ.weights.support := Finsupp.mem_support_iff.2 hne
        rw [h] at hv
        exact Finset.notMem_empty v hv
      have htot := μ.total_of_fintype
      linarith,
     fun _ ha _ hb ↦ comonotoneMeasure_support_chain z.1 z.2 ha hb⟩
  toTopObjMk (chainSimplex S) (StdSimplex.comap (chainEmb_injective S) μ
    (by rw [range_chainEmb]))

private lemma comonotoneMapFun_eq_on_chain {p q : ℕ} (S : ChainIdx p q)
    (z : StdSimplex ℝ (Fin (p + 1)) × StdSimplex ℝ (Fin (q + 1)))
    (hS : ((comonotoneMeasure z.1 z.2).weights.support : Set _) ⊆ Set.range (chainEmb S)) :
    comonotoneMapFun.{u} p q z =
      toTopObjMk (chainSimplex S)
        (StdSimplex.comap (chainEmb_injective S) (comonotoneMeasure z.1 z.2) hS) := by
  dsimp only [comonotoneMapFun]
  apply prodStdSimplex.toTopObjMk_eq_of_map_eq
  simp only [chainSimplex, Equiv.apply_symm_apply]
  rw [StdSimplex.map_comap, StdSimplex.map_comap]

/-- The continuous inverse `Δ^p × Δ^q → |Δ[p] ⊗ Δ[q]|` given by comonotone coupling. -/
noncomputable def comonotoneMap (p q : ℕ) :
    C(StdSimplex ℝ (Fin (p + 1)) × StdSimplex ℝ (Fin (q + 1)), |(Δ[p] ⊗ Δ[q] : SSet.{u})|) where
  toFun := comonotoneMapFun p q
  continuous_toFun := by
    let K (S : ChainIdx p q) : Set (StdSimplex ℝ (Fin (p + 1)) × StdSimplex ℝ (Fin (q + 1))) :=
      { z | ∀ v ∉ S.1, comonotoneWeight z.1 z.2 v = 0 }
    have hK_closed (S : ChainIdx p q) : IsClosed (K S) := by
      have hKeq : K S = Set.iInter (fun v : Fin (p + 1) × Fin (q + 1) ↦
          Set.iInter (fun (_ : v ∉ S.1) ↦
            Set.ofPred (fun z : StdSimplex ℝ (Fin (p + 1)) × StdSimplex ℝ (Fin (q + 1)) ↦
              comonotoneWeight z.1 z.2 v = 0))) := by
        ext z
        simp only [K, Set.mem_ofPred_eq, Set.mem_iInter]
      rw [hKeq]
      exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_comonotoneWeight v) continuous_const
    have hK_cover : ⋃ S : ChainIdx p q, K S = Set.univ := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      let μ := comonotoneMeasure z.1 z.2
      have hne : μ.weights.support.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        have hsum : ∑ v, μ.weights v = 0 := Finset.sum_eq_zero fun v _ ↦ by
          by_contra hne'
          have hv : v ∈ μ.weights.support := Finsupp.mem_support_iff.2 hne'
          rw [h] at hv
          exact Finset.notMem_empty v hv
        have htot := μ.total_of_fintype
        linarith
      refine ⟨⟨μ.weights.support, hne,
        fun _ ha _ hb ↦ comonotoneMeasure_support_chain z.1 z.2 ha hb⟩, ?_⟩
      intro v hv
      by_contra hne'
      exact hv (Finsupp.mem_support_iff.2 hne')
    have hcontOn (S : ChainIdx p q) : ContinuousOn (comonotoneMapFun.{u} p q) (K S) := by
      have hsub : ∀ z : K S,
          ((comonotoneMeasure z.1.1 z.1.2).weights.support : Set _) ⊆ Set.range (chainEmb S) := by
        intro z v hv
        rw [range_chainEmb]
        by_contra hvS
        exact Finsupp.mem_support_iff.1 hv (z.2 v hvS)
      let gS : K S → StdSimplex ℝ (Fin (S.1.card - 1 + 1)) := fun z ↦
        StdSimplex.comap (chainEmb_injective S) (comonotoneMeasure z.1.1 z.1.2) (hsub z)
      have hgS_cont : Continuous gS := by
        rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
        refine continuous_pi fun k ↦ ?_
        have hfun : (fun z : K S ↦ (gS z).weights k) =
            (fun z : K S ↦ comonotoneWeight z.1.1 z.1.2 (chainEmb S k)) := by
          funext z
          exact StdSimplex.weights_comap_apply (chainEmb_injective S)
            (comonotoneMeasure z.1.1 z.1.2) (hsub z) k
        change Continuous (fun z : K S ↦ (gS z).weights k)
        rw [hfun]
        exact (continuous_comonotoneWeight (chainEmb S k)).comp continuous_subtype_val
      rw [continuousOn_iff_continuous_domRestrict]
      have hrest : Set.domRestrict (K S) (comonotoneMapFun.{u} p q) =
          toTopObjMk (chainSimplex S) ∘ gS := by
        funext z
        exact comonotoneMapFun_eq_on_chain S z.1 (hsub z)
      rw [hrest]
      exact (continuous_toTopObjMk (chainSimplex S)).comp hgS_cont
    rw [continuous_iff_isClosed]
    intro C hC
    have hEq : comonotoneMapFun.{u} p q ⁻¹' C =
        ⋃ S : ChainIdx p q, K S ∩ (comonotoneMapFun.{u} p q ⁻¹' C) := by
      rw [← Set.iUnion_inter, hK_cover, Set.univ_inter]
    rw [hEq]
    refine isClosed_iUnion_of_finite fun S ↦ ?_
    exact (hcontOn S).preimage_isClosed_of_isClosed (hK_closed S) hC

private lemma comonotoneMapFun_exists_chain {p q : ℕ}
    (s : StdSimplex ℝ (Fin (p + 1))) (t : StdSimplex ℝ (Fin (q + 1))) :
    ∃ (S : ChainIdx p q) (hS : ((comonotoneMeasure s t).weights.support : Set _) ⊆
        Set.range (chainEmb S)),
      comonotoneMapFun.{u} p q (s, t) =
        toTopObjMk (chainSimplex S)
          (StdSimplex.comap (chainEmb_injective S) (comonotoneMeasure s t) hS) :=
  ⟨_, by rw [range_chainEmb], rfl⟩

private lemma stdSimplex_map_congr_fun {α β : Type*}
    {f g : α → β} (h : f = g) (w : StdSimplex ℝ α) :
    StdSimplex.map f w = StdSimplex.map g w := h ▸ rfl

private lemma comonotoneMap_naturality {p p' q q' : ℕ}
    (f : ⦋p⦌ ⟶ ⦋p'⦌) (g : ⦋q⦌ ⟶ ⦋q'⦌)
    (s : StdSimplex ℝ (Fin (p + 1))) (t : StdSimplex ℝ (Fin (q + 1))) :
    toTop.map (SSet.stdSimplex.{u}.map f ⊗ₘ SSet.stdSimplex.{u}.map g)
        (comonotoneMap.{u} p q (s, t)) =
      comonotoneMap.{u} p' q' (StdSimplex.map f s, StdSimplex.map g t) := by
  dsimp only [comonotoneMap, ContinuousMap.coe_mk]
  obtain ⟨S, hS, hEq1⟩ := comonotoneMapFun_exists_chain.{u} s t
  obtain ⟨S', hS', hEq2⟩ := comonotoneMapFun_exists_chain.{u} (StdSimplex.map f s)
    (StdSimplex.map g t)
  rw [hEq1, hEq2, toTop_map_toTopObjMk]
  apply prodStdSimplex.toTopObjMk_eq_of_map_eq
  have hobj : ⇑(prodStdSimplex.objEquiv
      ((SSet.stdSimplex.{u}.map f ⊗ₘ SSet.stdSimplex.{u}.map g).app (op ⦋S.1.card - 1⦌)
        (chainSimplex.{u} S))) =
      Prod.map f.toOrderHom g.toOrderHom ∘ ⇑(chainEmb S) := by
    funext k
    have h1 := prodStdSimplex.objEquiv_apply_fst
      ((SSet.stdSimplex.{u}.map f ⊗ₘ SSet.stdSimplex.{u}.map g).app (op ⦋S.1.card - 1⦌)
        (chainSimplex.{u} S)) k
    have h2 := prodStdSimplex.objEquiv_apply_snd
      ((SSet.stdSimplex.{u}.map f ⊗ₘ SSet.stdSimplex.{u}.map g).app (op ⦋S.1.card - 1⦌)
        (chainSimplex.{u} S)) k
    have heqS : prodStdSimplex.objEquiv.{u} (chainSimplex.{u} S) = chainEmb S :=
      Equiv.apply_symm_apply prodStdSimplex.objEquiv.{u} (chainEmb S)
    exact Prod.ext (by
      change ((prodStdSimplex.objEquiv _).toFun k).1 = f.toOrderHom (chainEmb S k).1
      rw [← heqS]
      exact h1) (by
      change ((prodStdSimplex.objEquiv _).toFun k).2 = g.toOrderHom (chainEmb S k).2
      rw [← heqS]
      exact h2)
  have hS'eq : ⇑(prodStdSimplex.objEquiv.{u} (chainSimplex.{u} S')) = ⇑(chainEmb S') :=
    congrArg DFunLike.coe (Equiv.apply_symm_apply prodStdSimplex.objEquiv.{u} (chainEmb S'))
  refine (stdSimplex_map_congr_fun hobj _).trans ?_
  have hL : StdSimplex.map (Prod.map f.toOrderHom g.toOrderHom ∘ ⇑(chainEmb S))
      (StdSimplex.comap (chainEmb_injective S) (comonotoneMeasure s t) hS) =
      StdSimplex.map (Prod.map f.toOrderHom g.toOrderHom) (comonotoneMeasure s t) :=
    ((StdSimplex.map_map _ (⇑(chainEmb S)) (Prod.map f.toOrderHom g.toOrderHom)).symm).trans
      (congrArg (StdSimplex.map (Prod.map f.toOrderHom g.toOrderHom))
        (StdSimplex.map_comap _ _ _))
  exact hL.trans ((comonotoneMeasure_naturality f g s t).trans
    (((StdSimplex.map_comap _ _ _).symm).trans (stdSimplex_map_congr_fun hS'eq.symm _)))

private lemma toTopHomeo_toTopObjMk_stdSimplex {p n : ℕ}
    (x : (Δ[p] : SSet.{u}) _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))) :
    ⦋p⦌.toTopHomeo (toTopObjMk x w) = StdSimplex.map (SSet.stdSimplex.objEquiv x) w := by
  have hx : x = (SSet.stdSimplex.map (SSet.stdSimplex.objEquiv x)).app (op ⦋n⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) := by
    apply SSet.stdSimplex.objEquiv.injective
    change SSet.stdSimplex.objEquiv x = 𝟙 ⦋n⦌ ≫ SSet.stdSimplex.objEquiv x
    rw [Category.id_comp]
  have hid :
      ⦋n⦌.toTopHomeo (toTopObjMk (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋n⦌)) w) = w := by
    have hunit := sSetTopAdj_unit_app_app_down (Δ[n] : SSet.{u}) (op ⦋n⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))
    have hyon : yonedaEquiv.symm (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋n⦌)) = 𝟙 Δ[n] := by
      apply yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      rfl
    have h1 : (((sSetTopAdj.{u}.unit.app Δ[n]).app (op ⦋n⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))).down :
          SimplexCategory.toTop.{u}.obj ⦋n⦌ ⟶ |Δ[n]|) = toTopSimplex.{u}.inv.app ⦋n⦌ := by
      rw [hunit, hyon, CategoryTheory.Functor.map_id]
      exact Category.comp_id _
    have hmk2 : toTopObjMk (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋n⦌)) w =
        (toTopSimplex.{u}.inv.app ⦋n⦌) (ULift.up w) := by
      rw [toTopObjMk_def]
      exact ConcreteCategory.congr_hom h1 (ULift.up w)
    rw [hmk2]
    change ((toTopSimplex.{u}.hom.app ⦋n⦌) ((toTopSimplex.{u}.inv.app ⦋n⦌) (ULift.up w))).down = w
    exact congrArg ULift.down
      (ConcreteCategory.congr_hom (toTopSimplex.{u}.inv_hom_id_app ⦋n⦌) (ULift.up w))
  conv_lhs => rw [hx]
  rw [← toTop_map_toTopObjMk, SimplexCategory.toTopHomeo_naturality_apply, hid]

private lemma comonotoneMap_left_inv (p q : ℕ) (z : |(Δ[p] ⊗ Δ[q] : SSet.{u})|) :
    comonotoneMap p q
      (⦋p⦌.toTopHomeo (toTop.map (fst Δ[p] Δ[q]) z),
       ⦋q⦌.toTopHomeo (toTop.map (snd Δ[p] Δ[q]) z)) = z := by
  obtain ⟨r, x, w, rfl⟩ := toTopObjMk_surjective _ z
  rw [toTop_map_toTopObjMk, toTop_map_toTopObjMk, toTopHomeo_toTopObjMk_stdSimplex,
    toTopHomeo_toTopObjMk_stdSimplex]
  let f : ⦋r⦌ ⟶ ⦋p⦌ := SSet.stdSimplex.objEquiv ((fst Δ[p] Δ[q]).app (op ⦋r⦌) x)
  let g : ⦋r⦌ ⟶ ⦋q⦌ := SSet.stdSimplex.objEquiv ((snd Δ[p] Δ[q]).app (op ⦋r⦌) x)
  rw [← comonotoneMap_naturality f g w w]
  let diag : (Δ[r] ⊗ Δ[r] : SSet.{u}) _⦋r⦌ :=
    prodStdSimplex.objEquiv.symm (OrderHom.id.prod OrderHom.id)
  have hdiag : comonotoneMap.{u} r r (w, w) = toTopObjMk diag w := by
    dsimp only [comonotoneMap, ContinuousMap.coe_mk, comonotoneMapFun]
    apply prodStdSimplex.toTopObjMk_eq_of_map_eq
    simp only [chainSimplex, diag, Equiv.apply_symm_apply]
    rw [StdSimplex.map_comap]
    apply StdSimplex.weights_inj.1
    ext ⟨i, j⟩
    rw [StdSimplex.weights_map_apply]
    change comonotoneWeight w w (i, j) =
      ∑ a ∈ Finset.univ.filter (fun a : Fin (r + 1) ↦ (a, a) = (i, j)), w.weights a
    rcases lt_trichotomy i j with hij | rfl | hij
    · have hfilt : Finset.univ.filter (fun a : Fin (r + 1) ↦ (a, a) = (i, j)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro a _ ha
        have : i = j := (Prod.mk.inj ha).1.symm.trans (Prod.mk.inj ha).2
        exact ne_of_lt hij this
      rw [hfilt, Finset.sum_empty]
      have hle : prefixSum (i.val + 1) w.weights ≤ prefixSum j.val w.weights :=
        prefixSum_mono_simplex w hij
      exact max_eq_left (sub_nonpos.2 ((min_le_left _ _).trans (hle.trans (le_max_right _ _))))
    · have hfilt : Finset.univ.filter (fun a : Fin (r + 1) ↦ (a, a) = (i, i)) = {i} := by
        ext a; simp
      rw [hfilt, Finset.sum_singleton]
      unfold comonotoneWeight
      rw [min_self, max_self, TauCeti.prefixSum_succ i.isLt w.weights, add_sub_cancel_left]
      exact max_eq_right (w.weights_nonneg i)
    · have hfilt : Finset.univ.filter (fun a : Fin (r + 1) ↦ (a, a) = (i, j)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro a _ ha
        have : i = j := (Prod.mk.inj ha).1.symm.trans (Prod.mk.inj ha).2
        exact ne_of_gt hij this
      rw [hfilt, Finset.sum_empty]
      have hle : prefixSum (j.val + 1) w.weights ≤ prefixSum i.val w.weights :=
        prefixSum_mono_simplex w hij
      exact max_eq_left (sub_nonpos.2 ((min_le_right _ _).trans (hle.trans (le_max_left _ _))))
  rw [hdiag, toTop_map_toTopObjMk]
  congr 1
  apply prodStdSimplex.objEquiv.injective
  apply OrderHom.ext
  funext k
  exact Prod.ext (prodStdSimplex.objEquiv_apply_fst _ k) (prodStdSimplex.objEquiv_apply_snd _ k)

private lemma comonotoneMap_right_inv (p q : ℕ)
    (s : StdSimplex ℝ (Fin (p + 1))) (t : StdSimplex ℝ (Fin (q + 1))) :
    (⦋p⦌.toTopHomeo (toTop.map (fst Δ[p] Δ[q]) (comonotoneMap.{u} p q (s, t))),
     ⦋q⦌.toTopHomeo (toTop.map (snd Δ[p] Δ[q]) (comonotoneMap.{u} p q (s, t)))) = (s, t) := by
  dsimp only [comonotoneMap, ContinuousMap.coe_mk]
  obtain ⟨S, hS, hEq⟩ := comonotoneMapFun_exists_chain.{u} s t
  rw [hEq, toTop_map_toTopObjMk, toTop_map_toTopObjMk, toTopHomeo_toTopObjMk_stdSimplex,
    toTopHomeo_toTopObjMk_stdSimplex]
  have heqS : prodStdSimplex.objEquiv.{u} (chainSimplex.{u} S) = chainEmb S :=
    Equiv.apply_symm_apply prodStdSimplex.objEquiv.{u} (chainEmb S)
  apply Prod.ext
  · dsimp only
    apply StdSimplex.weights_inj.1
    ext i
    have hcomp : ⇑(SSet.stdSimplex.objEquiv
        ((fst Δ[p] Δ[q]).app (op ⦋S.1.card - 1⦌) (chainSimplex.{u} S))) =
        Prod.fst ∘ ⇑(chainEmb S) := by
      funext k
      have h := (prodStdSimplex.objEquiv_apply_fst (chainSimplex.{u} S) k).symm
      rw [heqS] at h
      exact h
    have hmap : StdSimplex.map
        (⇑(SSet.stdSimplex.objEquiv
          ((fst Δ[p] Δ[q]).app (op ⦋S.1.card - 1⦌) (chainSimplex.{u} S))))
        (StdSimplex.comap (chainEmb_injective S) (comonotoneMeasure s t) hS) =
        StdSimplex.map Prod.fst (comonotoneMeasure s t) :=
      (stdSimplex_map_congr_fun hcomp _).trans
        (((StdSimplex.map_map _ (⇑(chainEmb S)) Prod.fst).symm).trans
          (congrArg (StdSimplex.map Prod.fst) (StdSimplex.map_comap _ _ _)))
    rw [hmap, StdSimplex.weights_map_apply]
    have hfilt : Finset.univ.filter (fun v : Fin (p + 1) × Fin (q + 1) ↦ v.1 = i) =
        Finset.univ.image (fun j : Fin (q + 1) ↦ (i, j)) := by
      ext ⟨i', j'⟩
      simp [eq_comm]
    rw [hfilt, Finset.sum_image (fun j₁ _ j₂ _ h ↦ (Prod.mk.inj h).2)]
    exact sum_comonotoneWeight_snd s t i
  · dsimp only
    apply StdSimplex.weights_inj.1
    ext j
    have hcomp : ⇑(SSet.stdSimplex.objEquiv
        ((snd Δ[p] Δ[q]).app (op ⦋S.1.card - 1⦌) (chainSimplex.{u} S))) =
        Prod.snd ∘ ⇑(chainEmb S) := by
      funext k
      have h := (prodStdSimplex.objEquiv_apply_snd (chainSimplex.{u} S) k).symm
      rw [heqS] at h
      exact h
    have hmap : StdSimplex.map
        (⇑(SSet.stdSimplex.objEquiv
          ((snd Δ[p] Δ[q]).app (op ⦋S.1.card - 1⦌) (chainSimplex.{u} S))))
        (StdSimplex.comap (chainEmb_injective S) (comonotoneMeasure s t) hS) =
        StdSimplex.map Prod.snd (comonotoneMeasure s t) :=
      (stdSimplex_map_congr_fun hcomp _).trans
        (((StdSimplex.map_map _ (⇑(chainEmb S)) Prod.snd).symm).trans
          (congrArg (StdSimplex.map Prod.snd) (StdSimplex.map_comap _ _ _)))
    rw [hmap, StdSimplex.weights_map_apply]
    have hfilt : Finset.univ.filter (fun v : Fin (p + 1) × Fin (q + 1) ↦ v.2 = j) =
        Finset.univ.image (fun i : Fin (p + 1) ↦ (i, j)) := by
      ext ⟨i', j'⟩
      simp [eq_comm]
    rw [hfilt, Finset.sum_image (fun i₁ _ i₂ _ h ↦ (Prod.mk.inj h).1)]
    exact sum_comonotoneWeight_fst s t j

private noncomputable def prodStdSimplexPaths (X : SSet.{u}) (q : ℕ) :
    X ⟶ TopCat.toSSet.obj (TopCat.of C(StdSimplex ℝ (Fin (q + 1)), |X ⊗ Δ[q]|)) where
  app n := TypeCat.ofHom fun x ↦ (TopCat.toSSetObjEquiv _ n).symm
    (((toTop.map (yonedaEquiv.symm x ▷ Δ[q])).hom.comp (comonotoneMap n.unop.len q)).curry)
  naturality n m f := by
    ext x
    induction n using Opposite.rec with | op n =>
    induction m using Opposite.rec with | op m =>
    induction n using SimplexCategory.rec with | _ n =>
    induction m using SimplexCategory.rec with | _ m =>
    obtain ⟨f, rfl⟩ : ∃ g : ⦋m⦌ ⟶ ⦋n⦌, g.op = f := ⟨f.unop, rfl⟩
    apply (TopCat.toSSetObjEquiv _ _).injective
    ext w t
    simp only [TypeCat.Fun.toFun_apply, ConcreteCategory.comp_apply, TypeCat.ofHom_apply,
      Equiv.apply_symm_apply, ContinuousMap.curry_apply, ContinuousMap.comp_apply]
    rw [← yonedaEquiv_symm_naturality_left, MonoidalCategory.comp_whiskerRight, Functor.map_comp,
      TopCat.hom_comp, ContinuousMap.comp_apply, TopCat.toSSetObjEquiv_naturality_apply,
      Equiv.apply_symm_apply, ContinuousMap.curry_apply, ContinuousMap.comp_apply]
    have hnat := comonotoneMap_naturality.{u} f (𝟙 ⦋q⦌) w t
    have hid_t : StdSimplex.map (𝟙 ⦋q⦌ : ⦋q⦌ ⟶ ⦋q⦌) t = t := StdSimplex.map_id t
    simp only [CategoryTheory.Functor.map_id] at hnat
    rw [hid_t, MonoidalCategory.tensorHom_id] at hnat
    exact congrArg (toTop.map (yonedaEquiv.symm x ▷ Δ[q])) hnat

/-- For every simplicial set `X` and `q : ℕ`, the geometric realization of `X ⊗ Δ[q]` is
homeomorphic to `|X| × StdSimplex ℝ (Fin (q + 1))`. -/
noncomputable def toTopProdStdSimplexHomeo (X : SSet.{u}) (q : ℕ) :
    |X ⊗ Δ[q]| ≃ₜ |X| × StdSimplex ℝ (Fin (q + 1)) where
  toFun z := (toTop.map (fst X Δ[q]) z, ⦋q⦌.toTopHomeo (toTop.map (snd X Δ[q]) z))
  invFun := ((sSetTopAdj.homEquiv X _).symm (prodStdSimplexPaths X q)).hom.uncurry
  continuous_toFun :=
    (toTop.map (fst X Δ[q])).hom.continuous.prodMk
      (⦋q⦌.toTopHomeo.continuous.comp (toTop.map (snd X Δ[q])).hom.continuous)
  continuous_invFun :=
    ((sSetTopAdj.homEquiv X _).symm (prodStdSimplexPaths X q)).hom.uncurry.continuous
  left_inv z := by
    have hinv_mk : ∀ (p : ℕ) (x : X _⦋p⦌) (w : StdSimplex ℝ (Fin (p + 1)))
        (t : StdSimplex ℝ (Fin (q + 1))),
        ((sSetTopAdj.homEquiv X _).symm (prodStdSimplexPaths X q)).hom.uncurry
            (toTopObjMk x w, t) =
          toTop.map (yonedaEquiv.symm x ▷ Δ[q]) (comonotoneMap p q (w, t)) := by
      intro p x w t
      have h := apply_toTopObjMk ((sSetTopAdj.homEquiv X _).symm (prodStdSimplexPaths X q)) x w
      rw [Equiv.apply_symm_apply] at h
      exact DFunLike.congr_fun h t
    obtain ⟨n, y, w, rfl⟩ := toTopObjMk_surjective (X ⊗ Δ[q]) z
    dsimp only
    rw [toTop_map_toTopObjMk, toTop_map_toTopObjMk, hinv_mk]
    let y₁ : X _⦋n⦌ := (fst X Δ[q]).app (op ⦋n⦌) y
    let y₂ : (Δ[q] : SSet.{u}) _⦋n⦌ := (snd X Δ[q]).app (op ⦋n⦌) y
    let σ : (Δ[n] ⊗ Δ[q] : SSet.{u}) _⦋n⦌ := (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌), y₂)
    have hσ : (yonedaEquiv.symm y₁ ▷ Δ[q]).app (op ⦋n⦌) σ = y := by
      apply Prod.ext
      · change (yonedaEquiv.symm y₁).app (op ⦋n⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) = y₁
        rw [SSet.yonedaEquiv_symm_app_objEquiv_symm, op_id, CategoryTheory.Functor.map_id,
          types_id_apply]
      · rfl
    have hcom := comonotoneMap_left_inv.{u} n q (toTopObjMk σ w)
    rw [toTop_map_toTopObjMk, toTop_map_toTopObjMk, toTopHomeo_toTopObjMk_stdSimplex] at hcom
    have hfst_σ :
        StdSimplex.map (SSet.stdSimplex.objEquiv ((fst Δ[n] Δ[q]).app (op ⦋n⦌) σ)) w = w := by
      change StdSimplex.map
        (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋n⦌))) w = w
      rw [Equiv.apply_symm_apply]
      exact StdSimplex.map_id w
    have hsnd_σ : (snd Δ[n] Δ[q]).app (op ⦋n⦌) σ = y₂ := rfl
    rw [hfst_σ, hsnd_σ] at hcom
    change toTop.map (yonedaEquiv.symm y₁ ▷ Δ[q])
        (comonotoneMap n q (w, ⦋q⦌.toTopHomeo (toTopObjMk y₂ w))) = _
    rw [hcom, toTop_map_toTopObjMk, hσ]
  right_inv p := by
    rcases p with ⟨z, t⟩
    obtain ⟨n, x, w, rfl⟩ := toTopObjMk_surjective X z
    have hinv_mk : ((sSetTopAdj.homEquiv X _).symm (prodStdSimplexPaths X q)).hom.uncurry
          (toTopObjMk x w, t) =
        toTop.map (yonedaEquiv.symm x ▷ Δ[q]) (comonotoneMap n q (w, t)) := by
      have h := apply_toTopObjMk ((sSetTopAdj.homEquiv X _).symm (prodStdSimplexPaths X q)) x w
      rw [Equiv.apply_symm_apply] at h
      exact DFunLike.congr_fun h t
    dsimp only
    rw [hinv_mk]
    have hr := comonotoneMap_right_inv.{u} n q w t
    have hr₁ := (Prod.mk.inj hr).1
    have hr₂ := (Prod.mk.inj hr).2
    apply Prod.ext
    · dsimp only
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, whiskerRight_fst, Functor.map_comp,
        ConcreteCategory.comp_apply]
      have hpt : toTop.map (fst Δ[n] Δ[q]) (comonotoneMap n q (w, t)) =
          toTopObjMk (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)) w := by
        apply ⦋n⦌.toTopHomeo.injective
        rw [hr₁, toTopHomeo_toTopObjMk_stdSimplex, Equiv.apply_symm_apply]
        exact (StdSimplex.map_id w).symm
      rw [hpt, toTop_map_toTopObjMk, SSet.yonedaEquiv_symm_app_objEquiv_symm, op_id,
        CategoryTheory.Functor.map_id, types_id_apply]
    · dsimp only
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, whiskerRight_snd]
      exact hr₂

@[simp]
lemma toTopProdStdSimplexHomeo_fst (X : SSet.{u}) (q : ℕ) (z : |X ⊗ Δ[q]|) :
    (toTopProdStdSimplexHomeo X q z).1 = toTop.map (fst X Δ[q]) z := by
  dsimp [toTopProdStdSimplexHomeo]

@[simp]
lemma toTopProdStdSimplexHomeo_snd (X : SSet.{u}) (q : ℕ) (z : |X ⊗ Δ[q]|) :
    (toTopProdStdSimplexHomeo X q z).2 = ⦋q⦌.toTopHomeo (toTop.map (snd X Δ[q]) z) := by
  dsimp [toTopProdStdSimplexHomeo]

end ProductRealization

/-! ### 2. Bijection on Realizations of Products and Pullbacks -/

section PullbackBijection

private lemma epi_eq_of_map_weights_eq {n r : ℕ} (e₁ e₂ : ⦋n⦌ ⟶ ⦋r⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) (hw : ∀ j, w.weights j ≠ 0)
    (heq : StdSimplex.map e₁ w = StdSimplex.map e₂ w) : e₁ = e₂ := by
  have hw_pos : ∀ j, 0 < w.weights j := fun j ↦
    lt_of_le_of_ne (w.weights_nonneg j) (Ne.symm (hw j))
  have hprefix_strict : ∀ a b : ℕ, a ≤ n + 1 → b ≤ n + 1 →
      prefixSum a w.weights = prefixSum b w.weights → a = b := by
    intro a b ha hb hsum
    rcases lt_trichotomy a b with hlt | heq' | hlt
    · exfalso
      have h1 : prefixSum a w.weights + w.weights ⟨a, lt_of_lt_of_le hlt hb⟩ ≤
          prefixSum b w.weights := by
        rw [← TauCeti.prefixSum_succ (lt_of_lt_of_le hlt hb)]
        exact prefixSum_mono_simplex w hlt
      linarith [hw_pos ⟨a, lt_of_lt_of_le hlt hb⟩]
    · exact heq'
    · exfalso
      have h1 : prefixSum b w.weights + w.weights ⟨b, lt_of_lt_of_le hlt ha⟩ ≤
          prefixSum a w.weights := by
        rw [← TauCeti.prefixSum_succ (lt_of_lt_of_le hlt ha)]
        exact prefixSum_mono_simplex w hlt
      linarith [hw_pos ⟨b, lt_of_lt_of_le hlt ha⟩]
  have hcut : ∀ (e : ⦋n⦌ ⟶ ⦋r⦌) (k : ℕ), ∃ c : ℕ, c ≤ n + 1 ∧
      (∀ j : Fin (n + 1), (e j).val < k ↔ j.val < c) ∧
      prefixSum k (StdSimplex.map e w).weights = prefixSum c w.weights := by
    intro e k
    by_cases hne : (Finset.univ.filter (fun j : Fin (n + 1) ↦ (e j).val < k)).Nonempty
    · let m := (Finset.univ.filter (fun j : Fin (n + 1) ↦ (e j).val < k)).max' hne
      have hiff : ∀ j : Fin (n + 1), (e j).val < k ↔ j.val < m.val + 1 := by
        intro j
        constructor
        · intro hj
          exact Nat.lt_succ_of_le
            (Finset.le_max' _ j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩))
        · intro hj
          have hm : (e m).val < k := (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2
          exact lt_of_le_of_lt (e.toOrderHom.monotone (Nat.le_of_lt_succ hj)) hm
      refine ⟨m.val + 1, m.isLt, hiff, ?_⟩
      rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
      simp_rw [StdSimplex.weights_map_apply]
      rw [← Finset.sum_biUnion]
      · congr 1; ext j; simp [hiff]
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro j hja hjb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hja hjb
        exact hab (hja.symm.trans hjb)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hiff : ∀ j : Fin (n + 1), (e j).val < k ↔ j.val < 0 := fun j ↦
        ⟨fun hj ↦ by
          have hmem : j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ (e j).val < k) :=
            Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩
          rw [hne] at hmem
          exact False.elim (Finset.notMem_empty j hmem),
         fun hj ↦ absurd hj (Nat.not_lt_zero _)⟩
      refine ⟨0, Nat.zero_le _, hiff, ?_⟩
      rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
      simp_rw [StdSimplex.weights_map_apply]
      rw [← Finset.sum_biUnion]
      · congr 1; ext j; simp [hiff]
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro j hja hjb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hja hjb
        exact hab (hja.symm.trans hjb)
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c₁, hc₁_le, hc₁_iff, hp₁⟩ := hcut e₁ (e₂ j).val
    obtain ⟨c₂, hc₂_le, hc₂_iff, hp₂⟩ := hcut e₂ (e₂ j).val
    have hpeq : prefixSum c₁ w.weights = prefixSum c₂ w.weights :=
      hp₁.symm.trans
        ((congrArg (fun u : StdSimplex ℝ (Fin (r + 1)) ↦
          prefixSum (e₂ j).val u.weights) heq).trans hp₂)
    have hc_eq : c₁ = c₂ := hprefix_strict c₁ c₂ hc₁_le hc₂_le hpeq
    have h1 := (hc₁_iff j).1 hlt
    rw [hc_eq, ← hc₂_iff] at h1
    exact lt_irrefl _ h1
  · obtain ⟨c₁, hc₁_le, hc₁_iff, hp₁⟩ := hcut e₁ (e₁ j).val
    obtain ⟨c₂, hc₂_le, hc₂_iff, hp₂⟩ := hcut e₂ (e₁ j).val
    have hpeq : prefixSum c₁ w.weights = prefixSum c₂ w.weights :=
      hp₁.symm.trans
        ((congrArg (fun u : StdSimplex ℝ (Fin (r + 1)) ↦
          prefixSum (e₁ j).val u.weights) heq).trans hp₂)
    have hc_eq : c₁ = c₂ := hprefix_strict c₁ c₂ hc₁_le hc₂_le hpeq
    have h2 := (hc₂_iff j).1 hgt
    rw [← hc_eq, ← hc₁_iff] at h2
    exact lt_irrefl _ h2

/-- The canonical map `|X ⊗ Y| → |X| × |Y|` is a continuous bijection for all simplicial sets. -/
theorem toTop_prod_bijective (X Y : SSet.{u}) :
    Function.Bijective (fun z : |X ⊗ Y| ↦ (toTop.map (fst X Y) z, toTop.map (snd X Y) z)) := by
  constructor
  · intro z₁ z₂ h
    have h₁ : toTop.map (fst X Y) z₁ = toTop.map (fst X Y) z₂ := congrArg Prod.fst h
    have h₂ : toTop.map (snd X Y) z₁ = toTop.map (snd X Y) z₂ := congrArg Prod.snd h
    rcases hn₁ : toTopNormalForm X (toTop.map (fst X Y) z₁) with ⟨p, x₀, ⟨s, hs⟩⟩
    rcases hn₂ : toTopNormalForm Y (toTop.map (snd X Y) z₁) with ⟨q, y₀, ⟨t, ht⟩⟩
    have lift_to_prod : ∀ z : |X ⊗ Y|,
        toTopNormalForm X (toTop.map (fst X Y) z) = ⟨p, x₀, ⟨s, hs⟩⟩ →
        toTopNormalForm Y (toTop.map (snd X Y) z) = ⟨q, y₀, ⟨t, ht⟩⟩ →
        z = toTop.map (yonedaEquiv.symm x₀.1 ⊗ₘ yonedaEquiv.symm y₀.1)
          (comonotoneMap p q (s, t)) := by
      intro z hzx hzy
      rcases hnz : toTopNormalForm (X ⊗ Y) z with ⟨r, xy, ⟨w, hw⟩⟩
      have hz_eq : z = toTopObjMk xy.1 w := by
        rw [← (toTopNormalForm (X ⊗ Y)).symm_apply_apply z, hnz, toTopNormalForm_symm_apply]
      obtain ⟨p', e₁, he₁, x', hx'⟩ := X.exists_nonDegenerate xy.1.1
      obtain ⟨q', e₂, he₂, y', hy'⟩ := Y.exists_nonDegenerate xy.1.2
      have hnfX : toTopNormalForm X (toTop.map (fst X Y) z) =
          ⟨p', x', ⟨StdSimplex.map e₁ w, @weights_map_ne_zero_of_epi _ _ e₁ he₁ _ hw⟩⟩ := by
        rw [hz_eq, toTop_map_toTopObjMk, toTopNormalForm_toTopObjMk]
        exact @nfRaw_eq_of_factor X r r p' xy.1.1 w (𝟙 ⦋r⦌) inferInstance w hw (by simp)
          e₁ he₁ x' (by simpa using hx')
      have hnfY : toTopNormalForm Y (toTop.map (snd X Y) z) =
          ⟨q', y', ⟨StdSimplex.map e₂ w, @weights_map_ne_zero_of_epi _ _ e₂ he₂ _ hw⟩⟩ := by
        rw [hz_eq, toTop_map_toTopObjMk, toTopNormalForm_toTopObjMk]
        exact @nfRaw_eq_of_factor Y r r q' xy.1.2 w (𝟙 ⦋r⦌) inferInstance w hw (by simp)
          e₂ he₂ y' (by simpa using hy')
      rw [hzx] at hnfX
      rw [hzy] at hnfY
      have hp' : p = p' := congrArg Sigma.fst hnfX
      subst hp'
      have hX2 := eq_of_heq (Sigma.mk.inj hnfX).2
      have hx_eq : x₀ = x' := congrArg Prod.fst hX2
      have hs_eq : s = StdSimplex.map e₁ w := congrArg (fun u ↦ u.2.1) hX2
      subst hx_eq
      have hq' : q = q' := congrArg Sigma.fst hnfY
      subst hq'
      have hY2 := eq_of_heq (Sigma.mk.inj hnfY).2
      have hy_eq : y₀ = y' := congrArg Prod.fst hY2
      have ht_eq : t = StdSimplex.map e₂ w := congrArg (fun u ↦ u.2.1) hY2
      subst hy_eq
      let σ : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋r⦌ :=
        (SSet.stdSimplex.objEquiv.symm e₁, SSet.stdSimplex.objEquiv.symm e₂)
      have hσ : (yonedaEquiv.symm x₀.1 ⊗ₘ yonedaEquiv.symm y₀.1).app (op ⦋r⦌) σ = xy.1 := by
        apply Prod.ext
        · exact (SSet.yonedaEquiv_symm_app_objEquiv_symm x₀.1 e₁).trans hx'.symm
        · exact (SSet.yonedaEquiv_symm_app_objEquiv_symm y₀.1 e₂).trans hy'.symm
      have hcom := comonotoneMap_left_inv.{u} p q (toTopObjMk σ w)
      rw [toTop_map_toTopObjMk, toTop_map_toTopObjMk, toTopHomeo_toTopObjMk_stdSimplex,
        toTopHomeo_toTopObjMk_stdSimplex] at hcom
      have he1_eq : SSet.stdSimplex.objEquiv ((fst Δ[p] Δ[q]).app (op ⦋r⦌) σ) = e₁ :=
        Equiv.apply_symm_apply _ _
      have he2_eq : SSet.stdSimplex.objEquiv ((snd Δ[p] Δ[q]).app (op ⦋r⦌) σ) = e₂ :=
        Equiv.apply_symm_apply _ _
      rw [he1_eq, he2_eq, ← hs_eq, ← ht_eq] at hcom
      rw [hz_eq, ← hσ, ← toTop_map_toTopObjMk, ← hcom]
    exact (lift_to_prod z₁ hn₁ hn₂).trans (lift_to_prod z₂ (h₁ ▸ hn₁) (h₂ ▸ hn₂)).symm
  · rintro ⟨a, b⟩
    rcases hna : toTopNormalForm X a with ⟨p, x₀, ⟨s, hs⟩⟩
    rcases hnb : toTopNormalForm Y b with ⟨q, y₀, ⟨t, ht⟩⟩
    have ha : a = toTopObjMk x₀.1 s := by
      rw [← (toTopNormalForm X).symm_apply_apply a, hna, toTopNormalForm_symm_apply]
    have hb : b = toTopObjMk y₀.1 t := by
      rw [← (toTopNormalForm Y).symm_apply_apply b, hnb, toTopNormalForm_symm_apply]
    refine ⟨toTop.map (yonedaEquiv.symm x₀.1 ⊗ₘ yonedaEquiv.symm y₀.1)
      (comonotoneMap p q (s, t)), ?_⟩
    have hr := comonotoneMap_right_inv.{u} p q s t
    apply Prod.ext
    · dsimp only
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, tensorHom_fst, Functor.map_comp,
        ConcreteCategory.comp_apply]
      have hpt : toTop.map (fst Δ[p] Δ[q]) (comonotoneMap p q (s, t)) =
          toTopObjMk (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋p⦌)) s := by
        apply ⦋p⦌.toTopHomeo.injective
        rw [(Prod.mk.inj hr).1, toTopHomeo_toTopObjMk_stdSimplex, Equiv.apply_symm_apply]
        exact (StdSimplex.map_id s).symm
      rw [hpt, toTop_map_toTopObjMk, SSet.yonedaEquiv_symm_app_objEquiv_symm, op_id,
        CategoryTheory.Functor.map_id, types_id_apply, ha]
    · dsimp only
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, tensorHom_snd, Functor.map_comp,
        ConcreteCategory.comp_apply]
      have hpt : toTop.map (snd Δ[p] Δ[q]) (comonotoneMap p q (s, t)) =
          toTopObjMk (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋q⦌)) t := by
        apply ⦋q⦌.toTopHomeo.injective
        rw [(Prod.mk.inj hr).2, toTopHomeo_toTopObjMk_stdSimplex, Equiv.apply_symm_apply]
        exact (StdSimplex.map_id t).symm
      rw [hpt, toTop_map_toTopObjMk, SSet.yonedaEquiv_symm_app_objEquiv_symm, op_id,
        CategoryTheory.Functor.map_id, types_id_apply, hb]

/-- The canonical continuous map from `|pullback f g|` to the topological pullback
`{ p : |X| × |Y| // |f| p.1 = |g| p.2 }` is bijective for all morphisms `f, g` in `SSet`. -/
theorem toTop_pullback_bijective {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) :
    Function.Bijective (fun w : |pullback f g| ↦
      (⟨(toTop.map (pullback.fst f g) w, toTop.map (pullback.snd f g) w), by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, pullback.condition, Functor.map_comp,
          ConcreteCategory.comp_apply]⟩ :
        { p : |X| × |Y| // toTop.map f p.1 = toTop.map g p.2 })) := by
  let Psub : (X ⊗ Y).Subcomplex :=
    { obj := fun m ↦ { xy | f.app m xy.1 = g.app m xy.2 }
      map := fun θ xy hxy ↦ by
        change f.app _ (X.map θ xy.1) = g.app _ (Y.map θ xy.2)
        rw [NatTrans.naturality_apply f θ, NatTrans.naturality_apply g θ, hxy] }
  let homP : pullback f g ⟶ (Psub : SSet.{u}) :=
    Subcomplex.lift (lift (pullback.fst f g) (pullback.snd f g)) (by
      rintro m _ ⟨w, rfl⟩
      change f.app m ((pullback.fst f g).app m w) = g.app m ((pullback.snd f g).app m w)
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (pullback.condition (f := f) (g := g)) m) w)
  have hhomP_ι : homP ≫ Psub.ι = lift (pullback.fst f g) (pullback.snd f g) :=
    Subcomplex.lift_ι _ _
  let invP : (Psub : SSet.{u}) ⟶ pullback f g :=
    pullback.lift (Psub.ι ≫ fst X Y) (Psub.ι ≫ snd X Y) (by
      ext m ⟨xy, hxy⟩
      exact hxy)
  let eP : pullback f g ≅ (Psub : SSet.{u}) :=
    { hom := homP
      inv := invP
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, hhomP_ι, lift_fst,
            Category.id_comp]
        · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hhomP_ι, lift_snd,
            Category.id_comp]
      inv_hom_id := by
        rw [← cancel_mono Psub.ι, Category.assoc, hhomP_ι, Category.id_comp]
        ext : 1
        · rw [Category.assoc, lift_fst, pullback.lift_fst]
        · rw [Category.assoc, lift_snd, pullback.lift_snd] }
  have h1 : eP.hom ≫ Psub.ι ≫ fst X Y = pullback.fst f g := by
    rw [← Category.assoc]; exact (congrArg (· ≫ fst X Y) hhomP_ι).trans (lift_fst _ _)
  have h2 : eP.hom ≫ Psub.ι ≫ snd X Y = pullback.snd f g := by
    rw [← Category.assoc]; exact (congrArg (· ≫ snd X Y) hhomP_ι).trans (lift_snd _ _)
  have hcomp_eq : (fun w : |pullback f g| ↦
      (toTop.map (pullback.fst f g) w, toTop.map (pullback.snd f g) w)) =
      (fun u : |X ⊗ Y| ↦ (toTop.map (fst X Y) u, toTop.map (snd X Y) u)) ∘
        toTop.map Psub.ι ∘ toTop.map eP.hom := by
    funext w
    simp only [Function.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      Category.assoc, h1, h2]
  constructor
  · intro w₁ w₂ hw
    have hw' : (toTop.map (pullback.fst f g) w₁, toTop.map (pullback.snd f g) w₁) =
        (toTop.map (pullback.fst f g) w₂, toTop.map (pullback.snd f g) w₂) :=
      congrArg Subtype.val hw
    have h1' : toTop.map Psub.ι (toTop.map eP.hom w₁) =
        toTop.map Psub.ι (toTop.map eP.hom w₂) := by
      apply (toTop_prod_bijective X Y).1
      have ha1 := congrFun hcomp_eq w₁
      have ha2 := congrFun hcomp_eq w₂
      dsimp only [Function.comp_apply] at ha1 ha2
      exact ha1.symm.trans (hw'.trans ha2)
    have h2' := toTop_map_ι_injective Psub h1'
    have h3 := congrArg (toTop.map eP.inv) h2'
    simpa [← ConcreteCategory.comp_apply, ← Functor.map_comp] using h3
  · rintro ⟨⟨a, b⟩, hab⟩
    obtain ⟨u, hu⟩ := (toTop_prod_bijective X Y).2 (a, b)
    have hua : toTop.map (fst X Y) u = a := congrArg Prod.fst hu
    have hub : toTop.map (snd X Y) u = b := congrArg Prod.snd hu
    have hu_mem : u ∈ Set.range (toTop.map Psub.ι) := by
      rw [mem_range_toTop_subcomplex_iff]
      rcases hnu : toTopNormalForm (X ⊗ Y) u with ⟨n, xy, ⟨w, hw⟩⟩
      have hu_eq : u = toTopObjMk xy.1 w := by
        rw [← (toTopNormalForm (X ⊗ Y)).symm_apply_apply u, hnu, toTopNormalForm_symm_apply]
      have hfg : toTopObjMk (f.app (op ⦋n⦌) xy.1.1) w = toTopObjMk (g.app (op ⦋n⦌) xy.1.2) w := by
        rw [← toTop_map_toTopObjMk, ← toTop_map_toTopObjMk]
        have hfst : toTopObjMk xy.1.1 w = toTop.map (fst X Y) (toTopObjMk xy.1 w) :=
          (toTop_map_toTopObjMk (fst X Y) xy.1 w).symm
        have hsnd : toTopObjMk xy.1.2 w = toTop.map (snd X Y) (toTopObjMk xy.1 w) :=
          (toTop_map_toTopObjMk (snd X Y) xy.1 w).symm
        rw [hfst, hsnd, ← hu_eq, hua, hub]
        exact hab
      obtain ⟨r₁, e₁, he₁, z₁, hz₁⟩ := Z.exists_nonDegenerate (f.app (op ⦋n⦌) xy.1.1)
      obtain ⟨r₂, e₂, he₂, z₂, hz₂⟩ := Z.exists_nonDegenerate (g.app (op ⦋n⦌) xy.1.2)
      have hnf₁ : toTopNormalForm Z (toTopObjMk (f.app (op ⦋n⦌) xy.1.1) w) =
          ⟨r₁, z₁, ⟨StdSimplex.map e₁ w, @weights_map_ne_zero_of_epi _ _ e₁ he₁ _ hw⟩⟩ := by
        rw [toTopNormalForm_toTopObjMk]
        exact @nfRaw_eq_of_factor Z n n r₁ _ w (𝟙 ⦋n⦌) inferInstance w hw (by simp)
          e₁ he₁ z₁ (by simpa using hz₁)
      have hnf₂ : toTopNormalForm Z (toTopObjMk (g.app (op ⦋n⦌) xy.1.2) w) =
          ⟨r₂, z₂, ⟨StdSimplex.map e₂ w, @weights_map_ne_zero_of_epi _ _ e₂ he₂ _ hw⟩⟩ := by
        rw [toTopNormalForm_toTopObjMk]
        exact @nfRaw_eq_of_factor Z n n r₂ _ w (𝟙 ⦋n⦌) inferInstance w hw (by simp)
          e₂ he₂ z₂ (by simpa using hz₂)
      have hnf_eq : toTopNormalForm Z (toTopObjMk (f.app (op ⦋n⦌) xy.1.1) w) =
          toTopNormalForm Z (toTopObjMk (g.app (op ⦋n⦌) xy.1.2) w) :=
        congrArg (toTopNormalForm Z) hfg
      rw [hnf₁, hnf₂] at hnf_eq
      have hr : r₁ = r₂ := congrArg Sigma.fst hnf_eq
      subst hr
      have hrest := eq_of_heq (Sigma.mk.inj hnf_eq).2
      have hz_eq : z₁ = z₂ := congrArg Prod.fst hrest
      have hw_eq : StdSimplex.map e₁ w = StdSimplex.map e₂ w := congrArg (fun p ↦ p.2.1) hrest
      subst hz_eq
      have he_eq : e₁ = e₂ := epi_eq_of_map_weights_eq e₁ e₂ w hw hw_eq
      subst he_eq
      exact hz₁.trans hz₂.symm
    obtain ⟨v, hv⟩ := hu_mem
    refine ⟨toTop.map eP.inv v, Subtype.ext ?_⟩
    have hv' : toTop.map Psub.ι (toTop.map eP.hom (toTop.map eP.inv v)) = u := by
      have hid : toTop.map eP.hom (toTop.map eP.inv v) = v := by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, eP.inv_hom_id,
          CategoryTheory.Functor.map_id, TopCat.id_app]
      rw [hid, hv]
    have h1' := congrFun hcomp_eq (toTop.map eP.inv v)
    simp only [Function.comp_apply, hv'] at h1'
    exact h1'.trans hu

private lemma prod_nonDegenerate_maps_injective {X Y : SSet.{u}} {n p q : ℕ}
    (c : (X ⊗ Y).nonDegenerate n) (ex : ⦋n⦌ ⟶ ⦋p⦌) (ey : ⦋n⦌ ⟶ ⦋q⦌)
    (x₀ : X _⦋p⦌) (y₀ : Y _⦋q⦌)
    (hx : c.1.1 = X.map ex.op x₀) (hy : c.1.2 = Y.map ey.op y₀) :
    Function.Injective (fun k : Fin (n + 1) ↦ (ex.toOrderHom k, ey.toOrderHom k)) := by
  by_contra hni
  rcases c with ⟨⟨a, b⟩, hnd⟩
  dsimp only at hx hy
  obtain _ | n := n
  · exact hni (fun i j _ ↦ (Fin.eq_zero i).trans (Fin.eq_zero j).symm)
  have hnot : ¬ StrictMono (ex.toOrderHom.prod ey.toOrderHom) := fun h ↦ hni h.injective
  have hpair : ∃ j : Fin (n + 1), (ex.toOrderHom j.castSucc, ey.toOrderHom j.castSucc) =
      (ex.toOrderHom j.succ, ey.toOrderHom j.succ) := by
    by_contra hall
    push Not at hall
    refine hnot (fun i₁ i₂ hilt ↦ ?_)
    have hle := (ex.toOrderHom.prod ey.toOrderHom).monotone (le_of_lt hilt)
    refine lt_of_le_of_ne hle ?_
    intro heq'
    have hstep : i₁.val < n + 1 := lt_of_lt_of_le hilt (Nat.le_of_lt_succ i₂.isLt)
    let j : Fin (n + 1) := ⟨i₁.val, hstep⟩
    have hj_eq : j.castSucc = i₁ := Fin.ext rfl
    have hm1 := (ex.toOrderHom.prod ey.toOrderHom).monotone (Fin.castSucc_le_succ j)
    have hm2 := (ex.toOrderHom.prod ey.toOrderHom).monotone (show j.succ ≤ i₂ from hilt)
    have hm2' : (ex.toOrderHom.prod ey.toOrderHom) j.succ ≤
        (ex.toOrderHom.prod ey.toOrderHom) j.castSucc :=
      hm2.trans (le_of_eq (heq'.symm.trans (congrArg _ hj_eq.symm)))
    exact hall j (le_antisymm hm1 hm2')
  obtain ⟨j, hj⟩ := hpair
  have hσx : SimplexCategory.σ j ≫ SimplexCategory.δ j.succ ≫ ex = ex := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
    change ex.toOrderHom (j.succ.succAbove (j.predAbove k)) = ex.toOrderHom k
    rcases lt_trichotomy k j.succ with hk | rfl | hk
    · rw [Fin.predAbove_of_le_castSucc _ _ (Fin.le_castSucc_iff.2 hk),
        Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hk), Fin.castSucc_castPred]
    · rw [Fin.predAbove_succ_self, Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
      exact (Prod.mk.inj hj).1
    · rw [Fin.predAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def] at hk ⊢; omega),
        Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, Fin.lt_def] at hk ⊢; omega),
        Fin.succ_pred]
  have hσy : SimplexCategory.σ j ≫ SimplexCategory.δ j.succ ≫ ey = ey := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
    change ey.toOrderHom (j.succ.succAbove (j.predAbove k)) = ey.toOrderHom k
    rcases lt_trichotomy k j.succ with hk | rfl | hk
    · rw [Fin.predAbove_of_le_castSucc _ _ (Fin.le_castSucc_iff.2 hk),
        Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using hk), Fin.castSucc_castPred]
    · rw [Fin.predAbove_succ_self, Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ]
      exact (Prod.mk.inj hj).2
    · rw [Fin.predAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def] at hk ⊢; omega),
        Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, Fin.lt_def] at hk ⊢; omega),
        Fin.succ_pred]
  have hdeg : (a, b) ∈ (X ⊗ Y).degenerate (n + 1) := by
    refine ⟨n, Nat.lt_succ_self n, SimplexCategory.σ j,
      (X.map (SimplexCategory.δ j.succ ≫ ex).op x₀,
       Y.map (SimplexCategory.δ j.succ ≫ ey).op y₀), ?_⟩
    apply Prod.ext
    · change X.map (SimplexCategory.σ j).op (X.map (SimplexCategory.δ j.succ ≫ ex).op x₀) = a
      rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, hσx, hx]
    · change Y.map (SimplexCategory.σ j).op (Y.map (SimplexCategory.δ j.succ ≫ ey).op y₀) = b
      rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, hσy, hy]
  exact (mem_nonDegenerate_iff_notMem_degenerate _ _).1 hnd hdeg

/-- If `X` and `Y` have finitely many nondegenerate simplices, then so does `X ⊗ Y`. -/
lemma finite_nonDegenerate_prod (X Y : SSet.{u})
    [Finite (Σ n : ℕ, X.nonDegenerate n)] [Finite (Σ n : ℕ, Y.nonDegenerate n)] :
    Finite (Σ n : ℕ, (X ⊗ Y).nonDegenerate n) := by
  let enc (c : Σ n : ℕ, (X ⊗ Y).nonDegenerate n) :
      Σ (cx : Σ p : ℕ, X.nonDegenerate p) (cy : Σ q : ℕ, Y.nonDegenerate q),
        Finset (Fin (cx.1 + 1) × Fin (cy.1 + 1)) :=
    let hx := X.exists_nonDegenerate c.2.1.1
    let p := Classical.choose hx
    let ex : ⦋c.1⦌ ⟶ ⦋p⦌ := Classical.choose (Classical.choose_spec hx)
    let x₀ : X.nonDegenerate p :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hx)))
    let hy := Y.exists_nonDegenerate c.2.1.2
    let q := Classical.choose hy
    let ey : ⦋c.1⦌ ⟶ ⦋q⦌ := Classical.choose (Classical.choose_spec hy)
    let y₀ : Y.nonDegenerate q :=
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hy)))
    ⟨⟨p, x₀⟩, ⟨q, y₀⟩, Finset.univ.image fun k ↦ (ex.toOrderHom k, ey.toOrderHom k)⟩
  have hfin_cod : Finite (Σ (cx : Σ p : ℕ, X.nonDegenerate p) (cy : Σ q : ℕ, Y.nonDegenerate q),
      Finset (Fin (cx.1 + 1) × Fin (cy.1 + 1))) := inferInstance
  refine @Finite.of_injective _ _ hfin_cod enc ?_
  intro c₁ c₂ heq
  have hspec : ∀ c : Σ n : ℕ, (X ⊗ Y).nonDegenerate n,
      ∃ (p q : ℕ) (x₀ : X.nonDegenerate p) (y₀ : Y.nonDegenerate q)
        (ex : ⦋c.1⦌ ⟶ ⦋p⦌) (ey : ⦋c.1⦌ ⟶ ⦋q⦌),
        c.2.1.1 = X.map ex.op x₀.1 ∧ c.2.1.2 = Y.map ey.op y₀.1 ∧
        enc c = ⟨⟨p, x₀⟩, ⟨q, y₀⟩,
          Finset.univ.image fun k ↦ (ex.toOrderHom k, ey.toOrderHom k)⟩ := by
    intro c
    let hx := X.exists_nonDegenerate c.2.1.1
    let hy := Y.exists_nonDegenerate c.2.1.2
    refine ⟨Classical.choose hx, Classical.choose hy,
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hx))),
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hy))),
      Classical.choose (Classical.choose_spec hx),
      Classical.choose (Classical.choose_spec hy),
      Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hx))),
      Classical.choose_spec
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hy))),
      rfl⟩
  obtain ⟨p₁, q₁, x₁, y₁, ex₁, ey₁, hxeq₁, hyeq₁, henc₁⟩ := hspec c₁
  obtain ⟨p₂, q₂, x₂, y₂, ex₂, ey₂, hxeq₂, hyeq₂, henc₂⟩ := hspec c₂
  rw [henc₁, henc₂] at heq
  have hinj₁ := prod_nonDegenerate_maps_injective c₁.2 ex₁ ey₁ x₁.1 y₁.1 hxeq₁ hyeq₁
  have hinj₂ := prod_nonDegenerate_maps_injective c₂.2 ex₂ ey₂ x₂.1 y₂.1 hxeq₂ hyeq₂
  have hcx : (⟨p₁, x₁⟩ : Σ p, X.nonDegenerate p) = ⟨p₂, x₂⟩ := congrArg Sigma.fst heq
  cases hcx
  have hrest := eq_of_heq (Sigma.mk.inj heq).2
  have hcy : (⟨q₁, y₁⟩ : Σ q, Y.nonDegenerate q) = ⟨q₂, y₂⟩ := congrArg Sigma.fst hrest
  cases hcy
  have himg : Finset.univ.image (fun k ↦ (ex₁.toOrderHom k, ey₁.toOrderHom k)) =
      Finset.univ.image (fun k ↦ (ex₂.toOrderHom k, ey₂.toOrderHom k)) :=
    eq_of_heq (Sigma.mk.inj hrest).2
  have hdim : c₁.1 = c₂.1 := by
    have hcard := congrArg Finset.card himg
    rw [Finset.card_image_of_injective _ hinj₁, Finset.card_image_of_injective _ hinj₂,
      Finset.card_fin, Finset.card_fin] at hcard
    simpa only [SimplexCategory.len_mk, add_left_inj] using hcard
  rcases c₁ with ⟨n₁, ⟨⟨a₁, b₁⟩, hnd₁⟩⟩
  rcases c₂ with ⟨n₂, ⟨⟨a₂, b₂⟩, hnd₂⟩⟩
  dsimp only at hdim ex₁ ey₁ ex₂ ey₂ hxeq₁ hyeq₁ hxeq₂ hyeq₂ hinj₁ hinj₂ himg
  subst hdim
  have hlex₁ : StrictMono (fun k ↦ toLex (ex₁.toOrderHom k, ey₁.toOrderHom k)) :=
    (Prod.Lex.toLex_mono.comp
      (ex₁.toOrderHom.prod ey₁.toOrderHom).monotone).strictMono_of_injective
        (toLex.injective.comp hinj₁)
  have hlex₂ : StrictMono (fun k ↦ toLex (ex₂.toOrderHom k, ey₂.toOrderHom k)) :=
    (Prod.Lex.toLex_mono.comp
      (ex₂.toOrderHom.prod ey₂.toOrderHom).monotone).strictMono_of_injective
        (toLex.injective.comp hinj₂)
  have hrange : Set.range (fun k ↦ toLex (ex₁.toOrderHom k, ey₁.toOrderHom k)) =
      Set.range (fun k ↦ toLex (ex₂.toOrderHom k, ey₂.toOrderHom k)) := by
    have h1 : Set.range (fun k ↦ (ex₁.toOrderHom k, ey₁.toOrderHom k)) =
        Set.range (fun k ↦ (ex₂.toOrderHom k, ey₂.toOrderHom k)) := by
      simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
        congrArg (fun s : Finset (Fin (p₁ + 1) × Fin (q₁ + 1)) ↦
          (s : Set (Fin (p₁ + 1) × Fin (q₁ + 1)))) himg
    change Set.range (toLex ∘ fun k ↦ (ex₁.toOrderHom k, ey₁.toOrderHom k)) =
      Set.range (toLex ∘ fun k ↦ (ex₂.toOrderHom k, ey₂.toOrderHom k))
    rw [Set.range_comp, Set.range_comp, h1]
  have hfeq := (StrictMono.range_inj_of_wellFoundedLT hlex₁ hlex₂).1 hrange
  have hex_eq : ex₁ = ex₂ := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
    exact (Prod.mk.inj (toLex.injective (congrFun hfeq k))).1
  have hey_eq : ey₁ = ey₂ := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext k
    exact (Prod.mk.inj (toLex.injective (congrFun hfeq k))).2
  have ha : a₁ = a₂ := hxeq₁.trans (hex_eq ▸ hxeq₂.symm)
  have hb : b₁ = b₂ := hyeq₁.trans (hey_eq ▸ hyeq₂.symm)
  subst ha
  subst hb
  rfl

/-- If `X` and `Y` have finitely many nondegenerate simplices, then so does any pullback
`pullback f g`. -/
lemma finite_nonDegenerate_pullback {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [Finite (Σ n : ℕ, X.nonDegenerate n)] [Finite (Σ n : ℕ, Y.nonDegenerate n)] :
    Finite (Σ n : ℕ, (pullback f g).nonDegenerate n) := by
  have hprod : Finite (Σ n : ℕ, (X ⊗ Y).nonDegenerate n) := finite_nonDegenerate_prod X Y
  let i : pullback f g ⟶ X ⊗ Y := lift (pullback.fst f g) (pullback.snd f g)
  have hi_mono : Mono i := by
    constructor
    intro W h₁ h₂ h
    apply pullback.hom_ext
    · have := congrArg (· ≫ fst X Y) h; simpa [i] using this
    · have := congrArg (· ≫ snd X Y) h; simpa [i] using this
  have hmap_nd : ∀ {n : ℕ} (x : (pullback f g).nonDegenerate n),
      i.app (op ⦋n⦌) x.1 ∈ (X ⊗ Y).nonDegenerate n := by
    intro n x
    rw [mem_nonDegenerate_iff_notMem_degenerate]
    rintro ⟨m, hm, φ, y, hy⟩
    have hφ_epi : Epi (Limits.factorThruImage φ) := inferInstance
    obtain ⟨⟨hs⟩⟩ := isSplitEpi_of_epi (Limits.factorThruImage φ)
    have hmem_range : (X ⊗ Y).map (Limits.image.ι φ).op y ∈
        Set.range (i.app (op (Limits.image φ))) := by
      have h1 : (X ⊗ Y).map (Limits.factorThruImage φ).op ((X ⊗ Y).map (Limits.image.ι φ).op y) =
          i.app (op ⦋n⦌) x.1 := by
        rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
          Limits.image.fac, hy]
      refine ⟨(pullback f g).map hs.section_.op x.1, ?_⟩
      rw [NatTrans.naturality_apply i hs.section_.op, ← h1, ← ConcreteCategory.comp_apply,
        ← CategoryTheory.Functor.map_comp, ← op_comp, hs.id, op_id,
        CategoryTheory.Functor.map_id, types_id_apply]
    obtain ⟨w, hw⟩ := hmem_range
    have hi_inj : Function.Injective (i.app (op ⦋n⦌)) :=
      (CategoryTheory.mono_iff_injective (i.app (op ⦋n⦌))).1 inferInstance
    have hx_eq : (pullback f g).map (Limits.factorThruImage φ).op w = x.1 := by
      apply hi_inj
      rw [NatTrans.naturality_apply i (Limits.factorThruImage φ).op, hw,
        ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
        Limits.image.fac, hy]
    have hlt : (Limits.image φ).len < n :=
      lt_of_le_of_lt (SimplexCategory.len_le_of_mono (Limits.image.ι φ)) hm
    exact (mem_nonDegenerate_iff_notMem_degenerate _ _).1 x.2
      ⟨(Limits.image φ).len, hlt, Limits.factorThruImage φ, w, hx_eq⟩
  refine @Finite.of_injective _ _ hprod
    (fun c : Σ n : ℕ, (pullback f g).nonDegenerate n ↦
      ⟨c.1, ⟨i.app (op ⦋c.1⦌) c.2.1, hmap_nd c.2⟩⟩) ?_
  rintro ⟨n₁, ⟨x₁, hx₁⟩⟩ ⟨n₂, ⟨x₂, hx₂⟩⟩ h
  dsimp only at h
  have hn : n₁ = n₂ := congrArg Sigma.fst h
  subst hn
  have hval : i.app (op ⦋n₁⦌) x₁ = i.app (op ⦋n₁⦌) x₂ :=
    congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
  have hi_inj : Function.Injective (i.app (op ⦋n₁⦌)) :=
    (CategoryTheory.mono_iff_injective (i.app (op ⦋n₁⦌))).1 inferInstance
  have hx : x₁ = x₂ := hi_inj hval
  subst hx
  rfl

/-- If `K` has finitely many nondegenerate simplices, then `|K|` is compact. -/
theorem compactSpace_toTop_of_finite (K : SSet.{u}) [Finite (Σ n : ℕ, K.nonDegenerate n)] :
    CompactSpace |K| := by
  let cover : (Σ c : Σ n : ℕ, K.nonDegenerate n, StdSimplex ℝ (Fin (c.1 + 1))) → |K| :=
    fun p ↦ toTopObjMk p.1.2.1 p.2
  have hcont : Continuous cover := continuous_sigma fun c ↦ continuous_toTopObjMk c.2.1
  have hsurj : Function.Surjective cover := by
    intro z
    rcases h : toTopNormalForm K z with ⟨n, y, ⟨w, hw⟩⟩
    refine ⟨⟨⟨n, y⟩, w⟩, ?_⟩
    rw [← (toTopNormalForm K).symm_apply_apply z, h, toTopNormalForm_symm_apply]
  have hcomp_dom : CompactSpace (Σ c : Σ n : ℕ, K.nonDegenerate n,
      StdSimplex ℝ (Fin (c.1 + 1))) := inferInstance
  rw [← isCompact_univ_iff, ← hsurj.range_eq, ← Set.image_univ]
  exact isCompact_univ.image hcont

/-- If `X` and `Y` are finite simplicial sets whose geometric realizations are Hausdorff, then
`|pullback f g|` is homeomorphic to the topological pullback `|X| ×_{|Z|} |Y|`. -/
noncomputable def toTopPullbackHomeoOfFinite {X Y Z : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)
    [Finite (Σ n : ℕ, X.nonDegenerate n)] [Finite (Σ n : ℕ, Y.nonDegenerate n)]
    [T2Space |X|] [T2Space |Y|] :
    |pullback f g| ≃ₜ { p : |X| × |Y| // toTop.map f p.1 = toTop.map g p.2 } := by
  have hfin : Finite (Σ n : ℕ, (pullback f g).nonDegenerate n) :=
    finite_nonDegenerate_pullback f g
  have hcomp : CompactSpace |pullback f g| := @compactSpace_toTop_of_finite (pullback f g) hfin
  let e : |pullback f g| ≃ { p : |X| × |Y| // toTop.map f p.1 = toTop.map g p.2 } :=
    Equiv.ofBijective _ (toTop_pullback_bijective f g)
  have hcont : Continuous e :=
    Continuous.subtype_mk
      ((toTop.map (pullback.fst f g)).hom.continuous.prodMk
        (toTop.map (pullback.snd f g)).hom.continuous) _
  exact @Continuous.homeoOfEquivCompactToT2 _ _ _ _ hcomp inferInstance e hcont

end PullbackBijection

end SSet

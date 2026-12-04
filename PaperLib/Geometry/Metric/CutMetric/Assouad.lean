module

public import PaperLib.Geometry.Metric.CutMetric.Defs

/-!
# Assouad's Cut-Cone Criterion and the Bandelt--Chepoi--Laurent Coloring Theorem

This module proves the fundamental characterizations of finite-dimensional rectilinear ($\ell_1$)
embeddability in terms of cut decompositions and the nesting hypergraph:

- **Assouad's cut-cone criterion**
  (`PaperLib.Metric.isRectilinearEmbeddable_of_hasCutDecomposition_card`,
  `PaperLib.Metric.exists_cutDecomposition_of_isometry_real`,
  `PaperLib.Metric.isRectilinearEmbeddable_iff_inCutCone`):
  a finite pseudometric space embeds isometrically into `PiLp 1 (fun _ : Fin m ↦ ℝ)` for some
  `m : ℕ` if and only if its metric lies in the cut cone (`PaperLib.Metric.InCutCone X`), via
  coordinate level sets `{x | f x ≤ v_j}`.
- **Bandelt--Chepoi--Laurent chain-orientation and coloring theorem**
  (`PaperLib.Metric.exists_isometry_real_of_compatible_no_asteroid`,
  `PaperLib.Metric.isRectilinearEmbeddable_of_isProperColoring_nestingHypergraph`,
  `PaperLib.Metric.isRectilinearEmbeddable_iff_exists_cutDecomposition_colorable`,
  `PaperLib.Metric.l1Dim_le_of_isProperColoring_nestingHypergraph`,
  `PaperLib.Metric.l1Dim_eq_iInf_cutDecomposition`):
  any finite cut family without incompatible pairs or asteroid triplets admits a linear chain
  orientation and embeds in `ℝ`, and a finite metric space embeds in `ℝ^m_1` if and only if it
  admits a positive cut decomposition whose nesting hypergraph is `m`-colorable.
- **Concrete witnesses**: non-uniqueness of cut decompositions and nesting chromatic numbers on the
  unit equilateral `4`-point metric space (`K₄`), together with the `m = 0` pseudometric edge-case
  separation witness on `Bool`.

## Main results

- `PaperLib.Metric.isRectilinearEmbeddable_of_hasCutDecomposition_card`
- `PaperLib.Metric.exists_cutDecomposition_of_isometry_real`
- `PaperLib.Metric.isRectilinearEmbeddable_iff_inCutCone`
- `PaperLib.Metric.exists_isometry_real_of_compatible_no_asteroid`
- `PaperLib.Metric.isRectilinearEmbeddable_of_isProperColoring_nestingHypergraph`
- `PaperLib.Metric.isRectilinearEmbeddable_iff_exists_cutDecomposition_colorable_of_pos`
- `PaperLib.Metric.isRectilinearEmbeddable_iff_exists_cutDecomposition_colorable`
- `PaperLib.Metric.l1Dim_le_of_isProperColoring_nestingHypergraph`
- `PaperLib.Metric.l1Dim_eq_iInf_cutDecomposition`
- `PaperLib.Metric.l1Dim_eq_iInf_cutDecomposition_of_exists_dist_pos`

## References

- Michel Marie Deza and Monique Laurent, *Geometry of Cuts and Metrics*, Algorithms and
  Combinatorics 15, Springer, Berlin, 1997, `doi:10.1007/978-3-642-04295-9`.
- David Avis and Michel Deza, *The cut cone, $L^1$ embeddability, complexity, and multicommodity
  flows*, Networks 21 (1991), 595--617, `doi:10.1002/net.3230210602`.
- Michel Deza and Monique Laurent, *Facets for the cut cone I*, Mathematical Programming 56
  (1992), 121--160, `doi:10.1007/BF01580897`.
- Jiří Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer,
  New York, 2002, `doi:10.1007/978-1-4613-0039-7`.
-/

public section

open scoped BigOperators

namespace PaperLib.Metric

section Assouad

private lemma abs_ite_eq_mul_cutDist {X : Type*} {c : Cut X} {S : Set X} (hS : S ∈ c)
    {w : ℝ} (hw : 0 ≤ w) (x y : X) [Decidable (x ∈ S)] [Decidable (y ∈ S)] :
    |(if x ∈ S then w else 0) - (if y ∈ S then w else 0)| = w * c.cutDist x y := by
  classical
  rw [c.eq_mk'_of_mem hS, Cut.cutDist_mk']
  split_ifs <;> simp_all [abs_of_nonneg hw]

/-- If `(C, w)` is a positive cut decomposition of a pseudometric space `X`, then `X` embeds
isometrically into the rectilinear space `PiLp 1 (fun _ : Fin C.card ↦ ℝ)`. -/
theorem isRectilinearEmbeddable_of_hasCutDecomposition_card {X : Type*} [PseudoMetricSpace X]
    {C : Finset (Cut X)} {w : Cut X → ℝ} (h : HasCutDecomposition X C w) :
    IsRectilinearEmbeddable X C.card := by
  classical
  rw [isRectilinearEmbeddable_iff]
  let e : Fin C.card ≃ C := C.equivFin.symm
  let side : Cut X → Set X := fun c ↦ c.sides.out.1
  refine ⟨fun x ↦ WithLp.toLp 1 (fun i ↦ if x ∈ side (e i).1 then w (e i).1 else 0),
    isometry_iff_dist_eq.mpr fun x y ↦ ?_⟩
  rw [PiLp.dist_eq_of_L1]
  have hterm : ∀ i : Fin C.card,
      dist (WithLp.toLp 1 (fun i ↦ if x ∈ side (e i).1 then w (e i).1 else 0) i)
        (WithLp.toLp 1 (fun i ↦ if y ∈ side (e i).1 then w (e i).1 else 0) i) =
        w (e i).1 * (e i).1.cutDist x y := fun i ↦ by
    rw [PiLp.toLp_apply, PiLp.toLp_apply, Real.dist_eq]
    exact abs_ite_eq_mul_cutDist (Sym2.out_fst_mem (e i).1.sides) (h.pos_of_mem (e i).2).le x y
  simp_rw [hterm]
  calc
    ∑ i : Fin C.card, w (e i).1 * (e i).1.cutDist x y
        = ∑ c : C, w c.1 * c.1.cutDist x y :=
          Fintype.sum_equiv e _ (fun c ↦ w c.1 * c.1.cutDist x y) fun _ ↦ rfl
    _ = ∑ c ∈ C, w c * c.cutDist x y := Finset.sum_coe_sort C fun c ↦ w c * c.cutDist x y
    _ = cutSumDist C w x y := (cutSumDist_def C w x y).symm
    _ = dist x y := (h.dist_eq x y).symm

private lemma not_incompatible_of_chain {X : Type*} {C : Finset (Cut X)} (S : Cut X → Set X)
    (hmem : ∀ c ∈ C, S c ∈ c)
    (hchain : ∀ c₁ ∈ C, ∀ c₂ ∈ C, S c₁ ⊆ S c₂ ∨ S c₂ ⊆ S c₁) :
    ∀ c₁ ∈ C, ∀ c₂ ∈ C, ¬ c₁.Incompatible c₂ := by
  intro c₁ hc₁ c₂ hc₂
  rcases hchain c₁ hc₁ c₂ hc₂ with h12 | h21
  · exact Cut.not_incompatible_iff_exists_subset.mpr ⟨S c₁, hmem c₁ hc₁, S c₂, hmem c₂ hc₂, h12⟩
  · intro hinc
    exact (Cut.not_incompatible_iff_exists_subset.mpr
      ⟨S c₂, hmem c₂ hc₂, S c₁, hmem c₁ hc₁, h21⟩) hinc.symm

private lemma not_isAsteroidTriplet_of_sandwich {X : Type*} {c₁ c₂ c₃ : Cut X}
    {S₁ S₂ S₃ : Set X} (h₁ : S₁ ∈ c₁) (h₂ : S₂ ∈ c₂) (h₃ : S₃ ∈ c₃)
    (h12 : S₁ ⊆ S₂) (h23 : S₂ ⊆ S₃) : ¬ Cut.IsAsteroidTriplet c₁ c₂ c₃ := by
  intro hat
  rcases (Cut.isAsteroidTriplet_iff c₁ c₂ c₃).mp hat with
    ⟨-, -, -, T₁, m₁, T₂, m₂, T₃, m₃, d₁₂, d₂₃, d₁₃⟩
  rcases c₂.eq_or_eq_compl_of_mem h₂ m₂ with rfl | hT₂
  · rcases c₁.eq_or_eq_compl_of_mem h₁ m₁ with rfl | hT₁
    · exact (c₁.nonempty_of_mem_cut h₁).ne_empty (_root_.disjoint_self.mp (d₁₂.mono_right h12))
    · obtain ⟨z, hz⟩ := c₃.nonempty_of_mem_cut m₃
      have hz12 : z ∈ T₁ ∪ T₂ := by
        by_cases hx : z ∈ S₁
        · exact Or.inr (h12 hx)
        · exact Or.inl (hT₁ ▸ hx)
      rcases hz12 with h1 | h2
      · exact Set.disjoint_left.mp d₁₃ h1 hz
      · exact Set.disjoint_left.mp d₂₃ h2 hz
  · rcases c₃.eq_or_eq_compl_of_mem h₃ m₃ with rfl | hT₃
    · obtain ⟨z, hz⟩ := c₁.nonempty_of_mem_cut m₁
      have hz23 : z ∈ T₂ ∪ T₃ := by
        by_cases hx : z ∈ S₂
        · exact Or.inr (h23 hx)
        · exact Or.inl (hT₂ ▸ hx)
      rcases hz23 with h2 | h3
      · exact Set.disjoint_left.mp d₁₂ hz h2
      · exact Set.disjoint_left.mp d₁₃ hz h3
    · have hsub : S₃ᶜ ⊆ T₂ := hT₂ ▸ Set.compl_subset_compl.mpr h23
      have hdisj : Disjoint T₂ (S₃ᶜ) := hT₃ ▸ d₂₃
      exact (c₃.nonempty_of_mem_cut m₃).ne_empty
        (hT₃ ▸ _root_.disjoint_self.mp (hdisj.mono_left hsub))

private lemma not_isAsteroidTriplet_of_chain {X : Type*} {C : Finset (Cut X)} (S : Cut X → Set X)
    (hmem : ∀ c ∈ C, S c ∈ c)
    (hchain : ∀ c₁ ∈ C, ∀ c₂ ∈ C, S c₁ ⊆ S c₂ ∨ S c₂ ⊆ S c₁) :
    ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ c₃ ∈ C, ¬ Cut.IsAsteroidTriplet c₁ c₂ c₃ := by
  intro c₁ hc₁ c₂ hc₂ c₃ hc₃ hat
  rcases hchain c₁ hc₁ c₂ hc₂ with h12 | h21 <;>
    rcases hchain c₂ hc₂ c₃ hc₃ with h23 | h32 <;>
    rcases hchain c₁ hc₁ c₃ hc₃ with h13 | h31
  · exact not_isAsteroidTriplet_of_sandwich (hmem c₁ hc₁) (hmem c₂ hc₂) (hmem c₃ hc₃) h12 h23 hat
  · exact not_isAsteroidTriplet_of_sandwich (hmem c₁ hc₁) (hmem c₂ hc₂) (hmem c₃ hc₃) h12 h23 hat
  · exact not_isAsteroidTriplet_of_sandwich (hmem c₁ hc₁) (hmem c₃ hc₃) (hmem c₂ hc₂)
      h13 h32 hat.swap_right
  · exact not_isAsteroidTriplet_of_sandwich (hmem c₃ hc₃) (hmem c₁ hc₁) (hmem c₂ hc₂)
      h31 h12 hat.cycle.cycle
  · exact not_isAsteroidTriplet_of_sandwich (hmem c₂ hc₂) (hmem c₁ hc₁) (hmem c₃ hc₃)
      h21 h13 hat.swap_left
  · exact not_isAsteroidTriplet_of_sandwich (hmem c₂ hc₂) (hmem c₃ hc₃) (hmem c₁ hc₁)
      h23 h31 hat.cycle
  · exact not_isAsteroidTriplet_of_sandwich (hmem c₃ hc₃) (hmem c₂ hc₂) (hmem c₁ hc₁)
      h32 h21 hat.symm_outer
  · exact not_isAsteroidTriplet_of_sandwich (hmem c₃ hc₃) (hmem c₂ hc₂) (hmem c₁ hc₁)
      h32 h21 hat.symm_outer

private lemma sum_Ico_sub_seq (seq : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (seq (k + 1) - seq k) = seq b - seq a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih]
    ring

private lemma cut_level_set_injective {X : Type*} {n : ℕ} (v : Fin (n + 1) ↪o ℝ)
    (f : X → ℝ) (hmem : ∀ i : Fin (n + 1), ∃ x : X, f x = v i) :
    ∀ j₁ j₂ : Fin n, j₁ < j₂ →
      {x : X | f x ≤ v j₁.castSucc} ≠ {x : X | f x ≤ v j₂.castSucc} ∧
        {x : X | f x ≤ v j₁.castSucc} ≠ ({x : X | f x ≤ v j₂.castSucc}ᶜ) := by
  intro j₁ j₂ hj
  have hlt : v j₁.castSucc < v j₂.castSucc :=
    v.strictMono (Fin.castSucc_lt_castSucc_iff.mpr hj)
  have hsub : {x : X | f x ≤ v j₁.castSucc} ⊆ {x : X | f x ≤ v j₂.castSucc} :=
    fun _ hx ↦ le_trans hx hlt.le
  obtain ⟨x₁, hx₁⟩ := hmem j₁.castSucc
  obtain ⟨x₂, hx₂⟩ := hmem j₂.castSucc
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hmem2 : x₂ ∈ {x : X | f x ≤ v j₂.castSucc} := by simp [hx₂]
    rw [← heq] at hmem2
    simp only [Set.mem_ofPred_eq, hx₂] at hmem2
    exact absurd hmem2 hlt.not_ge
  · have hmem1 : x₁ ∈ {x : X | f x ≤ v j₁.castSucc} := by simp [hx₁]
    have hmem2 : x₁ ∈ {x : X | f x ≤ v j₂.castSucc} := hsub hmem1
    rw [heq] at hmem1
    exact hmem1 hmem2

/-- Given any real-valued function `f : X → ℝ` on a finite type `X`, the seminorm `|f x - f y|`
admits a positive cut decomposition `(C, w)` whose cuts have no incompatible pairs and no asteroid
triplets. -/
theorem exists_cutDecomposition_of_isometry_real {X : Type*} [Finite X] (f : X → ℝ) :
    ∃ (C : Finset (Cut X)) (w : Cut X → ℝ),
      (∀ c ∈ C, 0 < w c) ∧
      (∀ c₁ ∈ C, ∀ c₂ ∈ C, ¬ c₁.Incompatible c₂) ∧
      (∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ c₃ ∈ C, ¬ Cut.IsAsteroidTriplet c₁ c₂ c₃) ∧
      ∀ x y : X, |f x - f y| = cutSumDist C w x y := by
  classical
  have := Fintype.ofFinite X
  let V : Finset ℝ := Finset.univ.image f
  by_cases hV : V.card ≤ 1
  · refine ⟨∅, fun _ ↦ 0, by simp, by simp, by simp, fun x y ↦ ?_⟩
    have hfx : f x ∈ V := Finset.mem_image_of_mem f (Finset.mem_univ x)
    have hfy : f y ∈ V := Finset.mem_image_of_mem f (Finset.mem_univ y)
    rw [Finset.card_le_one.mp hV _ hfx _ hfy]
    simp
  · let n : ℕ := V.card - 1
    have hcard : V.card = n + 1 := by omega
    let v : Fin (n + 1) ↪o ℝ := V.orderEmbOfFin hcard
    have hv_mem : ∀ i : Fin (n + 1), ∃ x : X, f x = v i := by
      intro i
      have hiV : v i ∈ V := Finset.orderEmbOfFin_mem V hcard i
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hiV
      exact ⟨x, hx⟩
    let S : Fin n → Set X := fun j ↦ {x : X | f x ≤ v j.castSucc}
    have hS : ∀ j : Fin n, (S j).Nonempty := fun j ↦ by
      obtain ⟨x, hx⟩ := hv_mem j.castSucc
      exact ⟨x, by simp [S, hx]⟩
    have hSc : ∀ j : Fin n, (S j)ᶜ.Nonempty := fun j ↦ by
      obtain ⟨y, hy⟩ := hv_mem (Fin.last n)
      exact ⟨y, by simp [S, hy]⟩
    let cut : Fin n → Cut X := fun j ↦ Cut.mk' (S j) (hS j) (hSc j)
    let wt : Fin n → ℝ := fun j ↦ v j.succ - v j.castSucc
    have hwt_pos : ∀ j : Fin n, 0 < wt j := fun j ↦
      sub_pos.mpr (v.strictMono j.castSucc_lt_succ)
    have hcut_inj : Function.Injective cut := by
      intro j₁ j₂ heq
      rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
      · have hne := cut_level_set_injective v f hv_mem j₁ j₂ hlt
        exfalso
        rcases Cut.mk'_eq_mk'_iff.mp heq with h1 | h2
        · exact hne.1 h1
        · exact hne.2 h2
      · rfl
      · have hne := cut_level_set_injective v f hv_mem j₂ j₁ hgt
        exfalso
        rcases Cut.mk'_eq_mk'_iff.mp heq.symm with h1 | h2
        · exact hne.1 h1
        · exact hne.2 h2
    let C : Finset (Cut X) := Finset.univ.image cut
    let w : Cut X → ℝ := fun c ↦ if h : ∃ j : Fin n, cut j = c then wt (Classical.choose h) else 0
    have hw_cut : ∀ j : Fin n, w (cut j) = wt j := fun j ↦ by
      have hex : ∃ k : Fin n, cut k = cut j := ⟨j, rfl⟩
      simp only [w, dite_eq_left hex]
      rw [hcut_inj (Classical.choose_spec hex)]
    let side : Cut X → Set X := fun c ↦
      if h : ∃ j : Fin n, cut j = c then S (Classical.choose h) else Set.univ
    have hside_mem : ∀ c ∈ C, side c ∈ c := by
      intro c hc
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hc
      have hex : ∃ k : Fin n, cut k = c := ⟨j, hj⟩
      simp only [side, dite_eq_left hex]
      have hmem0 : S (Classical.choose hex) ∈ cut (Classical.choose hex) :=
        Cut.mem_mk'_iff.mpr (Or.inl rfl)
      rwa [Classical.choose_spec hex] at hmem0
    have hchain : ∀ c₁ ∈ C, ∀ c₂ ∈ C, side c₁ ⊆ side c₂ ∨ side c₂ ⊆ side c₁ := by
      intro c₁ hc₁ c₂ hc₂
      obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.mp hc₁
      obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.mp hc₂
      have hex₁ : ∃ k : Fin n, cut k = cut j₁ := ⟨j₁, rfl⟩
      have hex₂ : ∃ k : Fin n, cut k = cut j₂ := ⟨j₂, rfl⟩
      simp only [side, dite_eq_left hex₁, dite_eq_left hex₂]
      rw [hcut_inj (Classical.choose_spec hex₁), hcut_inj (Classical.choose_spec hex₂)]
      rcases le_total j₁ j₂ with h12 | h21
      · left
        intro x hx
        exact le_trans hx (v.monotone (Fin.castSucc_le_castSucc_iff.mpr h12))
      · right
        intro x hx
        exact le_trans hx (v.monotone (Fin.castSucc_le_castSucc_iff.mpr h21))
    refine ⟨C, w, ?_, not_incompatible_of_chain side hside_mem hchain,
      not_isAsteroidTriplet_of_chain side hside_mem hchain, ?_⟩
    · intro c hc
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hc
      rw [hw_cut j]
      exact hwt_pos j
    · have hsum_le : ∀ x y : X, f x ≤ f y → cutSumDist C w x y = f y - f x := by
        intro x y hxy
        have hfx_range : f x ∈ Set.range v := by
          rw [Finset.range_orderEmbOfFin V hcard]
          exact Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ x))
        have hfy_range : f y ∈ Set.range v := by
          rw [Finset.range_orderEmbOfFin V hcard]
          exact Finset.mem_coe.mpr (Finset.mem_image_of_mem f (Finset.mem_univ y))
        obtain ⟨a, ha⟩ := hfx_range
        obtain ⟨b, hb⟩ := hfy_range
        have hab : a ≤ b := v.le_iff_le.mp (ha.trans_le (hxy.trans hb.symm.le))
        let seq : ℕ → ℝ := fun k ↦ if hk : k < n + 1 then v ⟨k, hk⟩ else 0
        have hsum_eq : cutSumDist C w x y =
            ∑ j : Fin n, (if a.1 ≤ j.1 ∧ j.1 < b.1 then seq (j.1 + 1) - seq j.1 else 0) := by
          rw [cutSumDist_def, Finset.sum_image (fun j₁ _ j₂ _ h ↦ hcut_inj h)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hw_cut j, Cut.cutDist_mk']
          have hxS : x ∈ S j ↔ a.1 ≤ j.1 := by
            simp only [S, Set.mem_ofPred_eq, ← ha, v.le_iff_le, Fin.le_def, Fin.val_castSucc]
          have hyS : y ∈ S j ↔ b.1 ≤ j.1 := by
            simp only [S, Set.mem_ofPred_eq, ← hb, v.le_iff_le, Fin.le_def, Fin.val_castSucc]
          have hwt_seq : wt j = seq (j.1 + 1) - seq j.1 := by
            have hj1 : j.1 + 1 < n + 1 := Nat.succ_lt_succ j.isLt
            have hj0 : j.1 < n + 1 := Nat.lt_succ_of_lt j.isLt
            simp only [wt, seq, dite_eq_left hj1, dite_eq_left hj0]
            rfl
          rw [hwt_seq]
          have hcond : ¬ (x ∈ S j ↔ y ∈ S j) ↔ a.1 ≤ j.1 ∧ j.1 < b.1 := by
            rw [hxS, hyS]
            have : a.1 ≤ b.1 := hab
            omega
          by_cases hxyS : x ∈ S j ↔ y ∈ S j
          · have hfalse : ¬ (a.1 ≤ j.1 ∧ j.1 < b.1) := fun h ↦ hcond.mpr h hxyS
            simp [hxyS, hfalse]
          · have htrue : a.1 ≤ j.1 ∧ j.1 < b.1 := hcond.mp hxyS
            simp [hxyS, htrue]
        rw [hsum_eq, Fin.sum_univ_eq_sum_range (fun k ↦
            if a.1 ≤ k ∧ k < b.1 then seq (k + 1) - seq k else 0) n,
          ← Finset.sum_filter]
        have hfilt : (Finset.range n).filter (fun k ↦ a.1 ≤ k ∧ k < b.1) = Finset.Ico a.1 b.1 := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
          have := b.isLt
          omega
        rw [hfilt, sum_Ico_sub_seq seq hab]
        simp only [seq, dite_eq_left b.isLt, dite_eq_left a.isLt, Fin.eta, ha, hb]
      intro x y
      rcases le_total (f x) (f y) with hxy | hyx
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy), hsum_le x y hxy]
      · rw [abs_of_nonneg (sub_nonneg.mpr hyx), cutSumDist_comm, hsum_le y x hyx]

private lemma exists_cutDecomposition_sum_of_dist_eq_sum_abs {X : Type*} [PseudoMetricSpace X]
    [Finite X] {m : ℕ} (f : X → Fin m → ℝ)
    (hf : ∀ x y : X, dist x y = ∑ k : Fin m, |f x k - f y k|) :
    ∃ (C : Finset (Cut X)) (w : Cut X → ℝ) (Ck : Fin m → Finset (Cut X)),
      HasCutDecomposition X C w ∧
      (∀ c ∈ C, ∃ k : Fin m, c ∈ Ck k) ∧
      (∀ k : Fin m, ∀ c₁ ∈ Ck k, ∀ c₂ ∈ Ck k, ¬ c₁.Incompatible c₂) ∧
      (∀ k : Fin m, ∀ c₁ ∈ Ck k, ∀ c₂ ∈ Ck k, ∀ c₃ ∈ Ck k, ¬ Cut.IsAsteroidTriplet c₁ c₂ c₃) := by
  classical
  have hcoord : ∀ k : Fin m,
      ∃ (Ck : Finset (Cut X)) (wk : Cut X → ℝ),
        (∀ c ∈ Ck, 0 < wk c) ∧
        (∀ c₁ ∈ Ck, ∀ c₂ ∈ Ck, ¬ c₁.Incompatible c₂) ∧
        (∀ c₁ ∈ Ck, ∀ c₂ ∈ Ck, ∀ c₃ ∈ Ck, ¬ Cut.IsAsteroidTriplet c₁ c₂ c₃) ∧
        ∀ x y : X, |f x k - f y k| = cutSumDist Ck wk x y :=
    fun k ↦ exists_cutDecomposition_of_isometry_real (fun x ↦ f x k)
  let Ck : Fin m → Finset (Cut X) := fun k ↦ Classical.choose (hcoord k)
  let wk : Fin m → Cut X → ℝ := fun k ↦ Classical.choose (Classical.choose_spec (hcoord k))
  have hspec : ∀ k : Fin m,
      (∀ c ∈ Ck k, 0 < wk k c) ∧
      (∀ c₁ ∈ Ck k, ∀ c₂ ∈ Ck k, ¬ c₁.Incompatible c₂) ∧
      (∀ c₁ ∈ Ck k, ∀ c₂ ∈ Ck k, ∀ c₃ ∈ Ck k, ¬ Cut.IsAsteroidTriplet c₁ c₂ c₃) ∧
      ∀ x y : X, |f x k - f y k| = cutSumDist (Ck k) (wk k) x y :=
    fun k ↦ Classical.choose_spec (Classical.choose_spec (hcoord k))
  let C : Finset (Cut X) := Finset.univ.biUnion Ck
  let w : Cut X → ℝ := fun c ↦ ∑ k : Fin m, if c ∈ Ck k then wk k c else 0
  refine ⟨C, w, Ck, ?_, ?_, fun k ↦ (hspec k).2.1, fun k ↦ (hspec k).2.2.1⟩
  · rw [hasCutDecomposition_iff]
    refine ⟨?_, ?_⟩
    · intro c hc
      obtain ⟨k, -, hck⟩ := Finset.mem_biUnion.mp hc
      have hterm_nonneg : ∀ j : Fin m, 0 ≤ if c ∈ Ck j then wk j c else 0 := fun j ↦ by
        split_ifs with hcj
        · exact (hspec j).1 c hcj |>.le
        · exact le_rfl
      have hk_pos : 0 < if c ∈ Ck k then wk k c else 0 := by
        rw [ite_eq_left hck]
        exact (hspec k).1 c hck
      exact Finset.sum_pos' (fun j _ ↦ hterm_nonneg j) ⟨k, Finset.mem_univ k, hk_pos⟩
    · intro x y
      rw [hf x y, cutSumDist_def]
      simp_rw [(hspec _).2.2.2 x y, cutSumDist_def]
      calc
        ∑ k : Fin m, ∑ c ∈ Ck k, wk k c * c.cutDist x y
            = ∑ k : Fin m, ∑ c ∈ C, (if c ∈ Ck k then wk k c * c.cutDist x y else 0) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext c
              simp only [C, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
              exact ⟨fun h ↦ ⟨⟨k, h⟩, h⟩, fun h ↦ h.2⟩
        _ = ∑ c ∈ C, ∑ k : Fin m, (if c ∈ Ck k then wk k c * c.cutDist x y else 0) :=
          Finset.sum_comm
        _ = ∑ c ∈ C, (∑ k : Fin m, if c ∈ Ck k then wk k c else 0) * c.cutDist x y := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          split_ifs <;> simp
  · intro c hc
    obtain ⟨k, -, hck⟩ := Finset.mem_biUnion.mp hc
    exact ⟨k, hck⟩

/-- **Assouad's cut-cone criterion.** A finite pseudometric space `X` embeds isometrically into
some finite-dimensional rectilinear space `PiLp 1 (fun _ : Fin m ↦ ℝ)` if and only if its
distance lies in the cut cone (`PaperLib.Metric.InCutCone X`). -/
theorem isRectilinearEmbeddable_iff_inCutCone {X : Type*} [PseudoMetricSpace X] [Finite X] :
    (∃ m : ℕ, IsRectilinearEmbeddable X m) ↔ InCutCone X := by
  constructor
  · rintro ⟨m, hm⟩
    rw [isRectilinearEmbeddable_iff] at hm
    obtain ⟨φ, hφ⟩ := hm
    have hdist : ∀ x y : X, dist x y = ∑ k : Fin m, |φ x k - φ y k| := fun x y ↦ by
      rw [← hφ.dist_eq x y, PiLp.dist_eq_of_L1]
      simp_rw [Real.dist_eq]
    obtain ⟨C, w, -, hdec, -⟩ :=
      exists_cutDecomposition_sum_of_dist_eq_sum_abs (fun x k ↦ φ x k) hdist
    exact inCutCone_iff.mpr ⟨C, w, hdec⟩
  · intro hin
    obtain ⟨C, w, hdec⟩ := inCutCone_iff.mp hin
    exact ⟨C.card, isRectilinearEmbeddable_of_hasCutDecomposition_card hdec⟩

end Assouad

section BandeltChepoiLaurent

/-- **Chain-orientation embedding lemma.** Any finite cut family `C : Finset (Cut X)` with
nonnegative weights `w`, no incompatible pairs, and no asteroid triplets admits a real-valued
function `g : X → ℝ` satisfying `|g x - g y| = cutSumDist C w x y` for all `x, y : X`. -/
theorem exists_isometry_real_of_compatible_no_asteroid {X : Type*} (C : Finset (Cut X))
    (w : Cut X → ℝ) (hw : ∀ c ∈ C, 0 ≤ w c)
    (hcomp : ∀ c₁ ∈ C, ∀ c₂ ∈ C, ¬ c₁.Incompatible c₂)
    (hast : ∀ c₁ ∈ C, ∀ c₂ ∈ C, ∀ c₃ ∈ C, ¬ Cut.IsAsteroidTriplet c₁ c₂ c₃) :
    ∃ g : X → ℝ, ∀ x y : X, |g x - g y| = cutSumDist C w x y := by
  classical
  by_cases hCne : C.Nonempty
  · let sides : Finset (Set X) := C.biUnion fun c ↦ c.sides.toFinset
    have hsides_ne : sides.Nonempty := by
      obtain ⟨c₀, hc₀⟩ := hCne
      obtain ⟨S₀, hS₀⟩ := c₀.exists_mem
      exact ⟨S₀, Finset.mem_biUnion.mpr ⟨c₀, hc₀, Sym2.mem_toFinset.mpr hS₀⟩⟩
    obtain ⟨M, hM_min⟩ := sides.exists_minimal hsides_ne
    have hM_mem : M ∈ sides := hM_min.prop
    obtain ⟨c₀, hc₀, hMc₀_raw⟩ := Finset.mem_biUnion.mp hM_mem
    have hMc₀ : M ∈ c₀ := Sym2.mem_toFinset.mp hMc₀_raw
    obtain ⟨x₀, hx₀M⟩ := c₀.nonempty_of_mem_cut hMc₀
    let A : Cut X → Set X := fun c ↦
      let S := c.sides.out.1
      if x₀ ∈ S then S else Sᶜ
    have hA_mem : ∀ c : Cut X, A c ∈ c := fun c ↦ by
      dsimp only [A]
      split_ifs
      · exact Sym2.out_fst_mem c.sides
      · exact c.compl_mem (Sym2.out_fst_mem c.sides)
    have hx₀_mem : ∀ c : Cut X, x₀ ∈ A c := fun c ↦ by
      dsimp only [A]
      split_ifs with hx
      · exact hx
      · exact hx
    have hM_sub : ∀ c ∈ C, M ⊆ A c := by
      intro c hc
      obtain ⟨U, hU, V, hV, hUV⟩ :=
        Cut.not_incompatible_iff_exists_subset.mp (hcomp c₀ hc₀ c hc)
      rcases c₀.eq_or_eq_compl_of_mem hMc₀ hU with rfl | rfl <;>
        rcases c.eq_or_eq_compl_of_mem (hA_mem c) hV with rfl | rfl
      · exact hUV
      · exfalso
        exact (hUV hx₀M) (hx₀_mem c)
      · exfalso
        have hsub : (A c)ᶜ ⊆ M := by
          intro x hx
          by_contra hxM
          exact hx (hUV hxM)
        have hc_sides : (A c)ᶜ ∈ sides :=
          Finset.mem_biUnion.mpr ⟨c, hc, Sym2.mem_toFinset.mpr (c.compl_mem (hA_mem c))⟩
        have heq : (A c)ᶜ = M := (hM_min.eq_of_ge hc_sides hsub).symm
        have hx₀_Ac : x₀ ∈ (A c)ᶜ := heq ▸ hx₀M
        exact hx₀_Ac (hx₀_mem c)
      · have hsub : A c ⊆ M := by
          intro x hx
          by_contra hxM
          exact hUV hxM hx
        have hc_sides : A c ∈ sides :=
          Finset.mem_biUnion.mpr ⟨c, hc, Sym2.mem_toFinset.mpr (hA_mem c)⟩
        have heq : A c = M := (hM_min.eq_of_ge hc_sides hsub).symm
        exact heq ▸ Set.Subset.rfl
    have hchain : ∀ c₁ ∈ C, ∀ c₂ ∈ C, A c₁ ⊆ A c₂ ∨ A c₂ ⊆ A c₁ := by
      intro c₁ hc₁ c₂ hc₂
      obtain ⟨T₁, hT₁, T₂, hT₂, hdisj⟩ :=
        Cut.not_incompatible_iff_exists_disjoint.mp (hcomp c₁ hc₁ c₂ hc₂)
      rcases c₁.eq_or_eq_compl_of_mem (hA_mem c₁) hT₁ with rfl | hT₁c <;>
        rcases c₂.eq_or_eq_compl_of_mem (hA_mem c₂) hT₂ with rfl | hT₂c
      · exfalso
        exact Set.disjoint_left.mp hdisj (hx₀_mem c₁) (hx₀_mem c₂)
      · left
        have hsub : A c₁ ⊆ (A c₂)ᶜᶜ := hT₂c ▸ hdisj.subset_compl_right
        simpa using hsub
      · right
        have hsub : A c₂ ⊆ (A c₁)ᶜᶜ := hT₁c ▸ hdisj.symm.subset_compl_right
        simpa using hsub
      · exfalso
        have hd01 : Disjoint M (A c₁)ᶜ := _root_.disjoint_compl_right.mono_left (hM_sub c₁ hc₁)
        have hd02 : Disjoint M (A c₂)ᶜ := _root_.disjoint_compl_right.mono_left (hM_sub c₂ hc₂)
        have hd12 : Disjoint (A c₁)ᶜ (A c₂)ᶜ := by rw [← hT₁c, ← hT₂c]; exact hdisj
        exact hast c₀ hc₀ c₁ hc₁ c₂ hc₂
          (Cut.isAsteroidTriplet_of_disjoint hMc₀ (c₁.compl_mem (hA_mem c₁))
            (c₂.compl_mem (hA_mem c₂)) hd01 hd12 hd02)
    let g : X → ℝ := fun x ↦ ∑ c ∈ C, if x ∈ A c then w c else 0
    have hdiff : ∀ x y : X, (∀ c ∈ C, y ∈ A c → x ∈ A c) → g x - g y = cutSumDist C w x y := by
      intro x y hmono
      rw [cutSumDist_def]
      dsimp only [g]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hcd : c.cutDist x y =
          @ite ℝ (x ∈ A c ↔ y ∈ A c) (Classical.propDecidable _) 0 1 := by
        conv_lhs => rw [c.eq_mk'_of_mem (hA_mem c)]
        exact Cut.cutDist_mk' _ _ _ x y
      rw [hcd]
      by_cases hx : x ∈ A c <;> by_cases hy : y ∈ A c
      · simp [hx, hy]
      · simp [hx, hy]
      · exact (hx (hmono c hc hy)).elim
      · simp [hx, hy]
    refine ⟨g, fun x y ↦ ?_⟩
    by_cases hxy : ∀ c ∈ C, y ∈ A c → x ∈ A c
    · rw [hdiff x y hxy, abs_of_nonneg (cutSumDist_nonneg hw x y)]
    · push Not at hxy
      obtain ⟨c₁, hc₁, hy₁, hx₁⟩ := hxy
      have hyx : ∀ c ∈ C, x ∈ A c → y ∈ A c := by
        intro c hc hx
        by_contra hy
        rcases hchain c₁ hc₁ c hc with h1 | h2
        · exact hy (h1 hy₁)
        · exact hx₁ (h2 hx)
      have hsub_ge : g y - g x = cutSumDist C w x y := by
        rw [cutSumDist_comm, hdiff y x hyx]
      rw [abs_sub_comm, hsub_ge, abs_of_nonneg (cutSumDist_nonneg hw x y)]
  · rw [Finset.not_nonempty_iff_eq_empty] at hCne
    subst hCne
    exact ⟨fun _ ↦ 0, by simp⟩

/-- **Bandelt--Chepoi--Laurent sufficiency.** If `(C, w)` is a positive cut decomposition of a
pseudometric space `X` and `col : Cut X → Fin m` is a proper coloring of `nestingHypergraph C`,
then `X` embeds isometrically into `PiLp 1 (fun _ : Fin m ↦ ℝ)`. -/
theorem isRectilinearEmbeddable_of_isProperColoring_nestingHypergraph {X : Type*}
    [PseudoMetricSpace X] {C : Finset (Cut X)} {w : Cut X → ℝ} {m : ℕ} {col : Cut X → Fin m}
    (hdec : HasCutDecomposition X C w)
    (hcol : (nestingHypergraph (C : Set (Cut X))).IsProperColoring col) :
    IsRectilinearEmbeddable X m := by
  classical
  have hcoord : ∀ k : Fin m, ∃ g : X → ℝ,
      ∀ x y : X, |g x - g y| = cutSumDist (C.filter (fun c ↦ col c = k)) w x y := by
    intro k
    refine exists_isometry_real_of_compatible_no_asteroid (C.filter (fun c ↦ col c = k)) w ?_ ?_ ?_
    · intro c hc
      exact (hdec.pos_of_mem (Finset.mem_filter.mp hc).1).le
    · intro c₁ hc₁ c₂ hc₂
      have h1 := Finset.mem_filter.mp hc₁
      have h2 := Finset.mem_filter.mp hc₂
      exact not_incompatible_of_isProperColoring_eq hcol h1.1 h2.1 (h1.2.trans h2.2.symm)
    · intro c₁ hc₁ c₂ hc₂ c₃ hc₃
      have h1 := Finset.mem_filter.mp hc₁
      have h2 := Finset.mem_filter.mp hc₂
      have h3 := Finset.mem_filter.mp hc₃
      exact not_isAsteroidTriplet_of_isProperColoring_eq hcol h1.1 h2.1 h3.1
        (h1.2.trans h2.2.symm) (h2.2.trans h3.2.symm)
  let g : Fin m → X → ℝ := fun k ↦ Classical.choose (hcoord k)
  have hg : ∀ k : Fin m, ∀ x y : X,
      |g k x - g k y| = cutSumDist (C.filter (fun c ↦ col c = k)) w x y :=
    fun k ↦ Classical.choose_spec (hcoord k)
  rw [isRectilinearEmbeddable_iff]
  refine ⟨fun x ↦ WithLp.toLp 1 (fun k ↦ g k x), isometry_iff_dist_eq.mpr fun x y ↦ ?_⟩
  rw [PiLp.dist_eq_of_L1]
  have hfib : ∑ k : Fin m, cutSumDist (C.filter (fun c ↦ col c = k)) w x y =
      cutSumDist C w x y := by
    simp_rw [cutSumDist_def]
    exact Finset.sum_fiberwise_of_maps_to (fun c _ ↦ Finset.mem_univ (col c))
      (fun c ↦ w c * c.cutDist x y)
  calc
    ∑ k : Fin m, dist (WithLp.toLp 1 (fun j ↦ g j x) k) (WithLp.toLp 1 (fun j ↦ g j y) k)
        = ∑ k : Fin m, |g k x - g k y| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [PiLp.toLp_apply, PiLp.toLp_apply, Real.dist_eq]
    _ = ∑ k : Fin m, cutSumDist (C.filter (fun c ↦ col c = k)) w x y :=
          Finset.sum_congr rfl fun k _ ↦ hg k x y
    _ = cutSumDist C w x y := hfib
    _ = dist x y := (hdec.dist_eq x y).symm

/-- **Bandelt--Chepoi--Laurent coloring theorem (positive dimension on pseudometric spaces).**
For a finite pseudometric space `X` and `m ≥ 1`, `X` embeds isometrically into `ℝ^m_1` if and
only if there exists a positive cut decomposition `(C, w)` of `X` whose nesting hypergraph
`nestingHypergraph C` admits a proper `m`-coloring. -/
theorem isRectilinearEmbeddable_iff_exists_cutDecomposition_colorable_of_pos {X : Type*}
    [PseudoMetricSpace X] [Finite X] {m : ℕ} (hm : 0 < m) :
    IsRectilinearEmbeddable X m ↔
      ∃ (C : Finset (Cut X)) (w : Cut X → ℝ), HasCutDecomposition X C w ∧
        ∃ col : Cut X → Fin m, (nestingHypergraph (C : Set (Cut X))).IsProperColoring col := by
  classical
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := isRectilinearEmbeddable_iff.mp h
    have hdist : ∀ x y : X, dist x y = ∑ k : Fin m, |φ x k - φ y k| := fun x y ↦ by
      rw [← hφ.dist_eq x y, PiLp.dist_eq_of_L1]
      simp_rw [Real.dist_eq]
    obtain ⟨C, w, Ck, hdec, hmemCk, hninc, hnast⟩ :=
      exists_cutDecomposition_sum_of_dist_eq_sum_abs (fun x k ↦ φ x k) hdist
    let col : Cut X → Fin m := fun c ↦
      if hc : ∃ k : Fin m, c ∈ Ck k then Classical.choose hc else ⟨0, hm⟩
    have hcol_mem : ∀ {c : Cut X}, c ∈ C → c ∈ Ck (col c) := fun {c} hc ↦ by
      have hex : ∃ k : Fin m, c ∈ Ck k := hmemCk c hc
      simp only [col, dite_eq_left hex]
      exact Classical.choose_spec hex
    refine ⟨C, w, hdec, col, isProperColoring_nestingHypergraph_iff.mpr ⟨?_, ?_⟩⟩
    · intro c₁ hc₁ c₂ hc₂ hinc heq
      exact hninc (col c₁) c₁ (hcol_mem hc₁) c₂ (heq ▸ hcol_mem hc₂) hinc
    · intro c₁ hc₁ c₂ hc₂ c₃ hc₃ hat ⟨h12, h23⟩
      exact hnast (col c₁) c₁ (hcol_mem hc₁) c₂ (h12 ▸ hcol_mem hc₂)
        c₃ ((h12.trans h23) ▸ hcol_mem hc₃) hat
  · rintro ⟨C, w, hdec, col, hcol⟩
    exact isRectilinearEmbeddable_of_isProperColoring_nestingHypergraph hdec hcol

/-- **Bandelt--Chepoi--Laurent coloring theorem (finite metric spaces).** A finite metric space
`X` embeds isometrically into `ℝ^m_1` if and only if there exists a positive cut decomposition
`(C, w)` of `X` whose nesting hypergraph `nestingHypergraph C` admits a proper `m`-coloring. -/
theorem isRectilinearEmbeddable_iff_exists_cutDecomposition_colorable {X : Type*}
    [MetricSpace X] [Finite X] (m : ℕ) :
    IsRectilinearEmbeddable X m ↔
      ∃ (C : Finset (Cut X)) (w : Cut X → ℝ), HasCutDecomposition X C w ∧
        ∃ col : Cut X → Fin m, (nestingHypergraph (C : Set (Cut X))).IsProperColoring col := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · constructor
    · intro h
      have hsub : Subsingleton X := ⟨fun x y ↦
        eq_of_dist_eq_zero (isRectilinearEmbeddable_zero_iff.mp h x y)⟩
      have hemp : IsEmpty (Cut X) := ⟨fun c ↦ by
        obtain ⟨S, hS⟩ := c.exists_mem
        obtain ⟨x, hx⟩ := c.nonempty_of_mem_cut hS
        exact c.ne_univ_of_mem hS (Set.eq_univ_iff_forall.mpr fun y ↦ hsub.elim y x ▸ hx)⟩
      exact ⟨∅, fun _ ↦ 0, hasCutDecomposition_iff.mpr ⟨by simp,
          fun x y ↦ by rw [hsub.elim x y, dist_self, cutSumDist_empty]⟩,
        isEmptyElim, by simp [isProperColoring_nestingHypergraph_iff]⟩
    · rintro ⟨C, w, hdec, col, -⟩
      have hempC : C = ∅ := Finset.eq_empty_of_forall_notMem fun c _ ↦ Fin.elim0 (col c)
      subst hempC
      exact isRectilinearEmbeddable_zero_iff.mpr fun x y ↦ by
        rw [hdec.dist_eq x y, cutSumDist_empty]
  · exact isRectilinearEmbeddable_iff_exists_cutDecomposition_colorable_of_pos hm

/-- Any proper `m`-coloring of `nestingHypergraph C` for a positive cut decomposition `(C, w)` of
`X` gives the upper bound `l1Dim X ≤ m`. -/
theorem l1Dim_le_of_isProperColoring_nestingHypergraph {X : Type*} [PseudoMetricSpace X]
    {C : Finset (Cut X)} {w : Cut X → ℝ} {m : ℕ} {col : Cut X → Fin m}
    (hdec : HasCutDecomposition X C w)
    (hcol : (nestingHypergraph (C : Set (Cut X))).IsProperColoring col) :
    l1Dim X ≤ m :=
  l1Dim_le_iff.mpr (isRectilinearEmbeddable_of_isProperColoring_nestingHypergraph hdec hcol)

/-- **Bandelt--Chepoi--Laurent dimension identity (finite metric spaces).** For every finite
metric space `X`, `l1Dim X` equals the least `m : ℕ` admitting a positive cut decomposition
whose nesting hypergraph is `m`-colorable. -/
theorem l1Dim_eq_iInf_cutDecomposition {X : Type*} [MetricSpace X] [Finite X] :
    l1Dim X =
      ⨅ (m : ℕ) (_ : ∃ (C : Finset (Cut X)) (w : Cut X → ℝ), HasCutDecomposition X C w ∧
        ∃ col : Cut X → Fin m, (nestingHypergraph (C : Set (Cut X))).IsProperColoring col),
        (m : ℕ∞) := by
  rw [l1Dim_def]
  refine iInf_congr fun m ↦ ?_
  simp_rw [isRectilinearEmbeddable_iff_exists_cutDecomposition_colorable m]

/-- **Bandelt--Chepoi--Laurent dimension identity (nontrivial finite pseudometric spaces).** For
any finite pseudometric space `X` containing two points at positive distance, `l1Dim X` equals the
least `m : ℕ` admitting a positive cut decomposition whose nesting hypergraph is `m`-colorable. -/
theorem l1Dim_eq_iInf_cutDecomposition_of_exists_dist_pos {X : Type*} [PseudoMetricSpace X]
    [Finite X] (hpos : ∃ x y : X, 0 < dist x y) :
    l1Dim X =
      ⨅ (m : ℕ) (_ : ∃ (C : Finset (Cut X)) (w : Cut X → ℝ), HasCutDecomposition X C w ∧
        ∃ col : Cut X → Fin m, (nestingHypergraph (C : Set (Cut X))).IsProperColoring col),
        (m : ℕ∞) := by
  rw [l1Dim_def]
  refine iInf_congr fun m ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hlhs : ¬ IsRectilinearEmbeddable X 0 := by
      intro h0
      obtain ⟨x, y, hxy⟩ := hpos
      exact absurd (isRectilinearEmbeddable_zero_iff.mp h0 x y) hxy.ne'
    have hrhs : ¬ ∃ (C : Finset (Cut X)) (w : Cut X → ℝ), HasCutDecomposition X C w ∧
        ∃ col : Cut X → Fin 0, (nestingHypergraph (C : Set (Cut X))).IsProperColoring col := by
      rintro ⟨C, w, hdec, col, -⟩
      have hempC : C = ∅ := Finset.eq_empty_of_forall_notMem fun c _ ↦ Fin.elim0 (col c)
      subst hempC
      obtain ⟨x, y, hxy⟩ := hpos
      have h0 : dist x y = 0 := by rw [hdec.dist_eq x y, cutSumDist_empty]
      exact hxy.ne' h0
    simp only [hlhs, hrhs, iInf_false]
  · simp_rw [isRectilinearEmbeddable_iff_exists_cutDecomposition_colorable_of_pos hm]

end BandeltChepoiLaurent

section Witnesses

@[instance_reducible]
private def k4Metric : MetricSpace (Fin 4) where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by by_cases h : x = y <;> simp [h, eq_comm]
  dist_triangle x y z := by
    by_cases hxz : x = z <;> by_cases hxy : x = y <;> by_cases hyz : y = z <;>
      simp_all
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    simp [hne] at h

private noncomputable def k4SingletonCut (i : Fin 4) : Cut (Fin 4) :=
  Cut.mk' {i} (Set.singleton_nonempty i)
    (show ({i}ᶜ : Set (Fin 4)).Nonempty from ⟨i + 1, by fin_cases i <;> decide⟩)

private lemma k4SingletonCut_injective : Function.Injective k4SingletonCut := by
  intro i j hij
  rcases Cut.mk'_eq_mk'_iff.mp hij with h1 | h2
  · exact Set.mem_singleton_iff.mp (h1 ▸ Set.mem_singleton i)
  · exfalso
    have h0 := Set.ext_iff.mp h2 0
    have h1 := Set.ext_iff.mp h2 1
    have h2' := Set.ext_iff.mp h2 2
    fin_cases i <;> fin_cases j <;> simp at h0 h1 h2'

private lemma k4SingletonCut_cutDist (i x y : Fin 4) :
    (k4SingletonCut i).cutDist x y =
      if (x = i ↔ y = i) then 0 else 1 := by
  rw [k4SingletonCut, Cut.cutDist_mk']
  by_cases hx : x = i <;> by_cases hy : y = i <;> simp [hx, hy]

private noncomputable def k4Bal1 : Cut (Fin 4) :=
  Cut.mk' {0, 1} (Set.insert_nonempty _ _)
    (show ({0, 1}ᶜ : Set (Fin 4)).Nonempty from ⟨2, by decide⟩)

private noncomputable def k4Bal2 : Cut (Fin 4) :=
  Cut.mk' {0, 2} (Set.insert_nonempty _ _)
    (show ({0, 2}ᶜ : Set (Fin 4)).Nonempty from ⟨1, by decide⟩)

private noncomputable def k4Bal3 : Cut (Fin 4) :=
  Cut.mk' {0, 3} (Set.insert_nonempty _ _)
    (show ({0, 3}ᶜ : Set (Fin 4)).Nonempty from ⟨1, by decide⟩)

private lemma k4Bal1_cutDist (x y : Fin 4) :
    k4Bal1.cutDist x y = if (x = 0 ∨ x = 1 ↔ y = 0 ∨ y = 1) then 0 else 1 := by
  rw [k4Bal1, Cut.cutDist_mk']
  by_cases hx : x = 0 ∨ x = 1 <;> by_cases hy : y = 0 ∨ y = 1 <;> simp [hx, hy]

private lemma k4Bal2_cutDist (x y : Fin 4) :
    k4Bal2.cutDist x y = if (x = 0 ∨ x = 2 ↔ y = 0 ∨ y = 2) then 0 else 1 := by
  rw [k4Bal2, Cut.cutDist_mk']
  by_cases hx : x = 0 ∨ x = 2 <;> by_cases hy : y = 0 ∨ y = 2 <;> simp [hx, hy]

private lemma k4Bal3_cutDist (x y : Fin 4) :
    k4Bal3.cutDist x y = if (x = 0 ∨ x = 3 ↔ y = 0 ∨ y = 3) then 0 else 1 := by
  rw [k4Bal3, Cut.cutDist_mk']
  by_cases hx : x = 0 ∨ x = 3 <;> by_cases hy : y = 0 ∨ y = 3 <;> simp [hx, hy]

private lemma k4Bal_ne_12 : k4Bal1 ≠ k4Bal2 := by
  intro h
  rcases Cut.mk'_eq_mk'_iff.mp h with h1 | h2
  · have hm : (1 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) := h1 ▸ by simp
    revert hm; decide
  · have hm : (0 : Fin 4) ∈ ({0, 2} : Set (Fin 4))ᶜ := h2 ▸ by simp
    revert hm; decide

private lemma k4Bal_ne_13 : k4Bal1 ≠ k4Bal3 := by
  intro h
  rcases Cut.mk'_eq_mk'_iff.mp h with h1 | h2
  · have hm : (1 : Fin 4) ∈ ({0, 3} : Set (Fin 4)) := h1 ▸ by simp
    revert hm; decide
  · have hm : (0 : Fin 4) ∈ ({0, 3} : Set (Fin 4))ᶜ := h2 ▸ by simp
    revert hm; decide

private lemma k4Bal_ne_23 : k4Bal2 ≠ k4Bal3 := by
  intro h
  rcases Cut.mk'_eq_mk'_iff.mp h with h1 | h2
  · have hm : (2 : Fin 4) ∈ ({0, 3} : Set (Fin 4)) := h1 ▸ by simp
    revert hm; decide
  · have hm : (0 : Fin 4) ∈ ({0, 3} : Set (Fin 4))ᶜ := h2 ▸ by simp
    revert hm; decide

private lemma k4_no_three_mono :
    ∀ i₁ i₂ i₃ : Fin 4,
      (![(0 : Fin 2), 0, 1, 1] i₁ = ![(0 : Fin 2), 0, 1, 1] i₂) →
      (![(0 : Fin 2), 0, 1, 1] i₂ = ![(0 : Fin 2), 0, 1, 1] i₃) →
      i₁ ≠ i₂ → i₂ ≠ i₃ → i₁ ≠ i₃ → False := by
  decide

/-- Non-uniqueness witness on the `4`-point unit equilateral metric space `K₄`: `l1Dim K₄ = 2`,
realized by the `4` singleton cuts (`2`-colorable nesting hypergraph), whereas the `3` balanced
bipartition cuts form a positive cut decomposition whose nesting hypergraph is `K₃` (not
`2`-colorable). -/
theorem exists_k4_cutDecompositions_nonunique_l1Dim :
    ∃ (K4 : Type) (_ : MetricSpace K4) (_ : Fintype K4),
      Fintype.card K4 = 4 ∧
      (∀ x y : K4, x ≠ y → dist x y = 1) ∧
      l1Dim K4 = 2 ∧
      ∃ (C₀ C₁ : Finset (Cut K4)) (w₀ w₁ : Cut K4 → ℝ),
        HasCutDecomposition K4 C₀ w₀ ∧
        HasCutDecomposition K4 C₁ w₁ ∧
        (∃ col : Cut K4 → Fin 2, (nestingHypergraph (C₀ : Set (Cut K4))).IsProperColoring col) ∧
        ∀ col : Cut K4 → Fin 2,
          ¬ (nestingHypergraph (C₁ : Set (Cut K4))).IsProperColoring col := by
  classical
  let instM := k4Metric
  let C₀ : Finset (Cut (Fin 4)) := Finset.univ.image k4SingletonCut
  let w₀ : Cut (Fin 4) → ℝ := fun _ ↦ 1 / 2
  have hdec₀ : @HasCutDecomposition (Fin 4) instM.toPseudoMetricSpace C₀ w₀ := by
    rw [@hasCutDecomposition_iff (Fin 4) instM.toPseudoMetricSpace]
    refine ⟨fun _ _ ↦ by norm_num, fun x y ↦ ?_⟩
    change (if x = y then (0 : ℝ) else 1) = cutSumDist C₀ w₀ x y
    rw [cutSumDist_def, Finset.sum_image (fun i _ j _ h ↦ k4SingletonCut_injective h)]
    simp_rw [k4SingletonCut_cutDist, w₀, Fin.sum_univ_four]
    fin_cases x <;> fin_cases y <;> norm_num
  let C₁ : Finset (Cut (Fin 4)) := {k4Bal1, k4Bal2, k4Bal3}
  let w₁ : Cut (Fin 4) → ℝ := fun _ ↦ 1 / 2
  have hdec₁ : @HasCutDecomposition (Fin 4) instM.toPseudoMetricSpace C₁ w₁ := by
    rw [@hasCutDecomposition_iff (Fin 4) instM.toPseudoMetricSpace]
    refine ⟨fun _ _ ↦ by norm_num, fun x y ↦ ?_⟩
    change (if x = y then (0 : ℝ) else 1) = cutSumDist C₁ w₁ x y
    rw [cutSumDist_def, Finset.sum_insert (by simp [k4Bal_ne_12, k4Bal_ne_13]),
      Finset.sum_insert (by simp [k4Bal_ne_23]), Finset.sum_singleton,
      k4Bal1_cutDist, k4Bal2_cutDist, k4Bal3_cutDist]
    fin_cases x <;> fin_cases y <;> simp [w₁] <;> norm_num
  let idxCol : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  let col₀ : Cut (Fin 4) → Fin 2 := fun c ↦
    if c = k4SingletonCut 0 ∨ c = k4SingletonCut 1 then 0 else 1
  have hcol₀_eq : ∀ i : Fin 4, col₀ (k4SingletonCut i) = idxCol i := by
    intro i
    fin_cases i <;> simp [col₀, idxCol, k4SingletonCut_injective.eq_iff]
  have hcol₀ : (nestingHypergraph (C₀ : Set (Cut (Fin 4)))).IsProperColoring col₀ := by
    rw [isProperColoring_nestingHypergraph_iff]
    refine ⟨?_, ?_⟩
    · intro c₁ hc₁ c₂ hc₂ hinc
      obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc₁)
      obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc₂)
      exfalso
      rcases eq_or_ne i₁ i₂ with rfl | hne
      · exact Cut.Incompatible.irrefl _ hinc
      · exact (Cut.not_incompatible_iff_exists_disjoint.mpr
          ⟨{i₁}, Cut.mem_mk'_iff.mpr (Or.inl rfl),
           {i₂}, Cut.mem_mk'_iff.mpr (Or.inl rfl),
           Set.disjoint_singleton.mpr hne⟩) hinc
    · intro c₁ hc₁ c₂ hc₂ c₃ hc₃ hat ⟨h12, h23⟩
      obtain ⟨i₁, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc₁)
      obtain ⟨i₂, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc₂)
      obtain ⟨i₃, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc₃)
      rw [hcol₀_eq, hcol₀_eq] at h12
      rw [hcol₀_eq, hcol₀_eq] at h23
      obtain ⟨h12_ne, h23_ne, h13_ne, -⟩ := (Cut.isAsteroidTriplet_iff _ _ _).mp hat
      exact k4_no_three_mono i₁ i₂ i₃ h12 h23
        (fun h ↦ h12_ne (congrArg k4SingletonCut h))
        (fun h ↦ h23_ne (congrArg k4SingletonCut h))
        (fun h ↦ h13_ne (congrArg k4SingletonCut h))
  have hncol₁ : ∀ col : Cut (Fin 4) → Fin 2,
      ¬ (nestingHypergraph (C₁ : Set (Cut (Fin 4)))).IsProperColoring col := by
    intro col hcol
    have hpair := (isProperColoring_nestingHypergraph_iff.mp hcol).1
    have hinc12 : k4Bal1.Incompatible k4Bal2 := Cut.incompatible_mk'.mpr
      ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ⟨2, by simp⟩, ⟨3, by simp⟩⟩
    have hinc23 : k4Bal2.Incompatible k4Bal3 := Cut.incompatible_mk'.mpr
      ⟨⟨0, by simp⟩, ⟨2, by simp⟩, ⟨3, by simp⟩, ⟨1, by simp⟩⟩
    have hinc13 : k4Bal1.Incompatible k4Bal3 := Cut.incompatible_mk'.mpr
      ⟨⟨0, by simp⟩, ⟨1, by simp⟩, ⟨3, by simp⟩, ⟨2, by simp⟩⟩
    have hc12 : col k4Bal1 ≠ col k4Bal2 := hpair k4Bal1 (by simp [C₁]) k4Bal2 (by simp [C₁]) hinc12
    have hc23 : col k4Bal2 ≠ col k4Bal3 := hpair k4Bal2 (by simp [C₁]) k4Bal3 (by simp [C₁]) hinc23
    have hc13 : col k4Bal1 ≠ col k4Bal3 := hpair k4Bal1 (by simp [C₁]) k4Bal3 (by simp [C₁]) hinc13
    omega
  have hnot1 : ¬ @IsRectilinearEmbeddable (Fin 4) instM.toPseudoMetricSpace 1 := by
    intro h1
    rcases (@isRectilinearEmbeddable_iff (Fin 4) instM.toPseudoMetricSpace 1).mp h1 with ⟨f, hf⟩
    let a : ℝ := (f 0).ofLp 0
    let b : ℝ := (f 1).ofLp 0
    let c : ℝ := (f 2).ofLp 0
    have hd : ∀ x y : Fin 4, x ≠ y → |(f x).ofLp 0 - (f y).ofLp 0| = 1 := fun x y hne ↦ by
      have hxy := @Isometry.dist_eq (Fin 4) _ instM.toPseudoMetricSpace _ f hf x y
      rw [PiLp.dist_eq_of_L1] at hxy
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Real.dist_eq] at hxy
      have hrhs : @Dist.dist (Fin 4) instM.toDist x y = 1 := ite_eq_right hne
      exact hxy.trans hrhs
    have hab : |a - b| = 1 := hd 0 1 (by decide)
    have hbc : |b - c| = 1 := hd 1 2 (by decide)
    have hac : |a - c| = 1 := hd 0 2 (by decide)
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hab with h1 | h1 <;>
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hbc with h2 | h2 <;>
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hac with h3 | h3 <;>
      linarith
  have hl1 : @l1Dim (Fin 4) instM.toPseudoMetricSpace = 2 := by
    refine le_antisymm
      (@l1Dim_le_of_isProperColoring_nestingHypergraph (Fin 4) instM.toPseudoMetricSpace
        C₀ w₀ 2 col₀ hdec₀ hcol₀) ?_
    rw [← Nat.cast_two, @le_l1Dim_iff (Fin 4) instM.toPseudoMetricSpace]
    intro m hm
    by_contra hm1
    have hm_le : m ≤ 1 := by omega
    exact hnot1 (@IsRectilinearEmbeddable.mono (Fin 4) instM.toPseudoMetricSpace m 1 hm_le hm)
  exact ⟨Fin 4, instM, inferInstance, Fintype.card_fin 4, fun x y hne ↦ ite_eq_right hne,
    hl1, C₀, C₁, w₀, w₁, hdec₀, hdec₁, ⟨col₀, hcol₀⟩, hncol₁⟩

/-- Edge-case separation witness on `Bool` equipped with the zero pseudometric:
`IsRectilinearEmbeddable` at `m = 0` holds, while `Cut Bool` is nonempty so no ambient coloring
`Cut Bool → Fin 0` exists. -/
theorem exists_pseudometric_zero_embeddable_isEmpty_cut_coloring :
    ∃ (X : Type) (_ : PseudoMetricSpace X) (_ : Finite X),
      IsRectilinearEmbeddable X 0 ∧ IsEmpty (Cut X → Fin 0) := by
  let _ : PseudoMetricSpace Bool :=
    { dist := fun _ _ ↦ 0
      dist_self := fun _ ↦ rfl
      dist_comm := fun _ _ ↦ rfl
      dist_triangle := fun _ _ _ ↦ by norm_num }
  refine ⟨Bool, inferInstance, inferInstance,
    isRectilinearEmbeddable_zero_iff.mpr (fun _ _ ↦ rfl), ⟨fun f ↦ ?_⟩⟩
  let c : Cut Bool := Cut.mk' {true} ⟨true, rfl⟩ ⟨false, by simp⟩
  exact Fin.elim0 (f c)

end Witnesses

end PaperLib.Metric

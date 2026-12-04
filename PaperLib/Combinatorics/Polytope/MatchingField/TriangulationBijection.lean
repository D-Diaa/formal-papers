module

public import PaperLib.Combinatorics.Polytope.MatchingField.Triangulation

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-!
# Develin–Sturmfels–Fink–Rincón Bijection for Regular Triangulations

The Develin–Sturmfels–Fink–Rincón bijection between regular triangulations of
$\Delta^{n-1} \times \Delta^{r-1}$ and pointed coherent matching fields of type `(n + r, r)`,
together with the explicit witness that the square $\Delta^1 \times \Delta^1$ has exactly `2`
regular triangulations.

## Main definitions

- `PaperLib.MatchingField.regularTriangulationsEquivPointedAdd`,
  `PaperLib.MatchingField.regularTriangulationsEquivPointed`: the Develin–Sturmfels–Fink–Rincón
  bijection between regular triangulations of $\Delta^{n-1} \times \Delta^{r-1}$ and pointed
  coherent matching fields of type `(n + r, r)`.

## Main results

- `PaperLib.MatchingField.card_regularTriangulations_eq_card_pointed`: cardinality equality between
  regular triangulations of $\Delta^{n-1} \times \Delta^{r-1}$ and pointed coherent matching fields
  of type `(n + r, r)`.
- `PaperLib.MatchingField.card_regularTriangulations_two_two`: explicit witness that the square
  $\Delta^1 \times \Delta^1$ has exactly `2` regular triangulations.

## References

- M. Develin and B. Sturmfels, *Tropical convexity*, Doc. Math. **9** (2004), 1–27,
  doi:10.4171/dm/154.
- A. Fink and F. Rincón, *Stiefel tropical linear spaces*, J. Combin. Theory Ser. A **135**
  (2015), 291–331, doi:10.1016/j.jcta.2015.06.001.
- A. Postnikov, *Permutohedra, associahedra, and beyond*, Int. Math. Res. Not. IMRN (2009),
  no. 6, 1026–1106, doi:10.1093/imrn/rnn153.
- I. M. Gelfand, M. M. Kapranov, and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, 1994, doi:10.1007/978-0-8176-4771-1.
- D. Maclagan and B. Sturmfels, *Introduction to Tropical Geometry*, Graduate Studies in
  Mathematics **161**, American Mathematical Society, 2015, doi:10.1090/gsm/161.
-/

public section

open scoped BigOperators

namespace PaperLib

namespace MatchingField

/-! ### Develin–Sturmfels–Fink–Rincón Bijection -/

private lemma min_matching_of_mem_regularTriangulationOf {n r : ℕ} {ω : Matrix (Fin n) (Fin r) ℝ}
    {F : Finset (Fin n × Fin r)} (hF : F ∈ regularTriangulationOf ω)
    {k : ℕ} {u : Fin k → Fin n} {v : Fin k → Fin r}
    (hmem : ∀ t : Fin k, (u t, v t) ∈ F) (τ : Equiv.Perm (Fin k)) :
    ∑ t : Fin k, ω (u t) (v t) ≤ ∑ t : Fin k, ω (u t) (v (τ t)) := by
  obtain ⟨y, x, hle, hFeq⟩ := (isLowerFace_iff_exists_potentials ω F).mp
    (mem_regularTriangulationOf.mp hF).1
  have heq t : y (u t) + x (v t) = ω (u t) (v t) := by
    have ht := hmem t; rw [hFeq] at ht; exact (Finset.mem_filter.mp ht).2
  calc ∑ t : Fin k, ω (u t) (v t)
      = ∑ t : Fin k, (y (u t) + x (v t)) := Finset.sum_congr rfl fun t _ ↦ (heq t).symm
    _ = ∑ t : Fin k, (y (u t) + x (v (τ t))) := by
        simp only [Finset.sum_add_distrib, Equiv.sum_comp τ (fun t ↦ x (v t))]
    _ ≤ ∑ t : Fin k, ω (u t) (v (τ t)) := Finset.sum_le_sum fun t _ ↦ hle (u t) (v (τ t))

private lemma eq_const_of_acyclic_two_val_sums {n r : ℕ} {c : ℝ} {wf : Fin n × Fin r → ℝ}
    (hwf0 : ∀ p, 0 ≤ wf p) (G : Finset (Fin n × Fin r)) (hacyc : (bipartiteGraph G).IsAcyclic)
    (hpos : ∀ p ∈ G, 0 < wf p)
    (hr0 : ∀ i, (∑ p ∈ G, if p.1 = i then wf p else 0) = 0 ∨
                (∑ p ∈ G, if p.1 = i then wf p else 0) = c)
    (hc0 : ∀ j, (∑ p ∈ G, if p.2 = j then wf p else 0) = 0 ∨
                (∑ p ∈ G, if p.2 = j then wf p else 0) = c) :
    ∀ p ∈ G, wf p = c := by
  classical
  induction hcard : G.card generalizing G with
  | zero =>
    intro p hp; rw [Finset.card_eq_zero.mp hcard] at hp; exact absurd hp (Finset.notMem_empty _)
  | succ m ih =>
    obtain ⟨p₀, hp₀, hleaf⟩ := exists_mem_of_degree_one hacyc (Finset.card_pos.mp (by omega))
    have hwp₀ : wf p₀ = c := by
      rcases hleaf with h1 | h2
      · have hs : ∑ p ∈ G, (if p.1 = p₀.1 then wf p else 0) = wf p₀ :=
          (Finset.sum_eq_single p₀ (fun q hq hne ↦ ite_eq_right fun (h : q.1 = p₀.1) ↦
            hne (Prod.ext h (h1 q.2 (h ▸ hq)))) (fun h ↦ absurd hp₀ h)).trans (by simp)
        rcases hr0 p₀.1 with h0 | hinv <;> linarith [hpos p₀ hp₀]
      · have hs : ∑ p ∈ G, (if p.2 = p₀.2 then wf p else 0) = wf p₀ :=
          (Finset.sum_eq_single p₀ (fun q hq hne ↦ ite_eq_right fun (h : q.2 = p₀.2) ↦
            hne (Prod.ext (h2 q.1 (h ▸ hq)) h)) (fun h ↦ absurd hp₀ h)).trans (by simp)
        rcases hc0 p₀.2 with h0 | hinv <;> linarith [hpos p₀ hp₀]
    have hr' i : (∑ p ∈ G.erase p₀, if p.1 = i then wf p else 0) = 0 ∨
        (∑ p ∈ G.erase p₀, if p.1 = i then wf p else 0) = c := by
      rw [Finset.sum_erase_eq_sub hp₀]; split_ifs with hi
      · left; have hge := Finset.single_le_sum (f := fun q ↦ if q.1 = i then wf q else 0)
          (fun q _ ↦ by split_ifs <;> [exact hwf0 q; exact le_rfl]) hp₀
        simp only [hi, ite_true] at hge
        rcases hr0 i with h0 | hinv <;> linarith [hpos p₀ hp₀]
      · simpa using hr0 i
    have hc' j : (∑ p ∈ G.erase p₀, if p.2 = j then wf p else 0) = 0 ∨
        (∑ p ∈ G.erase p₀, if p.2 = j then wf p else 0) = c := by
      rw [Finset.sum_erase_eq_sub hp₀]; split_ifs with hj
      · left; have hge := Finset.single_le_sum (f := fun q ↦ if q.2 = j then wf q else 0)
          (fun q _ ↦ by split_ifs <;> [exact hwf0 q; exact le_rfl]) hp₀
        simp only [hj, ite_true] at hge
        rcases hc0 j with h0 | hinv <;> linarith [hpos p₀ hp₀]
      · simpa using hc0 j
    intro p hp; by_cases hpp : p = p₀
    · exact hpp ▸ hwp₀
    · exact ih (G.erase p₀) (hacyc.anti (bipartiteGraph_mono (Finset.erase_subset p₀ G)))
        (fun q hq ↦ hpos q (Finset.mem_of_mem_erase hq)) hr' hc'
        (by rw [Finset.card_erase_of_mem hp₀, hcard]; omega) p (Finset.mem_erase.mpr ⟨hpp, hp⟩)

private lemma exists_mem_regularTriangulationOf_of_min_matching {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {ω : Matrix (Fin n) (Fin r) ℝ} (hreg : IsRegularTriangulationLifting ω)
    {k : ℕ} {u : Fin k → Fin n} {v : Fin k → Fin r}
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hmin : ∀ τ : Equiv.Perm (Fin k), τ ≠ 1 →
      ∑ t : Fin k, ω (u t) (v t) < ∑ t : Fin k, ω (u t) (v (τ t))) :
    ∃ F ∈ regularTriangulationOf ω, ∀ t : Fin k, (u t, v t) ∈ F := by
  classical
  by_cases hk : k = 0
  · subst hk
    obtain ⟨F, hFT, _⟩ := mem_convexHull_union_regularTriangulationOf ω
      (subset_convexHull ℝ _ ⟨(⟨0, hn⟩, ⟨0, hr⟩), rfl⟩)
    exact ⟨F, hFT, fun t ↦ Fin.elim0 t⟩
  have hkpos : 0 < k := Nat.pos_of_ne_zero hk
  let x := ((k : ℝ)⁻¹) • ∑ t : Fin k, simplexProdVertex n r (u t, v t)
  have hx_mem : x ∈ convexHull ℝ (Set.range (simplexProdVertex n r)) := by
    rw [convexHull_range_eq_exists_affineCombination]
    let S := Finset.univ.image fun t : Fin k ↦ (u t, v t)
    have hSinj : Function.Injective (fun t : Fin k ↦ (u t, v t)) := fun _ _ h ↦ hu (Prod.mk.inj h).1
    have hw1 : ∑ _p ∈ S, ((k : ℝ)⁻¹) = 1 := by
      rw [Finset.sum_const, Finset.card_image_of_injective _ hSinj, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk)]
    refine ⟨S, fun _ ↦ (k : ℝ)⁻¹, fun _ _ ↦ by positivity, hw1, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, ← Finset.smul_sum,
      Finset.sum_image (fun _ _ _ _ h ↦ hSinj h)]
  obtain ⟨F, hFT, hxF⟩ := mem_convexHull_union_regularTriangulationOf ω hx_mem
  obtain ⟨wf, hwf0, _, _, hcomb⟩ := exists_convex_weights_of_mem_convexHull hxF
  have hwf_row i : ∑ p ∈ F, (if p.1 = i then wf p else 0) = x.1 i := by
    rw [← congrFun (congrArg Prod.fst hcomb) i, Prod.fst_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Prod.smul_fst, Pi.smul_apply, simplexProdVertex_fst, smul_eq_mul]
    by_cases h : q.1 = i <;> simp [h]
  have hwf_col j : ∑ p ∈ F, (if p.2 = j then wf p else 0) = x.2 j := by
    rw [← congrFun (congrArg Prod.snd hcomb) j, Prod.snd_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Prod.smul_snd, Pi.smul_apply, simplexProdVertex_snd, smul_eq_mul]
    by_cases h : q.2 = j <;> simp [h]
  have hx1 i : x.1 i = if ∃ t : Fin k, u t = i then (k : ℝ)⁻¹ else 0 := by
    dsimp only [x]; rw [Prod.smul_fst, Prod.fst_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    split_ifs with h
    · obtain ⟨t, rfl⟩ := h
      rw [Finset.sum_eq_single t (fun s _ hs ↦ by
        simp only [simplexProdVertex_fst]; exact Pi.single_eq_of_ne (fun he ↦ hs (hu he.symm)) 1)
        (fun h ↦ absurd (Finset.mem_univ t) h)]; simp
    · rw [Finset.sum_eq_zero fun s _ ↦ by
        simp only [simplexProdVertex_fst]; exact Pi.single_eq_of_ne (fun he ↦ h ⟨s, he.symm⟩) 1,
        mul_zero]
  have hx2 j : x.2 j = if ∃ t : Fin k, v t = j then (k : ℝ)⁻¹ else 0 := by
    dsimp only [x]; rw [Prod.smul_snd, Prod.snd_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    split_ifs with h
    · obtain ⟨t, rfl⟩ := h
      rw [Finset.sum_eq_single t (fun s _ hs ↦ by
        simp only [simplexProdVertex_snd]; exact Pi.single_eq_of_ne (fun he ↦ hs (hv he.symm)) 1)
        (fun h ↦ absurd (Finset.mem_univ t) h)]; simp
    · rw [Finset.sum_eq_zero fun s _ ↦ by
        simp only [simplexProdVertex_snd]; exact Pi.single_eq_of_ne (fun he ↦ h ⟨s, he.symm⟩) 1,
        mul_zero]
  let E := F.filter fun p ↦ 0 < wf p
  have hE_sub : E ⊆ F := Finset.filter_subset _ _
  have hE_sum_row i : ∑ p ∈ E, (if p.1 = i then wf p else 0) = x.1 i := by
    rw [← hwf_row i]
    exact Finset.sum_subset hE_sub fun p hp hpE ↦ by
      have h0 : wf p = 0 :=
        le_antisymm (not_lt.mp fun h ↦ hpE (Finset.mem_filter.mpr ⟨hp, h⟩)) (hwf0 p)
      simp [h0]
  have hE_sum_col j : ∑ p ∈ E, (if p.2 = j then wf p else 0) = x.2 j := by
    rw [← hwf_col j]
    exact Finset.sum_subset hE_sub fun p hp hpE ↦ by
      have h0 : wf p = 0 :=
        le_antisymm (not_lt.mp fun h ↦ hpE (Finset.mem_filter.mpr ⟨hp, h⟩)) (hwf0 p)
      simp [h0]
  have hE_mem_v : ∀ p ∈ E, ∃ b : Fin k, v b = p.2 := fun p hp ↦ by
    by_contra hn'
    have h0 : ∑ q ∈ E, (if q.2 = p.2 then wf q else 0) = 0 := by
      rw [hE_sum_col, hx2, ite_eq_right hn']
    have hge := Finset.single_le_sum (f := fun q ↦ if q.2 = p.2 then wf q else 0)
      (fun q _ ↦ by split_ifs <;> [exact hwf0 q; exact le_rfl]) hp
    simp only [ite_true] at hge; linarith [(Finset.mem_filter.mp hp).2]
  have hwf_eq : ∀ p ∈ E, wf p = (k : ℝ)⁻¹ := eq_const_of_acyclic_two_val_sums hwf0 E
    ((isTree_of_mem_regularTriangulationOf hn hr hreg hFT).2.anti (bipartiteGraph_mono hE_sub))
    (fun p hp ↦ (Finset.mem_filter.mp hp).2)
    (fun i ↦ by rw [hE_sum_row, hx1]; split_ifs <;> simp)
    (fun j ↦ by rw [hE_sum_col, hx2]; split_ifs <;> simp)
  have hex_b : ∀ a : Fin k, ∃ b : Fin k, (u a, v b) ∈ E := fun a ↦ by
    have hpos : 0 < ∑ p ∈ E, (if p.1 = u a then wf p else 0) := by
      rw [hE_sum_row, hx1, ite_eq_left ⟨a, rfl⟩]; positivity
    by_contra hn'
    have h0 : ∑ p ∈ E, (if p.1 = u a then wf p else 0) = 0 := Finset.sum_eq_zero fun p hp ↦ by
      split_ifs with h1
      · obtain ⟨b, hb⟩ := hE_mem_v p hp
        exact absurd ⟨b, show (u a, v b) ∈ E by rwa [← h1, hb]⟩ hn'
      · rfl
    linarith
  let τfun a := Classical.choose (hex_b a)
  have hτ_mem a : (u a, v (τfun a)) ∈ E := Classical.choose_spec (hex_b a)
  have hτ_inj : Function.Injective τfun := fun a₁ a₂ h ↦ by
    by_contra hne
    have hne_p : (u a₁, v (τfun a₁)) ≠ (u a₂, v (τfun a₂)) := fun he ↦ hne (hu (Prod.mk.inj he).1)
    have hsum_le : wf (u a₁, v (τfun a₁)) + wf (u a₂, v (τfun a₂)) ≤
        ∑ p ∈ E, (if p.2 = v (τfun a₁) then wf p else 0) := by
      have hsub : ({(u a₁, v (τfun a₁)), (u a₂, v (τfun a₂))} : Finset _) ⊆ E := fun q hq ↦ by
        rcases Finset.mem_insert.mp hq with rfl | hq
        · exact hτ_mem a₁
        · rw [Finset.mem_singleton.mp hq]; exact hτ_mem a₂
      calc wf (u a₁, v (τfun a₁)) + wf (u a₂, v (τfun a₂))
          = ∑ p ∈ ({(u a₁, v (τfun a₁)), (u a₂, v (τfun a₂))} : Finset _),
              (if p.2 = v (τfun a₁) then wf p else 0) := by rw [Finset.sum_pair hne_p]; simp [h]
        _ ≤ ∑ p ∈ E, (if p.2 = v (τfun a₁) then wf p else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ ↦ by
              split_ifs <;> [exact hwf0 q; exact le_rfl]
    rw [hE_sum_col, hx2, ite_eq_left ⟨τfun a₁, rfl⟩, hwf_eq _ (hτ_mem a₁),
      hwf_eq _ (hτ_mem a₂)] at hsum_le
    have hpos : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hkpos)
    linarith
  let τ : Equiv.Perm (Fin k) := Equiv.ofBijective τfun (Finite.injective_iff_bijective.mp hτ_inj)
  have hτ_eq_one : τ = 1 := by
    by_contra hne
    have hlt := hmin τ hne
    have hle := min_matching_of_mem_regularTriangulationOf hFT (u := u) (v := fun t ↦ v (τ t))
      (fun t ↦ hE_sub (hτ_mem t)) τ.symm
    have hsymm : ∑ t : Fin k, ω (u t) (v (τ (τ.symm t))) = ∑ t : Fin k, ω (u t) (v t) :=
      Finset.sum_congr rfl fun t _ ↦ by simp
    linarith
  refine ⟨F, hFT, fun t ↦ ?_⟩
  have ht : τfun t = t := by simpa [τ] using congrArg (fun e : Equiv.Perm (Fin k) ↦ e t) hτ_eq_one
  exact hE_sub (by simpa [ht] using hτ_mem t)

private lemma walkAltSum_path_eq {n r : ℕ} {F : Finset (Fin n × Fin r)}
    (ω : Matrix (Fin n) (Fin r) ℝ)
    {k : ℕ} (hk : 1 ≤ k) {i : Fin n} {j : Fin r}
    (p : (bipartiteGraph F).Walk (Sum.inl i) (Sum.inr j)) (hlen : p.length = 2 * k - 1)
    (u : Fin k → Fin n) (v : Fin k → Fin r)
    (hu : ∀ t : Fin k, p.getVert (2 * t.1) = Sum.inl (u t))
    (hv : ∀ t : Fin k, p.getVert (2 * t.1 + 1) = Sum.inr (v t)) :
    walkAltSum ω p = (∑ t : Fin k, ω (u t) (v t)) -
      ∑ a : Fin (k - 1), ω (u ⟨a.1 + 1, by omega⟩) (v ⟨a.1, by omega⟩) := by
  induction k generalizing i p with
  | zero => omega
  | succ m ih =>
    cases p with
    | @cons _ b _ hab rest =>
      cases b with
      | inl _ => exact False.elim hab
      | inr j₁ =>
        have hu0 : u ⟨0, by omega⟩ = i := by
          have h := hu ⟨0, by omega⟩; simp at h; exact h.symm
        have hv0 : v ⟨0, by omega⟩ = j₁ := by
          have h := hv ⟨0, by omega⟩; simp at h; exact h.symm
        cases m with
        | zero =>
          cases rest with
          | nil =>
            have hu0' : u 0 = i := hu0
            have hv0' : v 0 = j := hv0
            simp [hu0', hv0']
          | cons _ _ => simp at hlen
        | succ m' =>
          cases rest with
          | nil => simp at hlen; omega
          | @cons _ c _ hbc rest' =>
            cases c with
            | inr _ => exact False.elim hbc
            | inl i₂ =>
              have hu1 : u ⟨1, by omega⟩ = i₂ := by
                have h := hu ⟨1, by omega⟩; simp at h; exact h.symm
              have hrest := ih (by omega) rest' (by simp at hlen; omega)
                (fun t ↦ u ⟨t.1 + 1, by omega⟩) (fun t ↦ v ⟨t.1 + 1, by omega⟩)
                (fun t ↦ by
                  have := hu ⟨t.1 + 1, by omega⟩
                  rwa [show 2 * (t.1 + 1) = (2 * t.1).succ.succ by omega,
                    SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_cons_succ] at this)
                (fun t ↦ by
                  have := hv ⟨t.1 + 1, by omega⟩
                  rwa [show 2 * (t.1 + 1) + 1 = (2 * t.1 + 1).succ.succ by omega,
                    SimpleGraph.Walk.getVert_cons_succ, SimpleGraph.Walk.getVert_cons_succ] at this)
              rw [walkAltSum_cons_inl_inr, walkAltSum_cons_inr_inl]
              have h1 := Fin.sum_univ_succ (n := m' + 1) (f := fun t ↦ ω (u t) (v t))
              have h2 := Fin.sum_univ_succ (n := m') (f := fun a : Fin (m' + 1) ↦
                ω (u ⟨a.1 + 1, by omega⟩) (v ⟨a.1, by omega⟩))
              change ω i j₁ - (ω i₂ j₁ - walkAltSum ω rest') =
                (∑ t : Fin (m' + 1 + 1), ω (u t) (v t)) -
                  ∑ a : Fin (m' + 1), ω (u ⟨a.1 + 1, by omega⟩) (v ⟨a.1, by omega⟩)
              have hsum1 :
                  (∑ t : Fin (m' + 1), ω (u ⟨t.1 + 1, by omega⟩) (v ⟨t.1 + 1, by omega⟩)) =
                  ∑ t : Fin (m' + 1), ω (u t.succ) (v t.succ) :=
                Finset.sum_congr rfl fun t _ ↦ rfl
              have hsum2 :
                  (∑ a : Fin (m' + 1 - 1),
                      ω (u ⟨(⟨a.1 + 1, by omega⟩ : Fin (m' + 1)).1 + 1, by omega⟩)
                        (v ⟨(⟨a.1, by omega⟩ : Fin (m' + 1)).1 + 1, by omega⟩)) =
                  ∑ a : Fin m', ω (u ⟨a.succ.1 + 1, by omega⟩) (v ⟨a.succ.1, by omega⟩) :=
                Finset.sum_congr rfl fun a _ ↦ rfl
              rw [hsum1, hsum2] at hrest
              rw [hrest, h1, h2]
              have hu0' : u 0 = i := hu0
              have hv0' : v 0 = j₁ := hv0
              have h01 : u ⟨(0 : Fin (m' + 1)).1 + 1, by omega⟩ = i₂ := hu1
              have h00 : v ⟨(0 : Fin (m' + 1)).1, by omega⟩ = j₁ := hv0
              rw [hu0', hv0', h01, h00]
              ring

private lemma mem_regularTriangulationOf_of_min_submatchings {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    {ω : Matrix (Fin n) (Fin r) ℝ}
    (hgen : Matrix.IsTropGeneric (Matrix.pointedAugment ((-ω).map WithBot.some)))
    {F : Finset (Fin n × Fin r)} (htree : (bipartiteGraph F).IsTree)
    (hmin : ∀ (k : ℕ) (_ : 2 ≤ k) (u : Fin k → Fin n) (v : Fin k → Fin r),
      Function.Injective u → Function.Injective v →
      (∀ t : Fin k, (u t, v t) ∈ F) → ∀ τ : Equiv.Perm (Fin k),
      ∑ t : Fin k, ω (u t) (v t) ≤ ∑ t : Fin k, ω (u t) (v (τ t))) :
    F ∈ regularTriangulationOf ω := by
  have hreg := isRegularTriangulationLifting_of_isTropGeneric hgen
  let y := (treePotentials hr htree ω).1; let x := (treePotentials hr htree ω).2
  have hEqF := (treePotentials_eq_on_edges hr htree ω).2
  have hstrict : ∀ (i : Fin n) (j : Fin r), (i, j) ∉ F → y i + x j < ω i j := fun i j hij ↦ by
    obtain ⟨p, hp, _⟩ := htree.existsUnique_path (Sum.inl i) (Sum.inr j)
    have hodd : p.length % 2 = 1 := by
      have h := (bipartiteGraph_walk_alternate p p.length le_rfl).1 rfl
      rw [p.getVert_length] at h
      rcases Nat.mod_two_eq_zero_or_one p.length with h0 | h1
      · simp [h0] at h
      · exact h1
    have hlen_ge3 : 3 ≤ p.length := by
      by_contra hlt
      have h1 : p.length = 1 := by omega
      cases p with
      | @cons _ b _ hab rest =>
        cases rest with
        | nil => exact hij hab
        | cons _ _ => simp at h1
    let k := (p.length + 1) / 2
    have hk_ge2 : 2 ≤ k := by omega
    have hplen : p.length = 2 * k - 1 := by omega
    have hL : ∀ t : Fin k, ∃ a, p.getVert (2 * t.1) = Sum.inl a := fun t ↦ by
      have h := (bipartiteGraph_walk_alternate p (2 * t.1) (by omega)).1 rfl
      cases hg : p.getVert (2 * t.1) with
      | inl a => exact ⟨a, rfl⟩ | inr _ => rw [hg] at h; simp [Nat.mul_mod_right] at h
    have hR : ∀ t : Fin k, ∃ b, p.getVert (2 * t.1 + 1) = Sum.inr b := fun t ↦ by
      have h := (bipartiteGraph_walk_alternate p (2 * t.1 + 1) (by omega)).1 rfl
      cases hg : p.getVert (2 * t.1 + 1) with
      | inr b => exact ⟨b, rfl⟩ | inl _ => rw [hg] at h; simp [Nat.add_mod, Nat.mul_mod_right] at h
    let u t := Classical.choose (hL t); let v t := Classical.choose (hR t)
    have hu t : p.getVert (2 * t.1) = Sum.inl (u t) := Classical.choose_spec (hL t)
    have hv t : p.getVert (2 * t.1 + 1) = Sum.inr (v t) := Classical.choose_spec (hR t)
    have hinj : ∀ a b : Fin (p.length + 1), p.getVert a.1 = p.getVert b.1 → a = b := fun a b h ↦ by
      have h1 : p.support[a.1]'(by rw [p.length_support]; exact a.isLt) =
          p.support[b.1]'(by rw [p.length_support]; exact b.isLt) := by
        rw [← p.getVert_eq_support_getElem (by omega), ← p.getVert_eq_support_getElem (by omega), h]
      exact Fin.ext ((List.Nodup.getElem_inj_iff hp.support_nodup).mp h1)
    have hu_inj : Function.Injective u := fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val (hinj ⟨2 * a.1, by omega⟩ ⟨2 * b.1, by omega⟩
        (by rw [hu, hu, h])); dsimp at this; omega)
    have hv_inj : Function.Injective v := fun a b h ↦ Fin.ext (by
      have := congrArg Fin.val (hinj ⟨2 * a.1 + 1, by omega⟩ ⟨2 * b.1 + 1, by omega⟩
        (by rw [hv, hv, h])); dsimp at this; omega)
    have hFmem t : (u t, v t) ∈ F := by
      have hadj := p.adj_getVert_succ (by omega : 2 * t.1 < p.length)
      rwa [hu t, hv t] at hadj
    have hu0 : u ⟨0, by omega⟩ = i := by
      have h := hu ⟨0, by omega⟩; simp at h; exact h.symm
    have hvk : v ⟨k - 1, by omega⟩ = j := by
      have h := hv ⟨k - 1, by omega⟩
      rw [show 2 * (k - 1) + 1 = p.length by omega, p.getVert_length] at h
      exact Sum.inr.inj h.symm
    let τ : Equiv.Perm (Fin k) := (cyclicShift (by omega : 0 < k)).symm
    have hτ_ne : τ ≠ 1 := fun h ↦ by
      have h0 := congrArg (fun e : Equiv.Perm (Fin k) ↦ (e ⟨0, by omega⟩).1) h
      have hval : (τ ⟨0, by omega⟩).1 = k - 1 := by
        rw [cyclicShift_symm_val]; dsimp; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      simp only [Equiv.Perm.coe_one, id_eq] at h0; omega
    have hle_τ := hmin k hk_ge2 u v hu_inj hv_inj hFmem τ
    have hne_sum : ∑ t : Fin k, ω (u t) (v t) ≠ ∑ t : Fin k, ω (u t) (v (τ t)) := fun heq ↦ by
      have hns := submatrix_isTropNonsingular_of_injective hgen hu_inj hv_inj
      have hcoe (σ : Equiv.Perm (Fin k)) :
          ∑ t : Fin k, ((-ω).map WithBot.some).submatrix u v t (σ t) =
            ((-(∑ t : Fin k, ω (u t) (v (σ t))) : ℝ) : WithBot ℝ) := by
        simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.neg_apply,
          ← Finset.sum_neg_distrib]
        exact (WithBot.coe_sum Finset.univ _).symm
      have htop : Matrix.tropPerm (((-ω).map WithBot.some).submatrix u v) =
          ((-(∑ t : Fin k, ω (u t) (v t)) : ℝ) : WithBot ℝ) :=
        le_antisymm (Matrix.tropPerm_le _ fun σ ↦ by
            rw [hcoe, WithBot.coe_le_coe]; linarith [hmin k hk_ge2 u v hu_inj hv_inj hFmem σ])
          (by
            have h1 := Matrix.le_tropPerm (((-ω).map WithBot.some).submatrix u v) 1
            rwa [hcoe 1, Equiv.Perm.coe_one] at h1)
      exact hτ_ne (hns.eq_of_tropPerm_eq (by rw [hcoe, ← heq, htop])
        (by rw [hcoe 1, Equiv.Perm.coe_one, htop]))
    have hsum_τ : ∑ t : Fin k, ω (u t) (v (τ t)) =
        ω i j + ∑ a : Fin (k - 1), ω (u ⟨a.1 + 1, by omega⟩) (v ⟨a.1, by omega⟩) := by
      let e : Fin ((k - 1) + 1) ≃ Fin k := finCongr (by omega)
      rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
      congr 1
      · have he0 : e 0 = ⟨0, by omega⟩ := Fin.ext rfl
        have hτ0 : τ ⟨0, by omega⟩ = ⟨k - 1, by omega⟩ := Fin.ext (by
          rw [cyclicShift_symm_val]; dsimp; rw [zero_add, Nat.mod_eq_of_lt (by omega)])
        rw [he0, hτ0, hu0, hvk]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hea : e a.succ = ⟨a.1 + 1, by omega⟩ := Fin.ext rfl
        have hτa : τ ⟨a.1 + 1, by omega⟩ = ⟨a.1, by omega⟩ := Fin.ext (by
          rw [cyclicShift_symm_val]; dsimp
          rw [show a.1 + 1 + k - 1 = a.1 + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)])
        rw [hea, hτa]
    have halt : y i + x j = walkAltSum ω p := (walkAltSum_eq_potentials ω p y x hEqF).symm
    rw [walkAltSum_path_eq ω (by omega) p hplen u v hu hv] at halt
    linarith [lt_of_le_of_ne hle_τ hne_sum]
  refine mem_regularTriangulationOf.mpr (isMaximalLowerFace_of_isTree hn hreg ?_ htree)
  refine (isLowerFace_iff_exists_potentials ω F).mpr
    ⟨y, x, fun i j ↦
      if h : (i, j) ∈ F then le_of_eq (hEqF (i, j) h) else le_of_lt (hstrict i j h), ?_⟩
  ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hp ↦ hEqF p hp, fun heq ↦ by by_contra hnot; exact ne_of_lt (hstrict p.1 p.2 hnot) heq⟩

private lemma pointedAugment_matching_iff {n r k : ℕ} {ω : Matrix (Fin n) (Fin r) ℝ}
    (hgen : Matrix.IsTropGeneric (Matrix.pointedAugment ((-ω).map WithBot.some)))
    {K : Finset (Fin n)} {J : Finset (Fin r)} (hK : K.card = k) (hJ : J.card = k)
    (σ : Equiv.Perm (Fin k)) :
    let I_set : Finset (Fin (r + n)) :=
      (Finset.univ \ J).map (Fin.castAddEmb n) ∪ K.map (Fin.natAddEmb r)
    have hI : I_set.card = r := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨b, _, hb⟩ := Finset.mem_map.mp h2
        have := congrArg Fin.val hb; simp at this; omega),
        Finset.card_map, Finset.card_map, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_fin, hK, hJ]
      have : k ≤ r := by rw [← hJ]; exact (Finset.card_le_univ J).trans (by simp)
      omega
    (∀ t : Fin k, (Fin.natAdd r (K.orderEmbOfFin hK t), J.orderEmbOfFin hJ (σ t)) ∈
      (matchingFieldOfGeneric hgen).edges ⟨I_set, hI⟩) ↔
    (∀ τ : Equiv.Perm (Fin k), τ ≠ σ →
      ∑ t : Fin k, ω (K.orderEmbOfFin hK t) (J.orderEmbOfFin hJ (σ t)) <
      ∑ t : Fin k, ω (K.orderEmbOfFin hK t) (J.orderEmbOfFin hJ (τ t))) := by
  classical
  intro I_set hI
  let W := Matrix.pointedAugment ((-ω).map WithBot.some)
  let Λ := matchingFieldOfGeneric hgen
  have hreal := matchingFieldOfGeneric_isRealizedBy hgen
  let I : RowSubset (r + n) r := ⟨I_set, hI⟩
  let u := K.orderEmbOfFin hK; let v := J.orderEmbOfFin hJ
  have hI_mem_nat (t : Fin k) : Fin.natAdd r (u t) ∈ I_set :=
    Finset.mem_union_right _ (Finset.mem_map.mpr ⟨u t, K.orderEmbOfFin_mem hK t, rfl⟩)
  have hI_mem_cast (j : Fin r) (hj : j ∉ J) : Fin.castAdd n j ∈ I_set :=
    Finset.mem_union_left _
      (Finset.mem_map.mpr ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩)
  -- For any permutation `τ : Equiv.Perm (Fin k)`, lift it to `lift τ : Equiv.Perm (Fin r)` on `I`.
  have hpos_of_mem : ∀ a : Fin r,
      (∃ j : Fin r, j ∉ J ∧ I.1.orderEmbOfFin I.2 a = Fin.castAdd n j) ∨
      (∃ t : Fin k, I.1.orderEmbOfFin I.2 a = Fin.natAdd r (u t)) := fun a ↦ by
    have ha := I.1.orderEmbOfFin_mem I.2 a
    rcases Finset.mem_union.mp ha with h1 | h2
    · obtain ⟨j, hj, hjeq⟩ := Finset.mem_map.mp h1
      exact Or.inl ⟨j, (Finset.mem_sdiff.mp hj).2, hjeq.symm⟩
    · obtain ⟨i, hi, hieq⟩ := Finset.mem_map.mp h2
      obtain ⟨t, rfl⟩ : ∃ t : Fin k, u t = i :=
        ⟨(K.orderIsoOfFin hK).symm ⟨i, hi⟩, by
          change ((K.orderIsoOfFin hK ((K.orderIsoOfFin hK).symm ⟨i, hi⟩)) : Fin n) = i; simp⟩
      exact Or.inr ⟨t, hieq.symm⟩
  let liftFun (τ : Equiv.Perm (Fin k)) (a : Fin r) : Fin r :=
    if h : ∃ j : Fin r, j ∉ J ∧ I.1.orderEmbOfFin I.2 a = Fin.castAdd n j then
      Classical.choose h
    else
      v (τ (Classical.choose ((hpos_of_mem a).resolve_left h)))
  have hlift_cast (τ : Equiv.Perm (Fin k)) (a : Fin r) {j : Fin r} (hj : j ∉ J)
      (ha : I.1.orderEmbOfFin I.2 a = Fin.castAdd n j) : liftFun τ a = j := by
    have hex : ∃ j' : Fin r, j' ∉ J ∧ I.1.orderEmbOfFin I.2 a = Fin.castAdd n j' := ⟨j, hj, ha⟩
    simp only [liftFun, dite_eq_left hex]
    exact Fin.castAdd_injective r n ((Classical.choose_spec hex).2.symm.trans ha)
  have hlift_nat (τ : Equiv.Perm (Fin k)) (a : Fin r) {t : Fin k}
      (ha : I.1.orderEmbOfFin I.2 a = Fin.natAdd r (u t)) : liftFun τ a = v (τ t) := by
    have hno : ¬ ∃ j : Fin r, j ∉ J ∧ I.1.orderEmbOfFin I.2 a = Fin.castAdd n j := by
      rintro ⟨j, _, hj⟩; rw [ha] at hj
      have := congrArg Fin.val hj; simp at this; omega
    simp only [liftFun, dite_eq_right hno]
    have hsp := Classical.choose_spec ((hpos_of_mem a).resolve_left hno)
    rw [u.injective (Fin.natAdd_injective n r (hsp.symm.trans ha))]
  have hlift_inj (τ : Equiv.Perm (Fin k)) : Function.Injective (liftFun τ) := fun a₁ a₂ heq ↦ by
    rcases hpos_of_mem a₁ with ⟨j₁, hj₁, ha₁⟩ | ⟨t₁, ha₁⟩ <;>
      rcases hpos_of_mem a₂ with ⟨j₂, hj₂, ha₂⟩ | ⟨t₂, ha₂⟩
    · rw [hlift_cast τ a₁ hj₁ ha₁, hlift_cast τ a₂ hj₂ ha₂] at heq
      exact (I.1.orderEmbOfFin I.2).injective (by rw [ha₁, ha₂, heq])
    · rw [hlift_cast τ a₁ hj₁ ha₁, hlift_nat τ a₂ ha₂] at heq
      exact absurd (heq ▸ J.orderEmbOfFin_mem hJ (τ t₂)) hj₁
    · rw [hlift_nat τ a₁ ha₁, hlift_cast τ a₂ hj₂ ha₂] at heq
      exact absurd (heq.symm ▸ J.orderEmbOfFin_mem hJ (τ t₁)) hj₂
    · rw [hlift_nat τ a₁ ha₁, hlift_nat τ a₂ ha₂] at heq
      exact (I.1.orderEmbOfFin I.2).injective (by rw [ha₁, ha₂, τ.injective (v.injective heq)])
  let lift (τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin r) :=
    Equiv.ofBijective (liftFun τ) (Finite.injective_iff_bijective.mp (hlift_inj τ))
  have hlift_wt (τ : Equiv.Perm (Fin k)) :
      matchingWeight W I (lift τ) = ((∑ t : Fin k, -ω (u t) (v (τ t)) : ℝ) : WithBot ℝ) := by
    rw [matchingWeight_def]
    let eK : Fin k ↪ Fin r :=
      ⟨fun t ↦ (I.1.orderIsoOfFin I.2).symm ⟨Fin.natAdd r (u t), hI_mem_nat t⟩,
      fun a b h ↦ u.injective (Fin.natAdd_injective n r (by
        have := congrArg (fun z ↦ ((I.1.orderIsoOfFin I.2 z) : Fin (r + n))) h; simpa using this))⟩
    have heK_apply t : I.1.orderEmbOfFin I.2 (eK t) = Fin.natAdd r (u t) := by
      change ((I.1.orderIsoOfFin I.2
        ((I.1.orderIsoOfFin I.2).symm ⟨Fin.natAdd r (u t), hI_mem_nat t⟩)) : Fin (r + n)) =
        Fin.natAdd r (u t)
      simp
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map eK)) fun a _ ha ↦ by
      rcases hpos_of_mem a with ⟨j, hj, haj⟩ | ⟨t, hat⟩
      · have hl : lift τ a = j := hlift_cast τ a hj haj
        rw [haj, hl]; simp [W, Matrix.pointedAugment_castAdd, Matrix.tropOne_apply]
      · exact absurd (Finset.mem_map.mpr ⟨t, Finset.mem_univ t,
          (I.1.orderEmbOfFin I.2).injective (by rw [heK_apply, hat])⟩) ha,
      Finset.sum_map]
    have hterm t : W (I.1.orderEmbOfFin I.2 (eK t)) (lift τ (eK t)) =
        ((-ω (u t) (v (τ t)) : ℝ) : WithBot ℝ) := by
      have hl : lift τ (eK t) = v (τ t) := hlift_nat τ (eK t) (heK_apply t)
      rw [heK_apply, hl]; simp [W, Matrix.pointedAugment_natAdd]
    rw [Finset.sum_congr rfl fun t _ ↦ hterm t, ← WithBot.coe_sum]
  have hΛ_cast (a : Fin r) {j : Fin r} (ha : I.1.orderEmbOfFin I.2 a = Fin.castAdd n j) :
      Λ I a = j := by
    by_contra hne
    have hbot : W (I.1.orderEmbOfFin I.2 a) (Λ I a) = ⊥ := by
      rw [ha]; simp [W, Matrix.pointedAugment_castAdd, Matrix.tropOne_apply, Ne.symm hne]
    have hwbot : matchingWeight W I (Λ I) = ⊥ := by
      rw [matchingWeight_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), hbot,
        WithBot.bot_add]
    exact (hreal I).1 hwbot
  have hΛ_eq_lift : ∃ τ₀ : Equiv.Perm (Fin k), Λ I = lift τ₀ := by
    have hJmem : ∀ t : Fin k, ∃ s : Fin k, v s =
        Λ I ((I.1.orderIsoOfFin I.2).symm ⟨Fin.natAdd r (u t), hI_mem_nat t⟩) := fun t ↦ by
      let a := (I.1.orderIsoOfFin I.2).symm ⟨Fin.natAdd r (u t), hI_mem_nat t⟩
      have ha : I.1.orderEmbOfFin I.2 a = Fin.natAdd r (u t) := by
        change ((I.1.orderIsoOfFin I.2 a) : Fin (r + n)) = _; simp [a]
      have hmemJ : Λ I a ∈ J := by
        by_contra hnotJ
        let a' := (I.1.orderIsoOfFin I.2).symm ⟨Fin.castAdd n (Λ I a), hI_mem_cast _ hnotJ⟩
        have ha' : I.1.orderEmbOfFin I.2 a' = Fin.castAdd n (Λ I a) := by
          change ((I.1.orderIsoOfFin I.2 a') : Fin (r + n)) = _; simp [a']
        have heq := (Λ I).injective ((hΛ_cast a' ha').trans rfl)
        have hcontr := congrArg (fun z ↦ (I.1.orderEmbOfFin I.2 z).1) heq
        rw [ha', ha] at hcontr; simp at hcontr; omega
      exact ⟨(J.orderIsoOfFin hJ).symm ⟨Λ I a, hmemJ⟩, by
        change ((J.orderIsoOfFin hJ ((J.orderIsoOfFin hJ).symm ⟨Λ I a, hmemJ⟩)) : Fin r) = Λ I a
        simp⟩
    let τfun t := Classical.choose (hJmem t)
    have hτ_inj : Function.Injective τfun := fun t₁ t₂ h ↦ by
      have h1 : v (τfun t₁) = _ := Classical.choose_spec (hJmem t₁)
      have h2 : v (τfun t₂) = _ := Classical.choose_spec (hJmem t₂)
      have heq := (Λ I).injective (h1.symm.trans (by rw [h]; exact h2))
      have hval := congrArg (fun z ↦ ((I.1.orderIsoOfFin I.2 z) : Fin (r + n))) heq
      simp only [OrderIso.apply_symm_apply] at hval
      exact u.injective (Fin.natAdd_injective n r hval)
    let τ₀ : Equiv.Perm (Fin k) := Equiv.ofBijective τfun (Finite.injective_iff_bijective.mp hτ_inj)
    refine ⟨τ₀, Equiv.ext fun a ↦ ?_⟩
    rcases hpos_of_mem a with ⟨j, hj, ha⟩ | ⟨t, ha⟩
    · rw [hΛ_cast a ha]; exact (hlift_cast τ₀ a hj ha).symm
    · have ha_eq : a = (I.1.orderIsoOfFin I.2).symm ⟨Fin.natAdd r (u t), hI_mem_nat t⟩ :=
        (I.1.orderEmbOfFin I.2).injective (by
          rw [ha]; change Fin.natAdd r (u t) = ((I.1.orderIsoOfFin I.2 _) : Fin (r + n)); simp)
      change Λ I a = liftFun τ₀ a
      rw [hlift_nat τ₀ a ha, ha_eq]; exact (Classical.choose_spec (hJmem t)).symm
  obtain ⟨τ₀, hτ₀⟩ := hΛ_eq_lift
  have hlift_inj_perm : Function.Injective lift := fun τ₁ τ₂ h ↦ Equiv.ext fun t ↦ by
    let a := (I.1.orderIsoOfFin I.2).symm ⟨Fin.natAdd r (u t), hI_mem_nat t⟩
    have ha : I.1.orderEmbOfFin I.2 a = Fin.natAdd r (u t) := by
      change ((I.1.orderIsoOfFin I.2 a) : Fin (r + n)) = _; simp [a]
    have h1 := congrArg (fun e : Equiv.Perm (Fin r) ↦ e a) h
    change liftFun τ₁ a = liftFun τ₂ a at h1
    rw [hlift_nat τ₁ a ha, hlift_nat τ₂ a ha] at h1; exact v.injective h1
  have hmem_iff : (∀ t : Fin k, (Fin.natAdd r (u t), v (σ t)) ∈ Λ.edges I) ↔ τ₀ = σ := by
    constructor
    · intro h; refine Equiv.ext fun t ↦ ?_
      obtain ⟨a, ha1, ha2⟩ := (mem_edges_iff Λ I _ _).mp (h t)
      rw [hτ₀] at ha2; have := hlift_nat τ₀ a ha1; exact v.injective (this.symm.trans ha2)
    · rintro rfl t
      let a := (I.1.orderIsoOfFin I.2).symm ⟨Fin.natAdd r (u t), hI_mem_nat t⟩
      have ha : I.1.orderEmbOfFin I.2 a = Fin.natAdd r (u t) := by
        change ((I.1.orderIsoOfFin I.2 a) : Fin (r + n)) = _; simp [a]
      exact (mem_edges_iff Λ I _ _).mpr ⟨a, ha, by rw [hτ₀]; exact hlift_nat τ₀ a ha⟩
  rw [hmem_iff]
  constructor
  · rintro rfl τ hne
    have hlt : matchingWeight W I (lift τ) < matchingWeight W I (Λ I) :=
      (hreal I).2 (lift τ) (by change lift τ ≠ Λ I; rw [hτ₀]; exact fun h ↦ hne (hlift_inj_perm h))
    rw [hτ₀, hlift_wt τ, hlift_wt τ₀, WithBot.coe_lt_coe, Finset.sum_neg_distrib,
      Finset.sum_neg_distrib] at hlt; linarith
  · intro hmin; by_contra hne
    have h1 := hmin τ₀ hne
    have hlt : matchingWeight W I (lift σ) < matchingWeight W I (Λ I) :=
      (hreal I).2 (lift σ) (by
        change lift σ ≠ Λ I; rw [hτ₀]; exact fun h ↦ hne (hlift_inj_perm h.symm))
    rw [hτ₀, hlift_wt σ, hlift_wt τ₀, WithBot.coe_lt_coe, Finset.sum_neg_distrib,
      Finset.sum_neg_distrib] at hlt; linarith

private lemma matchingFieldOfGeneric_eq_of_regularTriangulationOf_eq {n r : ℕ} (hn : 1 ≤ n)
    (hr : 1 ≤ r) {ω₁ ω₂ : Matrix (Fin n) (Fin r) ℝ}
    (hgen₁ : Matrix.IsTropGeneric (Matrix.pointedAugment ((-ω₁).map WithBot.some)))
    (hgen₂ : Matrix.IsTropGeneric (Matrix.pointedAugment ((-ω₂).map WithBot.some)))
    (heq : regularTriangulationOf ω₁ = regularTriangulationOf ω₂) :
    matchingFieldOfGeneric hgen₁ = matchingFieldOfGeneric hgen₂ := by
  classical
  let Λ₁ := matchingFieldOfGeneric hgen₁; let Λ₂ := matchingFieldOfGeneric hgen₂
  have hreal₁ := matchingFieldOfGeneric_isRealizedBy hgen₁
  have hreal₂ := matchingFieldOfGeneric_isRealizedBy hgen₂
  funext I
  let K : Finset (Fin n) := Finset.univ.filter fun i ↦ Fin.natAdd r i ∈ I.1
  let J : Finset (Fin r) := Finset.univ.filter fun j ↦ Fin.castAdd n j ∉ I.1
  have hI_eq : I.1 = (Finset.univ \ J).map (Fin.castAddEmb n) ∪ K.map (Fin.natAddEmb r) := by
    ext z; simp only [Finset.mem_union, Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ,
      true_and, K, J, Finset.mem_filter, not_not, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
    refine Fin.addCases (m := r) (n := n) (fun a ↦ ?_) (fun b ↦ ?_) z
    · constructor
      · intro h; exact Or.inl ⟨a, h, rfl⟩
      · rintro (⟨a', h, he⟩ | ⟨b, _, he⟩)
        · rw [Fin.castAdd_injective r n he] at h; exact h
        · have := congrArg Fin.val he; simp at this; omega
    · constructor
      · intro h; exact Or.inr ⟨b, h, rfl⟩
      · rintro (⟨a, _, he⟩ | ⟨b', h, he⟩)
        · have := congrArg Fin.val he; simp at this; omega
        · rw [Fin.natAdd_injective n r he] at h; exact h
  have hKJ : K.card = J.card := by
    have hcard := congrArg Finset.card hI_eq
    rw [I.2, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun z h1 h2 ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨b, _, hb⟩ := Finset.mem_map.mp h2
      have := congrArg Fin.val hb; simp at this; omega),
      Finset.card_map, Finset.card_map, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin] at hcard
    have : J.card ≤ r := (Finset.card_le_univ J).trans (by simp)
    omega
  let k := K.card; have hK : K.card = k := rfl; have hJ : J.card = k := hKJ.symm
  let u := K.orderEmbOfFin hK; let v := J.orderEmbOfFin hJ
  have hI_sub : I = ⟨(Finset.univ \ J).map (Fin.castAddEmb n) ∪ K.map (Fin.natAddEmb r), by
      rw [← hI_eq]; exact I.2⟩ := Subtype.ext hI_eq
  -- Extract the permutation `σ : Equiv.Perm (Fin k)` given by `Λ₁` on `I`.
  have hcast_eq : ∀ (Λ : MatchingField (r + n) r) (W : Matrix (Fin (r + n)) (Fin r) (WithBot ℝ)),
      W = Matrix.pointedAugment ((-ω₁).map WithBot.some) ∨
      W = Matrix.pointedAugment ((-ω₂).map WithBot.some) →
      Λ.IsRealizedBy W → ∀ a j, I.1.orderEmbOfFin I.2 a = Fin.castAdd n j → Λ I a = j := by
    intro Λ W hW hr a j ha; by_contra hne
    have hbot : W (I.1.orderEmbOfFin I.2 a) (Λ I a) = ⊥ := by
      rcases hW with rfl | rfl <;>
        simp [ha, Matrix.pointedAugment_castAdd, Matrix.tropOne_apply, Ne.symm hne]
    exact (hr I).1 (by
      rw [matchingWeight_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), hbot,
        WithBot.bot_add])
  have hex_σ (t : Fin k) : ∃ s : Fin k, (Fin.natAdd r (u t), v s) ∈ Λ₁.edges I := by
    have hmem : Fin.natAdd r (u t) ∈ I.1 := (Finset.mem_filter.mp (K.orderEmbOfFin_mem hK t)).2
    let a := (I.1.orderIsoOfFin I.2).symm ⟨Fin.natAdd r (u t), hmem⟩
    have ha : I.1.orderEmbOfFin I.2 a = Fin.natAdd r (u t) := by
      change ((I.1.orderIsoOfFin I.2 a) : Fin (r + n)) = _; simp [a]
    have hjJ : Λ₁ I a ∈ J := by
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, fun hcast ↦ ?_⟩
      let a' := (I.1.orderIsoOfFin I.2).symm ⟨Fin.castAdd n (Λ₁ I a), hcast⟩
      have ha' : I.1.orderEmbOfFin I.2 a' = Fin.castAdd n (Λ₁ I a) := by
        change ((I.1.orderIsoOfFin I.2 a') : Fin (r + n)) = _; simp [a']
      have heq := (Λ₁ I).injective (hcast_eq Λ₁ _ (Or.inl rfl) hreal₁ a' _ ha')
      have hc := congrArg (fun z ↦ (I.1.orderEmbOfFin I.2 z).1) heq
      rw [ha', ha] at hc; simp at hc; omega
    exact ⟨(J.orderIsoOfFin hJ).symm ⟨Λ₁ I a, hjJ⟩, (mem_edges_iff Λ₁ I _ _).mpr ⟨a, ha, by
      symm
      change ((J.orderIsoOfFin hJ ((J.orderIsoOfFin hJ).symm ⟨Λ₁ I a, hjJ⟩)) : Fin r) = Λ₁ I a
      simp⟩⟩
  let σfun t := Classical.choose (hex_σ t)
  have hσ_mem t : (Fin.natAdd r (u t), v (σfun t)) ∈ Λ₁.edges I := Classical.choose_spec (hex_σ t)
  have hσ_inj : Function.Injective σfun := fun t₁ t₂ h ↦ by
    obtain ⟨a₁, ha₁, hb₁⟩ := (mem_edges_iff Λ₁ I _ _).mp (hσ_mem t₁)
    obtain ⟨a₂, ha₂, hb₂⟩ := (mem_edges_iff Λ₁ I _ _).mp (hσ_mem t₂)
    have haeq : a₁ = a₂ := (Λ₁ I).injective (hb₁.trans (by rw [h]; exact hb₂.symm))
    rw [haeq] at ha₁; exact u.injective (Fin.natAdd_injective n r (ha₁.symm.trans ha₂))
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective σfun (Finite.injective_iff_bijective.mp hσ_inj)
  have hmin₁ := (pointedAugment_matching_iff hgen₁ hK hJ σ).mp (by
    rw [← hI_sub]; exact fun t ↦ hσ_mem t)
  obtain ⟨F, hFT₁, hFmem⟩ := exists_mem_regularTriangulationOf_of_min_matching hn hr
    (isRegularTriangulationLifting_of_isTropGeneric hgen₁)
    (u := u) (v := fun t ↦ v (σ t)) u.injective (v.injective.comp σ.injective)
    (fun τ hne ↦ by
      have h := hmin₁ (τ.trans σ) fun h1 ↦ hne (Equiv.ext fun t ↦ σ.injective (by
        simpa [Equiv.trans_apply] using congrArg (fun e : Equiv.Perm (Fin k) ↦ e t) h1))
      simpa [Equiv.trans_apply] using h)
  have hFT₂ : F ∈ regularTriangulationOf ω₂ := heq ▸ hFT₁
  have hmin₂ : ∀ τ : Equiv.Perm (Fin k), τ ≠ σ →
      ∑ t : Fin k, ω₂ (u t) (v (σ t)) < ∑ t : Fin k, ω₂ (u t) (v (τ t)) := fun τ hne ↦ by
    have hle := min_matching_of_mem_regularTriangulationOf hFT₂
      (u := u) (v := fun t ↦ v (σ t)) hFmem (τ.trans σ.symm)
    have hle' : ∑ t : Fin k, ω₂ (u t) (v (σ t)) ≤ ∑ t : Fin k, ω₂ (u t) (v (τ t)) := by
      simpa [Equiv.trans_apply] using hle
    refine lt_of_le_of_ne hle' fun heqs ↦ ?_
    have hns := submatrix_isTropNonsingular_of_injective hgen₂ u.injective v.injective
    have hcoe (ρ : Equiv.Perm (Fin k)) :
        ∑ t : Fin k, ((-ω₂).map WithBot.some).submatrix u v t (ρ t) =
          ((-(∑ t : Fin k, ω₂ (u t) (v (ρ t))) : ℝ) : WithBot ℝ) := by
      simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.neg_apply,
        ← Finset.sum_neg_distrib]
      exact (WithBot.coe_sum Finset.univ _).symm
    have htop : Matrix.tropPerm (((-ω₂).map WithBot.some).submatrix u v) =
        ((-(∑ t : Fin k, ω₂ (u t) (v (σ t))) : ℝ) : WithBot ℝ) :=
      le_antisymm (Matrix.tropPerm_le _ fun ρ ↦ by
          rw [hcoe, WithBot.coe_le_coe]
          have h := min_matching_of_mem_regularTriangulationOf hFT₂
            (u := u) (v := fun t ↦ v (σ t)) hFmem (ρ.trans σ.symm)
          simp only [Equiv.trans_apply, Equiv.apply_symm_apply] at h; linarith)
        (by rw [← hcoe σ]; exact Matrix.le_tropPerm _ σ)
    exact hne (hns.eq_of_tropPerm_eq (by rw [hcoe, ← heqs, htop]) (by rw [hcoe, htop]))
  have hmem₂ : ∀ t : Fin k, (Fin.natAdd r (u t), v (σ t)) ∈ Λ₂.edges I := by
    rw [hI_sub]; exact (pointedAugment_matching_iff hgen₂ hK hJ σ).mpr hmin₂
  refine Equiv.ext fun a ↦ ?_
  have ha : I.1.orderEmbOfFin I.2 a ∈
      (Finset.univ \ J).map (Fin.castAddEmb n) ∪ K.map (Fin.natAddEmb r) :=
    hI_eq ▸ I.1.orderEmbOfFin_mem I.2 a
  rcases Finset.mem_union.mp ha with h1 | h2
  · obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h1
    rw [hcast_eq Λ₁ _ (Or.inl rfl) hreal₁ a j hj.symm,
      hcast_eq Λ₂ _ (Or.inr rfl) hreal₂ a j hj.symm]
  · obtain ⟨i, hi, hieq⟩ := Finset.mem_map.mp h2
    obtain ⟨t, rfl⟩ : ∃ t : Fin k, u t = i :=
      ⟨(K.orderIsoOfFin hK).symm ⟨i, hi⟩, by
        change ((K.orderIsoOfFin hK ((K.orderIsoOfFin hK).symm ⟨i, hi⟩)) : Fin n) = i; simp⟩
    obtain ⟨a₁, ha₁, hb₁⟩ := (mem_edges_iff Λ₁ I _ _).mp (hσ_mem t)
    obtain ⟨a₂, ha₂, hb₂⟩ := (mem_edges_iff Λ₂ I _ _).mp (hmem₂ t)
    have h1 := (I.1.orderEmbOfFin I.2).injective (ha₁.trans hieq)
    have h2 := (I.1.orderEmbOfFin I.2).injective (ha₂.trans hieq)
    change Λ₁ I a = Λ₂ I a
    rw [← h1, hb₁, h1, ← h2, hb₂]; rfl

private lemma regularTriangulationOf_eq_of_matchingFieldOfGeneric_eq {n r : ℕ} (hn : 1 ≤ n)
    (hr : 1 ≤ r) {ω₁ ω₂ : Matrix (Fin n) (Fin r) ℝ}
    (hgen₁ : Matrix.IsTropGeneric (Matrix.pointedAugment ((-ω₁).map WithBot.some)))
    (hgen₂ : Matrix.IsTropGeneric (Matrix.pointedAugment ((-ω₂).map WithBot.some)))
    (heq : matchingFieldOfGeneric hgen₁ = matchingFieldOfGeneric hgen₂) :
    regularTriangulationOf ω₁ = regularTriangulationOf ω₂ := by
  classical
  have hsub : ∀ {ωa ωb : Matrix (Fin n) (Fin r) ℝ}
      (ha : Matrix.IsTropGeneric (Matrix.pointedAugment ((-ωa).map WithBot.some)))
      (hb : Matrix.IsTropGeneric (Matrix.pointedAugment ((-ωb).map WithBot.some))),
      matchingFieldOfGeneric ha = matchingFieldOfGeneric hb →
      regularTriangulationOf ωa ⊆ regularTriangulationOf ωb := fun {ωa ωb} ha hb hm F hFa ↦ by
    have htree := isTree_of_mem_regularTriangulationOf hn hr
      (isRegularTriangulationLifting_of_isTropGeneric ha) hFa
    refine mem_regularTriangulationOf_of_min_submatchings hn hr hb htree
      fun k _ u v hu hv hmem τ ↦ ?_
    let K := Finset.univ.image u; let J := Finset.univ.image v
    have hK : K.card = k := by
      rw [Finset.card_image_of_injective _ hu, Finset.card_univ, Fintype.card_fin]
    have hJ : J.card = k := by
      rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
    let eu : Fin k ≃ Fin k := Equiv.ofBijective
      (fun t ↦ (K.orderIsoOfFin hK).symm ⟨u t, Finset.mem_image_of_mem u (Finset.mem_univ t)⟩)
      (Finite.injective_iff_bijective.mp fun a b h ↦ hu (by
        simpa using congrArg (fun z ↦ ((K.orderIsoOfFin hK z) : Fin n)) h))
    let ev : Fin k ≃ Fin k := Equiv.ofBijective
      (fun t ↦ (J.orderIsoOfFin hJ).symm ⟨v t, Finset.mem_image_of_mem v (Finset.mem_univ t)⟩)
      (Finite.injective_iff_bijective.mp fun a b h ↦ hv (by
        simpa using congrArg (fun z ↦ ((J.orderIsoOfFin hJ z) : Fin r)) h))
    have heu t : K.orderEmbOfFin hK (eu t) = u t := by
      change ((K.orderIsoOfFin hK (eu t)) : Fin n) = u t; simp [eu]
    have hev t : J.orderEmbOfFin hJ (ev t) = v t := by
      change ((J.orderIsoOfFin hJ (ev t)) : Fin r) = v t; simp [ev]
    let σ : Equiv.Perm (Fin k) := eu.symm.trans ev
    have hmin_a : ∀ ρ : Equiv.Perm (Fin k), ρ ≠ σ →
        ∑ t : Fin k, ωa (K.orderEmbOfFin hK t) (J.orderEmbOfFin hJ (σ t)) <
        ∑ t : Fin k, ωa (K.orderEmbOfFin hK t) (J.orderEmbOfFin hJ (ρ t)) := fun ρ hne ↦ by
      have hle := min_matching_of_mem_regularTriangulationOf hFa hmem (eu.trans (ρ.trans ev.symm))
      have hs1 : ∑ t : Fin k, ωa (K.orderEmbOfFin hK t) (J.orderEmbOfFin hJ (σ t)) =
          ∑ t : Fin k, ωa (u t) (v t) := by
        rw [← Equiv.sum_comp eu]; refine Finset.sum_congr rfl fun t _ ↦ by
          simp [σ, heu, hev]
      have hs2 : ∑ t : Fin k, ωa (K.orderEmbOfFin hK t) (J.orderEmbOfFin hJ (ρ t)) =
          ∑ t : Fin k, ωa (u t) (v (ev.symm (ρ (eu t)))) := by
        rw [← Equiv.sum_comp eu]; refine Finset.sum_congr rfl fun t _ ↦ by
          rw [heu, ← hev (ev.symm (ρ (eu t))), Equiv.apply_symm_apply]
      refine lt_of_le_of_ne (by
        rw [hs1, hs2]; simpa [Equiv.trans_apply] using hle) fun heqs ↦ ?_
      have hns := submatrix_isTropNonsingular_of_injective ha (K.orderEmbOfFin hK).injective
        (J.orderEmbOfFin hJ).injective
      have hcoe (π : Equiv.Perm (Fin k)) :
          ∑ t : Fin k, ((-ωa).map WithBot.some).submatrix (K.orderEmbOfFin hK)
            (J.orderEmbOfFin hJ) t (π t) =
            ((-(∑ t : Fin k, ωa (K.orderEmbOfFin hK t) (J.orderEmbOfFin hJ (π t))) : ℝ) :
              WithBot ℝ) := by
        simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.neg_apply,
          ← Finset.sum_neg_distrib]
        exact (WithBot.coe_sum Finset.univ _).symm
      have htop : Matrix.tropPerm (((-ωa).map WithBot.some).submatrix (K.orderEmbOfFin hK)
          (J.orderEmbOfFin hJ)) =
          ((-(∑ t : Fin k, ωa (K.orderEmbOfFin hK t) (J.orderEmbOfFin hJ (σ t))) : ℝ) :
            WithBot ℝ) :=
        le_antisymm (Matrix.tropPerm_le _ fun π ↦ by
            rw [hcoe, WithBot.coe_le_coe]
            have hleπ := min_matching_of_mem_regularTriangulationOf hFa hmem
              (eu.trans (π.trans ev.symm))
            have hπ2 : ∑ t : Fin k, ωa (K.orderEmbOfFin hK t) (J.orderEmbOfFin hJ (π t)) =
                ∑ t : Fin k, ωa (u t) (v ((eu.trans (π.trans ev.symm)) t)) := by
              rw [← Equiv.sum_comp eu]; refine Finset.sum_congr rfl fun t _ ↦ by
                simp only [Equiv.trans_apply, heu]
                rw [← hev (ev.symm (π (eu t))), Equiv.apply_symm_apply]
            rw [hs1, hπ2]; linarith)
          (by rw [← hcoe σ]; exact Matrix.le_tropPerm _ σ)
      exact hne (hns.eq_of_tropPerm_eq (by rw [hcoe, ← heqs, htop]) (by rw [hcoe, htop]))
    have hmin_b := (pointedAugment_matching_iff hb hK hJ σ).mp
      (hm ▸ (pointedAugment_matching_iff ha hK hJ σ).mpr hmin_a)
    let ρ : Equiv.Perm (Fin k) := eu.symm.trans (τ.trans ev)
    have hs1 : ∑ t : Fin k, ωb (K.orderEmbOfFin hK t) (J.orderEmbOfFin hJ (σ t)) =
        ∑ t : Fin k, ωb (u t) (v t) := by
      rw [← Equiv.sum_comp eu]; refine Finset.sum_congr rfl fun t _ ↦ by simp [σ, heu, hev]
    have hs2 : ∑ t : Fin k, ωb (K.orderEmbOfFin hK t) (J.orderEmbOfFin hJ (ρ t)) =
        ∑ t : Fin k, ωb (u t) (v (τ t)) := by
      rw [← Equiv.sum_comp eu]; refine Finset.sum_congr rfl fun t _ ↦ by simp [ρ, heu, hev]
    by_cases hρ : ρ = σ
    · rw [← hs1, ← hs2, hρ]
    · exact le_of_lt (by rw [← hs1, ← hs2]; exact hmin_b ρ hρ)
  exact Finset.Subset.antisymm (hsub hgen₁ hgen₂ heq) (hsub hgen₂ hgen₁ heq.symm)

/-- Auxiliary bijection between regular triangulations of $\Delta^{n-1} \times \Delta^{r-1}$ and
pointed coherent matching fields of type `(r + n, r)`. -/
noncomputable def regularTriangulationsEquivPointedAdd (n r : ℕ) (hn : 1 ≤ n) (hr : 1 ≤ r) :
    { T // T ∈ regularTriangulations n r } ≃
      { Λ // Λ ∈ pointedCoherentMatchingFields (r + n) r } where
  toFun T :=
    let hgen_ex := exists_tropGeneric_eq_regularTriangulationOf hn hr
      (Classical.choose_spec (mem_regularTriangulations.mp T.2)).1
    let ω := Classical.choose hgen_ex
    let hgen := (Classical.choose_spec hgen_ex).1
    ⟨matchingFieldOfGeneric hgen, mem_pointedCoherentMatchingFields.mpr
      (isPointed_add_iff_exists_pointedAugment.mpr
        ⟨-ω, matchingFieldOfGeneric_isRealizedBy hgen⟩)⟩
  invFun Λ :=
    let hB := isPointed_add_iff_exists_pointedAugment.mp
      (mem_pointedCoherentMatchingFields.mp Λ.2)
    let B := Classical.choose hB
    let hreal := Classical.choose_spec hB
    let hgen : Matrix.IsTropGeneric (Matrix.pointedAugment ((-(-B)).map WithBot.some)) := by
      simpa only [neg_neg] using hreal.isTropGeneric
    ⟨regularTriangulationOf (-B), mem_regularTriangulations.mpr
      ⟨-B, isRegularTriangulationLifting_of_isTropGeneric hgen, rfl⟩⟩
  left_inv T := by
    apply Subtype.ext
    dsimp only
    let hT := Classical.choose_spec (mem_regularTriangulations.mp T.2)
    let hgen_ex := exists_tropGeneric_eq_regularTriangulationOf hn hr hT.1
    let ω := Classical.choose hgen_ex
    have hω := Classical.choose_spec hgen_ex
    let Λ := matchingFieldOfGeneric hω.1
    have hΛ : Λ ∈ pointedCoherentMatchingFields (r + n) r :=
      mem_pointedCoherentMatchingFields.mpr
        (isPointed_add_iff_exists_pointedAugment.mpr ⟨-ω, matchingFieldOfGeneric_isRealizedBy hω.1⟩)
    let hB := isPointed_add_iff_exists_pointedAugment.mp (mem_pointedCoherentMatchingFields.mp hΛ)
    let B := Classical.choose hB
    have hreal : Λ.IsRealizedBy (Matrix.pointedAugment (B.map WithBot.some)) :=
      Classical.choose_spec hB
    have hgenB : Matrix.IsTropGeneric (Matrix.pointedAugment ((-(-B)).map WithBot.some)) := by
      simpa only [neg_neg] using hreal.isTropGeneric
    have hrealB : Λ.IsRealizedBy (Matrix.pointedAugment ((-(-B)).map WithBot.some)) := by
      simpa only [neg_neg] using hreal
    have hmf_eq : matchingFieldOfGeneric hgenB = matchingFieldOfGeneric hω.1 :=
      (matchingFieldOfGeneric_isRealizedBy hgenB).eq_of_isRealizedBy hrealB
    exact (regularTriangulationOf_eq_of_matchingFieldOfGeneric_eq hn hr hgenB hω.1 hmf_eq).trans
      (hω.2.trans hT.2)
  right_inv Λ := by
    apply Subtype.ext
    dsimp only
    let hB := isPointed_add_iff_exists_pointedAugment.mp (mem_pointedCoherentMatchingFields.mp Λ.2)
    let B := Classical.choose hB
    have hreal : Λ.1.IsRealizedBy (Matrix.pointedAugment (B.map WithBot.some)) :=
      Classical.choose_spec hB
    have hgenB : Matrix.IsTropGeneric (Matrix.pointedAugment ((-(-B)).map WithBot.some)) := by
      simpa only [neg_neg] using hreal.isTropGeneric
    have hrealB : Λ.1.IsRealizedBy (Matrix.pointedAugment ((-(-B)).map WithBot.some)) := by
      simpa only [neg_neg] using hreal
    have hTmem : regularTriangulationOf (-B) ∈ regularTriangulations n r :=
      mem_regularTriangulations.mpr ⟨-B, isRegularTriangulationLifting_of_isTropGeneric hgenB, rfl⟩
    let hT := Classical.choose_spec (mem_regularTriangulations.mp hTmem)
    let hgen_ex := exists_tropGeneric_eq_regularTriangulationOf hn hr hT.1
    have hω := Classical.choose_spec hgen_ex
    have hmf_eq := matchingFieldOfGeneric_eq_of_regularTriangulationOf_eq hn hr hω.1 hgenB
      (hω.2.trans hT.2)
    exact hmf_eq.trans ((matchingFieldOfGeneric_isRealizedBy hgenB).eq_of_isRealizedBy hrealB)

/-- The Develin–Sturmfels–Fink–Rincón bijection between regular triangulations of
$\Delta^{n-1} \times \Delta^{r-1}$ and pointed coherent matching fields of type `(n + r, r)`. -/
noncomputable def regularTriangulationsEquivPointed (n r : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r) :
    { T // T ∈ regularTriangulations n r } ≃
      { Λ // Λ ∈ pointedCoherentMatchingFields (n + r) r } :=
  (regularTriangulationsEquivPointedAdd n r hn (by omega)).trans
    (Equiv.cast (congrArg (fun m ↦ { Λ // Λ ∈ pointedCoherentMatchingFields m r })
      (Nat.add_comm r n)))

/-- The number of regular triangulations of $\Delta^{n-1} \times \Delta^{r-1}$ equals the number of
pointed coherent matching fields of type `(n + r, r)` (`1 ≤ n`, `2 ≤ r`). -/
theorem card_regularTriangulations_eq_card_pointed (n r : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r) :
    (regularTriangulations n r).card = (pointedCoherentMatchingFields (n + r) r).card := by
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (regularTriangulationsEquivPointed n r hn hr)

/-! ### Concrete Witness: Regular Triangulations of $\Delta^1 \times \Delta^1$ -/

/-- The square $\Delta^1 \times \Delta^1$ admits exactly two regular triangulations. -/
theorem card_regularTriangulations_two_two : (regularTriangulations 2 2).card = 2 := by
  classical
  let e00 : Fin 2 × Fin 2 := (0, 0); let e01 : Fin 2 × Fin 2 := (0, 1)
  let e10 : Fin 2 × Fin 2 := (1, 0); let e11 : Fin 2 × Fin 2 := (1, 1)
  let T₁ : Finset (Finset (Fin 2 × Fin 2)) := {{e00, e01, e11}, {e00, e10, e11}}
  let T₂ : Finset (Finset (Fin 2 × Fin 2)) := {{e00, e01, e10}, {e01, e10, e11}}
  have hTne : T₁ ≠ T₂ := fun h ↦ by
    have hm : ({e00, e01, e11} : Finset _) ∈ T₂ := h ▸ by simp [T₁]
    simp only [T₂, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2
    · have h11 : e11 ∈ ({e00, e01, e10} : Finset _) := h1 ▸ by simp
      simp [e00, e01, e10, e11] at h11
    · have h00 : e00 ∈ ({e01, e10, e11} : Finset _) := h2 ▸ by simp
      simp [e00, e01, e10, e11] at h00
  have hchar : ∀ ω : Matrix (Fin 2) (Fin 2) ℝ,
      (ω 0 0 + ω 1 1 < ω 0 1 + ω 1 0 →
        IsRegularTriangulationLifting ω ∧ regularTriangulationOf ω = T₁) ∧
      (ω 0 1 + ω 1 0 < ω 0 0 + ω 1 1 →
        IsRegularTriangulationLifting ω ∧ regularTriangulationOf ω = T₂) := by
    intro ω
    have hdiag : ∀ (a b c d : Fin 2), a ≠ c → b ≠ d →
        ω a b + ω c d < ω a d + ω c b →
        IsRegularTriangulationLifting ω ∧
          regularTriangulationOf ω = {{(a, b), (a, d), (c, d)}, {(a, b), (c, b), (c, d)}} := by
      intro a b c d hac hbd hlt
      have hreg : IsRegularTriangulationLifting ω := fun F hF ↦ by
        rw [affineIndependent_simplexProdVertex_iff_acyclic]
        obtain ⟨y, x, hle, hFeq⟩ := (isLowerFace_iff_exists_potentials ω F).mp hF
        have hnotall : ¬ ((a, d) ∈ F ∧ (c, b) ∈ F) := fun ⟨h1, h2⟩ ↦ by
          rw [hFeq] at h1 h2
          linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2, hle a b, hle c d]
        by_contra hnot
        obtain ⟨_, cyc, hcyc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp hnot
        obtain ⟨k, hk, u, v, hu, hv, hm1, hm2⟩ := exists_bipartite_cycle_matchings hcyc
        have hk2 : k = 2 := by
          have := Fintype.card_le_of_injective u hu; simp at this; omega
        subst hk2
        have hfull : ∀ p : Fin 2 × Fin 2, p ∈ F := fun ⟨i, j⟩ ↦ by
          have hu_s : Function.Surjective u := Finite.injective_iff_surjective.mp hu
          have hv_s : Function.Surjective v := Finite.injective_iff_surjective.mp hv
          obtain ⟨t₁, rfl⟩ := hu_s i; obtain ⟨t₂, rfl⟩ := hv_s j
          by_cases ht : t₁ = t₂
          · subst ht; exact hm1 t₁
          · have hsh : cyclicShift (by omega : 0 < 2) t₁ = t₂ := by
              apply Fin.ext
              rw [cyclicShift_val]
              fin_cases t₁ <;> fin_cases t₂ <;> simp_all
            rw [← hsh]; exact hm2 t₁
        exact hnotall ⟨hfull (a, d), hfull (c, b)⟩
      refine ⟨hreg, Finset.ext fun F ↦ ?_⟩
      have htree_mk (p : Fin 2 × Fin 2) (hp : p = (a, d) ∨ p = (c, b)) :
          IsLowerFace ω {(a, b), p, (c, d)} ∧
            (bipartiteGraph ({(a, b), p, (c, d)} : Finset _)).IsTree := by
        have hlf : IsLowerFace ω {(a, b), p, (c, d)} := by
          rw [isLowerFace_iff_exists_potentials]
          rcases hp with rfl | rfl
          · refine ⟨fun i ↦ if i = a then 0 else ω c d - ω a d,
              fun j ↦ if j = b then ω a b else ω a d, fun i j ↦ ?_, ?_⟩
            · have hi : i = a ∨ i = c := by omega
              have hj : j = b ∨ j = d := by omega
              rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
              · simp
              · simp [hbd.symm]
              · simp only [hac.symm, ↓reduceIte]; linarith
              · simp [hac.symm, hbd.symm]
            · ext ⟨i, j⟩
              have hi : i = a ∨ i = c := by omega
              have hj : j = b ∨ j = d := by omega
              rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
              · simp
              · simp [hbd.symm]
              · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
                  Finset.mem_univ, true_and, Prod.mk.injEq, hac.symm, hbd, and_false,
                  false_and, or_self, ↓reduceIte, false_iff]
                intro h; linarith
              · simp [hac.symm, hbd.symm]
          · refine ⟨fun i ↦ if i = a then ω a b else ω c b,
              fun j ↦ if j = b then 0 else ω c d - ω c b, fun i j ↦ ?_, ?_⟩
            · have hi : i = a ∨ i = c := by omega
              have hj : j = b ∨ j = d := by omega
              rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
              · simp
              · simp only [hbd.symm, ↓reduceIte]; linarith
              · simp [hac.symm]
              · simp [hac.symm, hbd.symm]
            · ext ⟨i, j⟩
              have hi : i = a ∨ i = c := by omega
              have hj : j = b ∨ j = d := by omega
              rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
              · simp
              · simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
                  Finset.mem_univ, true_and, Prod.mk.injEq, hac, hbd.symm, and_false,
                  false_and, or_self, ↓reduceIte, false_iff]
                intro h; linarith
              · simp [hac.symm]
              · simp [hac.symm, hbd.symm]
        refine ⟨hlf, ⟨⟨fun u v ↦ ?_⟩,
          (affineIndependent_simplexProdVertex_iff_acyclic _).mp (hreg _ hlf)⟩⟩
        have h1 : (bipartiteGraph ({(a, b), p, (c, d)} : Finset _)).Adj (Sum.inl a) (Sum.inr b) :=
          by simp
        have h2 : (bipartiteGraph ({(a, b), p, (c, d)} : Finset _)).Adj (Sum.inl c) (Sum.inr d) :=
          by simp
        rcases hp with rfl | rfl
        · have h3 : (bipartiteGraph ({(a, b), (a, d), (c, d)} : Finset _)).Adj
              (Sum.inl a) (Sum.inr d) := by simp
          have hreach : ∀ w, (bipartiteGraph ({(a, b), (a, d), (c, d)} : Finset _)).Reachable
              (Sum.inl a) w := by
            rintro (i | j)
            · rcases (show i = a ∨ i = c by omega) with rfl | rfl
              · exact .refl _
              · exact h3.reachable.trans h2.symm.reachable
            · rcases (show j = b ∨ j = d by omega) with rfl | rfl
              · exact h1.reachable
              · exact h3.reachable
          exact (hreach u).symm.trans (hreach v)
        · have h3 : (bipartiteGraph ({(a, b), (c, b), (c, d)} : Finset _)).Adj
              (Sum.inl c) (Sum.inr b) := by simp
          have hreach : ∀ w, (bipartiteGraph ({(a, b), (c, b), (c, d)} : Finset _)).Reachable
              (Sum.inr b) w := by
            rintro (i | j)
            · rcases (show i = a ∨ i = c by omega) with rfl | rfl
              · exact h1.symm.reachable
              · exact h3.symm.reachable
            · rcases (show j = b ∨ j = d by omega) with rfl | rfl
              · exact .refl _
              · exact h3.symm.reachable.trans h2.reachable
          exact (hreach u).symm.trans (hreach v)
      constructor
      · intro hF
        have hcard := card_eq_of_mem_regularTriangulationOf (by omega) (by omega) hreg hF
        obtain ⟨y, x, hle, hFeq⟩ := (isLowerFace_iff_exists_potentials ω F).mp
          (mem_regularTriangulationOf.mp hF).1
        have hnotboth : ¬ ((a, d) ∈ F ∧ (c, b) ∈ F) := fun ⟨h1, h2⟩ ↦ by
          rw [hFeq] at h1 h2
          linarith [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2, hle a b, hle c d]
        have huniv : (Finset.univ : Finset (Fin 2 × Fin 2)) = {(a, b), (a, d), (c, b), (c, d)} := by
          ext ⟨i, j⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          rcases (show i = a ∨ i = c by omega) with rfl | rfl <;>
            rcases (show j = b ∨ j = d by omega) with rfl | rfl <;> simp
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases h1 : (a, d) ∈ F
        · left; refine Finset.eq_of_subset_of_card_le (fun p hp ↦ ?_) (by
            have h3 : ({(a, b), (a, d), (c, d)} : Finset _).card ≤ 3 := by
              exact (Finset.card_insert_le _ _).trans (by
                have := Finset.card_insert_le (a, d) {(c, d)}; simp at this; omega)
            omega)
          have hmem : p ∈ ({(a, b), (a, d), (c, b), (c, d)} : Finset _) := huniv ▸ Finset.mem_univ p
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd ⟨h1, hp⟩ hnotboth
          · exact Or.inr (Or.inr rfl)
        · right; refine Finset.eq_of_subset_of_card_le (fun p hp ↦ ?_) (by
            have h3 : ({(a, b), (c, b), (c, d)} : Finset _).card ≤ 3 := by
              exact (Finset.card_insert_le _ _).trans (by
                have := Finset.card_insert_le (c, b) {(c, d)}; simp at this; omega)
            omega)
          have hmem : p ∈ ({(a, b), (a, d), (c, b), (c, d)} : Finset _) := huniv ▸ Finset.mem_univ p
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hp h1
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      · intro hF; simp only [Finset.mem_insert, Finset.mem_singleton] at hF
        rcases hF with rfl | rfl
        · exact mem_regularTriangulationOf.mpr
            (isMaximalLowerFace_of_isTree (by omega) hreg (htree_mk _ (Or.inl rfl)).1
              (htree_mk _ (Or.inl rfl)).2)
        · exact mem_regularTriangulationOf.mpr
            (isMaximalLowerFace_of_isTree (by omega) hreg (htree_mk _ (Or.inr rfl)).1
              (htree_mk _ (Or.inr rfl)).2)
    refine ⟨fun hlt ↦ hdiag 0 0 1 1 (by decide) (by decide) hlt, fun hlt ↦ ?_⟩
    obtain ⟨hr, heq⟩ := hdiag 0 1 1 0 (by decide) (by decide) hlt
    refine ⟨hr, heq.trans ?_⟩
    ext F; simp only [T₂, e00, e01, e10, e11, Finset.mem_insert, Finset.mem_singleton]
    have hA : ({((0 : Fin 2), (1 : Fin 2)), (0, 0), (1, 0)} : Finset (Fin 2 × Fin 2)) =
        {((0 : Fin 2), (0 : Fin 2)), (0, 1), (1, 0)} := by
      ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hB : ({((0 : Fin 2), (1 : Fin 2)), (1, 1), (1, 0)} : Finset (Fin 2 × Fin 2)) =
        {((0 : Fin 2), (1 : Fin 2)), (1, 0), (1, 1)} := by
      ext p; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hA, hB]
  have heq_set : regularTriangulations 2 2 = {T₁, T₂} := by
    ext T; simp only [mem_regularTriangulations, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ω, hreg, rfl⟩
      rcases lt_trichotomy (ω 0 0 + ω 1 1) (ω 0 1 + ω 1 0) with hlt | heq | hgt
      · exact Or.inl ((hchar ω).1 hlt).2
      · exfalso
        have hlf : IsLowerFace ω Finset.univ := (isLowerFace_iff_exists_potentials ω _).mpr
          ⟨fun i ↦ if i = 0 then ω 0 0 else ω 1 0, fun j ↦ if j = 0 then 0 else ω 0 1 - ω 0 0,
            fun i j ↦ by fin_cases i <;> fin_cases j <;> simp; linarith,
            by ext ⟨i, j⟩; fin_cases i <;> fin_cases j <;> simp; linarith⟩
        have hacyc := (affineIndependent_simplexProdVertex_iff_acyclic _).mp (hreg Finset.univ hlf)
        have hle := hacyc.ncard_edgeSet_add_one_le_card
        rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_bipartiteGraph,
          Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin] at hle
        simp at hle
      · exact Or.inr ((hchar ω).2 hgt).2
    · rintro (rfl | rfl)
      · let ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
        exact ⟨ω, (hchar ω).1 (by simp [ω])⟩
      · let ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
        exact ⟨ω, (hchar ω).2 (by simp [ω])⟩
  rw [heq_set, Finset.card_pair hTne]

end MatchingField

end PaperLib

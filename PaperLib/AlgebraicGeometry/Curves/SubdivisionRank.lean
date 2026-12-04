module

public import PaperLib.AlgebraicGeometry.Curves.DualGraphSubdivision
public import PaperLib.AlgebraicGeometry.Curves.WeightedDualGraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subdivision Rank Descent on Dual Graphs

This module provides combinatorial tools for descending effectivity, $v_0$-reducedness, and
vertex-weighted Baker–Norine rank along uniform $m$-fold edge subdivisions `H.subdivide m`
(`m : ℕ+`) of a dual graph `H : TauCeti.DualGraph κ`. All results are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `PaperLib.DualGraph.exists_single_of_nonneg_of_divDeg_eq_one`: a nonnegative divisor of
  degree `1` is a single-point divisor `Pi.single x 1`.
* `PaperLib.DualGraph.isReducedDiv_subdivideExtend`: extending a divisor by `0` on interior
  subdivision vertices preserves $v_0$-reducedness.
* `PaperLib.DualGraph.hasEffectiveLinearlyEquiv_subdivideExtend_iff`: winnability equivalence
  between `H.subdivideExtend m D` on `H.subdivide m` and `D` on `H`.
* `PaperLib.DualGraph.one_le_weightedRank_of_subdivideExtend`: rank `≥ 1` descent along uniform
  $m$-fold subdivision for any `m : ℕ+` and any original-vertex divisor `D : H.Vertex → ℤ`.

## References

* M. H. Baker and S. Norine, *Riemann–Roch and Abel–Jacobi theory on a finite graph*, Adv. Math.
  **215** (2007), no. 2, 766–788, doi:10.1016/j.aim.2007.04.012.
* M. Baker and S. Norine, *Harmonic morphisms and hyperelliptic graphs*, Int. Math. Res. Not.
  IMRN (2009), no. 15, 2914–2955, doi:10.1093/imrn/rnp037.
* O. Amini and L. Caporaso, *Riemann–Roch theory for weighted graphs and tropical curves*, Adv.
  Math. **240** (2013), 1–23, doi:10.1016/j.aim.2013.03.003.
-/

public section

namespace PaperLib.DualGraph

open Finset TauCeti TauCeti.DualGraph

universe u v

section SubdivisionRank

/-! ### Effectivity and `v₀`-reduced divisor preservation under `subdivideExtend` -/

/-- A nonnegative divisor of degree `1` is a single-point divisor `Pi.single x 1`. -/
theorem exists_single_of_nonneg_of_divDeg_eq_one {α : Type*} [Fintype α] [DecidableEq α]
    {E : α → ℤ} (hE : 0 ≤ E) (hdeg : divDeg E = 1) : ∃ x : α, E = Pi.single x 1 := by
  have hpos : ∃ x : α, 0 < E x := by
    by_contra h
    push Not at h
    have : ∑ x : α, E x ≤ 0 := Finset.sum_nonpos fun x _ ↦ h x
    rw [← divDeg_def] at this; omega
  obtain ⟨x, hx⟩ := hpos
  refine ⟨x, funext fun y ↦ ?_⟩
  by_cases hyx : y = x
  · subst hyx
    have hrest : 0 ≤ ∑ z ∈ univ.erase y, E z := Finset.sum_nonneg fun z _ ↦ hE z
    have hsplit := Finset.add_sum_erase univ E (mem_univ y)
    rw [← divDeg_def] at hsplit; rw [Pi.single_eq_same]; omega
  · rw [Pi.single_eq_of_ne hyx]
    have hsplit := Finset.add_sum_erase univ E (mem_univ x)
    rw [← divDeg_def] at hsplit
    have hle := Finset.single_le_sum (f := E) (fun z _ ↦ hE z)
      (mem_erase.mpr ⟨hyx, mem_univ y⟩)
    have hy_nn : (0 : ℤ) ≤ E y := hE y
    omega

private lemma prinDiv_eq_sum_halfEdges' {κ : Type v} (H : DualGraph.{u, v} κ)
    (φ : H.Vertex → ℤ) (z : H.Vertex) :
    H.prinDiv φ z =
      ∑ p ∈ univ.filter (fun p : H.Edge × Fin 2 ↦ H.endpoint p.1 p.2 = z),
        (φ z - φ (H.endpoint p.1 p.2.rev)) := by
  rw [H.prinDiv_apply]
  symm
  rw [← sum_fiberwise_of_maps_to
    (g := fun p : H.Edge × Fin 2 ↦ H.endpoint p.1 p.2.rev)
    (t := (univ : Finset H.Vertex)) (fun _ _ ↦ mem_univ _)]
  refine sum_congr rfl fun y _ ↦ ?_
  calc ∑ p ∈ (univ.filter fun p : H.Edge × Fin 2 ↦ H.endpoint p.1 p.2 = z).filter
          (fun p ↦ H.endpoint p.1 p.2.rev = y), (φ z - φ (H.endpoint p.1 p.2.rev))
      = ∑ _p ∈ (univ.filter fun p : H.Edge × Fin 2 ↦ H.endpoint p.1 p.2 = z).filter
          (fun p ↦ H.endpoint p.1 p.2.rev = y), (φ z - φ y) :=
        sum_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2]
    _ = (H.halfEdgeLink z y : ℤ) * (φ z - φ y) := by
        rw [sum_const, nsmul_eq_mul, halfEdgeLink_def, filter_filter]

private lemma subdivide_mem_inl_endpoints_of_not_cut {κ : Type v} (H : DualGraph.{u, v} κ)
    (m : ℕ+) {A : Finset (H.subdivide m).Vertex}
    (hcut : ∀ p : H.Edge × Fin ((m : ℕ) - 1), (.inr p : (H.subdivide m).Vertex) ∈ A →
      ∀ w ∈ Aᶜ, (H.subdivide m).halfEdgeLink (.inr p) w ≤ 0)
    (e : H.Edge) (k : Fin ((m : ℕ) - 1))
    (hkA : (.inr (e, k) : (H.subdivide m).Vertex) ∈ A) :
    (.inl (H.endpoint e 0) : (H.subdivide m).Vertex) ∈ A ∧
      (.inl (H.endpoint e 1) : (H.subdivide m).Vertex) ∈ A := by
  have hstep_adj : ∀ (p : H.Edge × Fin ((m : ℕ) - 1)) (w : (H.subdivide m).Vertex),
      (.inr p : (H.subdivide m).Vertex) ∈ A →
      0 < (H.subdivide m).halfEdgeLink (.inr p) w → w ∈ A := by
    intro p w hpA hpos
    by_contra hwA
    have := hcut p hpA w (mem_compl.mpr hwA); omega
  have hpos_of_edge : ∀ (q : (H.subdivide m).Edge) (i : Fin 2),
      0 < (H.subdivide m).halfEdgeLink
        ((H.subdivide m).endpoint q i) ((H.subdivide m).endpoint q i.rev) := by
    intro q i
    rw [halfEdgeLink_def]
    exact Finset.card_pos.mpr ⟨(q, i), mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩⟩
  have hleft : ∀ (j : ℕ) (hj : j < (m : ℕ) - 1),
      (.inr (e, ⟨j, hj⟩) : (H.subdivide m).Vertex) ∈ A →
      (.inl (H.endpoint e 0) : (H.subdivide m).Vertex) ∈ A := by
    intro j
    induction j with
    | zero =>
      intro hj hmem
      have h1 : (H.subdivide m).endpoint (e, ⟨0, m.pos⟩) 1 = .inr (e, ⟨0, hj⟩) := by
        rw [endpoint_subdivide_one]; exact dite_eq_left (by simp; omega)
      have h0 : (H.subdivide m).endpoint (e, ⟨0, m.pos⟩) (1 : Fin 2).rev =
          .inl (H.endpoint e 0) := by
        change (H.subdivide m).endpoint (e, ⟨0, m.pos⟩) 0 = _
        rw [endpoint_subdivide_zero, dite_eq_left rfl]
      exact hstep_adj (e, ⟨0, hj⟩) _ hmem (by rw [← h1, ← h0]; exact hpos_of_edge _ 1)
    | succ j ih =>
      intro hj hmem
      have h1 : (H.subdivide m).endpoint (e, ⟨j + 1, by omega⟩) 1 = .inr (e, ⟨j + 1, hj⟩) := by
        rw [endpoint_subdivide_one]; exact dite_eq_left (by simp; omega)
      have h0 : (H.subdivide m).endpoint (e, ⟨j + 1, by omega⟩) (1 : Fin 2).rev =
          .inr (e, ⟨j, by omega⟩) := by
        change (H.subdivide m).endpoint (e, ⟨j + 1, by omega⟩) 0 = _
        rw [endpoint_subdivide_zero, dite_eq_right (Nat.succ_ne_zero _)]; rfl
      exact ih (by omega)
        (hstep_adj (e, ⟨j + 1, hj⟩) _ hmem (by rw [← h1, ← h0]; exact hpos_of_edge _ 1))
  have hright : ∀ (r : ℕ) (hr : r < (m : ℕ) - 1),
      (.inr (e, ⟨(m : ℕ) - 2 - r, by omega⟩) : (H.subdivide m).Vertex) ∈ A →
      (.inl (H.endpoint e 1) : (H.subdivide m).Vertex) ∈ A := by
    intro r
    induction r with
    | zero =>
      intro hr hmem
      have h0 : (H.subdivide m).endpoint (e, ⟨(m : ℕ) - 1, by omega⟩) 0 =
          .inr (e, ⟨(m : ℕ) - 2 - 0, by omega⟩) := by
        rw [endpoint_subdivide_zero, dite_eq_right (by dsimp only; omega)]; rfl
      have h1 : (H.subdivide m).endpoint (e, ⟨(m : ℕ) - 1, by omega⟩) (0 : Fin 2).rev =
          .inl (H.endpoint e 1) := by
        change (H.subdivide m).endpoint (e, ⟨(m : ℕ) - 1, by omega⟩) 1 = _
        rw [endpoint_subdivide_one, dite_eq_right (by dsimp only; omega)]
      exact hstep_adj (e, ⟨(m : ℕ) - 2 - 0, by omega⟩) _ hmem
        (by rw [← h0, ← h1]; exact hpos_of_edge _ 0)
    | succ r ih =>
      intro hr hmem
      have h0 : (H.subdivide m).endpoint (e, ⟨(m : ℕ) - 2 - r, by omega⟩) 0 =
          .inr (e, ⟨(m : ℕ) - 2 - (r + 1), by omega⟩) := by
        rw [endpoint_subdivide_zero, dite_eq_right (by dsimp only; omega)]; rfl
      have h1 : (H.subdivide m).endpoint (e, ⟨(m : ℕ) - 2 - r, by omega⟩) (0 : Fin 2).rev =
          .inr (e, ⟨(m : ℕ) - 2 - r, by omega⟩) := by
        change (H.subdivide m).endpoint (e, ⟨(m : ℕ) - 2 - r, by omega⟩) 1 = _
        rw [endpoint_subdivide_one, dite_eq_left (by dsimp only; omega)]
      exact ih (by omega)
        (hstep_adj _ _ hmem (by rw [← h0, ← h1]; exact hpos_of_edge _ 0))
  refine ⟨hleft k.val k.isLt hkA, ?_⟩
  have hr : (m : ℕ) - 2 - k.val < (m : ℕ) - 1 := by have := k.isLt; omega
  have heq : (⟨(m : ℕ) - 2 - ((m : ℕ) - 2 - k.val), by have := k.isLt; omega⟩ :
      Fin ((m : ℕ) - 1)) = k := by ext; dsimp only; have := k.isLt; omega
  exact hright ((m : ℕ) - 2 - k.val) hr (heq.symm ▸ hkA)

/-- `subdivideExtend m` preserves `v₀`-reducedness of divisors. -/
theorem isReducedDiv_subdivideExtend {κ : Type v} (H : DualGraph.{u, v} κ) (m : ℕ+)
    {v₀ : H.Vertex} {D : H.Vertex → ℤ} (hred : H.IsReducedDiv v₀ D) :
    (H.subdivide m).IsReducedDiv (.inl v₀) (H.subdivideExtend m D) := by
  refine ⟨fun u hu ↦ ?_, fun A hA hv₀A ↦ ?_⟩
  · rcases u with v | p
    · exact hred.1 v fun h ↦ hu (congrArg Sum.inl h)
    · simp [H.subdivideExtend_apply_inr]
  · by_cases hcut : ∃ p : H.Edge × Fin ((m : ℕ) - 1), (.inr p : (H.subdivide m).Vertex) ∈ A ∧
        ∃ w ∈ Aᶜ, 0 < (H.subdivide m).halfEdgeLink (.inr p) w
    · obtain ⟨p, hpA, w, hwAc, hpos⟩ := hcut
      refine ⟨.inr p, hpA, ?_⟩
      rw [H.subdivideExtend_apply_inr]
      have hle := Finset.single_le_sum (f := fun z ↦ ((H.subdivide m).halfEdgeLink (.inr p) z : ℤ))
        (fun _ _ ↦ Int.natCast_nonneg _) hwAc
      omega
    · push Not at hcut
      have hseg_sub := subdivide_mem_inl_endpoints_of_not_cut H m hcut
      let B : Finset H.Vertex := univ.filter fun v ↦ (.inl v : (H.subdivide m).Vertex) ∈ A
      have hB_ne : B.Nonempty := by
        obtain ⟨u, huA⟩ := hA
        rcases u with v | ⟨e, k⟩
        · exact ⟨v, mem_filter.mpr ⟨mem_univ v, huA⟩⟩
        · exact ⟨H.endpoint e 0, mem_filter.mpr ⟨mem_univ _, (hseg_sub e k huA).1⟩⟩
      have hv₀B : v₀ ∉ B := fun h ↦ hv₀A (mem_filter.mp h).2
      obtain ⟨v, hvB, hlt⟩ := hred.2 B hB_ne hv₀B
      refine ⟨.inl v, (mem_filter.mp hvB).2, ?_⟩
      rw [H.subdivideExtend_apply_inl]
      have hout_eq :
          (∑ w ∈ Bᶜ, H.halfEdgeLink v w) ≤
            ∑ z ∈ Aᶜ, (H.subdivide m).halfEdgeLink (.inl v) z := by
        have hLHS : ∑ w ∈ Bᶜ, H.halfEdgeLink v w =
            (univ.filter fun h : H.Edge × Fin 2 ↦
              H.endpoint h.1 h.2 = v ∧ H.endpoint h.1 h.2.rev ∈ Bᶜ).card := by
          simp_rw [halfEdgeLink_def]
          rw [← card_biUnion (fun w₁ _ w₂ _ hne ↦ Finset.disjoint_left.mpr fun h h1 h2 ↦
            hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2))]
          congr 1; ext ⟨e, i⟩
          simp only [mem_biUnion, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨w, hw, h1, h2⟩ ↦ ⟨h1, h2 ▸ hw⟩, fun ⟨h1, h2⟩ ↦ ⟨_, h2, h1, rfl⟩⟩
        have hRHS : ∑ z ∈ Aᶜ, (H.subdivide m).halfEdgeLink (.inl v) z =
            (univ.filter fun h : (H.subdivide m).Edge × Fin 2 ↦
              (H.subdivide m).endpoint h.1 h.2 = .inl v ∧
                (H.subdivide m).endpoint h.1 h.2.rev ∈ Aᶜ).card := by
          simp_rw [halfEdgeLink_def]
          rw [← card_biUnion (fun z₁ _ z₂ _ hne ↦ Finset.disjoint_left.mpr fun h h1 h2 ↦
            hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2))]
          congr 1; ext ⟨q, i⟩
          simp only [mem_biUnion, mem_filter, mem_univ, true_and]
          exact ⟨fun ⟨z, hz, h1, h2⟩ ↦ ⟨h1, h2 ▸ hz⟩, fun ⟨h1, h2⟩ ↦ ⟨_, h2, h1, rfl⟩⟩
        rw [hLHS, hRHS]
        let φ : H.Edge × Fin 2 → (H.subdivide m).Edge × Fin 2 := fun h ↦
          if h.2 = 0 then ((h.1, ⟨0, m.pos⟩), 0)
          else ((h.1, ⟨(m : ℕ) - 1, by have := m.pos; omega⟩), 1)
        refine card_le_card_of_injOn φ ?_ ?_
        · intro ⟨e, i⟩ hh
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hh ⊢
          rcases hh with ⟨he_v, he_notB⟩
          have hnotA : (.inl (H.endpoint e i.rev) : (H.subdivide m).Vertex) ∉ A := fun hmem ↦
            (mem_compl.mp he_notB) (mem_filter.mpr ⟨mem_univ _, hmem⟩)
          fin_cases i
          · refine ⟨by
                change (H.subdivide m).endpoint (e, ⟨0, m.pos⟩) 0 = .inl v
                rw [endpoint_subdivide_zero, dite_eq_left rfl]
                exact congrArg Sum.inl he_v, ?_⟩
            change (H.subdivide m).endpoint (e, ⟨0, m.pos⟩) 1 ∈ Aᶜ
            rw [endpoint_subdivide_one]
            split_ifs with hltm
            · exact mem_compl.mpr fun hmem ↦ hnotA (hseg_sub e ⟨0, by omega⟩ hmem).2
            · exact mem_compl.mpr hnotA
          · refine ⟨by
                change (H.subdivide m).endpoint (e, ⟨(m : ℕ) - 1, by have := m.pos; omega⟩) 1 = _
                rw [endpoint_subdivide_one, dite_eq_right (by dsimp only; have := m.pos; omega)]
                exact congrArg Sum.inl he_v, ?_⟩
            change (H.subdivide m).endpoint (e, ⟨(m : ℕ) - 1, by have := m.pos; omega⟩) 0 ∈ Aᶜ
            rw [endpoint_subdivide_zero]
            split_ifs with hm1
            · exact mem_compl.mpr hnotA
            · exact mem_compl.mpr fun hmem ↦
                hnotA (hseg_sub e ⟨(m : ℕ) - 1 - 1, by have := m.pos; omega⟩ hmem).1
        · intro ⟨e₁, i₁⟩ _ ⟨e₂, i₂⟩ _ hEq
          fin_cases i₁ <;> fin_cases i₂ <;> simp_all [φ]
      have hout_int : (∑ w ∈ Bᶜ, (H.halfEdgeLink v w : ℤ)) ≤
          ∑ z ∈ Aᶜ, ((H.subdivide m).halfEdgeLink (.inl v) z : ℤ) := by
        exact_mod_cast hout_eq
      omega

/-- Effectivity of `H.subdivideExtend m D` on `H.subdivide m` is equivalent to effectivity of `D`
on `H`. -/
theorem hasEffectiveLinearlyEquiv_subdivideExtend_iff {κ : Type v}
    (H : DualGraph.{u, v} κ) (m : ℕ+) (D : H.Vertex → ℤ) :
    (H.subdivide m).HasEffectiveLinearlyEquiv (H.subdivideExtend m D) ↔
      H.HasEffectiveLinearlyEquiv D := by
  refine ⟨fun h ↦ ?_, fun ⟨E, hE, hlin⟩ ↦
    ⟨H.subdivideExtend m E, (H.subdivideExtend_nonneg_iff m E).mpr hE, hlin.subdivideExtend m⟩⟩
  obtain ⟨v₀⟩ := H.vertexNonempty
  have hlin := (H.reducedDiv_linearlyEquiv v₀ D).subdivideExtend m
  have hred := isReducedDiv_subdivideExtend H m (H.reducedDiv_isReducedDiv v₀ D)
  have hred_eq : (H.subdivide m).reducedDiv (.inl v₀) (H.subdivideExtend m D) =
      H.subdivideExtend m (H.reducedDiv v₀ D) :=
    (H.subdivide m).reducedDiv_eq_of_isReducedDiv hlin hred
  have hnn : 0 ≤ (H.subdivide m).reducedDiv (.inl v₀) (H.subdivideExtend m D) :=
    ((H.subdivide m).bakerNorineRank_nonneg_iff_reducedDiv_nonneg (.inl v₀) _).mp
      (((H.subdivide m).bakerNorineRank_nonneg_iff _).mpr h)
  rw [hred_eq, H.subdivideExtend_nonneg_iff] at hnn
  exact (H.bakerNorineRank_nonneg_iff D).mp
    ((H.bakerNorineRank_nonneg_iff_reducedDiv_nonneg v₀ D).mpr hnn)

/-! ### Rank `≥ 1` descent for original-vertex divisors -/

private lemma int_drops_of_convex_periodic {m : ℕ} (hm : 2 ≤ m) {g : ℕ → ℤ}
    (hgm : g m = g 0)
    (hstep1 : (g 1 - g 0) + 1 ≤ g 2 - g 1)
    (hstep_le : ∀ j : ℕ, 1 ≤ j → j + 1 < m → g (j + 1) - g j ≤ g (j + 2) - g (j + 1)) :
    1 ≤ g 0 - g 1 ∧ 1 ≤ g 0 - g (m - 1) := by
  have hmono : ∀ j : ℕ, 1 ≤ j → j < m → g 2 - g 1 ≤ g (j + 1) - g j := by
    intro j hj1 hjlt
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hj1
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 := ih (by omega)
      have h2 := hstep_le (1 + t) (by omega) (by omega)
      rw [show 1 + (t + 1) = 1 + t + 1 by omega, show 1 + t + 1 + 1 = 1 + t + 2 by omega]; omega
  have hdiff_sum : ∀ k : ℕ, 1 ≤ k → k ≤ m → ((k : ℤ) - 1) * (g 2 - g 1) ≤ g k - g 1 := by
    intro k hk1 hkm
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk1
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := hmono (1 + t) (by omega) (by omega)
      rw [show 1 + (t + 1) = 1 + t + 1 by omega,
        show (((1 + t + 1 : ℕ) : ℤ) - 1) = (((1 + t : ℕ) : ℤ) - 1) + 1 by omega]; linarith
  have hdiff_m := hdiff_sum m (by omega) le_rfl
  rw [hgm] at hdiff_m
  have hm_ge2 : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
  have hleft_drop : 1 ≤ g 0 - g 1 := by nlinarith
  have hright_mono : ∀ j : ℕ, 1 ≤ j → j < m → g (j + 1) - g j ≤ g m - g (m - 1) := by
    intro j hj1 hjlt
    have hup : ∀ r : ℕ, j + r < m → g (j + 1) - g j ≤ g (j + r + 1) - g (j + r) := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hr
        have h1 := ih (by omega)
        have h2 := hstep_le (j + r) (by omega) (by omega)
        rw [show j + (r + 1) = j + r + 1 by omega, show j + r + 1 + 1 = j + r + 2 by omega]; omega
    have hr := hup (m - 1 - j) (by omega)
    rwa [show j + (m - 1 - j) = m - 1 by omega, show m - 1 + 1 = m by omega] at hr
  have hright_sum : ∀ k : ℕ, 1 ≤ k → k ≤ m → g k - g 1 ≤ ((k : ℤ) - 1) * (g m - g (m - 1)) := by
    intro k hk1 hkm
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk1
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := hright_mono (1 + t) (by omega) (by omega)
      rw [show 1 + (t + 1) = 1 + t + 1 by omega,
        show (((1 + t + 1 : ℕ) : ℤ) - 1) = (((1 + t : ℕ) : ℤ) - 1) + 1 by omega]; linarith
  have hsum_m := hright_sum m (by omega) le_rfl
  have h12 := hright_mono 1 le_rfl (by omega)
  rw [hgm] at hsum_m h12
  exact ⟨hleft_drop, by nlinarith⟩

private def loopNegProfile {κ : Type v} (H : DualGraph.{u, v} κ) (m : ℕ+)
    (e : H.Edge) (f : (H.subdivide m).Vertex → ℤ) (j : ℕ) : ℤ :=
  if hj0 : j = 0 then -f (.inl (H.endpoint e 0))
  else if hlt : j < (m : ℕ) then -f (.inr (e, ⟨j - 1, by omega⟩))
  else -f (.inl (H.endpoint e 0))

private lemma neg_prinDiv_subdivide_inr_loop_eq {κ : Type v} (H : DualGraph.{u, v} κ) (m : ℕ+)
    {e : H.Edge} (hloop : H.endpoint e 0 = H.endpoint e 1) (f : (H.subdivide m).Vertex → ℤ)
    (k : Fin ((m : ℕ) - 1)) :
    -(H.subdivide m).prinDiv f (.inr (e, k)) =
      2 * loopNegProfile H m e f (k.val + 1) - loopNegProfile H m e f k.val -
        loopNegProfile H m e f (k.val + 2) := by
  have hk_lt : k.val + 1 < (m : ℕ) := by have := k.isLt; omega
  have hfilter : univ.filter (fun p : (H.subdivide m).Edge × Fin 2 ↦
      (H.subdivide m).endpoint p.1 p.2 = .inr (e, k)) =
      {((e, ⟨k.val, by omega⟩), 1), ((e, ⟨k.val + 1, by omega⟩), 0)} := by
    ext ⟨⟨e', j⟩, i⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq,
      Fin.ext_iff]
    fin_cases i
    · change (H.subdivide m).endpoint (e', j) 0 = .inr (e, k) ↔ _
      rw [endpoint_subdivide_zero]
      simp only [Fin.val_zero, Fin.val_one, zero_ne_one, and_false, false_or, and_true]
      by_cases hj : j.val = 0
      · rw [dite_eq_left hj]; simp only [reduceCtorEq, false_iff, not_and]; intro _; omega
      · rw [dite_eq_right hj]; simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
        exact ⟨fun ⟨he', hval⟩ ↦ ⟨he', by omega⟩, fun ⟨he', hval⟩ ↦ ⟨he', by omega⟩⟩
    · change (H.subdivide m).endpoint (e', j) 1 = .inr (e, k) ↔ _
      rw [endpoint_subdivide_one]
      simp only [Fin.val_one, Fin.val_zero, one_ne_zero, and_false, or_false, and_true]
      by_cases hj : j.val + 1 < (m : ℕ)
      · rw [dite_eq_left hj]; simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
      · rw [dite_eq_right hj]; simp only [reduceCtorEq, false_iff, not_and]; intro _ hval; omega
  rw [prinDiv_eq_sum_halfEdges', hfilter, sum_pair (by simp)]
  have hg1 : loopNegProfile H m e f (k.val + 1) = -f (.inr (e, k)) := by
    simp only [loopNegProfile, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hk_lt,
      Nat.add_sub_cancel]
  have hg0 : loopNegProfile H m e f k.val =
      -f ((H.subdivide m).endpoint (e, ⟨k.val, by omega⟩) 0) := by
    rw [endpoint_subdivide_zero]; simp only [loopNegProfile]; split_ifs with h0
    · rfl
    · rfl
    · omega
  have hg2 : loopNegProfile H m e f (k.val + 2) =
      -f ((H.subdivide m).endpoint (e, ⟨k.val + 1, by omega⟩) 1) := by
    rw [endpoint_subdivide_one, hloop.symm]
    simp only [loopNegProfile, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceDIte]
    split_ifs <;> rfl
  change -((f (.inr (e, k)) - f ((H.subdivide m).endpoint (e, ⟨k.val, by omega⟩) 0)) +
      (f (.inr (e, k)) - f ((H.subdivide m).endpoint (e, ⟨k.val + 1, by omega⟩) 1))) = _
  linarith [hg1, hg0, hg2]

private lemma fst_eq_of_endpoint_subdivide_eq_inr {κ : Type v} (H : DualGraph.{u, v} κ) (m : ℕ+)
    (e' : H.Edge) (j : Fin m) (i : Fin 2) (q : H.Edge × Fin ((m : ℕ) - 1))
    (hq : (H.subdivide m).endpoint (e', j) i = .inr q) : q.1 = e' := by
  fin_cases i
  · change (H.subdivide m).endpoint (e', j) 0 = .inr q at hq
    rw [endpoint_subdivide_zero] at hq
    by_cases h0 : j.val = 0
    · rw [dite_eq_left h0] at hq; cases hq
    · rw [dite_eq_right h0] at hq; exact congrArg Prod.fst (Sum.inr.inj hq).symm
  · change (H.subdivide m).endpoint (e', j) 1 = .inr q at hq
    rw [endpoint_subdivide_one] at hq
    by_cases hlt : j.val + 1 < (m : ℕ)
    · rw [dite_eq_left hlt] at hq; exact congrArg Prod.fst (Sum.inr.inj hq).symm
    · rw [dite_eq_right hlt] at hq; cases hq

private def loopFlatten {κ : Type v} (H : DualGraph.{u, v} κ) (m : ℕ+)
    (e : H.Edge) (f : (H.subdivide m).Vertex → ℤ) : (H.subdivide m).Vertex → ℤ
  | .inl v => f (.inl v)
  | .inr (e', k) => if e' = e then f (.inl (H.endpoint e 0)) else f (.inr (e', k))

private lemma prinDiv_loopFlatten_inl_sub {κ : Type v} (H : DualGraph.{u, v} κ)
    {m : ℕ+} (hm : 2 ≤ (m : ℕ)) {e : H.Edge}
    (hloop : H.endpoint e 0 = H.endpoint e 1) (f : (H.subdivide m).Vertex → ℤ) :
    (H.subdivide m).prinDiv (loopFlatten H m e f) (.inl (H.endpoint e 0)) -
        (H.subdivide m).prinDiv f (.inl (H.endpoint e 0)) =
      (loopNegProfile H m e f 0 - loopNegProfile H m e f 1) +
        (loopNegProfile H m e f 0 - loopNegProfile H m e f ((m : ℕ) - 1)) := by
  let w := H.endpoint e 0
  let f' := loopFlatten H m e f
  have he1 : H.endpoint e 1 = w := hloop.symm
  change (H.subdivide m).prinDiv f' (.inl w) - (H.subdivide m).prinDiv f (.inl w) = _
  rw [prinDiv_eq_sum_halfEdges', prinDiv_eq_sum_halfEdges', ← sum_sub_distrib]
  let p0 : (H.subdivide m).Edge × Fin 2 := ((e, ⟨0, m.pos⟩), 0)
  let p1 : (H.subdivide m).Edge × Fin 2 := ((e, ⟨(m : ℕ) - 1, by omega⟩), 1)
  have hp0_mem : p0 ∈ univ.filter (fun p : (H.subdivide m).Edge × Fin 2 ↦
      (H.subdivide m).endpoint p.1 p.2 = .inl w) := by simp [p0, w]
  have hp1_mem : p1 ∈ univ.filter (fun p : (H.subdivide m).Edge × Fin 2 ↦
      (H.subdivide m).endpoint p.1 p.2 = .inl w) := by
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    change (H.subdivide m).endpoint (e, ⟨(m : ℕ) - 1, by omega⟩) 1 = .inl w
    rw [endpoint_subdivide_one, dite_eq_right (by dsimp only; omega), he1]
  have hzero : ∀ p ∈ univ.filter (fun p : (H.subdivide m).Edge × Fin 2 ↦
      (H.subdivide m).endpoint p.1 p.2 = .inl w), p ∉ ({p0, p1} : Finset _) →
      (f' (.inl w) - f' ((H.subdivide m).endpoint p.1 p.2.rev)) -
        (f (.inl w) - f ((H.subdivide m).endpoint p.1 p.2.rev)) = 0 := by
    rintro ⟨⟨e', j⟩, i⟩ hp hnot
    simp only [mem_filter, mem_univ, true_and] at hp
    simp only [mem_insert, mem_singleton, not_or] at hnot
    have hf'rev : f' ((H.subdivide m).endpoint (e', j) i.rev) =
        f ((H.subdivide m).endpoint (e', j) i.rev) := by
      by_cases heq : e' = e
      · subst heq
        fin_cases i
        · change (H.subdivide m).endpoint (e', j) 0 = .inl w at hp
          have hj0 : j.val = 0 := by
            rw [endpoint_subdivide_zero] at hp
            by_cases h0 : j.val = 0
            · exact h0
            · rw [dite_eq_right h0] at hp; cases hp
          have hpeq : ((e', j), (0 : Fin 2)) = p0 := Prod.ext (Prod.ext rfl (Fin.ext hj0)) rfl
          exact absurd hpeq hnot.1
        · change (H.subdivide m).endpoint (e', j) 1 = .inl w at hp
          have hjm : j.val = (m : ℕ) - 1 := by
            rw [endpoint_subdivide_one] at hp
            by_cases hlt : j.val + 1 < (m : ℕ)
            · rw [dite_eq_left hlt] at hp; cases hp
            · have := j.isLt; omega
          have hpeq : ((e', j), (1 : Fin 2)) = p1 := Prod.ext (Prod.ext rfl (Fin.ext hjm)) rfl
          exact absurd hpeq hnot.2
      · cases hrev : (H.subdivide m).endpoint (e', j) i.rev with
        | inl _ => rfl
        | inr q =>
          rcases q with ⟨q1, q2⟩
          have hq1 : q1 = e' := fst_eq_of_endpoint_subdivide_eq_inr H m e' j i.rev (q1, q2) hrev
          subst hq1; simp [f', loopFlatten, heq]
    change (f (.inl w) - f' _) - (f (.inl w) - f _) = 0
    rw [hf'rev]; ring
  rw [← sum_subset (Finset.insert_subset hp0_mem (Finset.singleton_subset_iff.mpr hp1_mem))
    hzero, sum_pair (by simp [p0, p1])]
  have hp0_rev : (H.subdivide m).endpoint p0.1 p0.2.rev = .inr (e, ⟨0, by omega⟩) := by
    change (H.subdivide m).endpoint (e, ⟨0, m.pos⟩) 1 = _
    rw [endpoint_subdivide_one, dite_eq_left (by dsimp only; omega)]
  have hp1_rev : (H.subdivide m).endpoint p1.1 p1.2.rev = .inr (e, ⟨(m : ℕ) - 2, by omega⟩) := by
    change (H.subdivide m).endpoint (e, ⟨(m : ℕ) - 1, by omega⟩) 0 = _
    rw [endpoint_subdivide_zero, dite_eq_right (by dsimp only; omega)]
    exact congrArg (fun x ↦ Sum.inr (e, x)) (Fin.ext (by dsimp only; omega))
  have hg1_eq : loopNegProfile H m e f 1 = -f (.inr (e, ⟨0, by omega⟩)) := by
    simp only [loopNegProfile, one_ne_zero, ↓reduceDIte, show (1 : ℕ) < (m : ℕ) by omega]
  have hgm1_eq : loopNegProfile H m e f ((m : ℕ) - 1) =
      -f (.inr (e, ⟨(m : ℕ) - 2, by omega⟩)) := by
    simp only [loopNegProfile, show (m : ℕ) - 1 ≠ 0 by omega, ↓reduceDIte,
      show (m : ℕ) - 1 < (m : ℕ) by omega]
    exact congrArg (fun x ↦ -f (Sum.inr (e, x))) (Fin.ext (by dsimp only; omega))
  have hg0_eq : loopNegProfile H m e f 0 = -f (.inl w) := rfl
  rw [hp0_rev, hp1_rev]
  simp only [f', loopFlatten, ↓reduceIte, w]
  rw [hg0_eq, hg1_eq, hgm1_eq]; ring

/-- Concavity along a subdivided self-loop `e` at `w`: if `D' - [inr (e, 0)]` is winnable on
`H.subdivide m` (`m ≥ 2`), then `D' - 2[inl w]` is winnable on `H.subdivide m`. -/
private lemma hasEffective_sub_two_single_of_loop {κ : Type v} (H : DualGraph.{u, v} κ)
    {m : ℕ+} (hm : 2 ≤ (m : ℕ)) {D : H.Vertex → ℤ} {e : H.Edge}
    (hloop : H.endpoint e 0 = H.endpoint e 1)
    (h : (H.subdivide m).HasEffectiveLinearlyEquiv
      (H.subdivideExtend m D - Pi.single (.inr (e, ⟨0, by omega⟩)) 1)) :
    (H.subdivide m).HasEffectiveLinearlyEquiv
      (H.subdivideExtend m (D - 2 • Pi.single (H.endpoint e 0) 1)) := by
  obtain ⟨E, hE, f, hf⟩ := h
  let w : H.Vertex := H.endpoint e 0
  have he1 : H.endpoint e 1 = w := hloop.symm
  let v_e0 : (H.subdivide m).Vertex := .inr (e, ⟨0, by omega⟩)
  let g := loopNegProfile H m e f
  have hprin_inr := neg_prinDiv_subdivide_inr_loop_eq H m hloop f
  have hE_eq : ∀ z, E z = H.subdivideExtend m D z -
      (Pi.single v_e0 1 : (H.subdivide m).Vertex → ℤ) z + (H.subdivide m).prinDiv f z := fun z ↦ by
    have := congr_fun hf z
    change E z - (H.subdivideExtend m D z -
      (Pi.single v_e0 1 : (H.subdivide m).Vertex → ℤ) z) = (H.subdivide m).prinDiv f z at this
    omega
  have ⟨hleft_drop, hright_drop⟩ : 1 ≤ g 0 - g 1 ∧ 1 ≤ g 0 - g ((m : ℕ) - 1) := by
    refine int_drops_of_convex_periodic hm (by simp [g, loopNegProfile, m.ne_zero]) ?_ ?_
    · have hE0 : (0 : ℤ) ≤ E v_e0 := hE v_e0
      have hEq0 := hE_eq v_e0
      have hpr0 := hprin_inr ⟨0, by omega⟩
      rw [H.subdivideExtend_apply_inr, Pi.single_eq_same] at hEq0
      change -(H.subdivide m).prinDiv f v_e0 = 2 * g 1 - g 0 - g 2 at hpr0
      omega
    · intro j hj1 hjlt
      have hk_lt : j < (m : ℕ) - 1 := by omega
      have hEj : (0 : ℤ) ≤ E (.inr (e, ⟨j, hk_lt⟩)) := hE (.inr (e, ⟨j, hk_lt⟩))
      have hEqj := hE_eq (.inr (e, ⟨j, hk_lt⟩))
      have hpr := hprin_inr ⟨j, hk_lt⟩
      change -(H.subdivide m).prinDiv f (.inr (e, ⟨j, hk_lt⟩)) =
        2 * g (j + 1) - g j - g (j + 2) at hpr
      have hne0 : (⟨j, hk_lt⟩ : Fin ((m : ℕ) - 1)) ≠ ⟨0, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp only at this; omega
      rw [H.subdivideExtend_apply_inr, Pi.single_eq_of_ne (by simp [v_e0, hne0])] at hEqj
      omega
  let f' := loopFlatten H m e f
  have hf'_rev_ne : ∀ (e' : H.Edge) (j : Fin m) (i : Fin 2), e' ≠ e →
      f' ((H.subdivide m).endpoint (e', j) i.rev) =
        f ((H.subdivide m).endpoint (e', j) i.rev) := fun e' j i hne ↦ by
    cases hrev : (H.subdivide m).endpoint (e', j) i.rev with
    | inl _ => rfl
    | inr q =>
      rcases q with ⟨q1, q2⟩
      have hq1 : q1 = e' := fst_eq_of_endpoint_subdivide_eq_inr H m e' j i.rev (q1, q2) hrev
      subst hq1; simp [f', loopFlatten, hne]
  refine ⟨H.subdivideExtend m (D - 2 • Pi.single w 1) + (H.subdivide m).prinDiv f',
    fun u ↦ ?_, f', by simp [w]⟩
  rcases u with v | ⟨e', k⟩
  · by_cases hvw : v = w
    · subst hvw
      have hbase := hE_eq (.inl w)
      have hEw : (0 : ℤ) ≤ E (.inl w) := hE (.inl w)
      rw [H.subdivideExtend_apply_inl, Pi.single_eq_of_ne (by simp [v_e0]), sub_zero] at hbase
      have hdiff_prin : (H.subdivide m).prinDiv f' (.inl w) - (H.subdivide m).prinDiv f (.inl w) =
          (g 0 - g 1) + (g 0 - g ((m : ℕ) - 1)) := prinDiv_loopFlatten_inl_sub H hm hloop f
      change (0 : ℤ) ≤ H.subdivideExtend m (D - 2 • Pi.single w 1) (.inl w) +
        (H.subdivide m).prinDiv f' (.inl w)
      rw [H.subdivideExtend_apply_inl, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same]
      change (0 : ℤ) ≤ D w - 2 + (H.subdivide m).prinDiv f' (.inl w)
      omega
    · have hbase := hE_eq (.inl v)
      have hEv : (0 : ℤ) ≤ E (.inl v) := hE (.inl v)
      rw [H.subdivideExtend_apply_inl, Pi.single_eq_of_ne (by simp [v_e0]), sub_zero] at hbase
      change (0 : ℤ) ≤ H.subdivideExtend m (D - 2 • Pi.single w 1) (.inl v) +
        (H.subdivide m).prinDiv f' (.inl v)
      simp only [H.subdivideExtend_apply_inl, Pi.sub_apply, Pi.smul_apply,
        Pi.single_eq_of_ne hvw, smul_zero, sub_zero]
      have hprin_eq : (H.subdivide m).prinDiv f' (.inl v) =
          (H.subdivide m).prinDiv f (.inl v) := by
        rw [prinDiv_eq_sum_halfEdges', prinDiv_eq_sum_halfEdges']
        refine sum_congr rfl fun ⟨⟨e', j⟩, i⟩ hp ↦ ?_
        simp only [mem_filter, mem_univ, true_and] at hp
        have he'_ne : e' ≠ e := by
          rintro rfl
          fin_cases i
          · change (H.subdivide m).endpoint (e', j) 0 = .inl v at hp
            rw [endpoint_subdivide_zero] at hp
            by_cases h0 : j.val = 0
            · rw [dite_eq_left h0] at hp; exact hvw (Sum.inl.inj hp).symm
            · rw [dite_eq_right h0] at hp; cases hp
          · change (H.subdivide m).endpoint (e', j) 1 = .inl v at hp
            rw [endpoint_subdivide_one] at hp
            by_cases hlt : j.val + 1 < (m : ℕ)
            · rw [dite_eq_left hlt] at hp; cases hp
            · rw [dite_eq_right hlt] at hp; exact hvw ((Sum.inl.inj hp).symm.trans he1)
        rw [hf'_rev_ne e' j i he'_ne]; rfl
      omega
  · by_cases heq : e' = e
    · subst heq
      change (0 : ℤ) ≤ H.subdivideExtend m (D - 2 • Pi.single w 1) (.inr (e', k)) +
        (H.subdivide m).prinDiv f' (.inr (e', k))
      rw [H.subdivideExtend_apply_inr, zero_add, prinDiv_eq_sum_halfEdges']
      refine le_of_eq (Eq.symm ?_)
      refine sum_eq_zero fun ⟨⟨e'', j⟩, i⟩ hp ↦ ?_
      simp only [mem_filter, mem_univ, true_and] at hp
      have he''_eq : e'' = e' :=
        (fst_eq_of_endpoint_subdivide_eq_inr H m e'' j i (e', k) hp).symm
      subst he''_eq
      have hval : f' ((H.subdivide m).endpoint (e'', j) i.rev) = f (.inl w) := by
        fin_cases i
        · change f' ((H.subdivide m).endpoint (e'', j) 1) = _
          rw [endpoint_subdivide_one]; split_ifs <;> simp [f', loopFlatten, he1, w]
        · change f' ((H.subdivide m).endpoint (e'', j) 0) = _
          rw [endpoint_subdivide_zero]; split_ifs <;> simp [f', loopFlatten, w]
      rw [hval]; simp [f', loopFlatten, w]
    · have hbase := hE_eq (.inr (e', k))
      have hEek : (0 : ℤ) ≤ E (.inr (e', k)) := hE (.inr (e', k))
      rw [H.subdivideExtend_apply_inr,
        Pi.single_eq_of_ne (by simp [v_e0, heq]), sub_zero] at hbase
      change (0 : ℤ) ≤ H.subdivideExtend m (D - 2 • Pi.single w 1) (.inr (e', k)) +
        (H.subdivide m).prinDiv f' (.inr (e', k))
      rw [H.subdivideExtend_apply_inr, zero_add]
      have hprin_eq : (H.subdivide m).prinDiv f' (.inr (e', k)) =
          (H.subdivide m).prinDiv f (.inr (e', k)) := by
        rw [prinDiv_eq_sum_halfEdges', prinDiv_eq_sum_halfEdges']
        refine sum_congr rfl fun ⟨⟨e'', j⟩, i⟩ hp ↦ ?_
        simp only [mem_filter, mem_univ, true_and] at hp
        have he''_eq : e'' = e' :=
          (fst_eq_of_endpoint_subdivide_eq_inr H m e'' j i (e', k) hp).symm
        subst he''_eq
        rw [hf'_rev_ne e'' j i heq]; simp [f', loopFlatten, heq]
      omega

private lemma virtualLoopless_hasEffective_sub_inr_of_sub_two {κ : Type v} (H : DualGraph.{u, v} κ)
    {D : H.Vertex → ℤ} {w : H.Vertex}
    (mid : {e : H.Edge // H.endpoint e 0 = H.endpoint e 1} ⊕ Σ v : H.Vertex, Fin (H.genus v))
    (hanc : Sum.elim (fun e ↦ H.endpoint e.1 0) Sigma.fst mid = w)
    (h : H.HasEffectiveLinearlyEquiv (fun u ↦ D u - if u = w then 2 else 0)) :
    H.virtualLoopless.HasEffectiveLinearlyEquiv
      (fun z ↦ H.virtualExtend D z -
        @ite _ (z = .inr mid) (Classical.propDecidable _) 1 0) := by
  classical
  have h' : H.HasEffectiveLinearlyEquiv (D - 2 • Pi.single w 1) := by
    convert h using 1; ext u; simp [Pi.single_apply, two_smul]; split_ifs <;> omega
  obtain ⟨F, hF, hlinF⟩ := h'
  have hvirt_single : H.virtualExtend (Pi.single w 1) = Pi.single (.inl w) 1 := by
    ext (u | m')
    · by_cases hu : u = w
      · subst hu; simp [H.virtualExtend_apply_inl]
      · simp [H.virtualExtend_apply_inl, Pi.single_eq_of_ne hu,
          Pi.single_eq_of_ne (mt Sum.inl.inj hu)]
    · simp [H.virtualExtend_apply_inr]
  have hlin1 : H.virtualLoopless.LinearlyEquiv
      (H.virtualExtend D - 2 • Pi.single (.inl w) 1) (H.virtualExtend F) := by
    have h1 := hlinF.virtualExtend
    have h2 : H.virtualExtend (D - 2 • Pi.single w 1) =
        H.virtualExtend D - 2 • Pi.single (.inl w) 1 := by
      rw [map_sub, map_nsmul, hvirt_single]
    rwa [h2] at h1
  have hlin_fire : H.virtualLoopless.LinearlyEquiv
      (2 • Pi.single (.inl w) 1 - Pi.single (.inr mid) 1) (Pi.single (.inr mid) 1) := by
    refine ⟨Pi.single (.inr mid) 1, ?_⟩
    ext u
    rw [Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, H.virtualLoopless.prinDiv_apply,
      Fintype.sum_sum_type]
    rcases u with v | m'
    · rw [sum_eq_zero (fun v' _ ↦ by simp), zero_add,
        sum_eq_single mid (fun m'' _ hm'' ↦ by simp [hm'']) (fun h ↦ (h (mem_univ _)).elim),
        H.virtualLoopless.halfEdgeLink_comm, H.halfEdgeLink_virtualLoopless_inr_inl, hanc]
      by_cases hvw : v = w
      · subst hvw; simp
      · simp [hvw, Ne.symm hvw, Pi.single_eq_of_ne]
    · by_cases hm' : m' = mid
      · subst hm'
        rw [sum_eq_single w (fun v' _ hv' ↦ by
              rw [H.halfEdgeLink_virtualLoopless_inr_inl, hanc]; simp [Ne.symm hv'])
            (fun h ↦ (h (mem_univ _)).elim),
          sum_eq_zero (fun m'' _ ↦ by rw [H.halfEdgeLink_virtualLoopless_inr_inr]; simp),
          add_zero, H.halfEdgeLink_virtualLoopless_inr_inl, hanc]
        simp
      · rw [sum_eq_zero (fun v' _ ↦ by simp [hm']), zero_add,
          sum_eq_zero (fun m'' _ ↦ by rw [H.halfEdgeLink_virtualLoopless_inr_inr]; simp)]
        simp [hm']
  have hEq : (fun z ↦ H.virtualExtend D z -
        @ite _ (z = .inr mid) (Classical.propDecidable _) 1 0) =
      (H.virtualExtend D - 2 • Pi.single (.inl w) 1) +
        (2 • Pi.single (.inl w) 1 - Pi.single (.inr mid) 1) := by
    ext z; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply,
      nsmul_eq_mul, Nat.cast_ofNat]; split_ifs <;> omega
  refine ⟨H.virtualExtend F + Pi.single (.inr mid) 1, fun z ↦ ?_, ?_⟩
  · have h1 : (0 : ℤ) ≤ H.virtualExtend F z := (H.virtualExtend_nonneg_iff.mpr hF) z
    have h2 : (0 : ℤ) ≤ (Pi.single (.inr mid) 1 : H.virtualLoopless.Vertex → ℤ) z := by
      by_cases hz : z = .inr mid <;> simp [hz]
    exact add_nonneg h1 h2
  · rw [hEq]; exact hlin1.add hlin_fire

private lemma hasEffective_sub_two_single_of_virtual_genus_mid {κ : Type v}
    (H : DualGraph.{u, v} κ) (m : ℕ+) {D : H.Vertex → ℤ} {w : H.Vertex}
    (i : Fin ((H.subdivide m).genus (.inl w)))
    (h : (H.subdivide m).virtualLoopless.HasEffectiveLinearlyEquiv
      (fun z ↦ (H.subdivide m).virtualExtend (H.subdivideExtend m D) z -
        @ite _ (z = .inr (.inr ⟨.inl w, i⟩)) (Classical.propDecidable _) 1 0)) :
    (H.subdivide m).HasEffectiveLinearlyEquiv
      (H.subdivideExtend m (fun u ↦ D u - if u = w then 2 else 0)) := by
  classical
  let y : (H.subdivide m).virtualLoopless.Vertex := .inr (.inr ⟨.inl w, i⟩)
  have h' : (H.subdivide m).virtualLoopless.HasEffectiveLinearlyEquiv
      ((H.subdivide m).virtualExtend (H.subdivideExtend m D) - Pi.single y 1) := by
    convert h using 1; ext z; simp [y, Pi.single_apply]
  obtain ⟨E', hE', f', hf'⟩ := h'
  have hE'_eq : ∀ z, E' z =
      (H.subdivide m).virtualExtend (H.subdivideExtend m D) z -
        (Pi.single y 1 : (H.subdivide m).virtualLoopless.Vertex → ℤ) z +
        (H.subdivide m).virtualLoopless.prinDiv f' z := fun z ↦ by
    have := congr_fun hf' z
    change E' z - ((H.subdivide m).virtualExtend (H.subdivideExtend m D) z -
      (Pi.single y 1 : (H.subdivide m).virtualLoopless.Vertex → ℤ) z) =
      (H.subdivide m).virtualLoopless.prinDiv f' z at this
    omega
  have hy_drop : 1 ≤ f' y - f' (.inl (.inl w)) := by
    have hEy : (0 : ℤ) ≤ E' y := hE' y
    have hEqy := hE'_eq y
    rw [(H.subdivide m).virtualExtend_apply_inr,
      Pi.single_eq_same, (H.subdivide m).virtualLoopless.prinDiv_apply,
      Fintype.sum_sum_type,
      sum_eq_single (.inl w) (fun u _ hu ↦ by
        rw [(H.subdivide m).halfEdgeLink_virtualLoopless_inr_inl]; simp [Ne.symm hu])
        (fun h ↦ (h (mem_univ _)).elim),
      sum_eq_zero (fun m'' _ ↦ by
        rw [(H.subdivide m).halfEdgeLink_virtualLoopless_inr_inr]; simp),
      add_zero, (H.subdivide m).halfEdgeLink_virtualLoopless_inr_inl] at hEqy
    simp only [Sum.elim_inr, ↓reduceIte, Nat.cast_ofNat] at hEqy
    change E' y = 0 - 1 + 2 * (f' y - f' (.inl (.inl w))) at hEqy
    omega
  have hmid_le : ∀ m' : {e : (H.subdivide m).Edge //
        (H.subdivide m).endpoint e 0 = (H.subdivide m).endpoint e 1} ⊕
      Σ u : (H.subdivide m).Vertex, Fin ((H.subdivide m).genus u),
      f' (.inl (Sum.elim (fun e ↦ (H.subdivide m).endpoint e.1 0) Sigma.fst m')) ≤
        f' (.inr m') := by
    intro m'
    by_cases hm' : m' = .inr ⟨.inl w, i⟩
    · subst hm'; dsimp only [Sum.elim_inr]; change f' (.inl (.inl w)) ≤ f' y; omega
    · have hEm : (0 : ℤ) ≤ E' (.inr m') := hE' (.inr m')
      have hEqm := hE'_eq (.inr m')
      let anc : (H.subdivide m).Vertex :=
        Sum.elim (fun e : {e : (H.subdivide m).Edge //
          (H.subdivide m).endpoint e 0 = (H.subdivide m).endpoint e 1} ↦
          (H.subdivide m).endpoint e.1 0) Sigma.fst m'
      rw [(H.subdivide m).virtualExtend_apply_inr,
        Pi.single_eq_of_ne (by simp [y, hm']), sub_zero,
        (H.subdivide m).virtualLoopless.prinDiv_apply, Fintype.sum_sum_type,
        sum_eq_single anc (fun u _ hu ↦ by
          rw [(H.subdivide m).halfEdgeLink_virtualLoopless_inr_inl,
            ite_eq_right (by simpa [anc] using hu.symm), Nat.cast_zero, zero_mul])
          (fun h ↦ (h (mem_univ _)).elim),
        sum_eq_zero (fun m'' _ ↦ by
          rw [(H.subdivide m).halfEdgeLink_virtualLoopless_inr_inr]; simp),
        add_zero, (H.subdivide m).halfEdgeLink_virtualLoopless_inr_inl,
        ite_eq_left rfl, Nat.cast_ofNat] at hEqm
      change E' (.inr m') = 0 + 2 * (f' (.inr m') - f' (.inl anc)) at hEqm
      change f' (.inl anc) ≤ f' (.inr m')
      omega
  let f : (H.subdivide m).Vertex → ℤ := fun u ↦ f' (.inl u)
  refine ⟨H.subdivideExtend m (fun u ↦ D u - if u = w then 2 else 0) +
      (H.subdivide m).prinDiv f,
    fun u ↦ ?_, f, add_sub_cancel_left _ _⟩
  have hEu : (0 : ℤ) ≤ E' (.inl u) := hE' (.inl u)
  have hu_eq := hE'_eq (.inl u)
  rw [(H.subdivide m).virtualExtend_apply_inl,
    Pi.single_eq_of_ne (by simp [y]), sub_zero,
    (H.subdivide m).virtualLoopless.prinDiv_apply, Fintype.sum_sum_type] at hu_eq
  have h1_sum : (∑ z : (H.subdivide m).Vertex,
        ((H.subdivide m).virtualLoopless.halfEdgeLink (.inl u) (.inl z) : ℤ) *
          (f' (.inl u) - f' (.inl z))) = (H.subdivide m).prinDiv f u := by
    rw [(H.subdivide m).prinDiv_apply]
    refine sum_congr rfl fun z _ ↦ ?_
    by_cases huz : u = z
    · subst huz; simp
    · simp [f, (H.subdivide m).halfEdgeLink_virtualLoopless_inl_inl huz]
  rw [h1_sum] at hu_eq
  have h2_sum : (∑ m', ((H.subdivide m).virtualLoopless.halfEdgeLink (.inl u) (.inr m') : ℤ) *
        (f' (.inl u) - f' (.inr m'))) ≤ -(if u = .inl w then (2 : ℤ) else 0) := by
    calc _ ≤ ∑ m', if m' = .inr ⟨.inl w, i⟩ ∧ u = .inl w then (-2 : ℤ) else 0 :=
          sum_le_sum fun m' _ ↦ by
            rw [(H.subdivide m).virtualLoopless.halfEdgeLink_comm,
              (H.subdivide m).halfEdgeLink_virtualLoopless_inr_inl]
            by_cases hanc : Sum.elim (fun e : {e : (H.subdivide m).Edge //
                (H.subdivide m).endpoint e 0 = (H.subdivide m).endpoint e 1} ↦
                (H.subdivide m).endpoint e.1 0) Sigma.fst m' = u
            · rw [ite_eq_left hanc]
              split_ifs with hcond
              · obtain ⟨rfl, rfl⟩ := hcond
                change (2 : ℤ) * (f' (.inl (.inl w)) - f' y) ≤ -2
                omega
              · have hle := hmid_le m'; rw [hanc] at hle; omega
            · rw [ite_eq_right hanc]
              split_ifs with hcond
              · obtain ⟨rfl, rfl⟩ := hcond; exact absurd rfl hanc
              · simp
      _ = -(if u = .inl w then (2 : ℤ) else 0) := by
            rw [sum_eq_single (.inr ⟨.inl w, i⟩)
              (fun m' _ hm' ↦ by simp [hm'])
              (fun h ↦ (h (mem_univ _)).elim)]
            by_cases hu : u = .inl w <;> simp [hu]
  change (0 : ℤ) ≤ H.subdivideExtend m (fun u ↦ D u - if u = w then 2 else 0) u +
    (H.subdivide m).prinDiv f u
  rcases u with v | p
  · by_cases hvw : v = w
    · subst hvw
      simp only [↓reduceIte] at h2_sum
      simp only [H.subdivideExtend_apply_inl, ↓reduceIte] at hu_eq ⊢
      linarith
    · simp only [Sum.inl.injEq, hvw, ↓reduceIte, neg_zero] at h2_sum
      simp only [H.subdivideExtend_apply_inl, hvw, ↓reduceIte, sub_zero] at hu_eq ⊢
      linarith
  · simp only [reduceCtorEq, ↓reduceIte, neg_zero] at h2_sum
    simp only [H.subdivideExtend_apply_inr, zero_add] at hu_eq ⊢
    linarith

/-- Rank `≥ 1` descent along uniform subdivision for original-vertex divisors: for any `m : ℕ+`,
if `D : H.Vertex → ℤ` satisfies `1 ≤ (H.subdivide m).weightedRank (H.subdivideExtend m D)`, then
`1 ≤ H.weightedRank D`. -/
theorem one_le_weightedRank_of_subdivideExtend {κ : Type v} (H : DualGraph.{u, v} κ)
    (m : ℕ+) {D : H.Vertex → ℤ}
    (hr : 1 ≤ (H.subdivide m).weightedRank (H.subdivideExtend m D)) :
    1 ≤ H.weightedRank D := by
  by_cases hm : 2 ≤ (m : ℕ)
  · classical
    rw [weightedRank_def] at hr ⊢
    rw [H.virtualLoopless.le_bakerNorineRank_iff (H.virtualExtend D) zero_le_one]
    intro E hE hdegE
    obtain ⟨x, rfl⟩ := exists_single_of_nonneg_of_divDeg_eq_one hE hdegE
    have hsub_one : ∀ y : (H.subdivide m).virtualLoopless.Vertex,
        (H.subdivide m).virtualLoopless.HasEffectiveLinearlyEquiv
          ((H.subdivide m).virtualExtend (H.subdivideExtend m D) - Pi.single y 1) := fun y ↦
      ((H.subdivide m).virtualLoopless.le_bakerNorineRank_iff _ zero_le_one).mp hr
        (Pi.single y 1) (fun z ↦ by by_cases hz : z = y <;> simp [hz]) (divDeg_single y 1)
    have hvirt_single : ∀ {κ' : Type v} (K : DualGraph.{u, v} κ') [DecidableEq K.Vertex]
        [DecidableEq K.virtualLoopless.Vertex] (v : K.Vertex),
        K.virtualExtend (Pi.single v 1) = Pi.single (.inl v) 1 := fun K _ _ v ↦ by
      ext (u | m')
      · by_cases hu : u = v
        · subst hu; simp [K.virtualExtend_apply_inl]
        · simp [K.virtualExtend_apply_inl, Pi.single_eq_of_ne hu,
            Pi.single_eq_of_ne (mt Sum.inl.inj hu)]
      · simp [K.virtualExtend_apply_inr]
    have hsub_single : ∀ v : H.Vertex,
        H.subdivideExtend m (Pi.single v 1) = Pi.single (.inl v) 1 := fun v ↦ by
      ext (u | p)
      · by_cases hu : u = v
        · subst hu; simp [H.subdivideExtend_apply_inl]
        · simp [H.subdivideExtend_apply_inl, Pi.single_eq_of_ne hu,
            Pi.single_eq_of_ne (mt Sum.inl.inj hu)]
      · simp [H.subdivideExtend_apply_inr]
    rcases x with v | (⟨e, he⟩ | ⟨w, i⟩)
    · have h1 := hsub_one (.inl (.inl v))
      have hEq1 : (H.subdivide m).virtualExtend (H.subdivideExtend m D) -
          Pi.single (.inl (.inl v)) 1 =
          (H.subdivide m).virtualExtend (H.subdivideExtend m (D - Pi.single v 1)) := by
        rw [map_sub, map_sub, hsub_single v, hvirt_single (H.subdivide m) (.inl v)]
      rw [hEq1, ← (H.subdivide m).virtualLoopless.bakerNorineRank_nonneg_iff,
        ← weightedRank_def,
        (H.subdivide m).weightedRank_nonneg_iff_bakerNorineRank_nonneg,
        (H.subdivide m).bakerNorineRank_nonneg_iff,
        hasEffectiveLinearlyEquiv_subdivideExtend_iff] at h1
      have hEq2 : H.virtualExtend D - Pi.single (.inl v) 1 =
          H.virtualExtend (D - Pi.single v 1) := by
        rw [map_sub, hvirt_single H v]
      rw [hEq2, ← H.virtualLoopless.bakerNorineRank_nonneg_iff, ← weightedRank_def,
        H.weightedRank_nonneg_iff_bakerNorineRank_nonneg, H.bakerNorineRank_nonneg_iff]
      exact h1
    · have h1 := hsub_one (.inl (.inr (e, ⟨0, by omega⟩)))
      have hEq1 : (H.subdivide m).virtualExtend (H.subdivideExtend m D) -
          Pi.single (.inl (.inr (e, ⟨0, by omega⟩))) 1 =
          (H.subdivide m).virtualExtend
            (H.subdivideExtend m D - Pi.single (.inr (e, ⟨0, by omega⟩)) 1) := by
        rw [map_sub, hvirt_single (H.subdivide m) (.inr (e, ⟨0, by omega⟩))]
      rw [hEq1, ← (H.subdivide m).virtualLoopless.bakerNorineRank_nonneg_iff,
        ← weightedRank_def,
        (H.subdivide m).weightedRank_nonneg_iff_bakerNorineRank_nonneg,
        (H.subdivide m).bakerNorineRank_nonneg_iff] at h1
      have h2 : H.HasEffectiveLinearlyEquiv
          (fun u ↦ D u - if u = H.endpoint e 0 then 2 else 0) := by
        have hloop_eff : (H.subdivide m).HasEffectiveLinearlyEquiv
            (H.subdivideExtend m (fun u ↦ D u - if u = H.endpoint e 0 then 2 else 0)) := by
          convert hasEffective_sub_two_single_of_loop H hm he (by convert h1) using 2
          ext u; simp [Pi.single_apply, two_smul]; split_ifs <;> omega
        exact (hasEffectiveLinearlyEquiv_subdivideExtend_iff H m _).mp hloop_eff
      convert virtualLoopless_hasEffective_sub_inr_of_sub_two H (.inl ⟨e, he⟩) rfl h2 using 1
      ext z; simp [Pi.single_apply]
    · have hsub_eff := hasEffective_sub_two_single_of_virtual_genus_mid H m (D := D) (w := w) i
        (by
          convert hsub_one (.inr (.inr ⟨.inl w, i⟩)) using 1
          ext z; simp [Pi.single_apply])
      rw [hasEffectiveLinearlyEquiv_subdivideExtend_iff] at hsub_eff
      convert virtualLoopless_hasEffective_sub_inr_of_sub_two H (w := w) (.inr ⟨w, i⟩) rfl
        hsub_eff using 1
      ext z; simp [Pi.single_apply]
  · have hm1 : m = 1 := PNat.eq (by have := m.pos; simp only [PNat.one_coe]; omega)
    subst hm1
    have hcomp : H.subdivideExtend 1 D = D ∘ H.subdivideOneIso.vertexEquiv := by
      ext (v | ⟨_, k⟩)
      · rfl
      · exact Fin.elim0 k
    rw [hcomp, H.subdivideOneIso.weightedRank_comp D] at hr
    exact hr

end SubdivisionRank

example : 1 ≤ thetaGraph.weightedRank ![1, 1] := by
  have hcan : (![1, 1] : Fin 2 → ℤ) = thetaGraph.canonicalDivisor :=
    canonicalDivisor_thetaGraph.symm
  have hsub : 1 ≤ (thetaGraph.subdivide 2).weightedRank (thetaGraph.subdivideExtend 2 ![1, 1]) := by
    rw [hcan, thetaGraph.subdivideExtend_canonicalDivisor]
    have hrr := (thetaGraph.subdivide 2).weighted_riemann_roch 0
    have hr0 : (thetaGraph.subdivide 2).weightedRank 0 = 0 := by
      rw [(thetaGraph.subdivide 2).weightedRank_eq_bakerNorineRank_of_loopless_of_genus_zero
        (thetaGraph.halfEdgeLink_subdivide_self_eq_zero (le_rfl : 2 ≤ ((2 : ℕ+) : ℕ)))
        (by ext u; rcases u with _ | _ <;> rfl)]
      have hge0 : 0 ≤ (thetaGraph.subdivide 2).bakerNorineRank 0 :=
        ((thetaGraph.subdivide 2).bakerNorineRank_nonneg_iff 0).mpr
          (.of_nonneg (thetaGraph.subdivide 2) fun _ ↦ le_rfl)
      have hle0 : (thetaGraph.subdivide 2).bakerNorineRank 0 ≤ 0 :=
        ((thetaGraph.subdivide 2).bakerNorineRank_le_divDeg hge0).trans_eq divDeg_zero
      omega
    have hd0 : divDeg (0 : (thetaGraph.subdivide 2).Vertex → ℤ) = 0 := divDeg_zero
    rw [sub_zero, hr0, hd0, thetaGraph.arithmeticGenus_subdivide, arithmeticGenus_thetaGraph] at hrr
    omega
  exact one_le_weightedRank_of_subdivideExtend thetaGraph 2 hsub

end PaperLib.DualGraph

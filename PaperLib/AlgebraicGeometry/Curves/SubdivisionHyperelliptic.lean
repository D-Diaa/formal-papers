module

public import PaperLib.AlgebraicGeometry.Curves.SpecialDivisorRank
public import PaperLib.AlgebraicGeometry.Curves.SubdivisionRank
public import PaperLib.AlgebraicGeometry.NodalCurveSpecialization.DualGraphSmoothing.TailContraction

import Mathlib.Tactic.Abel

/-!
# Hyperellipticity Descent and Metric Vertex-Weighted Rank Under Uniform Subdivision

Proves the descent of hyperellipticity under uniform `m`-fold edge subdivisions `G.subdivide m`
(`m : ℕ+`) and builds the rational metric vertex-weighted rank API on `G.MetricDivisor`:

1. **Bridge-freeness, tree clutching, and subdivision functoriality**: `isBridgeFree_subdivide`,
   `isBridgeFree_virtualLoopless`, `isHyperelliptic_clutch_of_left_of_genus_zero`, and
   `Iso.subdivide`.
2. **Hyperellipticity descent**: `isHyperelliptic_of_subdivide` proves that if `G.subdivide m`
   is hyperelliptic for some `m : ℕ+`, then `G` itself is hyperelliptic; equivalently,
   `not_isHyperelliptic_subdivide` lifts non-hyperellipticity to every uniform subdivision.
3. **Metric vertex-weighted rank**: `metricCanonicalDivisor`, `metricPointDen`,
   `metricDivisorDen`, `metricDivisorCoeffs`, `metricWeightedRank`, the metric weighted
   Riemann–Roch theorem `metricWeightedRank_riemann_roch`, effectivity
   `exists_effective_of_metricWeightedRank_nonneg`, and the genus-`3` non-hyperelliptic canonical
   dichotomy `metricWeightedRank_canonical_sub_le_zero_of_genus_three`.

## Main declarations

* `TauCeti.DualGraph.isHyperelliptic_subdivide_one_iff`: `1`-fold subdivision preserves
  hyperellipticity.
* `TauCeti.DualGraph.isHyperelliptic_clutch_of_left_of_genus_zero`: clutching a genus-`0` dual
  graph preserves hyperellipticity.
* `TauCeti.DualGraph.isBridgeFree_subdivide`: uniform subdivision preserves bridge-freeness.
* `TauCeti.DualGraph.isBridgeFree_virtualLoopless`: the loopless genus-`0` model of a bridge-free
  dual graph is bridge-free.
* `TauCeti.DualGraph.Iso.subdivide`: functoriality of uniform `m`-fold subdivision under
  dual-graph isomorphisms.
* `TauCeti.DualGraph.isHyperelliptic_of_subdivide`: hyperellipticity descends from `G.subdivide m`
  to `G`.
* `TauCeti.DualGraph.not_isHyperelliptic_subdivide`: non-hyperellipticity lifts from `G` to every
  uniform subdivision `G.subdivide m`.
* `TauCeti.DualGraph.metricCanonicalDivisor`: canonical divisor on `G.MetricDivisor`.
* `TauCeti.DualGraph.metricDivisorDen`, `TauCeti.DualGraph.metricDivisorCoeffs`: canonical
  minimal subdivision denominator and discrete coefficients of a rational metric divisor.
* `TauCeti.DualGraph.metricWeightedRank`: vertex-weighted rank of a rational metric divisor.
* `TauCeti.DualGraph.metricWeightedRank_riemann_roch`: vertex-weighted Riemann–Roch on
  `G.MetricDivisor`.
* `TauCeti.DualGraph.exists_effective_of_metricWeightedRank_nonneg`: effectivity criterion for
  nonnegative `metricWeightedRank`.
* `TauCeti.DualGraph.metricWeightedRank_le_zero_of_divDeg_le_two`: degree `≤ 2` bound on a
  non-hyperelliptic metric graph of arithmetic genus `≥ 2`.
* `TauCeti.DualGraph.metricWeightedRank_canonical_sub_le_zero_of_genus_three`: metric genus-`3`
  non-hyperelliptic canonical dichotomy.
-/

@[expose] public section

namespace TauCeti

namespace DualGraph

open Finset PaperLib.DualGraph

universe u u' v w

section SubdivisionHyperelliptic

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- The trivial `1`-fold subdivision preserves hyperellipticity. -/
theorem isHyperelliptic_subdivide_one_iff :
    (G.subdivide 1).IsHyperelliptic ↔ G.IsHyperelliptic :=
  ⟨fun h ↦ h.of_iso G.subdivideOneIso, fun h ↦ h.of_iso G.subdivideOneIso.symm⟩

/-- Tree-clutching preserves hyperellipticity: if `G₁` is hyperelliptic and `G₂` has arithmetic
genus `0` (so `G₂.virtualLoopless` is a tree), then `G₁.clutch G₂` is hyperelliptic. -/
theorem isHyperelliptic_clutch_of_left_of_genus_zero {κ₁ : Type v} {κ₂ : Type w}
    (G₁ : DualGraph.{u, v} (Option κ₁)) (G₂ : DualGraph.{u, w} (Option κ₂))
    (h₁ : G₁.IsHyperelliptic) (hg₂ : G₂.arithmeticGenus = 0) :
    (G₁.clutch G₂).IsHyperelliptic := by
  classical
  obtain ⟨hg₁, D₁, hdeg₁, hr₁⟩ := h₁
  have hB₂ : G₂.virtualLoopless.firstBetti = 0 := by
    have hga : G₂.virtualLoopless.arithmeticGenus = 0 := by
      rw [G₂.arithmeticGenus_virtualLoopless, hg₂]
    rw [G₂.virtualLoopless.arithmeticGenus_def] at hga; omega
  let φ := G₁.clutchVirtualLooplessIso G₂
  let D : (G₁.virtualLoopless.clutch G₂.virtualLoopless).Vertex → ℤ := Sum.elim D₁ 0
  have hdegD : divDeg D = 2 := by
    rw [G₁.virtualLoopless.divDeg_clutch_eq_add G₂.virtualLoopless D]; simp [D, hdeg₁]
  have hrankD_ge1 : 1 ≤ (G₁.virtualLoopless.clutch G₂.virtualLoopless).bakerNorineRank D := by
    rw [(G₁.virtualLoopless.clutch G₂.virtualLoopless).le_bakerNorineRank_iff D zero_le_one]
    intro E hE hdegE
    obtain ⟨x, rfl⟩ := exists_single_of_nonneg_of_divDeg_eq_one hE hdegE
    rcases x with u₁ | u₂
    · obtain ⟨F₁, hF₁, hlin₁⟩ := (G₁.virtualLoopless.le_bakerNorineRank_iff D₁ zero_le_one).mp
        (by omega) (Pi.single u₁ 1)
        (fun z ↦ by by_cases hz : z = u₁ <;> simp [hz]) (divDeg_single u₁ 1)
      have hEq : D - Pi.single (.inl u₁) 1 =
          Sum.elim (D₁ - Pi.single u₁ 1) (0 : G₂.virtualLoopless.Vertex → ℤ) := by
        ext (z | z)
        · by_cases hz : z = u₁ <;> simp [D, hz, Pi.single_eq_of_ne]
        · simp [D]
      rw [hEq]
      refine ⟨Sum.elim F₁ (0 : G₂.virtualLoopless.Vertex → ℤ), fun z ↦ ?_,
        hlin₁.clutch_sumElim (LinearlyEquiv.refl G₂.virtualLoopless 0)⟩
      rcases z with z₁ | z₂
      · exact hF₁ z₁
      · exact le_rfl
    · let p₁ := G₁.virtualLoopless.marking none
      let p₂ := G₂.virtualLoopless.marking none
      have hlin_tree : G₂.virtualLoopless.LinearlyEquiv (-Pi.single u₂ 1) (-Pi.single p₂ 1) := by
        rw [← G₂.virtualLoopless.sub_mem_prinSubmodule_iff,
          G₂.virtualLoopless.mem_prinSubmodule_iff_divDeg_eq_zero_of_firstBetti_eq_zero hB₂,
          divDeg_sub, divDeg_neg, divDeg_neg, divDeg_single, divDeg_single, sub_self]
      obtain ⟨F₁, hF₁, hlin₁⟩ := (G₁.virtualLoopless.le_bakerNorineRank_iff D₁ zero_le_one).mp
        (by omega) (Pi.single p₁ 1)
        (fun z ↦ by by_cases hz : z = p₁ <;> simp [hz]) (divDeg_single p₁ 1)
      have hEq : D - Pi.single (.inr u₂) 1 = Sum.elim D₁ (-Pi.single u₂ 1) := by
        ext (z | z)
        · simp [D]
        · by_cases hz : z = u₂ <;> simp [D, hz, Pi.single_eq_of_ne]
      have hshift : (G₁.virtualLoopless.clutch G₂.virtualLoopless).LinearlyEquiv
          (Sum.elim D₁ (-Pi.single p₂ 1)) (Sum.elim (D₁ - Pi.single p₁ 1) 0) := by
        have h := G₁.virtualLoopless.clutch_linearlyEquiv_shift G₂.virtualLoopless
          (D₁ - Pi.single p₁ 1) 0 1
        have h1 : D₁ - Pi.single p₁ 1 + (1 : ℤ) • Pi.single p₁ 1 = D₁ := by simp
        have h2 : (0 : G₂.virtualLoopless.Vertex → ℤ) - (1 : ℤ) • Pi.single p₂ 1 =
            -Pi.single p₂ 1 := by simp
        rw [h1, h2] at h; exact h.symm
      rw [hEq]
      refine ⟨Sum.elim F₁ (0 : G₂.virtualLoopless.Vertex → ℤ), fun z ↦ ?_,
        ((LinearlyEquiv.refl G₁.virtualLoopless D₁).clutch_sumElim hlin_tree).trans
          (hshift.trans (hlin₁.clutch_sumElim (LinearlyEquiv.refl G₂.virtualLoopless 0)))⟩
      rcases z with z₁ | z₂
      · exact hF₁ z₁
      · exact le_rfl
  have hrankD_le1 : (G₁.virtualLoopless.clutch G₂.virtualLoopless).bakerNorineRank D ≤ 1 := by
    have hle := (G₁.virtualLoopless.bakerNorineRank_clutch_le G₂.virtualLoopless D₁ 0).trans
      (min_le_left _ _)
    simp only [divDeg_zero, zero_smul, add_zero, hr₁] at hle; exact hle
  refine ⟨by rw [arithmeticGenus_clutch, hg₂, add_zero]; exact hg₁, D ∘ φ.vertexEquiv, ?_, ?_⟩
  · simp only [divDeg_def, Function.comp_apply]
    rw [φ.vertexEquiv.sum_comp, ← divDeg_def, hdegD]
  · rw [φ.bakerNorineRank_comp D]; omega

/-! ### Bridge-free case -/

/-- Uniform `m`-fold edge subdivision preserves bridge-freeness. -/
theorem isBridgeFree_subdivide {κ : Type v} (H : DualGraph.{u, v} κ) (m : ℕ+)
    (hbf : H.IsBridgeFree) : (H.subdivide m).IsBridgeFree := by
  intro ⟨e, k⟩ hbr
  rw [(H.subdivide m).isBridge_iff_exists_sep (e, k)] at hbr
  obtain ⟨f, hsep, hconst⟩ := hbr
  apply hbf e
  rw [H.isBridge_iff_exists_sep e]
  refine ⟨fun v ↦ f (.inl v), ?_, fun e' he' ↦ ?_⟩
  · have hleft : ∀ j : ℕ, (hj : j ≤ k.val) →
        f (.inl (H.endpoint e 0)) =
          f ((H.subdivide m).endpoint (e, ⟨j, by have := k.isLt; omega⟩) 0) := by
      intro j
      induction j with
      | zero => intro _; rw [endpoint_subdivide_zero, dite_eq_left rfl]
      | succ j ih =>
        intro hj
        have hstep := hconst (e, ⟨j, by have := k.isLt; omega⟩) (by
          intro hEq; have := congrArg (fun p : H.Edge × Fin m ↦ p.2.val) hEq; dsimp only at this
          omega)
        have hjoin : (H.subdivide m).endpoint (e, ⟨j, by have := k.isLt; omega⟩) 1 =
            (H.subdivide m).endpoint (e, ⟨j + 1, by have := k.isLt; omega⟩) 0 := by
          rw [endpoint_subdivide_one, dite_eq_left (by dsimp only; have := k.isLt; omega),
            endpoint_subdivide_zero, dite_eq_right (Nat.succ_ne_zero _)]; rfl
        exact (ih (by omega)).trans (hstep.trans (congrArg f hjoin))
    have hdown : ∀ t : ℕ, (ht : t ≤ (m : ℕ) - 1 - k.val) →
        f ((H.subdivide m).endpoint (e, ⟨(m : ℕ) - 1 - t, by have := m.pos; omega⟩) 1) =
          f (.inl (H.endpoint e 1)) := by
      intro t
      induction t with
      | zero =>
        intro _
        rw [endpoint_subdivide_one, dite_eq_right (by dsimp only; have := m.pos; omega)]
      | succ t iht =>
        intro ht
        have hstep := hconst (e, ⟨(m : ℕ) - 1 - t, by have := m.pos; omega⟩) (by
          intro hEq; have := congrArg (fun p : H.Edge × Fin m ↦ p.2.val) hEq
          dsimp only at this; have := k.isLt; omega)
        have hjoin :
            (H.subdivide m).endpoint (e, ⟨(m : ℕ) - 1 - (t + 1), by have := m.pos; omega⟩) 1 =
              (H.subdivide m).endpoint (e, ⟨(m : ℕ) - 1 - t, by have := m.pos; omega⟩) 0 := by
          rw [endpoint_subdivide_one, dite_eq_left (by dsimp only; have := k.isLt; omega),
            endpoint_subdivide_zero, dite_eq_right (by dsimp only; have := k.isLt; omega)]
          rfl
        exact (congrArg f hjoin).trans (hstep.trans (iht (by omega)))
    have hL := hleft k.val le_rfl
    have hEq : (⟨(m : ℕ) - 1 - ((m : ℕ) - 1 - k.val), by have := m.pos; omega⟩ : Fin m) = k := by
      ext; dsimp only; have := k.isLt; omega
    have hR : f ((H.subdivide m).endpoint (e, k) 1) = f (.inl (H.endpoint e 1)) := by
      have hd := hdown ((m : ℕ) - 1 - k.val) le_rfl
      rwa [hEq] at hd
    change f (.inl (H.endpoint e 0)) ≠ f (.inl (H.endpoint e 1))
    rw [hL, ← hR]; exact hsep
  · have hchain : ∀ j : ℕ, (hj : j < (m : ℕ)) →
        f (.inl (H.endpoint e' 0)) = f ((H.subdivide m).endpoint (e', ⟨j, hj⟩) 1) := by
      intro j
      induction j with
      | zero =>
        intro hj
        have hstep := hconst (e', ⟨0, hj⟩) (fun h ↦ he' (congrArg Prod.fst h))
        rwa [endpoint_subdivide_zero, dite_eq_left rfl] at hstep
      | succ j ih =>
        intro hj
        have hstep := hconst (e', ⟨j + 1, hj⟩) (fun h ↦ he' (congrArg Prod.fst h))
        have hjoin : (H.subdivide m).endpoint (e', ⟨j, by omega⟩) 1 =
            (H.subdivide m).endpoint (e', ⟨j + 1, hj⟩) 0 := by
          rw [endpoint_subdivide_one, dite_eq_left (by dsimp only; exact hj),
            endpoint_subdivide_zero, dite_eq_right (Nat.succ_ne_zero _)]; rfl
        exact (ih (by omega)).trans ((congrArg f hjoin).trans hstep)
    have hlast := hchain ((m : ℕ) - 1) (by have := m.pos; omega)
    rw [endpoint_subdivide_one, dite_eq_right (by dsimp only; have := m.pos; omega)] at hlast
    exact hlast

/-- Passing to the loopless genus-`0` model `H.virtualLoopless` preserves bridge-freeness. -/
theorem isBridgeFree_virtualLoopless {κ : Type v} (H : DualGraph.{u, v} κ)
    (hbf : H.IsBridgeFree) : H.virtualLoopless.IsBridgeFree := by
  intro e hbr
  rw [H.virtualLoopless.isBridge_iff_exists_sep e] at hbr
  obtain ⟨f, hsep, hconst⟩ := hbr
  rcases e with ⟨e₀, he₀⟩ | ⟨mid, k⟩
  · apply hbf e₀
    rw [H.isBridge_iff_exists_sep e₀]
    refine ⟨fun v ↦ f (.inl v), hsep, fun e' he' ↦ ?_⟩
    by_cases hloop : H.endpoint e' 0 = H.endpoint e' 1
    · rw [hloop]
    · exact hconst (.inl ⟨e', hloop⟩) fun h ↦ he' (congrArg Subtype.val (Sum.inl.inj h))
  · have hother := hconst (.inr (mid, k.rev)) (by
      intro hEq
      have hk := congrArg Prod.snd (Sum.inr.inj hEq)
      fin_cases k <;> simp at hk)
    exact hsep hother

/-- Every non-original vertex of `(H.subdivide m).virtualLoopless` has valence `2`. -/
private lemma valence_subdivide_virtualLoopless_eq_two_of_ne_inl {κ : Type v}
    (H : DualGraph.{u, v} κ) (m : ℕ+) {u : (H.subdivide m).virtualLoopless.Vertex}
    (h : ∀ v : H.Vertex, u ≠ .inl (.inl v)) :
    (H.subdivide m).virtualLoopless.valence u = 2 := by
  rcases u with (v | p) | mid
  · exact absurd rfl (h v)
  · rw [(H.subdivide m).valence_virtualLoopless_inl (.inr p),
      H.valence_subdivide_inr m p.1 p.2, H.genus_subdivide_inr m p]
  · exact (H.subdivide m).valence_virtualLoopless_inr mid

/-- On a bridge-free graph `H`, hyperellipticity descends from `H.subdivide m` to `H`. -/
private lemma isHyperelliptic_of_subdivide_of_isBridgeFree {κ : Type v}
    (H : DualGraph.{u, v} κ) {m : ℕ+} (hbf : H.IsBridgeFree)
    (hhyp : (H.subdivide m).IsHyperelliptic) : H.IsHyperelliptic := by
  obtain ⟨hg_sub, D', hdegD', hrD'⟩ := hhyp
  have hgH : 2 ≤ H.arithmeticGenus := by rwa [H.arithmeticGenus_subdivide] at hg_sub
  let J := (H.subdivide m).virtualLoopless
  let _ : DecidableEq J.Vertex := J.instDecidableEqVertex
  have hloopJ : ∀ u, J.halfEdgeLink u u = 0 := (H.subdivide m).halfEdgeLink_virtualLoopless_self
  have hbfJ : J.IsBridgeFree := isBridgeFree_virtualLoopless (H.subdivide m)
    (isBridgeFree_subdivide H m hbf)
  have hex_val3 : ∃ u₀ : J.Vertex, 3 ≤ J.valence u₀ := by
    by_contra h
    push Not at h
    have hsum : ∑ u : J.Vertex, ((J.valence u : ℤ) - 2) ≤ 0 :=
      Finset.sum_nonpos fun u _ ↦ by have := h u; omega
    have hcan := J.divDeg_canonicalDivisor
    rw [divDeg_def, (H.subdivide m).arithmeticGenus_virtualLoopless,
      H.arithmeticGenus_subdivide] at hcan
    have hEq : ∑ u : J.Vertex, J.canonicalDivisor u =
        ∑ u : J.Vertex, ((J.valence u : ℤ) - 2) :=
      sum_congr rfl fun u _ ↦ by
        rw [DualGraph.canonicalDivisor_apply, (H.subdivide m).genus_virtualLoopless]
        simp only [Pi.zero_apply, Nat.cast_zero, mul_zero, zero_sub]
        ring
    omega
  obtain ⟨u₀, hu₀_val⟩ := hex_val3
  have hu₀_orig : ∃ v₀ : H.Vertex, u₀ = .inl (.inl v₀) := by
    by_contra h; push Not at h
    have h2 : J.valence u₀ = 2 := valence_subdivide_virtualLoopless_eq_two_of_ne_inl H m h
    omega
  obtain ⟨v₀, rfl⟩ := hu₀_orig
  let R := J.reducedDiv (.inl (.inl v₀)) D'
  have hlinR : J.LinearlyEquiv D' R := J.reducedDiv_linearlyEquiv _ D'
  have hredR : J.IsReducedDiv (.inl (.inl v₀)) R := J.reducedDiv_isReducedDiv _ D'
  have hdegR : divDeg R = 2 := by rw [← hlinR.divDeg_eq, hdegD']
  have hrR : J.bakerNorineRank R = 1 := by rw [← hlinR.bakerNorineRank_eq, hrD']
  have hR_ge1 : 1 ≤ R (.inl (.inl v₀)) := by
    have hw : 0 ≤ J.bakerNorineRank (R - Pi.single (.inl (.inl v₀)) 1) := by
      have := J.bakerNorineRank_sub_one_le_sub_single R (.inl (.inl v₀))
      omega
    have hred_sub : J.IsReducedDiv (.inl (.inl v₀)) (R - Pi.single (.inl (.inl v₀)) 1) := by
      refine ⟨fun x hx ↦ ?_, fun A hA hpA ↦ ?_⟩
      · simpa [Pi.single_eq_of_ne hx] using hredR.1 x hx
      · obtain ⟨x, hxA, hlt⟩ := hredR.2 A hA hpA
        have hne : x ≠ .inl (.inl v₀) := fun h ↦ hpA (h ▸ hxA)
        exact ⟨x, hxA, by simpa [Pi.single_eq_of_ne hne] using hlt⟩
    have hnn := (J.bakerNorineRank_nonneg_iff_reducedDiv_nonneg (.inl (.inl v₀)) _).mp hw
    rw [J.reducedDiv_eq_of_isReducedDiv (LinearlyEquiv.refl J _) hred_sub] at hnn
    have := hnn (.inl (.inl v₀)); simp at this; omega
  have hS_nn : 0 ≤ R - Pi.single (.inl (.inl v₀)) 1 := fun x ↦ by
    by_cases hx : x = .inl (.inl v₀)
    · subst hx; simp; omega
    · simp only [Pi.zero_apply, Pi.sub_apply, Pi.single_eq_of_ne hx, sub_zero]
      exact hredR.1 x hx
  have hS_deg : divDeg (R - Pi.single (.inl (.inl v₀)) 1) = 1 := by
    rw [divDeg_sub, hdegR, divDeg_single]; omega
  obtain ⟨u₁, hu₁S⟩ := exists_single_of_nonneg_of_divDeg_eq_one hS_nn hS_deg
  have hu₁ : R = Pi.single (.inl (.inl v₀)) 1 + Pi.single u₁ 1 := by rw [← hu₁S]; abel
  have hu₁_val : 3 ≤ J.valence u₁ := by
    by_cases hEq : u₁ = .inl (.inl v₀)
    · subst hEq; exact hu₀_val
    · have hr' : J.bakerNorineRank (Pi.single (.inl (.inl v₀)) 1 + Pi.single u₁ 1) = 1 := by
        rw [← hu₁]; exact hrR
      have hle := valence_le_of_bakerNorineRank_eq_one_add_single J hloopJ hbfJ
        (Ne.symm hEq) hr'
      omega
  have hu₁_orig : ∃ v₁ : H.Vertex, u₁ = .inl (.inl v₁) := by
    by_contra h; push Not at h
    have h2 : J.valence u₁ = 2 := valence_subdivide_virtualLoopless_eq_two_of_ne_inl H m h
    omega
  obtain ⟨v₁, rfl⟩ := hu₁_orig
  let D : H.Vertex → ℤ := Pi.single v₀ 1 + Pi.single v₁ 1
  have hdegD : divDeg D = 2 := by rw [divDeg_add, divDeg_single, divDeg_single]; norm_num
  have hsub_single : ∀ v : H.Vertex,
      H.subdivideExtend m (Pi.single v 1) = Pi.single (.inl v) 1 := fun v ↦ by
    ext (x | p)
    · rw [H.subdivideExtend_apply_inl]
      by_cases hx : x = v
      · subst hx; simp
      · rw [Pi.single_eq_of_ne hx, Pi.single_eq_of_ne (mt Sum.inl.inj hx)]
    · rw [H.subdivideExtend_apply_inr, Pi.single_eq_of_ne (by simp)]
  have hR_eq : R = (H.subdivide m).virtualExtend (H.subdivideExtend m D) := by
    have h1 : (H.subdivide m).virtualExtend (H.subdivideExtend m D) =
        (H.subdivide m).virtualExtend (H.subdivideExtend m (Pi.single v₀ 1)) +
          (H.subdivide m).virtualExtend (H.subdivideExtend m (Pi.single v₁ 1)) := by
      ext (u | m')
      · rcases u with v | p <;> simp [D]
      · simp [D]
    have h2 : ∀ v : H.Vertex,
        (H.subdivide m).virtualExtend (Pi.single (.inl v) 1) = Pi.single (.inl (.inl v)) 1 := by
      intro v; ext (u | m')
      · rw [(H.subdivide m).virtualExtend_apply_inl]
        by_cases hu : u = .inl v
        · subst hu; simp
        · rw [Pi.single_eq_of_ne hu, Pi.single_eq_of_ne (mt Sum.inl.inj hu)]
      · rw [(H.subdivide m).virtualExtend_apply_inr, Pi.single_eq_of_ne (by simp)]
    rw [hu₁, h1, hsub_single v₀, hsub_single v₁, h2 v₀, h2 v₁]
  have hwr_sub : (H.subdivide m).weightedRank (H.subdivideExtend m D) = 1 := by
    rw [DualGraph.weightedRank_def, ← hR_eq, hrR]
  have hwr_ge1 : 1 ≤ H.weightedRank D := one_le_weightedRank_of_subdivideExtend H m (by omega)
  have hwr_le2 : H.weightedRank D ≤ 2 := (H.weightedRank_le_divDeg (by omega)).trans hdegD.le
  have hwr_ne2 : H.weightedRank D ≠ 2 := by
    intro h2
    obtain ⟨x⟩ := H.virtualLoopless.vertexNonempty
    rw [DualGraph.weightedRank_def] at h2
    have h1 := H.virtualLoopless.bakerNorineRank_sub_one_le_sub_single (H.virtualExtend D) x
    have hd1 : divDeg (H.virtualExtend D - Pi.single x 1) = 1 := by
      rw [divDeg_sub, H.divDeg_virtualExtend, hdegD, divDeg_single]; omega
    have hle0 := bakerNorineRank_deg1_le_zero H.virtualLoopless
      H.halfEdgeLink_virtualLoopless_self H.genus_virtualLoopless
      (by rw [H.arithmeticGenus_virtualLoopless]; omega) hd1
    omega
  exact ⟨hgH, H.virtualExtend D, by rw [H.divDeg_virtualExtend, hdegD], by
    rw [← DualGraph.weightedRank_def]; omega⟩

/-! ### Subdivision of clutched graphs and strong induction on `bridgeCount` -/

private lemma isBridge_subdivide_clutch_zero {κ₁ : Type v} {κ₂ : Type w}
    (G₁ : DualGraph.{u, v} (Option κ₁)) (G₂ : DualGraph.{u, w} (Option κ₂)) (m : ℕ+) :
    ((G₁.clutch G₂).subdivide m).IsBridge (none, ⟨0, m.pos⟩) := by
  rw [((G₁.clutch G₂).subdivide m).isBridge_iff_exists_sep]
  refine ⟨fun u ↦ match u with
      | .inl (.inl _) => true
      | .inl (.inr _) => false
      | .inr (.some (.inl _), _) => true
      | .inr (.some (.inr _), _) => false
      | .inr (none, _) => false, ?_, ?_⟩
  · rw [endpoint_subdivide_zero, dite_eq_left rfl, endpoint_subdivide_one]
    split_ifs <;> simp
  · rintro ⟨e, k⟩ hne
    rcases e with _ | (e₁ | e₂)
    · have hk0 : k.val ≠ 0 := fun h0 ↦ hne (Prod.ext rfl (Fin.ext h0))
      rw [endpoint_subdivide_zero, dite_eq_right hk0, endpoint_subdivide_one]
      split_ifs <;> rfl
    · rw [endpoint_subdivide_zero, endpoint_subdivide_one]; split_ifs <;> rfl
    · rw [endpoint_subdivide_zero, endpoint_subdivide_one]; split_ifs <;> rfl

private def subdivideClutchInLeft {κ₁ : Type v} {κ₂ : Type w}
    {G₁ : DualGraph.{u, v} (Option κ₁)} {G₂ : DualGraph.{u, w} (Option κ₂)} {m : ℕ+} :
    ((G₁.clutch G₂).subdivide m).Vertex → Bool
  | .inl (.inl _) => true
  | .inl (.inr _) => false
  | .inr (.some (.inl _), _) => true
  | .inr (.some (.inr _), _) => false
  | .inr (none, _) => false

private lemma smoothingVertex_subdivide_clutch_eq_iff {κ₁ : Type v} {κ₂ : Type w}
    (G₁ : DualGraph.{u, v} (Option κ₁)) (G₂ : DualGraph.{u, w} (Option κ₂)) (m : ℕ+)
    (u : ((G₁.clutch G₂).subdivide m).Vertex) :
    let S := (G₁.clutch G₂).subdivide m
    let b : S.Edge := (none, ⟨0, m.pos⟩)
    let C : Finset S.Edge := ({b}ᶜ : Finset S.Edge)
    S.smoothingVertex C u = S.smoothingVertex C (S.endpoint b 0) ↔
      subdivideClutchInLeft u = true := by
  intro S b C
  let x₀ := S.smoothingVertex C (S.endpoint b 0)
  have h_ep0 : S.endpoint b 0 = .inl (.inl (G₁.marking none)) := by simp [S, b]
  have hconst_C : ∀ e ∈ C,
      subdivideClutchInLeft (S.endpoint e 0) = subdivideClutchInLeft (S.endpoint e 1) := by
    intro ⟨e, k⟩ he
    have hne : (e, k) ≠ b := fun h ↦ (mem_compl.mp he) (mem_singleton.mpr h)
    rcases e with _ | (e₁ | e₂)
    · have hk0 : k.val ≠ 0 := fun h0 ↦ hne (Prod.ext rfl (Fin.ext h0))
      change subdivideClutchInLeft (((G₁.clutch G₂).subdivide m).endpoint (none, k) 0) =
        subdivideClutchInLeft (((G₁.clutch G₂).subdivide m).endpoint (none, k) 1)
      rw [endpoint_subdivide_zero, endpoint_subdivide_one, dite_eq_right hk0]; split_ifs <;> rfl
    · change subdivideClutchInLeft (((G₁.clutch G₂).subdivide m).endpoint (.some (.inl e₁), k) 0) =
        subdivideClutchInLeft (((G₁.clutch G₂).subdivide m).endpoint (.some (.inl e₁), k) 1)
      rw [endpoint_subdivide_zero, endpoint_subdivide_one]; split_ifs <;> rfl
    · change subdivideClutchInLeft (((G₁.clutch G₂).subdivide m).endpoint (.some (.inr e₂), k) 0) =
        subdivideClutchInLeft (((G₁.clutch G₂).subdivide m).endpoint (.some (.inr e₂), k) 1)
      rw [endpoint_subdivide_zero, endpoint_subdivide_one]; split_ifs <;> rfl
  have hseg_edge : ∀ e₁ : G₁.Edge,
      S.smoothingVertex C (.inl (.inl (G₁.endpoint e₁ 0))) =
        S.smoothingVertex C (.inl (.inl (G₁.endpoint e₁ 1))) := by
    intro e₁
    have hseg : ∀ j : ℕ, (hj : j < (m : ℕ)) →
        S.smoothingVertex C (.inl (.inl (G₁.endpoint e₁ 0))) =
          S.smoothingVertex C (S.endpoint (.some (.inl e₁), ⟨j, hj⟩) 1) := by
      intro j
      induction j with
      | zero =>
        intro hj
        have hmem : ((.some (.inl e₁), ⟨0, hj⟩) : S.Edge) ∈ C := by simp [C, b]
        have h := S.smoothingVertex_endpoint C hmem 0 1
        rwa [show S.endpoint (.some (.inl e₁), ⟨0, hj⟩) 0 =
          .inl (.inl (G₁.endpoint e₁ 0)) by simp [S]] at h
      | succ j ihj =>
        intro hj
        have hmem : ((.some (.inl e₁), ⟨j + 1, hj⟩) : S.Edge) ∈ C := by simp [C, b]
        have h := S.smoothingVertex_endpoint C hmem 0 1
        have hjoin : S.endpoint (.some (.inl e₁), ⟨j, by omega⟩) 1 =
            S.endpoint (.some (.inl e₁), ⟨j + 1, hj⟩) 0 := by
          change ((G₁.clutch G₂).subdivide m).endpoint (.some (.inl e₁), ⟨j, by omega⟩) 1 =
            ((G₁.clutch G₂).subdivide m).endpoint (.some (.inl e₁), ⟨j + 1, hj⟩) 0
          rw [endpoint_subdivide_one, dite_eq_left (by dsimp only; exact hj),
            endpoint_subdivide_zero, dite_eq_right (Nat.succ_ne_zero _)]; rfl
        exact (ihj (by omega)).trans ((congrArg (S.smoothingVertex C) hjoin).trans h)
    have hlast := hseg ((m : ℕ) - 1) (by have := m.pos; omega)
    have h1 : S.endpoint (.some (.inl e₁), ⟨(m : ℕ) - 1, by have := m.pos; omega⟩) 1 =
        .inl (.inl (G₁.endpoint e₁ 1)) := by
      change ((G₁.clutch G₂).subdivide m).endpoint _ 1 = _
      rw [endpoint_subdivide_one, dite_eq_right (by dsimp only; have := m.pos; omega)]
    rwa [h1] at hlast
  have hreach_G₁ : ∀ v₁ : G₁.Vertex, S.smoothingVertex C (.inl (.inl v₁)) = x₀ := by
    intro v₁
    induction G₁.connected (G₁.marking none) v₁ with
    | refl => exact congrArg (S.smoothingVertex C) h_ep0.symm
    | @tail a c _ hac ih =>
      rw [← ih]
      rcases hac with ⟨e₁, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact (hseg_edge e₁).symm
      · exact hseg_edge e₁
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · have := apply_eq_apply_of_smoothingVertex_eq subdivideClutchInLeft hconst_C hu
    rw [h_ep0] at this; exact this
  · rcases u with (v₁ | v₂) | ⟨e, k⟩
    · exact hreach_G₁ v₁
    · simp [subdivideClutchInLeft] at hu
    · rcases e with _ | (e₁ | e₂)
      · simp [subdivideClutchInLeft] at hu
      · have hseg : ∀ j : ℕ, (hj : j < (m : ℕ) - 1) →
            S.smoothingVertex C (.inr (.some (.inl e₁), ⟨j, hj⟩)) = x₀ := by
          intro j
          induction j with
          | zero =>
            intro hj
            have hmem : ((.some (.inl e₁), ⟨0, m.pos⟩) : S.Edge) ∈ C := by simp [C, b]
            have h := S.smoothingVertex_endpoint C hmem 0 1
            have h0 : S.endpoint (.some (.inl e₁), ⟨0, m.pos⟩) 0 =
                .inl (.inl (G₁.endpoint e₁ 0)) := by simp [S]
            have h1 : S.endpoint (.some (.inl e₁), ⟨0, m.pos⟩) 1 =
                .inr (.some (.inl e₁), ⟨0, hj⟩) := by
              change ((G₁.clutch G₂).subdivide m).endpoint _ 1 = _
              rw [endpoint_subdivide_one, dite_eq_left (by dsimp only; omega)]
            rw [h0, h1] at h; exact h.symm.trans (hreach_G₁ _)
          | succ j ihj =>
            intro hj
            have hmem : ((.some (.inl e₁), ⟨j + 1, by omega⟩) : S.Edge) ∈ C := by simp [C, b]
            have h := S.smoothingVertex_endpoint C hmem 0 1
            have h0 : S.endpoint (.some (.inl e₁), ⟨j + 1, by omega⟩) 0 =
                .inr (.some (.inl e₁), ⟨j, by omega⟩) := by
              change ((G₁.clutch G₂).subdivide m).endpoint _ 0 = _
              rw [endpoint_subdivide_zero, dite_eq_right (Nat.succ_ne_zero _)]; rfl
            have h1 : S.endpoint (.some (.inl e₁), ⟨j + 1, by omega⟩) 1 =
                .inr (.some (.inl e₁), ⟨j + 1, hj⟩) := by
              change ((G₁.clutch G₂).subdivide m).endpoint _ 1 = _
              rw [endpoint_subdivide_one, dite_eq_left (by dsimp only; omega)]
            rw [h0, h1] at h; exact h.symm.trans (ihj (by omega))
        exact hseg k.val k.isLt
      · simp [subdivideClutchInLeft] at hu

/-- The left side of the first subdivided segment `(none, 0)` of `(G₁.clutch G₂).subdivide m` is
isomorphic (forgetting extra markings) to `(G₁.subdivide m).forgetMarkings`. -/
private noncomputable def bridgeLeftSubdivideClutchIso {κ₁ : Type v} {κ₂ : Type w}
    (G₁ : DualGraph.{u, v} (Option κ₁)) (G₂ : DualGraph.{u, w} (Option κ₂)) (m : ℕ+) :
    (((G₁.clutch G₂).subdivide m).bridgeLeft (none, ⟨0, m.pos⟩)).forgetMarkings.Iso
      (G₁.subdivide m).forgetMarkings := by
  let S := (G₁.clutch G₂).subdivide m
  let b : S.Edge := (none, ⟨0, m.pos⟩)
  let C : Finset S.Edge := ({b}ᶜ : Finset S.Edge)
  let x₀ := S.smoothingVertex C (S.endpoint b 0)
  have hinLeft_iff : ∀ u : S.Vertex,
      S.smoothingVertex C u = x₀ ↔ subdivideClutchInLeft u = true :=
    smoothingVertex_subdivide_clutch_eq_iff G₁ G₂ m
  let vEquiv : (S.bridgeLeft b).Vertex ≃ (G₁.subdivide m).Vertex :=
    { toFun := fun ⟨u, hu⟩ ↦
        match u, (hinLeft_iff u).mp hu with
        | .inl (.inl v₁), _ => .inl v₁
        | .inr (.some (.inl e₁), k), _ => .inr (e₁, k)
      invFun := fun w ↦ match w with
        | .inl v₁ => ⟨.inl (.inl v₁), (hinLeft_iff _).mpr rfl⟩
        | .inr (e₁, k) => ⟨.inr (.some (.inl e₁), k), (hinLeft_iff _).mpr rfl⟩
      left_inv := fun ⟨u, hu⟩ ↦ by
        have h := (hinLeft_iff u).mp hu
        rcases u with (v₁ | v₂) | ⟨_ | (e₁ | e₂), k⟩ <;> simp [subdivideClutchInLeft] at h ⊢
      right_inv := fun w ↦ by rcases w with v₁ | ⟨e₁, k⟩ <;> rfl }
  have hedge_iff : ∀ p : S.Edge,
      (p ∈ C ∧ S.smoothingVertex C (S.endpoint p 0) = x₀) ↔
        ∃ e₁ : G₁.Edge, p.1 = .some (.inl e₁) := by
    rintro ⟨e, k⟩
    rw [hinLeft_iff]
    rcases e with _ | (e₁ | e₂)
    · refine ⟨fun ⟨hne, hL⟩ ↦ ?_, fun ⟨_, h⟩ ↦ by simp at h⟩
      have hk0 : k.val ≠ 0 := fun h0 ↦
        (mem_compl.mp hne) (mem_singleton.mpr (Prod.ext rfl (Fin.ext h0)))
      change subdivideClutchInLeft (((G₁.clutch G₂).subdivide m).endpoint (none, k) 0) = true at hL
      rw [endpoint_subdivide_zero, dite_eq_right hk0] at hL; simp [subdivideClutchInLeft] at hL
    · refine ⟨fun _ ↦ ⟨e₁, rfl⟩, fun _ ↦ ⟨?_, ?_⟩⟩
      · exact mem_compl.mpr fun h ↦ by
          have h1 := congrArg Prod.fst (mem_singleton.mp h); simp [b] at h1
      · change subdivideClutchInLeft
            (((G₁.clutch G₂).subdivide m).endpoint (.some (.inl e₁), k) 0) = true
        rw [endpoint_subdivide_zero]; split_ifs <;> rfl
    · refine ⟨fun ⟨_, hL⟩ ↦ ?_, fun ⟨_, h⟩ ↦ by simp at h⟩
      change subdivideClutchInLeft
          (((G₁.clutch G₂).subdivide m).endpoint (.some (.inr e₂), k) 0) = true at hL
      rw [endpoint_subdivide_zero] at hL; split_ifs at hL <;> simp [subdivideClutchInLeft] at hL
  let eEquiv : (S.bridgeLeft b).Edge ≃ (G₁.subdivide m).Edge :=
    { toFun := fun ⟨⟨e, k⟩, hp⟩ ↦
        match e, (hedge_iff (e, k)).mp hp with
        | .some (.inl e₁), _ => (e₁, k)
      invFun := fun ⟨e₁, k⟩ ↦ ⟨(.some (.inl e₁), k), (hedge_iff _).mpr ⟨e₁, rfl⟩⟩
      left_inv := fun ⟨⟨e, k⟩, hp⟩ ↦ by
        obtain ⟨e₁, h⟩ := (hedge_iff (e, k)).mp hp; subst h; rfl
      right_inv := fun ⟨e₁, k⟩ ↦ rfl }
  exact
    { vertexEquiv := vEquiv
      edgeEquiv := eEquiv
      ends_edgeEquiv := fun ⟨⟨e, k⟩, hp⟩ ↦ by
        obtain ⟨e₁, h⟩ := (hedge_iff (e, k)).mp hp
        subst h
        rw [DualGraph.ends_def, DualGraph.ends_def, Sym2.map_mk]
        refine congrArg₂ (fun a b ↦ s(a, b)) ?_ ?_
        · change (G₁.subdivide m).endpoint (e₁, k) 0 = vEquiv ⟨S.endpoint (.some (.inl e₁), k) 0, _⟩
          simp only [S]; split_ifs <;> rfl
        · change (G₁.subdivide m).endpoint (e₁, k) 1 = vEquiv ⟨S.endpoint (.some (.inl e₁), k) 1, _⟩
          simp only [S]; split_ifs <;> rfl
      genus_vertexEquiv := fun ⟨u, hu⟩ ↦ by
        have h := (hinLeft_iff u).mp hu
        rcases u with (v₁ | v₂) | ⟨_ | (e₁ | e₂), k⟩
        · rfl
        · simp [subdivideClutchInLeft] at h
        · simp [subdivideClutchInLeft] at h
        · rfl
        · simp [subdivideClutchInLeft] at h
      vertexEquiv_marking := fun a ↦ PEmpty.elim a }

/-- Uniform `m`-fold edge subdivision is functorial with respect to dual-graph isomorphisms,
reversing the interior index along any edge whose orientation is swapped by `φ`. -/
noncomputable def Iso.subdivide {κ : Type v} {H₁ : DualGraph.{u, v} κ}
    {H₂ : DualGraph.{u', v} κ} (φ : H₁.Iso H₂) (m : ℕ+) :
    (H₁.subdivide m).Iso (H₂.subdivide m) := by
  classical
  let pres : H₁.Edge → Bool := fun e ↦
    decide (H₂.endpoint (φ.edgeEquiv e) 0 = φ.vertexEquiv (H₁.endpoint e 0) ∧
      H₂.endpoint (φ.edgeEquiv e) 1 = φ.vertexEquiv (H₁.endpoint e 1))
  have hpres_iff : ∀ e : H₁.Edge,
      (pres e = true → H₂.endpoint (φ.edgeEquiv e) 0 = φ.vertexEquiv (H₁.endpoint e 0) ∧
        H₂.endpoint (φ.edgeEquiv e) 1 = φ.vertexEquiv (H₁.endpoint e 1)) ∧
      (pres e = false → H₂.endpoint (φ.edgeEquiv e) 0 = φ.vertexEquiv (H₁.endpoint e 1) ∧
        H₂.endpoint (φ.edgeEquiv e) 1 = φ.vertexEquiv (H₁.endpoint e 0)) := by
    intro e
    refine ⟨fun h ↦ of_decide_eq_true h, fun h ↦ ?_⟩
    have hnot := of_decide_eq_false h
    have hends := φ.ends_edgeEquiv e
    rw [DualGraph.ends_def, DualGraph.ends_def, Sym2.map_mk] at hends
    rcases Sym2.eq_iff.mp hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact absurd ⟨h0, h1⟩ hnot
    · exact ⟨h0, h1⟩
  let revFin : ∀ n : ℕ, Fin n ≃ Fin n := fun n ↦
    { toFun := fun k ↦ ⟨n - 1 - k.val, by have := k.isLt; omega⟩
      invFun := fun k ↦ ⟨n - 1 - k.val, by have := k.isLt; omega⟩
      left_inv := fun k ↦ by ext; dsimp only; have := k.isLt; omega
      right_inv := fun k ↦ by ext; dsimp only; have := k.isLt; omega }
  have hrev_inv : ∀ (n : ℕ) (k : Fin n), revFin n (revFin n k) = k :=
    fun n k ↦ (revFin n).left_inv k
  let eEquiv : (H₁.Edge × Fin m) ≃ (H₂.Edge × Fin m) :=
    { toFun := fun ⟨e, k⟩ ↦ (φ.edgeEquiv e, if pres e then k else revFin m k)
      invFun := fun ⟨e', k⟩ ↦
        (φ.edgeEquiv.symm e', if pres (φ.edgeEquiv.symm e') then k else revFin m k)
      left_inv := fun ⟨e, k⟩ ↦ by
        simp only [Equiv.symm_apply_apply]
        by_cases hp : pres e = true <;> simp [hp, hrev_inv]
      right_inv := fun ⟨e', k⟩ ↦ by
        simp only [Equiv.apply_symm_apply]
        by_cases hp : pres (φ.edgeEquiv.symm e') = true <;> simp [hp, hrev_inv] }
  let midEquiv : (H₁.Edge × Fin ((m : ℕ) - 1)) ≃ (H₂.Edge × Fin ((m : ℕ) - 1)) :=
    { toFun := fun ⟨e, k⟩ ↦ (φ.edgeEquiv e, if pres e then k else revFin ((m : ℕ) - 1) k)
      invFun := fun ⟨e', k⟩ ↦
        (φ.edgeEquiv.symm e',
          if pres (φ.edgeEquiv.symm e') then k else revFin ((m : ℕ) - 1) k)
      left_inv := fun ⟨e, k⟩ ↦ by
        simp only [Equiv.symm_apply_apply]
        by_cases hp : pres e = true <;> simp [hp, hrev_inv]
      right_inv := fun ⟨e', k⟩ ↦ by
        simp only [Equiv.apply_symm_apply]
        by_cases hp : pres (φ.edgeEquiv.symm e') = true <;> simp [hp, hrev_inv] }
  let vEquiv : (H₁.subdivide m).Vertex ≃ (H₂.subdivide m).Vertex :=
    Equiv.sumCongr φ.vertexEquiv midEquiv
  exact
    { vertexEquiv := vEquiv
      edgeEquiv := eEquiv
      ends_edgeEquiv := fun ⟨e, k⟩ ↦ by
        rw [DualGraph.ends_def, DualGraph.ends_def, Sym2.map_mk]
        by_cases hp : pres e = true
        · have ⟨h0, h1⟩ := (hpres_iff e).1 hp
          refine congrArg₂ (fun a b ↦ s(a, b)) ?_ ?_
          · change (H₂.subdivide m).endpoint (φ.edgeEquiv e, if pres e then k else revFin m k) 0 =
              vEquiv ((H₁.subdivide m).endpoint (e, k) 0)
            rw [ite_eq_left hp, H₂.endpoint_subdivide_zero, H₁.endpoint_subdivide_zero]
            by_cases hk0 : k.val = 0
            · rw [dite_eq_left hk0, dite_eq_left hk0]; simp [vEquiv, h0]
            · rw [dite_eq_right hk0, dite_eq_right hk0]; simp [vEquiv, midEquiv, hp]
          · change (H₂.subdivide m).endpoint (φ.edgeEquiv e, if pres e then k else revFin m k) 1 =
              vEquiv ((H₁.subdivide m).endpoint (e, k) 1)
            rw [ite_eq_left hp, H₂.endpoint_subdivide_one, H₁.endpoint_subdivide_one]
            by_cases hk1 : k.val + 1 < (m : ℕ)
            · rw [dite_eq_left hk1, dite_eq_left hk1]; simp [vEquiv, midEquiv, hp]
            · rw [dite_eq_right hk1, dite_eq_right hk1]; simp [vEquiv, h1]
        · have hpf : pres e = false := Bool.eq_false_iff.mpr hp
          have ⟨h0, h1⟩ := (hpres_iff e).2 hpf
          rw [Sym2.eq_swap]
          refine congrArg₂ (fun a b ↦ s(a, b)) ?_ ?_
          · change (H₂.subdivide m).endpoint (φ.edgeEquiv e, if pres e then k else revFin m k) 1 =
              vEquiv ((H₁.subdivide m).endpoint (e, k) 0)
            rw [ite_eq_right hp, H₂.endpoint_subdivide_one, H₁.endpoint_subdivide_zero]
            change (if h : ((m : ℕ) - 1 - k.val) + 1 < (m : ℕ) then
                Sum.inr (φ.edgeEquiv e, ⟨(m : ℕ) - 1 - k.val, by omega⟩)
              else Sum.inl (H₂.endpoint (φ.edgeEquiv e) 1)) =
              vEquiv (if h : k.val = 0 then Sum.inl (H₁.endpoint e 0)
                else Sum.inr (e, ⟨k.val - 1, by omega⟩))
            by_cases hk0 : k.val = 0
            · have hm1 : ¬ ((m : ℕ) - 1 - k.val) + 1 < (m : ℕ) := by have := m.pos; omega
              rw [dite_eq_right hm1, dite_eq_left hk0]; simp [vEquiv, h1]
            · have hm1 : ((m : ℕ) - 1 - k.val) + 1 < (m : ℕ) := by have := k.isLt; omega
              rw [dite_eq_left hm1, dite_eq_right hk0]
              simp only [vEquiv, Equiv.sumCongr_apply, Sum.map_inr, midEquiv, Equiv.coe_fn_mk,
                hpf, Bool.false_eq_true, ↓reduceIte, revFin]
              refine congrArg Sum.inr (Prod.ext rfl (Fin.ext ?_))
              dsimp only; have := k.isLt; omega
          · change (H₂.subdivide m).endpoint (φ.edgeEquiv e, if pres e then k else revFin m k) 0 =
              vEquiv ((H₁.subdivide m).endpoint (e, k) 1)
            rw [ite_eq_right hp, H₂.endpoint_subdivide_zero, H₁.endpoint_subdivide_one]
            change (if h : (m : ℕ) - 1 - k.val = 0 then Sum.inl (H₂.endpoint (φ.edgeEquiv e) 0)
              else Sum.inr (φ.edgeEquiv e, ⟨((m : ℕ) - 1 - k.val) - 1, by omega⟩)) =
              vEquiv (if h : k.val + 1 < (m : ℕ) then Sum.inr (e, ⟨k.val, by omega⟩)
                else Sum.inl (H₁.endpoint e 1))
            by_cases hk1 : k.val + 1 < (m : ℕ)
            · have hm0 : (m : ℕ) - 1 - k.val ≠ 0 := by omega
              rw [dite_eq_right hm0, dite_eq_left hk1]
              simp only [vEquiv, Equiv.sumCongr_apply, Sum.map_inr, midEquiv, Equiv.coe_fn_mk,
                hpf, Bool.false_eq_true, ↓reduceIte, revFin]
              refine congrArg Sum.inr (Prod.ext rfl (Fin.ext ?_))
              dsimp only; omega
            · have hm0 : (m : ℕ) - 1 - k.val = 0 := by have := k.isLt; omega
              rw [dite_eq_left hm0, dite_eq_right hk1]; simp [vEquiv, h0]
      genus_vertexEquiv := fun u ↦ by
        rcases u with v | p
        · exact φ.genus_vertexEquiv v
        · rfl
      vertexEquiv_marking := fun a ↦ by simp [vEquiv, φ.vertexEquiv_marking a] }

private def subdivideForgetMarkingsIso {κ : Type v} (H : DualGraph.{u, v} κ) (m : ℕ+) :
    (H.subdivide m).forgetMarkings.Iso (H.forgetMarkings.subdivide m) where
  vertexEquiv := Equiv.refl _
  edgeEquiv := Equiv.refl _
  ends_edgeEquiv := fun _ ↦ by rw [DualGraph.ends_def, DualGraph.ends_def, Sym2.map_mk]; rfl
  genus_vertexEquiv := fun _ ↦ rfl
  vertexEquiv_marking := fun a ↦ PEmpty.elim a

private lemma isHyperelliptic_forgetMarkings_subdivide_of_subdivide {κ : Type v}
    (H : DualGraph.{u, v} κ) (m : ℕ+) (h : (H.subdivide m).IsHyperelliptic) :
    (H.forgetMarkings.subdivide m).IsHyperelliptic :=
  (((H.subdivide m).isHyperelliptic_reindex_iff PEmpty.elim).mpr h).of_iso
    (subdivideForgetMarkingsIso H m)

private lemma isHyperelliptic_subdivide_of_iso_forgetMarkings {κ₁ : Type v} {κ₂ : Type w}
    {H₁ : DualGraph.{u, v} κ₁} {H₂ : DualGraph.{u', w} κ₂}
    (φ : H₁.forgetMarkings.Iso H₂.forgetMarkings) (m : ℕ+)
    (h : (H₁.subdivide m).IsHyperelliptic) : (H₂.subdivide m).IsHyperelliptic :=
  ((H₂.subdivide m).isHyperelliptic_reindex_iff PEmpty.elim).mp
    (((isHyperelliptic_forgetMarkings_subdivide_of_subdivide H₁ m h).of_iso
      (φ.subdivide m)).of_iso (subdivideForgetMarkingsIso H₂ m).symm)

private lemma isHyperelliptic_clutch_of_subdivide_pos_genus
    {κ₁ : Type v} {κ₂ : Type w}
    (L : DualGraph.{u, v} (Option κ₁)) (R : DualGraph.{u, w} (Option κ₂))
    {m : ℕ+}
    (hL_ge1 : 1 ≤ L.arithmeticGenus) (hR_ge1 : 1 ≤ R.arithmeticGenus)
    (hsub_C : ((L.clutch R).subdivide m).IsHyperelliptic) :
    (L.clutch R).IsHyperelliptic := by
  have hL_sub_gen : (((L.clutch R).subdivide m).bridgeLeft (none, ⟨0, m.pos⟩)).arithmeticGenus =
      L.arithmeticGenus := by
    have h := (bridgeLeftSubdivideClutchIso L R m).arithmeticGenus_eq
    rw [(((L.clutch R).subdivide m).bridgeLeft (none, ⟨0, m.pos⟩)).arithmeticGenus_reindex,
      (L.subdivide m).arithmeticGenus_reindex, L.arithmeticGenus_subdivide] at h
    exact h
  let S := (L.clutch R).subdivide m
  let b : S.Edge := (none, ⟨0, m.pos⟩)
  have hb : S.IsBridge b := isBridge_subdivide_clutch_zero L R m
  let S₁ := S.bridgeLeft b
  let S₂ := S.bridgeRight b
  have hS₁_ge1 : 1 ≤ S₁.arithmeticGenus := by
    change 1 ≤ (((L.clutch R).subdivide m).bridgeLeft (none, ⟨0, m.pos⟩)).arithmeticGenus
    omega
  have hS₂_ge1 : 1 ≤ S₂.arithmeticGenus := by
    have hsum := S.arithmeticGenus_bridgeLeft_add_bridgeRight hb
    have hS_gen : S.arithmeticGenus = L.arithmeticGenus + R.arithmeticGenus := by
      rw [DualGraph.arithmeticGenus_subdivide, arithmeticGenus_clutch]
    change S₁.arithmeticGenus + S₂.arithmeticGenus = S.arithmeticGenus at hsum
    have hS₁_eq : S₁.arithmeticGenus = L.arithmeticGenus := hL_sub_gen
    omega
  have hS_clutch_hyp : (S₁.clutch S₂).IsHyperelliptic :=
    ((S₁.clutch S₂).isHyperelliptic_reindex_iff PEmpty.elim).mp <|
      ((S.isHyperelliptic_reindex_iff PEmpty.elim).mpr hsub_C).of_iso (S.bridgeClutchIso hb)
  obtain ⟨_, D₀, hdegD₀, hrD₀⟩ := hS_clutch_hyp
  let φ := S₁.clutchVirtualLooplessIso S₂
  let _ : Fintype (S₁.virtualLoopless.clutch S₂.virtualLoopless).Vertex :=
    (S₁.virtualLoopless.clutch S₂.virtualLoopless).instFintypeVertex
  let _ : Fintype (S₁.clutch S₂).virtualLoopless.Vertex :=
    (S₁.clutch S₂).virtualLoopless.instFintypeVertex
  let _ : DecidableEq (S₁.virtualLoopless.clutch S₂.virtualLoopless).Vertex :=
    (S₁.virtualLoopless.clutch S₂.virtualLoopless).instDecidableEqVertex
  let _ : DecidableEq (S₁.clutch S₂).Vertex := (S₁.clutch S₂).instDecidableEqVertex
  let _ : DecidableEq (L.clutch R).virtualLoopless.Vertex :=
    (L.clutch R).virtualLoopless.instDecidableEqVertex
  let D₀' : (S₁.virtualLoopless.clutch S₂.virtualLoopless).Vertex → ℤ :=
    D₀ ∘ φ.vertexEquiv.symm
  have hdegD₀' : divDeg D₀' = 2 := by
    simp only [divDeg_def, D₀', Function.comp_apply]
    rw [φ.vertexEquiv.symm.sum_comp, ← divDeg_def, hdegD₀]
  have hrD₀' : (S₁.virtualLoopless.clutch S₂.virtualLoopless).bakerNorineRank D₀' = 1 := by
    have := φ.bakerNorineRank_comp D₀'
    rw [show D₀' ∘ φ.vertexEquiv = D₀ from funext fun _ ↦ by simp [D₀'], hrD₀] at this
    exact this.symm
  have hlin2 : (S₁.virtualLoopless.clutch S₂.virtualLoopless).LinearlyEquiv D₀'
      (2 • Pi.single (.inl (S₁.virtualLoopless.marking none)) 1) :=
    linearlyEquiv_two_single_of_clutch_hyperelliptic
      S₁.virtualLoopless S₂.virtualLoopless
      S₁.halfEdgeLink_virtualLoopless_self S₂.halfEdgeLink_virtualLoopless_self
      (by rw [S₁.arithmeticGenus_virtualLoopless]; exact hS₁_ge1)
      (by rw [S₂.arithmeticGenus_virtualLoopless]; exact hS₂_ge1)
      S₁.genus_virtualLoopless S₂.genus_virtualLoopless hdegD₀' hrD₀'
  let D_S1 : (S₁.clutch S₂).Vertex → ℤ :=
    2 • Pi.single (Sum.inl (S₁.marking none) : (S₁.clutch S₂).Vertex) 1
  have hr_p1_clutch : (S₁.clutch S₂).weightedRank D_S1 = 1 := by
    rw [S₁.weightedRank_clutch_eq_bakerNorineRank_virtualClutch]
    have hEq : Sum.elim (S₁.virtualExtend (D_S1 ∘ Sum.inl))
        (S₂.virtualExtend (D_S1 ∘ Sum.inr)) =
        2 • Pi.single (.inl (S₁.virtualLoopless.marking none)) 1 := by
      ext (u | u)
      · rcases u with v | mid
        · rw [Sum.elim_inl, S₁.virtualExtend_apply_inl]
          by_cases hv : v = S₁.marking none
          · subst hv; simp [D_S1]
          · simp [D_S1, Pi.single_eq_of_ne (mt Sum.inl.inj hv),
              Pi.single_eq_of_ne (mt (fun h ↦ Sum.inl.inj (Sum.inl.inj h)) hv)]
        · rw [Sum.elim_inl, S₁.virtualExtend_apply_inr]; simp
      · rcases u with v | mid
        · rw [Sum.elim_inr, S₂.virtualExtend_apply_inl]; simp [D_S1]
        · rw [Sum.elim_inr, S₂.virtualExtend_apply_inr]; simp
    rw [hEq, ← hlin2.bakerNorineRank_eq, hrD₀']
  have hr_S : S.weightedRank
      ((L.clutch R).subdivideExtend m (2 • Pi.single (.inl (L.marking none)) 1)) = 1 := by
    have hcomp := (S.bridgeClutchIso hb).weightedRank_comp
      (2 • Pi.single (.inl (S₁.marking none)) 1)
    rw [S.weightedRank_reindex, (S₁.clutch S₂).weightedRank_reindex, hr_p1_clutch] at hcomp
    have hpull : (2 • Pi.single (.inl (S₁.marking none)) (1 : ℤ)) ∘
        (S.bridgeClutchIso hb).vertexEquiv =
        (L.clutch R).subdivideExtend m (2 • Pi.single (.inl (L.marking none)) 1) := by
      have hval : (S.bridgeClutchIso hb).vertexEquiv (.inl (.inl (L.marking none))) =
          .inl (S₁.marking none) := by
        have h_ep0 : S.endpoint b 0 = .inl (.inl (L.marking none)) := by simp [S, b]
        rw [← h_ep0]
        exact S.bridgeClutchIso_vertexEquiv_endpoint_zero hb
      ext u
      by_cases hu : u = .inl (.inl (L.marking none))
      · subst hu
        rw [Function.comp_apply, Pi.smul_apply, hval, Pi.single_eq_same,
          (L.clutch R).subdivideExtend_apply_inl, Pi.smul_apply, Pi.single_eq_same]
      · have hne' : (S.bridgeClutchIso hb).vertexEquiv u ≠ .inl (S₁.marking none) := by
          rw [← hval]; exact (S.bridgeClutchIso hb).vertexEquiv.injective.ne hu
        simp only [Function.comp_apply, Pi.smul_apply, Pi.single_eq_of_ne hne', smul_zero]
        rcases u with v | p
        · have hv : v ≠ .inl (L.marking none) := fun h ↦ hu (congrArg Sum.inl h)
          rw [subdivideExtend_apply_inl, Pi.smul_apply, Pi.single_eq_of_ne hv, smul_zero]
        · rw [subdivideExtend_apply_inr]
    rw [hpull] at hcomp; exact hcomp
  let D_LR : (L.clutch R).Vertex → ℤ := 2 • Pi.single (.inl (L.marking none)) 1
  have hdeg_LR : divDeg D_LR = 2 := by
    change divDeg ((2 : ℤ) • Pi.single (Sum.inl (L.marking none) : (L.clutch R).Vertex) 1) = 2
    rw [divDeg_zsmul, divDeg_single]; norm_num
  have hge1 : 1 ≤ (L.clutch R).weightedRank D_LR :=
    one_le_weightedRank_of_subdivideExtend (L.clutch R) m (le_of_eq hr_S.symm)
  have hle2 : (L.clutch R).weightedRank D_LR ≤ 2 :=
    ((L.clutch R).weightedRank_le_divDeg (by omega)).trans hdeg_LR.le
  have hne2 : (L.clutch R).weightedRank D_LR ≠ 2 := by
    intro h2
    obtain ⟨x⟩ := (L.clutch R).virtualLoopless.vertexNonempty
    rw [DualGraph.weightedRank_def] at h2
    have h1 := (L.clutch R).virtualLoopless.bakerNorineRank_sub_one_le_sub_single
      ((L.clutch R).virtualExtend D_LR) x
    have hd1 : divDeg ((L.clutch R).virtualExtend D_LR - Pi.single x 1) = 1 := by
      rw [divDeg_sub, (L.clutch R).divDeg_virtualExtend, hdeg_LR, divDeg_single]; omega
    have hle0 := bakerNorineRank_deg1_le_zero (L.clutch R).virtualLoopless
      (L.clutch R).halfEdgeLink_virtualLoopless_self
      (L.clutch R).genus_virtualLoopless
      (by rw [(L.clutch R).arithmeticGenus_virtualLoopless, arithmeticGenus_clutch]; omega)
      hd1
    omega
  exact ⟨by rw [arithmeticGenus_clutch]; omega, (L.clutch R).virtualExtend D_LR,
    by rw [(L.clutch R).divDeg_virtualExtend, hdeg_LR],
    by rw [← DualGraph.weightedRank_def]; omega⟩

/-- Strong-induction worker on `PEmpty`-marked graphs (so `bridgeLeft`/`bridgeRight` stay in the
same universe `0` for markings). -/
private theorem isHyperelliptic_of_subdivide_aux {m : ℕ+} :
    ∀ (n : ℕ) (H : DualGraph.{u, 0} PEmpty),
      H.bridgeCount = n → (H.subdivide m).IsHyperelliptic → H.IsHyperelliptic := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hn hsub
    by_cases hbf : H.IsBridgeFree
    · exact isHyperelliptic_of_subdivide_of_isBridgeFree H hbf hsub
    · rw [H.isBridgeFree_iff] at hbf; push Not at hbf
      obtain ⟨e, he⟩ := hbf
      let L := H.bridgeLeft e
      let R := H.bridgeRight e
      have hC_iso : H.forgetMarkings.Iso (L.clutch R).forgetMarkings := H.bridgeClutchIso he
      have hsub_C : ((L.clutch R).subdivide m).IsHyperelliptic :=
        isHyperelliptic_subdivide_of_iso_forgetMarkings hC_iso m hsub
      have hsum_LR : L.arithmeticGenus + R.arithmeticGenus = H.arithmeticGenus :=
        H.arithmeticGenus_bridgeLeft_add_bridgeRight he
      have hgH : 2 ≤ H.arithmeticGenus := by rw [← H.arithmeticGenus_subdivide m]; exact hsub.1
      have hL_sub_gen : (((L.clutch R).subdivide m).bridgeLeft (none, ⟨0, m.pos⟩)).arithmeticGenus =
          L.arithmeticGenus := by
        have h := (bridgeLeftSubdivideClutchIso L R m).arithmeticGenus_eq
        rw [(((L.clutch R).subdivide m).bridgeLeft (none, ⟨0, m.pos⟩)).arithmeticGenus_reindex,
          (L.subdivide m).arithmeticGenus_reindex, L.arithmeticGenus_subdivide] at h
        exact h
      by_cases hR0 : R.arithmeticGenus = 0
      · have hL_sub : (L.subdivide m).IsHyperelliptic := by
          have hbr := isBridge_subdivide_clutch_zero L R m
          rcases hsub_C.bridgeLeft_or_genus_le_one hbr with hL_hyp | hL_le1
          · let B := ((L.clutch R).subdivide m).bridgeLeft (none, ⟨0, m.pos⟩)
            exact ((L.subdivide m).isHyperelliptic_reindex_iff PEmpty.elim).mp
              (((B.isHyperelliptic_reindex_iff PEmpty.elim).mpr hL_hyp).of_iso
                (bridgeLeftSubdivideClutchIso L R m))
          · omega
        have hL_lt : L.forgetMarkings.bridgeCount < n := by
          rw [L.bridgeCount_reindex, ← hn]; exact H.bridgeCount_bridgeLeft_lt he
        have hL_hyp : L.IsHyperelliptic :=
          (L.isHyperelliptic_reindex_iff PEmpty.elim).mp <|
            ih L.forgetMarkings.bridgeCount hL_lt L.forgetMarkings rfl <|
              isHyperelliptic_forgetMarkings_subdivide_of_subdivide L m hL_sub
        have hC_hyp : (L.clutch R).IsHyperelliptic :=
          isHyperelliptic_clutch_of_left_of_genus_zero L R hL_hyp hR0
        exact (H.isHyperelliptic_reindex_iff PEmpty.elim).mp <|
          (((L.clutch R).isHyperelliptic_reindex_iff PEmpty.elim).mpr hC_hyp).of_iso hC_iso.symm
      · by_cases hL0 : L.arithmeticGenus = 0
        · have hswap_sub : ((R.clutch L).subdivide m).IsHyperelliptic :=
            isHyperelliptic_subdivide_of_iso_forgetMarkings (clutchSwapIso L R) m hsub_C
          have hR_sub_gen :
              (((R.clutch L).subdivide m).bridgeLeft (none, ⟨0, m.pos⟩)).arithmeticGenus =
                R.arithmeticGenus := by
            have h := (bridgeLeftSubdivideClutchIso R L m).arithmeticGenus_eq
            rw [(((R.clutch L).subdivide m).bridgeLeft (none, ⟨0, m.pos⟩)).arithmeticGenus_reindex,
              (R.subdivide m).arithmeticGenus_reindex, R.arithmeticGenus_subdivide] at h
            exact h
          have hR_sub : (R.subdivide m).IsHyperelliptic := by
            have hbr := isBridge_subdivide_clutch_zero R L m
            rcases hswap_sub.bridgeLeft_or_genus_le_one hbr with hR_hyp | hR_le1
            · let B := ((R.clutch L).subdivide m).bridgeLeft (none, ⟨0, m.pos⟩)
              exact ((R.subdivide m).isHyperelliptic_reindex_iff PEmpty.elim).mp
                (((B.isHyperelliptic_reindex_iff PEmpty.elim).mpr hR_hyp).of_iso
                  (bridgeLeftSubdivideClutchIso R L m))
            · omega
          have hR_lt : R.forgetMarkings.bridgeCount < n := by
            rw [R.bridgeCount_reindex, ← hn]; exact H.bridgeCount_bridgeRight_lt he
          have hR_hyp : R.IsHyperelliptic :=
            (R.isHyperelliptic_reindex_iff PEmpty.elim).mp <|
              ih R.forgetMarkings.bridgeCount hR_lt R.forgetMarkings rfl <|
                isHyperelliptic_forgetMarkings_subdivide_of_subdivide R m hR_sub
          have hRL_hyp : (R.clutch L).IsHyperelliptic :=
            isHyperelliptic_clutch_of_left_of_genus_zero R L hR_hyp hL0
          have hC_hyp : (L.clutch R).IsHyperelliptic :=
            ((L.clutch R).isHyperelliptic_reindex_iff PEmpty.elim).mp <|
              (((R.clutch L).isHyperelliptic_reindex_iff PEmpty.elim).mpr hRL_hyp).of_iso
                (clutchSwapIso L R).symm
          exact (H.isHyperelliptic_reindex_iff PEmpty.elim).mp <|
            (((L.clutch R).isHyperelliptic_reindex_iff PEmpty.elim).mpr hC_hyp).of_iso hC_iso.symm
        · have hC_hyp : (L.clutch R).IsHyperelliptic :=
            isHyperelliptic_clutch_of_subdivide_pos_genus L R (by omega) (by omega) hsub_C
          exact (H.isHyperelliptic_reindex_iff PEmpty.elim).mp <|
            (((L.clutch R).isHyperelliptic_reindex_iff PEmpty.elim).mpr hC_hyp).of_iso hC_iso.symm

/-- **Main descent theorem:** if a uniform `m`-fold subdivision `G.subdivide m` (`m : ℕ+`) is
hyperelliptic, then `G` itself is hyperelliptic. -/
theorem isHyperelliptic_of_subdivide {m : ℕ+} (h : (G.subdivide m).IsHyperelliptic) :
    G.IsHyperelliptic := by
  have hfm_sub : (G.forgetMarkings.subdivide m).IsHyperelliptic :=
    isHyperelliptic_forgetMarkings_subdivide_of_subdivide G m h
  exact (G.isHyperelliptic_reindex_iff PEmpty.elim).mp
    (isHyperelliptic_of_subdivide_aux G.forgetMarkings.bridgeCount G.forgetMarkings rfl hfm_sub)

/-- Non-hyperellipticity lifts from `G` to every uniform `m`-fold subdivision `G.subdivide m`. -/
theorem not_isHyperelliptic_subdivide (hnh : ¬ G.IsHyperelliptic) (m : ℕ+) :
    ¬ (G.subdivide m).IsHyperelliptic :=
  fun h ↦ hnh (G.isHyperelliptic_of_subdivide h)

end SubdivisionHyperelliptic

/-! ### Rational metric vertex-weighted rank -/

section MetricWeightedRank

variable {ι : Type v} (G : DualGraph.{u, v} ι)

/-- The canonical divisor $K_{\bar{\Gamma}} \in \mathrm{Div}(\Gamma_{\mathbb{Q}})$ of the
vertex-weighted metric graph associated to `G`, supported on the original vertices of `G` with
coefficients `G.canonicalDivisor v`. -/
noncomputable def metricCanonicalDivisor : G.MetricDivisor :=
  ∑ v : G.Vertex, Finsupp.single (.inl v) (G.canonicalDivisor v)

/-- Definitional unfolding of `metricCanonicalDivisor`. -/
lemma metricCanonicalDivisor_def :
    G.metricCanonicalDivisor =
      ∑ v : G.Vertex, Finsupp.single (.inl v) (G.canonicalDivisor v) := rfl

/-- Evaluation of `metricCanonicalDivisor G` at an original vertex `.inl v`. -/
@[simp, grind =]
lemma metricCanonicalDivisor_apply_inl (v : G.Vertex) :
    G.metricCanonicalDivisor (.inl v) = G.canonicalDivisor v := by
  rw [metricCanonicalDivisor_def, Finset.sum_apply', sum_eq_single v
    (fun w _ hwv ↦ Finsupp.single_eq_of_ne (by simpa using hwv.symm))
    (fun hv ↦ False.elim (hv (mem_univ v))), Finsupp.single_eq_same]

/-- Evaluation of `metricCanonicalDivisor G` at an interior rational edge point `.inr p`. -/
@[simp, grind =]
lemma metricCanonicalDivisor_apply_inr (p : G.Edge × {q : ℚ // 0 < q ∧ q < 1}) :
    G.metricCanonicalDivisor (.inr p) = 0 := by
  rw [metricCanonicalDivisor_def, Finset.sum_apply']
  exact sum_eq_zero fun _ _ ↦ Finsupp.single_eq_of_ne (by simp)

/-- Pushing forward the canonical divisor of any uniform $m$-fold subdivision `G.subdivide m`
yields `G.metricCanonicalDivisor`. -/
@[simp, grind =]
theorem metricDivisorOfSubdivide_canonicalDivisor (m : ℕ+) :
    G.metricDivisorOfSubdivide m (G.subdivide m).canonicalDivisor = G.metricCanonicalDivisor := by
  rw [← G.subdivideExtend_canonicalDivisor m, G.metricDivisorOfSubdivide_def,
    Fintype.sum_sum_type, add_comm,
    sum_eq_zero (fun p _ ↦ by rw [G.subdivideExtend_apply_inr, Finsupp.single_zero]), zero_add]
  rfl

/-- The total metric degree of `G.metricCanonicalDivisor` is `2 * G.arithmeticGenus - 2`. -/
@[simp, grind =]
theorem metricDivDeg_metricCanonicalDivisor :
    G.metricDivDeg G.metricCanonicalDivisor = 2 * (G.arithmeticGenus : ℤ) - 2 := by
  rw [← G.metricDivisorOfSubdivide_canonicalDivisor 1, G.metricDivDeg_ofSubdivide,
    (G.subdivide 1).divDeg_canonicalDivisor, G.arithmeticGenus_subdivide]

/-- Denominator associated to a rational point of `G.MetricPoint`: `1` at original vertices and
the reduced rational denominator `q.1.den` at interior edge points. -/
def metricPointDen (x : G.MetricPoint) : ℕ :=
  match x with
  | .inl _ => 1
  | .inr (_, q) => q.1.den

/-- Definitional unfolding of `metricPointDen`. -/
lemma metricPointDen_def (x : G.MetricPoint) :
    G.metricPointDen x = match x with | .inl _ => 1 | .inr (_, q) => q.1.den := rfl

/-- `metricPointDen` equals `1` at every original vertex. -/
@[simp, grind =]
lemma metricPointDen_inl (v : G.Vertex) : G.metricPointDen (.inl v) = 1 := rfl

/-- `metricPointDen` equals `q.1.den` at every interior rational point. -/
@[simp, grind =]
lemma metricPointDen_inr (e : G.Edge) (q : {q : ℚ // 0 < q ∧ q < 1}) :
    G.metricPointDen (.inr (e, q)) = q.1.den := rfl

/-- Every point of `G.MetricPoint` has strictly positive `metricPointDen`. -/
lemma metricPointDen_pos (x : G.MetricPoint) : 0 < G.metricPointDen x := by
  cases x with
  | inl _ => exact Nat.one_pos
  | inr p => exact p.2.1.den_pos

private lemma finset_lcm_filter_isRight (s : Finset G.MetricPoint) :
    s.lcm G.metricPointDen =
      (s.filter fun x : G.MetricPoint ↦ x.isRight = true).lcm G.metricPointDen := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.lcm_insert, Finset.filter_insert]
    cases a with
    | inl v =>
      simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte, metricPointDen_inl]
      change Nat.lcm 1 (t.lcm G.metricPointDen) = _
      rw [Nat.lcm_one_left]
      exact ih
    | inr p =>
      simp only [Sum.isRight_inr, ↓reduceIte, Finset.lcm_insert, ih]

/-- The canonical minimal common denominator `m : ℕ+` of a finitely supported rational metric
divisor `d : G.MetricDivisor`, given by the least common multiple of the rational denominators of
interior edge points in `d.support`. -/
noncomputable def metricDivisorDen (d : G.MetricDivisor) : ℕ+ :=
  ⟨d.support.lcm G.metricPointDen, by
    classical
    have hpos : ∀ s : Finset G.MetricPoint, 0 < s.lcm G.metricPointDen := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t _ ih =>
        rw [Finset.lcm_insert]
        exact Nat.lcm_pos (G.metricPointDen_pos a) ih
    exact hpos d.support⟩

/-- Definitional unfolding of the natural-number value of `G.metricDivisorDen d`. -/
lemma metricDivisorDen_coe (d : G.MetricDivisor) :
    (G.metricDivisorDen d : ℕ) = d.support.lcm G.metricPointDen := rfl

/-- Subtracting `d` from `G.metricCanonicalDivisor` does not change `metricDivisorDen` because
`G.metricCanonicalDivisor` is supported solely on original vertices. -/
@[simp, grind =]
theorem metricDivisorDen_canonical_sub (d : G.MetricDivisor) :
    G.metricDivisorDen (G.metricCanonicalDivisor - d) = G.metricDivisorDen d := by
  apply PNat.eq
  rw [metricDivisorDen_coe, metricDivisorDen_coe,
    finset_lcm_filter_isRight G (G.metricCanonicalDivisor - d).support,
    finset_lcm_filter_isRight G d.support]
  congr 1
  ext x
  simp only [mem_filter, Finsupp.mem_support_iff]
  cases x with
  | inl v => simp only [Sum.isRight_inl, Bool.false_eq_true, and_false]
  | inr p =>
    simp only [Sum.isRight_inr, and_true, Finsupp.sub_apply, metricCanonicalDivisor_apply_inr,
      zero_sub, neg_ne_zero]

/-- Discrete divisor coefficients on `G.subdivide (G.metricDivisorDen d)` representing a rational
metric divisor `d : G.MetricDivisor`. -/
noncomputable def metricDivisorCoeffs (d : G.MetricDivisor) :
    (G.subdivide (G.metricDivisorDen d)).Vertex → ℤ :=
  fun u ↦ d (G.metricPointEmbed (G.metricDivisorDen d) u)

/-- Definitional unfolding of `metricDivisorCoeffs`. -/
lemma metricDivisorCoeffs_def (d : G.MetricDivisor) :
    G.metricDivisorCoeffs d = fun u ↦ d (G.metricPointEmbed (G.metricDivisorDen d) u) := rfl

/-- Evaluation of `G.metricDivisorCoeffs d` at a subdivision vertex `u`. -/
@[simp, grind =]
lemma metricDivisorCoeffs_apply (d : G.MetricDivisor)
    (u : (G.subdivide (G.metricDivisorDen d)).Vertex) :
    G.metricDivisorCoeffs d u = d (G.metricPointEmbed (G.metricDivisorDen d) u) := rfl

/-- Pushing forward `G.metricDivisorCoeffs d` from `G.subdivide (G.metricDivisorDen d)` recovers
`d` identically. -/
@[simp, grind =]
theorem metricDivisorOfSubdivide_metricDivisorCoeffs (d : G.MetricDivisor) :
    G.metricDivisorOfSubdivide (G.metricDivisorDen d) (G.metricDivisorCoeffs d) = d := by
  let m : ℕ+ := G.metricDivisorDen d
  have hmem_range : ∀ x ∈ d.support, x ∈ Set.range (G.metricPointEmbed m) := by
    rintro (v | ⟨e, ⟨q, hq0, hq1⟩⟩) hx
    · exact ⟨.inl v, rfl⟩
    · obtain ⟨c, hc⟩ := Finset.dvd_lcm (f := G.metricPointDen) hx
      change (m : ℕ) = q.den * c at hc
      have hc_pos : 0 < c := Nat.pos_of_ne_zero fun hc0 ↦ m.ne_zero (by rw [hc, hc0, mul_zero])
      have hq_eq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
      have hden_qpos : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
      have hnum_pos : 0 < q.num := by
        exact_mod_cast (div_pos_iff_of_pos_right hden_qpos).mp (hq_eq.symm ▸ hq0)
      have hnum_lt : q.num < (q.den : ℤ) := by
        exact_mod_cast (div_lt_one hden_qpos).mp (hq_eq.symm ▸ hq1)
      let a : ℕ := q.num.toNat * c
      have ha_pos : 1 ≤ a := Nat.mul_pos (by omega) hc_pos
      have ha_lt : a < (m : ℕ) :=
        (Nat.mul_lt_mul_of_pos_right (by omega : q.num.toNat < q.den) hc_pos).trans_eq hc.symm
      refine ⟨.inr (e, ⟨a - 1, by omega⟩), ?_⟩
      rw [G.metricPointEmbed_apply_inr]
      refine congrArg Sum.inr (Prod.ext rfl (Subtype.ext ?_))
      change (((a - 1) + 1 : ℕ) : ℚ) / ((m : ℕ) : ℚ) = q
      rw [Nat.sub_add_cancel ha_pos]
      have htoNatQ : ((q.num.toNat : ℕ) : ℚ) = (q.num : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ q.num)
      have hc0 : ((c : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
      calc ((q.num.toNat * c : ℕ) : ℚ) / ((m : ℕ) : ℚ)
          = ((q.num.toNat : ℕ) : ℚ) * (c : ℚ) / ((q.den : ℚ) * (c : ℚ)) := by
            rw [hc]; push_cast; rfl
        _ = (q.num : ℚ) / (q.den : ℚ) := by rw [htoNatQ, mul_div_mul_right _ _ hc0]
        _ = q := hq_eq
  refine Finsupp.ext fun x ↦ ?_
  by_cases hx : x ∈ Set.range (G.metricPointEmbed m)
  · obtain ⟨u, rfl⟩ := hx
    exact G.metricDivisorOfSubdivide_apply_embed m (G.metricDivisorCoeffs d) u
  · rw [G.metricDivisorOfSubdivide_apply_of_notMem_range m (G.metricDivisorCoeffs d) hx]
    exact (Finsupp.notMem_support_iff.mp fun hsup ↦ hx (hmem_range x hsup)).symm

/-- The discrete degree of `G.metricDivisorCoeffs d` equals `G.metricDivDeg d`. -/
@[simp, grind =]
theorem divDeg_metricDivisorCoeffs (d : G.MetricDivisor) :
    divDeg (G.metricDivisorCoeffs d) = G.metricDivDeg d := by
  rw [← G.metricDivDeg_ofSubdivide (G.metricDivisorDen d),
    G.metricDivisorOfSubdivide_metricDivisorCoeffs]

/-- Vertex-weighted metric rank $r_{\bar{\Gamma}}(d) := r_{\bar{G}'}(d)$ of a rational metric
divisor `d : G.MetricDivisor`, evaluated on the canonical minimal subdivision
`G.subdivide (G.metricDivisorDen d)`. -/
noncomputable def metricWeightedRank (d : G.MetricDivisor) : ℤ :=
  (G.subdivide (G.metricDivisorDen d)).weightedRank (G.metricDivisorCoeffs d)

/-- Definitional unfolding of `metricWeightedRank`. -/
lemma metricWeightedRank_def (d : G.MetricDivisor) :
    G.metricWeightedRank d =
      (G.subdivide (G.metricDivisorDen d)).weightedRank (G.metricDivisorCoeffs d) := rfl

/-- Every rational metric divisor satisfies `-1 ≤ G.metricWeightedRank d`. -/
theorem neg_one_le_metricWeightedRank (d : G.MetricDivisor) : -1 ≤ G.metricWeightedRank d :=
  (G.subdivide (G.metricDivisorDen d)).neg_one_le_weightedRank _

/-- On a divisor supported solely on original vertices of `G`, `metricWeightedRank` agrees with
the discrete vertex-weighted rank `G.weightedRank`. -/
theorem metricWeightedRank_of_original (D : G.Vertex → ℤ) :
    G.metricWeightedRank (∑ v : G.Vertex, Finsupp.single (.inl v) (D v)) = G.weightedRank D := by
  let d : G.MetricDivisor := ∑ v : G.Vertex, Finsupp.single (.inl v) (D v)
  have hden : G.metricDivisorDen d = 1 := by
    apply PNat.eq
    rw [metricDivisorDen_coe, finset_lcm_filter_isRight]
    have hempty : (d.support.filter fun x : G.MetricPoint ↦ x.isRight = true) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro (v | p) hp
      · simp at hp
      · have hmem := Finsupp.mem_support_iff.mp (mem_filter.mp hp).1
        apply hmem
        simp only [d, Finset.sum_apply']
        exact sum_eq_zero fun _ _ ↦ Finsupp.single_eq_of_ne (by simp)
    rw [hempty, Finset.lcm_empty]
    rfl
  have hcoeffs : (fun u : (G.subdivide 1).Vertex ↦ d (G.metricPointEmbed 1 u)) =
      D ∘ G.subdivideOneIso.vertexEquiv := by
    ext u
    rcases u with v | ⟨_, k⟩
    · simp only [d, G.metricPointEmbed_apply_inl, Finset.sum_apply', Function.comp_apply,
        G.subdivideOneIso_vertexEquiv_inl]
      rw [sum_eq_single v
        (fun w _ hwv ↦ Finsupp.single_eq_of_ne (by simpa using hwv.symm))
        (fun hv ↦ False.elim (hv (mem_univ v))), Finsupp.single_eq_same]
    · exact Fin.elim0 k
  rw [metricWeightedRank_def]
  change (G.subdivide (G.metricDivisorDen d)).weightedRank
    (fun u ↦ d (G.metricPointEmbed (G.metricDivisorDen d) u)) = G.weightedRank D
  rw [hden, hcoeffs]
  exact G.subdivideOneIso.weightedRank_comp D

private lemma metricWeightedRank_canonical_sub_eq (d : G.MetricDivisor) :
    G.metricWeightedRank (G.metricCanonicalDivisor - d) =
      (G.subdivide (G.metricDivisorDen d)).weightedRank
        ((G.subdivide (G.metricDivisorDen d)).canonicalDivisor - G.metricDivisorCoeffs d) := by
  have haux : ∀ (m₁ m₂ : ℕ+), m₁ = m₂ →
      (G.subdivide m₁).weightedRank
          (fun u ↦ (G.metricCanonicalDivisor - d) (G.metricPointEmbed m₁ u)) =
        (G.subdivide m₂).weightedRank
          ((G.subdivide m₂).canonicalDivisor - fun u ↦ d (G.metricPointEmbed m₂ u)) := by
    rintro m _ rfl
    congr 1
    ext (v | ⟨e, k⟩)
    · simp only [Finsupp.sub_apply, Pi.sub_apply, G.metricPointEmbed_apply_inl,
        metricCanonicalDivisor_apply_inl, ← G.subdivideExtend_canonicalDivisor,
        G.subdivideExtend_apply_inl]
    · simp only [Finsupp.sub_apply, Pi.sub_apply, G.metricPointEmbed_apply_inr,
        metricCanonicalDivisor_apply_inr, ← G.subdivideExtend_canonicalDivisor,
        G.subdivideExtend_apply_inr]
  exact haux _ _ (G.metricDivisorDen_canonical_sub d)

/-- **Metric Weighted Riemann–Roch Theorem:** for every rational metric divisor
`d : G.MetricDivisor`,
$$r_{\bar{\Gamma}}(d) - r_{\bar{\Gamma}}(K_{\bar{\Gamma}} - d) = \deg(d) + 1 - p_a(G).$$ -/
theorem metricWeightedRank_riemann_roch (d : G.MetricDivisor) :
    G.metricWeightedRank d - G.metricWeightedRank (G.metricCanonicalDivisor - d) =
      G.metricDivDeg d + 1 - (G.arithmeticGenus : ℤ) := by
  rw [metricWeightedRank_def, metricWeightedRank_canonical_sub_eq]
  have hrr := (G.subdivide (G.metricDivisorDen d)).weighted_riemann_roch (G.metricDivisorCoeffs d)
  rwa [divDeg_metricDivisorCoeffs, G.arithmeticGenus_subdivide] at hrr

/-- Effectivity criterion for rational metric vertex-weighted rank: if
`0 ≤ G.metricWeightedRank d`, then there exists an effective rational metric divisor
`e : G.MetricDivisor` (`0 ≤ e`) with `e - d ∈ G.metricPrinSubmodule`. -/
theorem exists_effective_of_metricWeightedRank_nonneg {d : G.MetricDivisor}
    (h : 0 ≤ G.metricWeightedRank d) :
    ∃ e : G.MetricDivisor, 0 ≤ e ∧ e - d ∈ G.metricPrinSubmodule := by
  let m := G.metricDivisorDen d
  rw [metricWeightedRank_def, (G.subdivide m).weightedRank_nonneg_iff_bakerNorineRank_nonneg,
    (G.subdivide m).bakerNorineRank_nonneg_iff] at h
  obtain ⟨e', he'_nn, hlin⟩ := h
  refine ⟨G.metricDivisorOfSubdivide m e',
    (G.metricDivisorOfSubdivide_nonneg_iff m e').mpr he'_nn, ?_⟩
  rw [← G.metricDivisorOfSubdivide_metricDivisorCoeffs d, ← map_sub]
  exact G.metricDivisorOfSubdivide_mem_metricPrinSubmodule m
    ((G.subdivide m).sub_mem_prinSubmodule_iff.mpr hlin)

/-- On a non-hyperelliptic metric graph of arithmetic genus `≥ 2`, every rational metric divisor
of degree `≤ 2` has metric vertex-weighted rank `≤ 0`. -/
theorem metricWeightedRank_le_zero_of_divDeg_le_two (hg : 2 ≤ G.arithmeticGenus)
    (hnh : ¬ G.IsHyperelliptic) {d : G.MetricDivisor}
    (hdeg : G.metricDivDeg d ≤ 2) :
    G.metricWeightedRank d ≤ 0 := by
  rw [metricWeightedRank_def]
  exact DualGraph.weightedRank_le_zero_of_not_isHyperelliptic_of_divDeg_le_two
    (G.subdivide (G.metricDivisorDen d)) (by rw [G.arithmeticGenus_subdivide]; exact hg)
    (G.not_isHyperelliptic_subdivide hnh _)
    (by rw [divDeg_metricDivisorCoeffs]; exact hdeg)

/-- **Metric genus-`3` canonical dichotomy:** on a non-hyperelliptic genus-`3` metric graph, if
`1 ≤ G.metricWeightedRank d`, then `G.metricWeightedRank (G.metricCanonicalDivisor - d) ≤ 0`. -/
theorem metricWeightedRank_canonical_sub_le_zero_of_genus_three (hg : G.arithmeticGenus = 3)
    (hnh : ¬ G.IsHyperelliptic) {d : G.MetricDivisor}
    (hr : 1 ≤ G.metricWeightedRank d) :
    G.metricWeightedRank (G.metricCanonicalDivisor - d) ≤ 0 := by
  rw [metricWeightedRank_canonical_sub_eq]
  exact (G.subdivide (G.metricDivisorDen d)).weightedRank_canonical_sub_le_zero_of_genus_three
    (by rw [G.arithmeticGenus_subdivide]; exact hg)
    (G.not_isHyperelliptic_subdivide hnh _) hr

end MetricWeightedRank

/-! ### `[Nontrivial]` witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: the `1`-fold subdivision of the genus-`2` theta graph is
hyperelliptic. -/
theorem isHyperelliptic_subdivide_one_thetaGraph : (thetaGraph.subdivide 1).IsHyperelliptic :=
  (isHyperelliptic_subdivide_one_iff thetaGraph).mpr isHyperelliptic_thetaGraph

/-- Negative `[Nontrivial]` witness: no uniform `m`-fold subdivision of `cycle 3` is
hyperelliptic. -/
theorem not_isHyperelliptic_subdivide_cycle_three (m : ℕ+) :
    ¬ ((cycle 3).subdivide m).IsHyperelliptic :=
  (cycle 3).not_isHyperelliptic_subdivide not_isHyperelliptic_cycle_three m

/-- Active `[Nontrivial]` witness for `metricWeightedRank`: on `cycle 3`, the single-point metric
divisor at original vertex `0` has metric vertex-weighted rank `0`. -/
theorem metricWeightedRank_single_zero_cycle_three :
    (cycle 3).metricWeightedRank (Finsupp.single (.inl (0 : ZMod 3)) 1) = 0 := by
  have hsum : (∑ v : (cycle 3).Vertex,
      Finsupp.single (Sum.inl v : (cycle 3).MetricPoint)
        ((Pi.single (M := fun _ : ZMod 3 ↦ ℤ) 0 1) v)) =
      Finsupp.single (Sum.inl (0 : ZMod 3) : (cycle 3).MetricPoint) 1 := by
    rw [sum_eq_single (0 : ZMod 3)
      (fun v _ hv ↦ by rw [Pi.single_eq_of_ne hv, Finsupp.single_zero])
      (fun h ↦ False.elim (h (mem_univ _))), Pi.single_eq_same]
  rw [← hsum, (cycle 3).metricWeightedRank_of_original, weightedRank_single_zero_cycle_three]

end Witnesses

end DualGraph

end TauCeti

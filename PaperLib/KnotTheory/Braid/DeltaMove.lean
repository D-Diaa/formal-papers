module

public import PaperLib.KnotTheory.Braid.HalfTwist
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import TauCeti.KnotTheory.Markov.Conway

import TauCeti.KnotTheory.Markov.Skein

/-!
# Delta-Moves, Okada's Lower Bound, and Algebraic Clasp-Pushing on Closed Braids

Murakami–Nakanishi $\Delta$-moves on closed braids (`MarkovBraid` and `MarkovQuotient`), the
$\Delta$-move graph and $\Delta$-unknotting number $u_\Delta : \mathrm{MarkovQuotient} \to
\mathbb{N}_\infty$, Okada's lower bound $|a_2(K)| \le u_\Delta(K)$, the exact evaluation
$u_\Delta(3_1) = 1$, and an algebraic clasp-pushing upper bound on the $\Delta$-distance across
a single crossing change $\alpha \cdot \sigma_i^2 \to \alpha$ of a knot-presenting braid word.

## Main declarations

- `PaperLib.MarkovBraid.IsDeltaStep`, `PaperLib.MarkovQuotient.IsDeltaMove`,
  `PaperLib.MarkovQuotient.unknot`, `PaperLib.MarkovQuotient.IsKnot`,
  `PaperLib.MarkovQuotient.conwayPolynomial`, `PaperLib.MarkovQuotient.deltaMoveGraph`,
  `PaperLib.MarkovQuotient.deltaUnknottingNumber`, `PaperLib.MarkovBraid.deltaUnknottingNumber`.
- `PaperLib.MarkovBraid.coeff_zero_conwayPolynomial_eq`,
  `PaperLib.MarkovBraid.conwayPolynomial_deltaStep_sub`,
  `PaperLib.MarkovQuotient.natAbs_coeff_two_conwayPolynomial_sub_le_edist`,
  `PaperLib.MarkovQuotient.natAbs_coeff_two_conwayPolynomial_le_deltaUnknottingNumber`,
  `PaperLib.MarkovBraid.natAbs_coeff_two_conwayPolynomial_le_deltaUnknottingNumber`,
  `PaperLib.MarkovBraid.deltaUnknottingNumber_trefoil`.
- `PaperLib.BraidGroup.claspTop`, `PaperLib.BraidWord.pushCost`, `PaperLib.edist_mul_sigma_sq_le`.
-/

public section

open scoped Polynomial

namespace PaperLib

open TauCeti

open TauCeti.BraidGroup BraidGroup

/-! ### Section 1: $\Delta$-Moves, $\Delta$-Move Graph, and $\Delta$-Unknotting Number -/

namespace MarkovBraid
open TauCeti.MarkovBraid

/-- Two Markov braids differ by a single **$\Delta$-step** when they share the same strand count
$n + 3 \ge 3$ and differ inside a braid product by exchanging
$\sigma_i^\varepsilon \sigma_{i+1}^{-\varepsilon} \sigma_i^\varepsilon$ with
$\sigma_{i+1}^\varepsilon \sigma_i^{-\varepsilon} \sigma_{i+1}^\varepsilon$ (in either direction),
for some $i \in \mathrm{Fin}(n + 1)$ and $\varepsilon \in \{\pm 1\}$. -/
def IsDeltaStep (β γ : MarkovBraid) : Prop :=
  ∃ (n : ℕ) (b c : BraidGroup (n + 3)) (i : Fin (n + 1)) (ε : ℤˣ),
    (β = ⟨n + 2, b * (sigma i.castSucc ^ (ε : ℤ) * sigma i.succ ^ (-(ε : ℤ)) *
        sigma i.castSucc ^ (ε : ℤ)) * c⟩ ∧
      γ = ⟨n + 2, b * (sigma i.succ ^ (ε : ℤ) * sigma i.castSucc ^ (-(ε : ℤ)) *
        sigma i.succ ^ (ε : ℤ)) * c⟩) ∨
    (β = ⟨n + 2, b * (sigma i.succ ^ (ε : ℤ) * sigma i.castSucc ^ (-(ε : ℤ)) *
        sigma i.succ ^ (ε : ℤ)) * c⟩ ∧
      γ = ⟨n + 2, b * (sigma i.castSucc ^ (ε : ℤ) * sigma i.succ ^ (-(ε : ℤ)) *
        sigma i.castSucc ^ (ε : ℤ)) * c⟩)

/-- Defining equation for `MarkovBraid.IsDeltaStep`. -/
theorem isDeltaStep_def (β γ : MarkovBraid) :
    IsDeltaStep β γ =
      (∃ (n : ℕ) (b c : BraidGroup (n + 3)) (i : Fin (n + 1)) (ε : ℤˣ),
        (β = ⟨n + 2, b * (sigma i.castSucc ^ (ε : ℤ) * sigma i.succ ^ (-(ε : ℤ)) *
            sigma i.castSucc ^ (ε : ℤ)) * c⟩ ∧
          γ = ⟨n + 2, b * (sigma i.succ ^ (ε : ℤ) * sigma i.castSucc ^ (-(ε : ℤ)) *
            sigma i.succ ^ (ε : ℤ)) * c⟩) ∨
        (β = ⟨n + 2, b * (sigma i.succ ^ (ε : ℤ) * sigma i.castSucc ^ (-(ε : ℤ)) *
            sigma i.succ ^ (ε : ℤ)) * c⟩ ∧
          γ = ⟨n + 2, b * (sigma i.castSucc ^ (ε : ℤ) * sigma i.succ ^ (-(ε : ℤ)) *
            sigma i.castSucc ^ (ε : ℤ)) * c⟩)) := (rfl)

/-- Characterization of `MarkovBraid.IsDeltaStep`. -/
theorem isDeltaStep_iff (β γ : MarkovBraid) :
    IsDeltaStep β γ ↔
      ∃ (n : ℕ) (b c : BraidGroup (n + 3)) (i : Fin (n + 1)) (ε : ℤˣ),
        (β = ⟨n + 2, b * (sigma i.castSucc ^ (ε : ℤ) * sigma i.succ ^ (-(ε : ℤ)) *
            sigma i.castSucc ^ (ε : ℤ)) * c⟩ ∧
          γ = ⟨n + 2, b * (sigma i.succ ^ (ε : ℤ) * sigma i.castSucc ^ (-(ε : ℤ)) *
            sigma i.succ ^ (ε : ℤ)) * c⟩) ∨
        (β = ⟨n + 2, b * (sigma i.succ ^ (ε : ℤ) * sigma i.castSucc ^ (-(ε : ℤ)) *
            sigma i.succ ^ (ε : ℤ)) * c⟩ ∧
          γ = ⟨n + 2, b * (sigma i.castSucc ^ (ε : ℤ) * sigma i.succ ^ (-(ε : ℤ)) *
            sigma i.castSucc ^ (ε : ℤ)) * c⟩) := Iff.rfl

/-- `IsDeltaStep` is symmetric. -/
theorem IsDeltaStep.symm {β γ : MarkovBraid} (h : IsDeltaStep β γ) : IsDeltaStep γ β := by
  obtain ⟨n, b, c, i, ε, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨n, b, c, i, ε, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨n, b, c, i, ε, Or.inl ⟨rfl, rfl⟩⟩

/-- Symmetry equivalence for `MarkovBraid.IsDeltaStep`. -/
theorem isDeltaStep_comm {β γ : MarkovBraid} : IsDeltaStep β γ ↔ IsDeltaStep γ β :=
  ⟨IsDeltaStep.symm, IsDeltaStep.symm⟩

private theorem permHom_sigma_zpow_unit {n : ℕ} (j : Fin n) (ε : ℤˣ) :
    permHom (n + 1) (sigma (n := n + 1) j ^ (ε : ℤ)) = transposition (n := n + 1) j := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp
  · rw [Units.val_neg, Units.val_one, zpow_neg_one, map_inv, permHom_sigma,
      inv_eq_of_mul_eq_one_right (transposition_mul_self (n := n + 1) j)]

private theorem permHom_delta_tangle_eq {n : ℕ} (i : Fin (n + 1)) (ε : ℤˣ) :
    permHom (n + 3) (sigma i.castSucc ^ (ε : ℤ) * sigma i.succ ^ (-(ε : ℤ)) *
        sigma i.castSucc ^ (ε : ℤ)) =
      permHom (n + 3) (sigma i.succ ^ (ε : ℤ) * sigma i.castSucc ^ (-(ε : ℤ)) *
        sigma i.succ ^ (ε : ℤ)) := by
  have hneg (j : Fin (n + 2)) :
      permHom (n + 3) (sigma (n := n + 3) j ^ (-(ε : ℤ))) = transposition (n := n + 3) j := by
    simpa only [Units.val_neg] using permHom_sigma_zpow_unit (n := n + 2) j (-ε)
  simp only [map_mul, permHom_sigma_zpow_unit (n := n + 2), hneg]
  exact transposition_braid (n := n + 3) (Or.inl rfl)

/-- A $\Delta$-step preserves the number of closure components. -/
theorem IsDeltaStep.componentCount_eq {β γ : MarkovBraid} (h : IsDeltaStep β γ) :
    β.componentCount = γ.componentCount := by
  obtain ⟨n, b, c, i, ε, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h <;>
  · rw [componentCount_eq_orbitCount, componentCount_eq_orbitCount]
    change orbitCount (permHom (n + 3) _) = orbitCount (permHom (n + 3) _)
    simp only [map_mul (permHom (n + 3)) b, map_mul (permHom (n + 3)) _ c, permHom_delta_tangle_eq]

/-- A $\Delta$-step preserves the knot predicate. -/
theorem IsDeltaStep.isKnot_iff {β γ : MarkovBraid} (h : IsDeltaStep β γ) :
    β.IsKnot ↔ γ.IsKnot := by simp [h.componentCount_eq]

private theorem mirror_sigma_zpow {n : ℕ} (j : Fin (n - 1)) (k : ℤ) :
    BraidGroup.mirror (sigma (n := n) j ^ k) = sigma j ^ (-k) := by
  rw [map_zpow, BraidGroup.mirror_sigma, inv_zpow', zpow_neg]

/-- Mirror reflection preserves `MarkovBraid.IsDeltaStep`. -/
theorem IsDeltaStep.mirror {β γ : MarkovBraid} (h : IsDeltaStep β γ) :
    IsDeltaStep β.mirror γ.mirror := by
  obtain ⟨n, b, c, i, ε, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨n, BraidGroup.mirror b, BraidGroup.mirror c, i, -ε,
      Or.inl ⟨by simp [mirror_mk, map_mul, mirror_sigma_zpow],
        by simp [mirror_mk, map_mul, mirror_sigma_zpow]⟩⟩
  · exact ⟨n, BraidGroup.mirror b, BraidGroup.mirror c, i, -ε,
      Or.inr ⟨by simp [mirror_mk, map_mul, mirror_sigma_zpow],
        by simp [mirror_mk, map_mul, mirror_sigma_zpow]⟩⟩

private theorem IsDeltaStep.mul_left_right {n : ℕ} {g₁ g₂ : BraidGroup (n + 3)}
    (h : IsDeltaStep ⟨n + 2, g₁⟩ ⟨n + 2, g₂⟩) (l r : BraidGroup (n + 3)) :
    IsDeltaStep ⟨n + 2, l * g₁ * r⟩ ⟨n + 2, l * g₂ * r⟩ := by
  obtain ⟨n', b, c, i, ε, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h <;> (cases h1; cases h2)
  · refine ⟨n, l * b, c * r, i, ε, Or.inl ⟨?_, ?_⟩⟩ <;> simp [mul_assoc]
  · refine ⟨n, l * b, c * r, i, ε, Or.inr ⟨?_, ?_⟩⟩ <;> simp [mul_assoc]

/-- Positive witness for `MarkovBraid.IsDeltaStep`: the elementary $3$-strand $\Delta$-step. -/
theorem isDeltaStep_three_strand :
    IsDeltaStep ⟨2, sigma (0 : Fin 2) * (sigma (1 : Fin 2))⁻¹ * sigma (0 : Fin 2)⟩
      ⟨2, sigma (1 : Fin 2) * (sigma (0 : Fin 2))⁻¹ * sigma (1 : Fin 2)⟩ := by
  refine ⟨0, 1, 1, 0, 1, Or.inl ⟨?_, ?_⟩⟩ <;> simp

/-- Negative witness for `MarkovBraid.IsDeltaStep`: unequal component counts preclude a step. -/
theorem not_isDeltaStep_of_componentCount_ne {β γ : MarkovBraid}
    (h : β.componentCount ≠ γ.componentCount) : ¬ IsDeltaStep β γ := fun hs ↦ h hs.componentCount_eq

end MarkovBraid

namespace MarkovQuotient

/-- The unknot class in `MarkovQuotient`, represented by the one-strand trivial braid. -/
def unknot : MarkovQuotient := MarkovBraid.toMarkovQuotient ⟨0, 1⟩

/-- Defining equation for `MarkovQuotient.unknot`. -/
theorem unknot_def : unknot = MarkovBraid.toMarkovQuotient ⟨0, 1⟩ := (rfl)

/-- The unknot has a single component. -/
@[simp, grind =] theorem componentCount_unknot : unknot.componentCount = 1 := by simp [unknot_def]

/-- The unknot is amphicheiral: its mirror equals itself. -/
@[simp, grind =] theorem mirror_unknot : unknot.mirror = unknot := by simp [unknot_def]

/-- A Markov class presents a knot when its closure has exactly one component. -/
def IsKnot (K : MarkovQuotient) : Prop := K.componentCount = 1

/-- Defining equation for `MarkovQuotient.IsKnot`. -/
theorem isKnot_def (K : MarkovQuotient) : K.IsKnot = (K.componentCount = 1) := (rfl)

/-- A Markov class presents a knot if and only if it has one component. -/
@[simp, grind =] theorem isKnot_iff (K : MarkovQuotient) : K.IsKnot ↔ K.componentCount = 1 :=
  Iff.rfl

/-- Compatibility of `MarkovQuotient.IsKnot` with `MarkovBraid.IsKnot`. -/
@[grind =] theorem isKnot_toMarkovQuotient (β : MarkovBraid) :
    (MarkovBraid.toMarkovQuotient β).IsKnot ↔ β.IsKnot := by
  rw [isKnot_iff, TauCeti.MarkovBraid.isKnot_iff, componentCount_toMarkovQuotient]

/-- Positive witness for `MarkovQuotient.IsKnot`: the unknot is a knot. -/
theorem isKnot_unknot : unknot.IsKnot := componentCount_unknot

/-- Negative witness for `MarkovQuotient.IsKnot`: the two-component unlink is not a knot. -/
theorem not_isKnot_two_unlink : ¬ (MarkovBraid.toMarkovQuotient ⟨1, 1⟩).IsKnot := by simp

/-- The Conway polynomial descended to `MarkovQuotient`. -/
noncomputable def conwayPolynomial : MarkovQuotient → ℤ[X] :=
  Quotient.lift TauCeti.MarkovBraid.conwayPolynomial fun _ _ h ↦ MarkovEquiv.conwayPolynomial_eq h

/-- Defining equation for `MarkovQuotient.conwayPolynomial`. -/
theorem conwayPolynomial_def :
    conwayPolynomial =
      Quotient.lift TauCeti.MarkovBraid.conwayPolynomial
        fun _ _ h ↦ MarkovEquiv.conwayPolynomial_eq h := (rfl)

/-- Evaluating `MarkovQuotient.conwayPolynomial` on a representative braid. -/
@[simp, grind =] theorem conwayPolynomial_toMarkovQuotient (β : MarkovBraid) :
    (MarkovBraid.toMarkovQuotient β).conwayPolynomial = β.conwayPolynomial := (rfl)

/-- The Conway polynomial of the unknot is `1`. -/
@[simp, grind =] theorem conwayPolynomial_unknot : unknot.conwayPolynomial = 1 := by
  simp [unknot_def]

/-- Two Markov equivalence classes differ by a **$\Delta$-move** when they have Markov-braid
representatives related by a single `MarkovBraid.IsDeltaStep`. -/
def IsDeltaMove (K L : MarkovQuotient) : Prop :=
  ∃ β γ : MarkovBraid,
    MarkovBraid.IsDeltaStep β γ ∧
      MarkovBraid.toMarkovQuotient β = K ∧ MarkovBraid.toMarkovQuotient γ = L

/-- Defining equation for `MarkovQuotient.IsDeltaMove`. -/
theorem isDeltaMove_def (K L : MarkovQuotient) :
    IsDeltaMove K L =
      (∃ β γ : MarkovBraid,
        MarkovBraid.IsDeltaStep β γ ∧
          MarkovBraid.toMarkovQuotient β = K ∧ MarkovBraid.toMarkovQuotient γ = L) :=
  (rfl)

/-- Characterization of `MarkovQuotient.IsDeltaMove` via representing braids. -/
theorem isDeltaMove_iff (K L : MarkovQuotient) :
    IsDeltaMove K L ↔
      ∃ β γ : MarkovBraid,
        MarkovBraid.IsDeltaStep β γ ∧
          MarkovBraid.toMarkovQuotient β = K ∧ MarkovBraid.toMarkovQuotient γ = L :=
  Iff.rfl
end MarkovQuotient

namespace MarkovBraid
/-- A $\Delta$-step between Markov braids induces a $\Delta$-move between their quotient classes. -/
theorem IsDeltaStep.isDeltaMove {β γ : MarkovBraid}
    (h : IsDeltaStep β γ) :
    MarkovQuotient.IsDeltaMove (toMarkovQuotient β) (toMarkovQuotient γ) :=
  ⟨β, γ, h, rfl, rfl⟩
end MarkovBraid

namespace MarkovQuotient
/-- `MarkovQuotient.IsDeltaMove` is symmetric. -/
theorem IsDeltaMove.symm {K L : MarkovQuotient} (h : IsDeltaMove K L) : IsDeltaMove L K := by
  obtain ⟨β, γ, hstep, rfl, rfl⟩ := h; exact ⟨γ, β, hstep.symm, rfl, rfl⟩

/-- Symmetry equivalence for `MarkovQuotient.IsDeltaMove`. -/
theorem isDeltaMove_comm {K L : MarkovQuotient} : IsDeltaMove K L ↔ IsDeltaMove L K :=
  ⟨IsDeltaMove.symm, IsDeltaMove.symm⟩

/-- A $\Delta$-move preserves the number of closure components. -/
theorem IsDeltaMove.componentCount_eq {K L : MarkovQuotient} (h : IsDeltaMove K L) :
    K.componentCount = L.componentCount := by
  obtain ⟨β, γ, hstep, rfl, rfl⟩ := h; simpa using hstep.componentCount_eq

/-- A $\Delta$-move preserves the knot predicate. -/
theorem IsDeltaMove.isKnot_iff {K L : MarkovQuotient} (h : IsDeltaMove K L) :
    K.IsKnot ↔ L.IsKnot := by simp [h.componentCount_eq]

/-- Mirror reflection preserves `MarkovQuotient.IsDeltaMove`. -/
theorem IsDeltaMove.mirror {K L : MarkovQuotient} (h : IsDeltaMove K L) :
    IsDeltaMove K.mirror L.mirror := by
  obtain ⟨β, γ, hstep, rfl, rfl⟩ := h
  exact ⟨β.mirror, γ.mirror, hstep.mirror, (mirror_toMarkovQuotient β).symm,
    (mirror_toMarkovQuotient γ).symm⟩

/-- Positive witness for `MarkovQuotient.IsDeltaMove`: the right-handed trefoil differs from the
unknot by a single $\Delta$-move. -/
theorem isDeltaMove_trefoil_unknot :
    IsDeltaMove (MarkovBraid.toMarkovQuotient ⟨1, sigma (0 : Fin 1) ^ 3⟩) unknot := by
  let x : BraidGroup 3 := sigma (0 : Fin 2)
  let y : BraidGroup 3 := sigma (1 : Fin 2)
  have hbraid : y * x * y = x * y * x := sigma_braid (Or.inr rfl)
  refine ⟨⟨2, x * (x * y⁻¹ * x) * 1⟩, ⟨2, x * (y * x⁻¹ * y) * 1⟩,
    ⟨0, x, 1, 0, 1, Or.inl ⟨by simp [x, y], by simp [x, y]⟩⟩, ?_, ?_⟩
  · rw [MarkovBraid.toMarkovQuotient_eq_iff]
    have hc := (IsMarkovMove.conj (x ^ 3 * y⁻¹) x⁻¹).markovEquiv
    rw [show x⁻¹ * (x ^ 3 * y⁻¹) * x⁻¹⁻¹ = x * (x * y⁻¹ * x) * 1 by
      simp only [inv_inv, pow_succ, pow_zero, one_mul, mul_one]; group] at hc
    have hs := (IsMarkovMove.stabilizeInv (sigma (0 : Fin 1) ^ 3)).markovEquiv
    rw [show strandIncl (sigma (0 : Fin 1) ^ 3) * (sigma (Fin.last 1))⁻¹ = x ^ 3 * y⁻¹ by
      rw [map_pow, strandIncl_sigma]; rfl] at hs
    exact hc.trans hs
  · rw [unknot_def, MarkovBraid.toMarkovQuotient_eq_iff]
    have hc := (IsMarkovMove.conj (x * (y * x⁻¹ * y) * 1) y).markovEquiv
    rw [show y * (x * (y * x⁻¹ * y) * 1) * y⁻¹ = x * y by
      calc _ = (y * x * y) * x⁻¹ * (y * y⁻¹) := by group
        _ = (x * y * x) * x⁻¹ * 1 := by rw [hbraid, mul_inv_cancel]
        _ = x * y := by group] at hc
    have hs := (IsMarkovMove.stabilize (sigma (0 : Fin 1))).markovEquiv
    rw [show strandIncl (sigma (0 : Fin 1)) * sigma (Fin.last 1) = x * y by
      rw [strandIncl_sigma]; rfl] at hs
    exact hc.symm.trans (hs.trans markovEquiv_sigma_last_one_one)

/-- Negative witness for `MarkovQuotient.IsDeltaMove`: unequal component counts preclude a move. -/
theorem not_isDeltaMove_of_componentCount_ne {K L : MarkovQuotient}
    (h : K.componentCount ≠ L.componentCount) : ¬ IsDeltaMove K L := fun hm ↦ h hm.componentCount_eq

/-- The unknot and the two-component unlink do not differ by a $\Delta$-move. -/
theorem not_isDeltaMove_unknot_two_unlink :
    ¬ IsDeltaMove unknot (MarkovBraid.toMarkovQuotient ⟨1, 1⟩) :=
  not_isDeltaMove_of_componentCount_ne (by simp)

/-- The **$\Delta$-move graph** on `MarkovQuotient`: distinct classes joined by a $\Delta$-move. -/
def deltaMoveGraph : SimpleGraph MarkovQuotient where
  Adj K L := K ≠ L ∧ IsDeltaMove K L
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency in `deltaMoveGraph` iff distinct and related by a $\Delta$-move. -/
@[simp] theorem deltaMoveGraph_adj {K L : MarkovQuotient} :
    deltaMoveGraph.Adj K L ↔ K ≠ L ∧ IsDeltaMove K L := Iff.rfl

/-- Mirror reflection is a graph automorphism of `deltaMoveGraph`. -/
def deltaMoveGraphMirrorIso : deltaMoveGraph ≃g deltaMoveGraph where
  toFun := mirror; invFun := mirror; left_inv := mirror_mirror; right_inv := mirror_mirror
  map_rel_iff' {K L} :=
    ⟨fun h ↦ ⟨fun hKL ↦ h.1 (congrArg mirror hKL), by simpa using h.2.mirror⟩,
      fun h ↦ ⟨fun hKL ↦ h.1 (by simpa using congrArg mirror hKL), h.2.mirror⟩⟩

/-- Evaluating `deltaMoveGraphMirrorIso` gives `MarkovQuotient.mirror`. -/
@[simp, grind =] theorem deltaMoveGraphMirrorIso_apply (K : MarkovQuotient) :
    deltaMoveGraphMirrorIso K = K.mirror := (rfl)

/-- Mirror reflection preserves extended distance in `deltaMoveGraph`. -/
@[simp] theorem edist_mirror (K L : MarkovQuotient) :
    deltaMoveGraph.edist K.mirror L.mirror = deltaMoveGraph.edist K L :=
  deltaMoveGraphMirrorIso.edist_eq K L

/-- Classes related by a single $\Delta$-move are at $\Delta$-distance at most `1`. -/
theorem edist_le_one_of_isDeltaMove {K L : MarkovQuotient} (h : IsDeltaMove K L) :
    deltaMoveGraph.edist K L ≤ 1 := by
  rw [SimpleGraph.edist_le_one_iff_adj_or_eq]
  exact (Classical.em (K = L)).elim Or.inr fun hKL ↦ Or.inl ⟨hKL, h⟩

/-- The **$\Delta$-unknotting number** $u_\Delta(K) \in \mathbb{N}_\infty$: extended distance to
the unknot in `deltaMoveGraph`. -/
noncomputable def deltaUnknottingNumber (K : MarkovQuotient) : ℕ∞ := deltaMoveGraph.edist K unknot

/-- Defining equation for `MarkovQuotient.deltaUnknottingNumber`. -/
theorem deltaUnknottingNumber_def (K : MarkovQuotient) :
    K.deltaUnknottingNumber = deltaMoveGraph.edist K unknot := (rfl)

/-- A Markov class has $\Delta$-unknotting number `0` iff it is the unknot. -/
@[simp] theorem deltaUnknottingNumber_eq_zero_iff {K : MarkovQuotient} :
    K.deltaUnknottingNumber = 0 ↔ K = unknot := SimpleGraph.edist_eq_zero_iff

/-- The unknot has $\Delta$-unknotting number `0`. -/
@[simp] theorem deltaUnknottingNumber_unknot : unknot.deltaUnknottingNumber = 0 :=
  deltaUnknottingNumber_eq_zero_iff.mpr rfl

/-- Mirror reflection preserves the $\Delta$-unknotting number. -/
@[simp] theorem deltaUnknottingNumber_mirror (K : MarkovQuotient) :
    K.mirror.deltaUnknottingNumber = K.deltaUnknottingNumber := by
  rw [deltaUnknottingNumber_def, ← mirror_unknot, edist_mirror]; rfl

/-- A single $\Delta$-move changes the $\Delta$-unknotting number by at most `1`. -/
theorem IsDeltaMove.deltaUnknottingNumber_le {K L : MarkovQuotient} (h : IsDeltaMove K L) :
    K.deltaUnknottingNumber ≤ L.deltaUnknottingNumber + 1 :=
  SimpleGraph.edist_triangle.trans <|
    (add_le_add (edist_le_one_of_isDeltaMove h) le_rfl).trans_eq (add_comm _ _)

private theorem componentCount_eq_of_reachable {K L : MarkovQuotient}
    (h : deltaMoveGraph.Reachable K L) : K.componentCount = L.componentCount := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ hadj ih => exact ih.trans hadj.2.componentCount_eq

/-- Any Markov class with finite $\Delta$-unknotting number is a knot. -/
theorem isKnot_of_deltaUnknottingNumber_ne_top {K : MarkovQuotient}
    (h : K.deltaUnknottingNumber ≠ ⊤) : K.IsKnot := by
  rw [isKnot_iff, componentCount_eq_of_reachable (SimpleGraph.reachable_of_edist_ne_top h),
    componentCount_unknot]

end MarkovQuotient

namespace MarkovBraid

/-- The **$\Delta$-unknotting number** of a Markov braid, defined on its Markov class. -/
noncomputable def deltaUnknottingNumber (β : MarkovBraid) : ℕ∞ :=
  (toMarkovQuotient β).deltaUnknottingNumber

/-- Defining equation for `MarkovBraid.deltaUnknottingNumber`. -/
theorem deltaUnknottingNumber_def (β : MarkovBraid) :
    deltaUnknottingNumber β = (toMarkovQuotient β).deltaUnknottingNumber := (rfl)
end MarkovBraid

namespace MarkovEquiv

/-- Markov-equivalent braids have the same $\Delta$-unknotting number. -/
theorem deltaUnknottingNumber_eq {β γ : MarkovBraid}
    (h : MarkovEquiv β γ) :
    MarkovBraid.deltaUnknottingNumber β = MarkovBraid.deltaUnknottingNumber γ := by
  rw [MarkovBraid.deltaUnknottingNumber_def, MarkovBraid.deltaUnknottingNumber_def,
    MarkovBraid.toMarkovQuotient_eq_iff.mpr h]

end MarkovEquiv

namespace MarkovBraid
open TauCeti.MarkovBraid
/-- The one-strand trivial braid has $\Delta$-unknotting number `0`. -/
@[simp] theorem deltaUnknottingNumber_unknot :
    deltaUnknottingNumber ⟨0, 1⟩ = 0 :=
  MarkovQuotient.deltaUnknottingNumber_unknot

/-- A Markov braid has $\Delta$-unknotting number `0` iff it is Markov equivalent to the unknot. -/
@[simp] theorem deltaUnknottingNumber_eq_zero_iff {β : MarkovBraid} :
    deltaUnknottingNumber β = 0 ↔ MarkovEquiv β ⟨0, 1⟩ := by
  rw [deltaUnknottingNumber_def, MarkovQuotient.deltaUnknottingNumber_eq_zero_iff,
    MarkovQuotient.unknot_def, toMarkovQuotient_eq_iff]

/-- Mirror reflection preserves the $\Delta$-unknotting number of a Markov braid. -/
@[simp] theorem deltaUnknottingNumber_mirror (β : MarkovBraid) :
    deltaUnknottingNumber β.mirror = deltaUnknottingNumber β := by
  rw [deltaUnknottingNumber_def, deltaUnknottingNumber_def,
    ← MarkovQuotient.mirror_toMarkovQuotient, MarkovQuotient.deltaUnknottingNumber_mirror]

/-- Any Markov braid with finite $\Delta$-unknotting number presents a knot. -/
theorem isKnot_of_deltaUnknottingNumber_ne_top {β : MarkovBraid}
    (h : deltaUnknottingNumber β ≠ ⊤) : β.IsKnot :=
  (MarkovQuotient.isKnot_toMarkovQuotient β).mp
    (MarkovQuotient.isKnot_of_deltaUnknottingNumber_ne_top h)

end MarkovBraid

/-! ### Section 2: Okada's Lower Bound (`|a₂(K)| ≤ u_Δ(K)`) -/

namespace MarkovBraid
open TauCeti.MarkovBraid

/-- The constant term of the Conway polynomial is `1` for knots and `0` otherwise. -/
theorem coeff_zero_conwayPolynomial_eq (β : MarkovBraid) :
    β.conwayPolynomial.coeff 0 = if β.componentCount = 1 then 1 else 0 := by
  refine congrFun (eq_of_skein (R := ℤ) (M := ℤ) 1 0 0
    (F := fun γ ↦ γ.conwayPolynomial.coeff 0) (G := fun γ ↦ if γ.componentCount = 1 then 1 else 0)
    (fun _ _ h ↦ congrArg (fun p ↦ p.coeff 0) h.conwayPolynomial_eq)
    (fun _ _ h ↦ by simp only [h.componentCount_eq])
    (fun n c i ↦ by
      simpa [Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero] using
        congrArg (fun p ↦ p.coeff 0) (conwayPolynomial_skein 1 c i))
    (fun n c i ↦ by
      have hcc : (⟨n, sigma (n := n + 1) i * c⟩ : MarkovBraid).componentCount =
          (⟨n, (sigma (n := n + 1) i)⁻¹ * c⟩ : MarkovBraid).componentCount := by
        simp only [componentCount_eq_orbitCount, map_mul, map_inv, permHom_sigma,
          inv_eq_of_mul_eq_one_right (transposition_mul_self (n := n + 1) i)]
      simp [hcc])
    (fun n b ↦ by simp) (fun n b ↦ by simp [(componentCount_pos ⟨n, b⟩).ne']) (by simp)) β

/-- **Okada's 1-step Conway polynomial identity**: exchanging
$\sigma_i^\varepsilon \sigma_{i+1}^{-\varepsilon} \sigma_i^\varepsilon$ and
$\sigma_{i+1}^\varepsilon \sigma_i^{-\varepsilon} \sigma_{i+1}^\varepsilon$ changes the Conway
polynomial by $X^2 (\nabla(b \sigma_i^\varepsilon c) - \nabla(b \sigma_{i+1}^\varepsilon c))$. -/
theorem conwayPolynomial_deltaStep_sub {n : ℕ} (b c : BraidGroup (n + 3)) (i : Fin (n + 1))
    (ε : ℤˣ) :
    conwayPolynomial ⟨n + 2, b * (sigma i.succ ^ (ε : ℤ) * sigma i.castSucc ^ (-(ε : ℤ)) *
        sigma i.succ ^ (ε : ℤ)) * c⟩ -
      conwayPolynomial ⟨n + 2, b * (sigma i.castSucc ^ (ε : ℤ) * sigma i.succ ^ (-(ε : ℤ)) *
        sigma i.castSucc ^ (ε : ℤ)) * c⟩ =
    Polynomial.X ^ 2 *
      (conwayPolynomial ⟨n + 2, b * sigma i.castSucc ^ (ε : ℤ) * c⟩ -
        conwayPolynomial ⟨n + 2, b * sigma i.succ ^ (ε : ℤ) * c⟩) := by
  let x : BraidGroup (n + 3) := sigma i.castSucc
  let y : BraidGroup (n + 3) := sigma i.succ
  have hb : x * y * x = y * x * y := sigma_braid (Or.inl rfl)
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [Units.val_one, zpow_one, zpow_neg_one]
    have h1 := conwayPolynomial_skein (b * x) (x * c) i.succ
    have h2 := conwayPolynomial_skein (b * y) (y * c) i.castSucc
    have h3 := conwayPolynomial_skein b (x * c) i.castSucc
    have h4 := conwayPolynomial_skein b (y * c) i.succ
    rw [show b * x * y * (x * c) = b * y * x * (y * c) by
        calc _ = b * (x * y * x) * c := by group
          _ = _ := by rw [hb]; group,
      show b * x * y⁻¹ * (x * c) = b * (x * y⁻¹ * x) * c by group] at h1
    rw [show b * y * x⁻¹ * (y * c) = b * (y * x⁻¹ * y) * c by group] at h2
    rw [show b * x⁻¹ * (x * c) = b * c by group, show b * (x * c) = b * x * c by group] at h3
    rw [show b * y⁻¹ * (y * c) = b * c by group, show b * (y * c) = b * y * c by group] at h4
    linear_combination h1 - h2 + Polynomial.X * (h3 - h4)
  · simp only [Units.val_neg, Units.val_one, neg_neg, zpow_one, zpow_neg_one]
    have hbi : x⁻¹ * y⁻¹ * x⁻¹ = y⁻¹ * x⁻¹ * y⁻¹ := by
      simpa only [mul_inv_rev, mul_assoc] using congrArg Inv.inv hb
    have h1 := conwayPolynomial_skein (b * x⁻¹) (x⁻¹ * c) i.succ
    have h2 := conwayPolynomial_skein (b * y⁻¹) (y⁻¹ * c) i.castSucc
    have h3 := conwayPolynomial_skein b (x⁻¹ * c) i.castSucc
    have h4 := conwayPolynomial_skein b (y⁻¹ * c) i.succ
    rw [show b * x⁻¹ * y⁻¹ * (x⁻¹ * c) = b * y⁻¹ * x⁻¹ * (y⁻¹ * c) by
        calc _ = b * (x⁻¹ * y⁻¹ * x⁻¹) * c := by group
          _ = _ := by rw [hbi]; group,
      show b * x⁻¹ * y * (x⁻¹ * c) = b * (x⁻¹ * y * x⁻¹) * c by group] at h1
    rw [show b * y⁻¹ * x * (y⁻¹ * c) = b * (y⁻¹ * x * y⁻¹) * c by group] at h2
    rw [show b * x * (x⁻¹ * c) = b * c by group, show b * (x⁻¹ * c) = b * x⁻¹ * c by group] at h3
    rw [show b * y * (y⁻¹ * c) = b * c by group, show b * (y⁻¹ * c) = b * y⁻¹ * c by group] at h4
    linear_combination h2 - h1 + Polynomial.X * (h3 - h4)

/-- A single $\Delta$-step changes the second Conway coefficient $a_2$ by at most `1`. -/
theorem IsDeltaStep.natAbs_coeff_two_conwayPolynomial_sub_le_one {β γ : MarkovBraid}
    (h : IsDeltaStep β γ) :
    (β.conwayPolynomial.coeff 2 - γ.conwayPolynomial.coeff 2).natAbs ≤ 1 := by
  obtain ⟨n, b, c, i, ε, hdir⟩ := h
  have hc := congrArg (fun p ↦ p.coeff 2) (conwayPolynomial_deltaStep_sub b c i ε)
  simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', le_rfl, ↓reduceIte, Nat.sub_self,
    coeff_zero_conwayPolynomial_eq] at hc
  rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [← Int.natAbs_neg, neg_sub, hc]; split_ifs <;> decide
  · rw [hc]; split_ifs <;> decide

end MarkovBraid

namespace MarkovQuotient

/-- A single $\Delta$-move changes the second Conway coefficient $a_2$ by at most `1`. -/
theorem IsDeltaMove.natAbs_coeff_two_conwayPolynomial_sub_le_one {K L : MarkovQuotient}
    (h : IsDeltaMove K L) :
    (K.conwayPolynomial.coeff 2 - L.conwayPolynomial.coeff 2).natAbs ≤ 1 := by
  obtain ⟨β, γ, hstep, rfl, rfl⟩ := h; exact hstep.natAbs_coeff_two_conwayPolynomial_sub_le_one

private theorem natAbs_coeff_two_sub_le_walk_length {K L : MarkovQuotient}
    (w : deltaMoveGraph.Walk K L) :
    (K.conwayPolynomial.coeff 2 - L.conwayPolynomial.coeff 2).natAbs ≤ w.length := by
  induction w with
  | nil => simp
  | @cons u v z hadj w ih =>
    have h1 := hadj.2.natAbs_coeff_two_conwayPolynomial_sub_le_one
    have h2 := Int.natAbs_add_le (u.conwayPolynomial.coeff 2 - v.conwayPolynomial.coeff 2)
      (v.conwayPolynomial.coeff 2 - z.conwayPolynomial.coeff 2)
    rw [sub_add_sub_cancel] at h2; simp only [SimpleGraph.Walk.length_cons]; omega

/-- **Okada's distance lower bound**: $|a_2(K) - a_2(L)| \le d_\Delta(K, L)$. -/
theorem natAbs_coeff_two_conwayPolynomial_sub_le_edist (K L : MarkovQuotient) :
    ((K.conwayPolynomial.coeff 2 - L.conwayPolynomial.coeff 2).natAbs : ℕ∞) ≤
      deltaMoveGraph.edist K L :=
  le_iInf fun w ↦ Nat.cast_le.mpr (natAbs_coeff_two_sub_le_walk_length w)

/-- **Okada's lower bound on $\Delta$-unknotting number**: $|a_2(K)| \le u_\Delta(K)$. -/
theorem natAbs_coeff_two_conwayPolynomial_le_deltaUnknottingNumber (K : MarkovQuotient) :
    ((K.conwayPolynomial.coeff 2).natAbs : ℕ∞) ≤ K.deltaUnknottingNumber := by
  simpa [deltaUnknottingNumber_def, conwayPolynomial_unknot, Polynomial.coeff_one] using
    natAbs_coeff_two_conwayPolynomial_sub_le_edist K unknot

end MarkovQuotient

namespace MarkovBraid
open TauCeti.MarkovBraid

/-- **Okada's lower bound on `MarkovBraid`**: $|a_2(\beta)| \le u_\Delta(\beta)$. -/
theorem natAbs_coeff_two_conwayPolynomial_le_deltaUnknottingNumber (β : MarkovBraid) :
    ((β.conwayPolynomial.coeff 2).natAbs : ℕ∞) ≤ deltaUnknottingNumber β :=
  MarkovQuotient.natAbs_coeff_two_conwayPolynomial_le_deltaUnknottingNumber (toMarkovQuotient β)

/-- Exact evaluation: the right-handed trefoil has $\Delta$-unknotting number `1`. -/
@[simp] theorem deltaUnknottingNumber_trefoil :
    deltaUnknottingNumber ⟨1, sigma (0 : Fin 1) ^ 3⟩ = 1 := by
  refine le_antisymm (MarkovQuotient.edist_le_one_of_isDeltaMove
    MarkovQuotient.isDeltaMove_trefoil_unknot) ?_
  have h := natAbs_coeff_two_conwayPolynomial_le_deltaUnknottingNumber ⟨1, sigma (0 : Fin 1) ^ 3⟩
  rw [conwayPolynomial_sigma_pow_three] at h
  have hc : ((1 + Polynomial.X ^ 2 : ℤ[X]).coeff 2).natAbs = 1 := by simp [Polynomial.coeff_one]
  rwa [hc, Nat.cast_one] at h

end MarkovBraid

/-! ### Section 3: Algebraic Clasp-Pushing Lemma (`edist_mul_sigma_sq_le`) -/

namespace BraidGroup

private theorem sigma_eq_sigmaNat {n : ℕ} (i : Fin (n - 1)) : sigma i = sigmaNat n i.val :=
  (sigmaNat_eq_sigma i.isLt).symm

private theorem commute_sigmaNat_ascSweep_of_lt {n r i len : ℕ} (h : r + 1 < i) :
    Commute (sigmaNat n r) (ascSweep n i len) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [ascSweep_succ]; exact ih.mul_right (sigmaNat_mul_sigmaNat_comm (Or.inl (by omega)))

private theorem commute_sigmaNat_ascSweep_of_gt {n r i len : ℕ} (h : i + len < r) :
    Commute (sigmaNat n r) (ascSweep n i len) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [ascSweep_succ]
    exact (ih (by omega)).mul_right (sigmaNat_mul_sigmaNat_comm (Or.inr (by omega)))

private theorem sigmaNat_succ_mul_ascSweep {n i len r : ℕ} (hir : i ≤ r) (hr : r + 1 < i + len)
    (hn : i + len ≤ n - 1) :
    sigmaNat n (r + 1) * ascSweep n i len = ascSweep n i len * sigmaNat n r := by
  let L := ascSweep n i (r - i); let R := ascSweep n (r + 2) (i + len - (r + 2))
  have hsplit : ascSweep n i len = L * (sigmaNat n r * sigmaNat n (r + 1)) * R := by
    have h2 : ascSweep n r 2 = sigmaNat n r * sigmaNat n (r + 1) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ascSweep_succ, ascSweep_one]
    conv_lhs =>
      rw [show len = (r - i) + 2 + (i + len - (r + 2)) by omega, ascSweep_add, ascSweep_add]
    rw [show i + (r - i) = r by omega, show i + (r - i + 2) = r + 2 by omega, h2]
  have hL : Commute (sigmaNat n (r + 1)) L := commute_sigmaNat_ascSweep_of_gt (by omega)
  have hR : Commute (sigmaNat n r) R := commute_sigmaNat_ascSweep_of_lt (by omega)
  have hb : sigmaNat n (r + 1) * sigmaNat n r * sigmaNat n (r + 1) =
      sigmaNat n r * sigmaNat n (r + 1) * sigmaNat n r := (sigmaNat_braid (by omega)).symm
  rw [hsplit]
  calc _ = (sigmaNat n (r + 1) * L) * (sigmaNat n r * sigmaNat n (r + 1)) * R := by group
    _ = L * (sigmaNat n (r + 1) * sigmaNat n r * sigmaNat n (r + 1)) * R := by rw [hL.eq]; group
    _ = L * (sigmaNat n r * sigmaNat n (r + 1)) * (sigmaNat n r * R) := by rw [hb]; group
    _ = _ := by rw [hR.eq]; group

/-- The **top clasp braid** $A_p := \mathrm{ascSweep}(m + 2, p, m - p) \cdot \sigma_m^2 \cdot
\mathrm{ascSweep}(m + 2, p, m - p)^{-1} \in B_{m+2}$ linking strand `p` with the added top strand
`m + 1`. -/
def claspTop (m : ℕ) (p : Fin (m + 1)) : BraidGroup (m + 2) :=
  ascSweep (m + 2) p.val (m - p.val) * sigma (Fin.last m) ^ 2 *
    (ascSweep (m + 2) p.val (m - p.val))⁻¹

/-- Defining equation for `BraidGroup.claspTop`. -/
theorem claspTop_def (m : ℕ) (p : Fin (m + 1)) :
    claspTop m p =
      ascSweep (m + 2) p.val (m - p.val) * sigma (Fin.last m) ^ 2 *
        (ascSweep (m + 2) p.val (m - p.val))⁻¹ := (rfl)

/-- At the topmost original strand `Fin.last m`, the top clasp is simply $\sigma_m^2$. -/
@[simp] theorem claspTop_last (m : ℕ) : claspTop m (Fin.last m) = sigma (Fin.last m) ^ 2 := by
  simp [claspTop_def]

/-- Conjugating `claspTop m r.succ` by `sigma r.castSucc` yields `claspTop m r.castSucc`. -/
theorem sigma_mul_claspTop_succ_mul_inv {m : ℕ} (r : Fin m) :
    sigma (n := m + 2) r.castSucc * claspTop m r.succ * (sigma (n := m + 2) r.castSucc)⁻¹ =
      claspTop m r.castSucc := by
  have hsw : ascSweep (m + 2) r.val (m - r.val) =
      sigma (n := m + 2) r.castSucc * ascSweep (m + 2) (r.val + 1) (m - (r.val + 1)) := by
    rw [show m - r.val = 1 + (m - (r.val + 1)) by have := r.isLt; omega, ascSweep_add,
      ascSweep_one, sigmaNat_eq_sigma (by have := r.isLt; omega)]; rfl
  simp only [claspTop_def, Fin.val_castSucc, Fin.val_succ, hsw, mul_inv_rev]; group

/-- Conjugating `claspTop m r.castSucc` by `(sigma r.castSucc)⁻¹` yields `claspTop m r.succ`. -/
theorem sigma_inv_mul_claspTop_castSucc_mul {m : ℕ} (r : Fin m) :
    (sigma (n := m + 2) r.castSucc)⁻¹ * claspTop m r.castSucc * sigma (n := m + 2) r.castSucc =
      claspTop m r.succ := by rw [← sigma_mul_claspTop_succ_mul_inv r]; group

/-- A generator below `p - 1` commutes with `claspTop m p`. -/
theorem commute_sigma_claspTop_of_lt {m : ℕ} {r : Fin m} {p : Fin (m + 1)}
    (h : r.val + 1 < p.val) : Commute (sigma (n := m + 2) r.castSucc) (claspTop m p) := by
  have h1 : Commute (sigma (n := m + 2) r.castSucc) (ascSweep (m + 2) p.val (m - p.val)) := by
    rw [sigma_eq_sigmaNat]; exact commute_sigmaNat_ascSweep_of_lt (by simpa using h)
  have h2 : Commute (sigma (n := m + 2) r.castSucc) (sigma (Fin.last m) ^ 2) :=
    Commute.pow_right (sigma_mul_sigma_comm (Or.inl (by simp; have := p.isLt; omega))) 2
  rw [claspTop_def]; exact (h1.mul_right h2).mul_right h1.inv_right

/-- A generator strictly above `p` commutes with `claspTop m p`. -/
theorem commute_sigma_claspTop_of_gt {m : ℕ} {r : Fin m} {p : Fin (m + 1)}
    (h : p.val < r.val) : Commute (sigma (n := m + 2) r.castSucc) (claspTop m p) := by
  let s : BraidGroup (m + 2) := ascSweep (m + 2) p.val (m - p.val)
  have hslide :
      sigma (n := m + 2) r.castSucc * s = s * sigma (n := m + 2) ⟨r.val - 1, by omega⟩ := by
    have hs := sigmaNat_succ_mul_ascSweep (n := m + 2) (i := p.val) (len := m - p.val)
      (r := r.val - 1) (by omega) (by have := r.isLt; omega) (by have := p.isLt; omega)
    rw [sigmaNat_eq_sigma (by have := r.isLt; omega),
      sigmaNat_eq_sigma (by have := r.isLt; omega)] at hs
    rwa [show (⟨r.val - 1 + 1, by have := r.isLt; omega⟩ : Fin (m + 2 - 1)) = r.castSucc from
      Fin.ext (by simp; omega)] at hs
  have hslide_inv : sigma (n := m + 2) ⟨r.val - 1, by omega⟩ * s⁻¹ = s⁻¹ * sigma r.castSucc :=
    calc _ = s⁻¹ * (s * sigma ⟨r.val - 1, by omega⟩) * s⁻¹ := by group
      _ = _ := by rw [← hslide]; group
  have hcomm : Commute (sigma (n := m + 2) ⟨r.val - 1, by omega⟩) (sigma (Fin.last m) ^ 2) :=
    Commute.pow_right (sigma_mul_sigma_comm (Or.inl (by simp; have := r.isLt; omega))) 2
  rw [Commute, SemiconjBy, claspTop_def]
  change sigma r.castSucc * (s * sigma (Fin.last m) ^ 2 * s⁻¹) =
    s * sigma (Fin.last m) ^ 2 * s⁻¹ * sigma r.castSucc
  calc _ = (sigma r.castSucc * s) * sigma (Fin.last m) ^ 2 * s⁻¹ := by group
    _ = s * (sigma ⟨r.val - 1, by omega⟩ * sigma (Fin.last m) ^ 2) * s⁻¹ := by rw [hslide]; group
    _ = s * sigma (Fin.last m) ^ 2 * (sigma ⟨r.val - 1, by omega⟩ * s⁻¹) := by
          rw [hcomm.eq]; group
    _ = _ := by rw [hslide_inv]; group

end BraidGroup

/-! #### Algebraic helpers for fundamental clasp-flips, pushing, and pivot stabilization -/

private theorem braid_conj_sq {G : Type*} [Group G] {a b : G} (h : a * b * a = b * a * b) :
    a * b ^ 2 * a⁻¹ = b⁻¹ * a ^ 2 * b := by
  have h1 : b * a * b ^ 2 = a ^ 2 * b * a :=
    calc b * a * b ^ 2 = (b * a * b) * b := by rw [sq]; group
      _ = (a * b * a) * b := congrArg (· * b) h.symm
      _ = a * (b * a * b) := by group
      _ = a * (a * b * a) := congrArg (a * ·) h.symm
      _ = a ^ 2 * b * a := by rw [sq]; group
  calc a * b ^ 2 * a⁻¹ = b⁻¹ * (b * a * b ^ 2) * a⁻¹ := by group
    _ = b⁻¹ * a ^ 2 * b := by rw [h1]; group

private theorem braid_conj_sq_left {n : ℕ} (k : Fin (n + 1)) :
    sigma (n := n + 3) k.castSucc * sigma k.succ ^ 2 * (sigma k.castSucc)⁻¹ =
      (sigma k.succ)⁻¹ * sigma k.castSucc ^ 2 * sigma k.succ :=
  braid_conj_sq (sigma_braid (Or.inl rfl))

private theorem braid_conj_sq_right {n : ℕ} (k : Fin (n + 1)) :
    (sigma (n := n + 3) k.castSucc)⁻¹ * sigma k.succ ^ 2 * sigma k.castSucc =
      sigma k.succ * sigma k.castSucc ^ 2 * (sigma k.succ)⁻¹ :=
  (braid_conj_sq (sigma_braid (Or.inr rfl))).symm

private theorem isDeltaStep_claspFlip {n : ℕ} (k : Fin (n + 1)) :
    MarkovBraid.IsDeltaStep
      ⟨n + 2, (sigma (n := n + 3) k.castSucc)⁻¹ * sigma k.succ ^ 2 * sigma k.castSucc⟩
      ⟨n + 2, sigma (n := n + 3) k.castSucc * sigma k.succ ^ 2 * (sigma k.castSucc)⁻¹⟩ := by
  let x : BraidGroup (n + 3) := sigma k.castSucc; let y : BraidGroup (n + 3) := sigma k.succ
  have hb : x * y * x = y * x * y := sigma_braid (Or.inl rfl)
  refine ⟨n, x * y, y⁻¹, k, 1, Or.inl ⟨?_, ?_⟩⟩ <;>
    simp only [Units.val_one, zpow_one, zpow_neg_one]
  · refine congrArg (MarkovBraid.mk (n + 2)) ?_
    calc x⁻¹ * y ^ 2 * x = y * x ^ 2 * y⁻¹ := braid_conj_sq_right k
      _ = (x * y * x) * y⁻¹ * x * y⁻¹ := by rw [hb, sq]; group
      _ = _ := by dsimp only [x, y]; group
  · exact congrArg (MarkovBraid.mk (n + 2)) (by dsimp only [x, y]; rw [sq]; group)

private theorem claspTop_eq_inv_ascSweep_mul_sigma_sq {m : ℕ} (p : Fin (m + 1)) :
    claspTop m p = (ascSweep (m + 2) (p.val + 1) (m - p.val))⁻¹ * sigma p ^ 2 *
      ascSweep (m + 2) (p.val + 1) (m - p.val) := by
  rcases p with ⟨j, hj⟩
  suffices h : ∀ d j (hj : j < m + 1), m - j = d →
      claspTop m ⟨j, hj⟩ = (ascSweep (m + 2) (j + 1) (m - j))⁻¹ * sigma ⟨j, hj⟩ ^ 2 *
        ascSweep (m + 2) (j + 1) (m - j) from h (m - j) j hj rfl
  intro d; induction d with
  | zero =>
    intro j hj hmj; rcases (show j = m by omega) with rfl
    rw [show (⟨j, hj⟩ : Fin (j + 1)) = Fin.last j from rfl, claspTop_last, Nat.sub_self,
      ascSweep_zero]; simp
  | succ d ih =>
    intro j hj hmj; have hjm : j < m := by omega
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    let r : Fin (n + 1) := ⟨j, hjm⟩
    let s : BraidGroup (n + 3) := ascSweep (n + 3) (j + 2) (n + 1 - (j + 1))
    have hrc : r.castSucc = ⟨j, hj⟩ := rfl
    have hstep : claspTop (n + 1) ⟨j, hj⟩ =
        sigma r.castSucc * claspTop (n + 1) ⟨j + 1, by omega⟩ * (sigma r.castSucc)⁻¹ :=
      (sigma_mul_claspTop_succ_mul_inv r).symm
    have hprev : claspTop (n + 1) ⟨j + 1, by omega⟩ = s⁻¹ * sigma r.succ ^ 2 * s :=
      ih (j + 1) (by omega) (by omega)
    have hcomm : Commute (sigma (n := n + 3) r.castSucc) s := by
      rw [sigma_eq_sigmaNat]; exact commute_sigmaNat_ascSweep_of_lt (by simp [r])
    have hsw : ascSweep (n + 3) (j + 1) (n + 1 - j) = sigma r.succ * s := by
      rw [show n + 1 - j = 1 + (n + 1 - (j + 1)) by omega, ascSweep_add, ascSweep_one,
        sigmaNat_eq_sigma (by omega)]; rfl
    rw [hstep, hprev, hsw, mul_inv_rev]
    calc _ = (sigma r.castSucc * s⁻¹) * sigma r.succ ^ 2 * (s * (sigma r.castSucc)⁻¹) := by group
      _ = s⁻¹ * (sigma r.castSucc * sigma r.succ ^ 2 * (sigma r.castSucc)⁻¹) * s := by
            rw [hcomm.inv_right.eq, hcomm.inv_left.symm.eq]; group
      _ = _ := by rw [braid_conj_sq_left r, hrc]; group

private theorem isDeltaStep_sigma_inv_mul_claspTop_succ {n : ℕ} (r : Fin (n + 1)) :
    MarkovBraid.IsDeltaStep
      ⟨n + 2, (sigma (n := n + 3) r.castSucc)⁻¹ * claspTop (n + 1) r.succ⟩
      ⟨n + 2, claspTop (n + 1) r.castSucc * (sigma (n := n + 3) r.castSucc)⁻¹⟩ := by
  let c : BraidGroup (n + 3) := (ascSweep (n + 3) (r.val + 2) (n + 1 - (r.val + 1)))⁻¹
  have hcl : claspTop (n + 1) r.succ = c * sigma r.succ ^ 2 * c⁻¹ := by
    simpa [c, Fin.val_succ, inv_inv] using claspTop_eq_inv_ascSweep_mul_sigma_sq r.succ
  have hcomm : Commute (sigma (n := n + 3) r.castSucc) c := by
    rw [sigma_eq_sigmaNat]; exact (commute_sigmaNat_ascSweep_of_lt (by simp)).inv_right
  have hbase := (isDeltaStep_claspFlip r).mul_left_right c (c⁻¹ * (sigma r.castSucc)⁻¹)
  rwa [show c * ((sigma r.castSucc)⁻¹ * sigma r.succ ^ 2 * sigma r.castSucc) *
        (c⁻¹ * (sigma r.castSucc)⁻¹) = (sigma r.castSucc)⁻¹ * claspTop (n + 1) r.succ by
      rw [hcl]; calc _ = (c * (sigma r.castSucc)⁻¹) * sigma r.succ ^ 2 *
          (sigma r.castSucc * c⁻¹) * (sigma r.castSucc)⁻¹ := by group
        _ = _ := by rw [hcomm.inv_left.symm.eq, hcomm.inv_right.eq]; group,
    show c * (sigma r.castSucc * sigma r.succ ^ 2 * (sigma r.castSucc)⁻¹) *
        (c⁻¹ * (sigma r.castSucc)⁻¹) = claspTop (n + 1) r.castSucc * (sigma r.castSucc)⁻¹ by
      rw [← sigma_mul_claspTop_succ_mul_inv r, hcl]
      calc _ = (c * sigma r.castSucc) * sigma r.succ ^ 2 *
          ((sigma r.castSucc)⁻¹ * c⁻¹) * (sigma r.castSucc)⁻¹ := by group
        _ = _ := by rw [hcomm.symm.eq, hcomm.inv_left.inv_right.eq]; group] at hbase

private theorem isDeltaStep_sigma_mul_claspTop_castSucc {n : ℕ} (r : Fin (n + 1)) :
    MarkovBraid.IsDeltaStep
      ⟨n + 2, sigma (n := n + 3) r.castSucc * claspTop (n + 1) r.castSucc⟩
      ⟨n + 2, claspTop (n + 1) r.succ * sigma (n := n + 3) r.castSucc⟩ := by
  have h' := (isDeltaStep_sigma_inv_mul_claspTop_succ r).symm.mul_left_right
    (sigma r.castSucc) (sigma r.castSucc)
  rwa [show sigma r.castSucc * (claspTop (n + 1) r.castSucc * (sigma r.castSucc)⁻¹) *
      sigma r.castSucc = sigma r.castSucc * claspTop (n + 1) r.castSucc by group,
    show sigma r.castSucc * ((sigma r.castSucc)⁻¹ * claspTop (n + 1) r.succ) *
      sigma r.castSucc = claspTop (n + 1) r.succ * sigma r.castSucc by group] at h'

namespace BraidWord
open TauCeti.BraidWord

/-- Cost (in $\Delta$-moves) of pushing the top clasp $A_p$ leftward across a braid word. -/
def pushCost {m : ℕ} : BraidWord (m + 1) → Fin (m + 1) → ℕ
  | [], _ => 0
  | (r, ε) :: t, p =>
    let q := permHom (m + 1) (toBraid (n := m + 1) t) p
    (if (ε = 1 ∧ r.val = q.val) ∨ (ε = -1 ∧ r.val + 1 = q.val) then 1 else 0) + pushCost t p

/-- Pushing cost across the empty word is `0`. -/
@[simp, grind =] theorem pushCost_nil {m : ℕ} (p : Fin (m + 1)) :
    pushCost ([] : BraidWord (m + 1)) p = 0 := (rfl)

/-- Recursive formula for `BraidWord.pushCost` on a cons word. -/
@[simp] theorem pushCost_cons {m : ℕ} (r : Fin m) (ε : ℤˣ) (t : BraidWord (m + 1))
    (p : Fin (m + 1)) :
    pushCost ((r, ε) :: t : BraidWord (m + 1)) p =
      (if (ε = 1 ∧ r.val = (permHom (m + 1) t.toBraid p).val) ∨
          (ε = -1 ∧ r.val + 1 = (permHom (m + 1) t.toBraid p).val) then 1 else 0) +
        pushCost t p := (rfl)

/-- Summing `pushCost α p` over all strands `p` equals the word length `α.length`. -/
theorem sum_pushCost {m : ℕ} (α : BraidWord (m + 1)) :
    ∑ p : Fin (m + 1), pushCost α p = α.length := by
  induction α with
  | nil => exact Finset.sum_eq_zero fun _ _ ↦ rfl
  | cons x t ih =>
    rcases x with ⟨r, ε⟩
    simp only [pushCost_cons, Finset.sum_add_distrib, ih, List.length_cons]
    let f : Fin (m + 1) → ℕ :=
      fun q ↦ if (ε = 1 ∧ r.val = q.val) ∨ (ε = -1 ∧ r.val + 1 = q.val) then 1 else 0
    have hreidx : ∑ p : Fin (m + 1), f (permHom (m + 1) (toBraid (n := m + 1) t) p) =
        ∑ q : Fin (m + 1), f q := Equiv.sum_comp _ f
    change (∑ p : Fin (m + 1), f (permHom (m + 1) (toBraid (n := m + 1) t) p)) + _ = _
    rw [hreidx]
    have h1 : ∑ q : Fin (m + 1), f q = 1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · simp [show ∀ q, f q = if q = r.castSucc then 1 else 0 from
          fun q ↦ by simp [f, Fin.ext_iff, eq_comm]]
      · simp [show ∀ q, f q = if q = r.succ then 1 else 0 from
          fun q ↦ by simp [f, Fin.ext_iff, eq_comm]]
    omega

end BraidWord

private theorem edist_push_letter {n : ℕ} (L R : BraidGroup (n + 3)) (r : Fin (n + 1)) (ε : ℤˣ)
    (q : Fin (n + 2)) :
    MarkovQuotient.deltaMoveGraph.edist
      (MarkovBraid.toMarkovQuotient
        ⟨n + 2, L * (sigma r.castSucc ^ (ε : ℤ) * claspTop (n + 1) q) * R⟩)
      (MarkovBraid.toMarkovQuotient
        ⟨n + 2, L * (claspTop (n + 1) (permHom (n + 2) (sigma r ^ (ε : ℤ)) q) *
          sigma r.castSucc ^ (ε : ℤ)) * R⟩) ≤
      ((if (ε = 1 ∧ r.val = q.val) ∨ (ε = -1 ∧ r.val + 1 = q.val) then 1 else 0 : ℕ) : ℕ∞) := by
  rw [MarkovBraid.permHom_sigma_zpow_unit (n := n + 1), transposition_eq_swap_castSucc_succ]
  by_cases h1 : q = r.castSucc
  · subst h1; rw [Equiv.swap_apply_left]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simp only [Units.val_one, zpow_one, Fin.val_castSucc, true_and, true_or, ↓reduceIte,
        Nat.cast_one]
      exact MarkovQuotient.edist_le_one_of_isDeltaMove
        ((isDeltaStep_sigma_mul_claspTop_castSucc r).mul_left_right L R).isDeltaMove
    · simp only [Units.val_neg, Units.val_one, zpow_neg_one]
      rw [show (sigma r.castSucc)⁻¹ * claspTop (n + 1) r.castSucc =
          claspTop (n + 1) r.succ * (sigma r.castSucc)⁻¹ by
        rw [← sigma_inv_mul_claspTop_castSucc_mul r]; group, SimpleGraph.edist_self]; exact bot_le
  · by_cases h2 : q = r.succ
    · subst h2; rw [Equiv.swap_apply_right]
      rcases Int.units_eq_one_or ε with rfl | rfl
      · simp only [Units.val_one, zpow_one]
        rw [show sigma r.castSucc * claspTop (n + 1) r.succ =
            claspTop (n + 1) r.castSucc * sigma r.castSucc by
          rw [← sigma_mul_claspTop_succ_mul_inv r]; group, SimpleGraph.edist_self]; exact bot_le
      · simp only [Units.val_neg, Units.val_one, zpow_neg_one, Fin.val_succ, true_and, or_true,
          ↓reduceIte, Nat.cast_one]
        exact MarkovQuotient.edist_le_one_of_isDeltaMove
          ((isDeltaStep_sigma_inv_mul_claspTop_succ r).mul_left_right L R).isDeltaMove
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hcomm : Commute (sigma (n := n + 3) r.castSucc) (claspTop (n + 1) q) :=
        if hlt : r.val + 1 < q.val then commute_sigma_claspTop_of_lt hlt
        else commute_sigma_claspTop_of_gt (by
          have : r.val ≠ q.val := fun h ↦ h1 (Fin.ext h.symm)
          have : r.val + 1 ≠ q.val := fun h ↦ h2 (Fin.ext h.symm); omega)
      rw [(hcomm.zpow_left (ε : ℤ)).eq, SimpleGraph.edist_self]; exact bot_le

private theorem edist_push_word {n : ℕ} (α : BraidWord (n + 2)) (p : Fin (n + 2))
    (L R : BraidGroup (n + 3)) :
    MarkovQuotient.deltaMoveGraph.edist
      (MarkovBraid.toMarkovQuotient ⟨n + 2, L * (strandIncl α.toBraid * claspTop (n + 1) p) * R⟩)
      (MarkovBraid.toMarkovQuotient
        ⟨n + 2, L * (claspTop (n + 1) (permHom (n + 2) α.toBraid p) * strandIncl α.toBraid) * R⟩) ≤
      (BraidWord.pushCost α p : ℕ∞) := by
  induction α generalizing L R with
  | nil =>
    rw [BraidWord.toBraid_nil, map_one, one_mul, mul_one, map_one, Equiv.Perm.one_apply,
      SimpleGraph.edist_self]; exact bot_le
  | cons x t ih =>
    rcases x with ⟨r, ε⟩
    let t' : BraidWord (n + 2) := t; let w' : BraidWord (n + 2) := (r, ε) :: t'
    let q : Fin (n + 2) := permHom (n + 2) t'.toBraid p
    have hstep1 := ih (L * sigma r.castSucc ^ (ε : ℤ)) R
    have hstep2 := edist_push_letter L (strandIncl t'.toBraid * R) r ε q
    rw [show L * (sigma r.castSucc ^ (ε : ℤ) * claspTop (n + 1) q) * (strandIncl t'.toBraid * R) =
        (L * sigma r.castSucc ^ (ε : ℤ)) * (claspTop (n + 1) q * strandIncl t'.toBraid) * R by
          group,
      show L * (claspTop (n + 1) (permHom (n + 2) (sigma r ^ (ε : ℤ)) q) *
          sigma r.castSucc ^ (ε : ℤ)) * (strandIncl t'.toBraid * R) =
        L * (claspTop (n + 1) (permHom (n + 2) w'.toBraid p) * strandIncl w'.toBraid) * R by
          simp only [w', q, BraidWord.toBraid_cons, map_mul, map_zpow, strandIncl_sigma,
            Equiv.Perm.mul_apply]; group] at hstep2
    change MarkovQuotient.deltaMoveGraph.edist
      (MarkovBraid.toMarkovQuotient ⟨n + 2, L * (strandIncl w'.toBraid * claspTop (n + 1) p) * R⟩)
      (MarkovBraid.toMarkovQuotient
        ⟨n + 2, L * (claspTop (n + 1) (permHom (n + 2) w'.toBraid p) * strandIncl w'.toBraid) *
          R⟩) ≤
      (BraidWord.pushCost w' p : ℕ∞)
    rw [show L * (strandIncl w'.toBraid * claspTop (n + 1) p) * R =
      (L * sigma r.castSucc ^ (ε : ℤ)) * (strandIncl t'.toBraid * claspTop (n + 1) p) * R by
        simp only [w', BraidWord.toBraid_cons, map_mul, map_zpow, strandIncl_sigma]; group]
    let U : MarkovQuotient := MarkovBraid.toMarkovQuotient
      ⟨n + 2, (L * sigma r.castSucc ^ (ε : ℤ)) * (strandIncl t'.toBraid * claspTop (n + 1) p) * R⟩
    let V : MarkovQuotient := MarkovBraid.toMarkovQuotient
      ⟨n + 2, (L * sigma r.castSucc ^ (ε : ℤ)) * (claspTop (n + 1) q * strandIncl t'.toBraid) * R⟩
    let W : MarkovQuotient := MarkovBraid.toMarkovQuotient
      ⟨n + 2, L * (claspTop (n + 1) (permHom (n + 2) w'.toBraid p) * strandIncl w'.toBraid) * R⟩
    have htri : MarkovQuotient.deltaMoveGraph.edist U W ≤
        MarkovQuotient.deltaMoveGraph.edist U V + MarkovQuotient.deltaMoveGraph.edist V W :=
      SimpleGraph.edist_triangle
    refine htri.trans ((add_le_add hstep1 hstep2).trans_eq ?_)
    rw [show BraidWord.pushCost w' p = _ from BraidWord.pushCost_cons r ε t' p, Nat.cast_add,
      add_comm]; rfl

private theorem ascSweep_inv_mul_sigma_inv_mul_ascSweep {m : ℕ} (k : ℕ) (hk : k < m) :
    (ascSweep (m + 1) (k + 1) (m - 1 - k))⁻¹ * (sigma (n := m + 1) ⟨k, hk⟩)⁻¹ *
        ascSweep (m + 1) (k + 1) (m - 1 - k) =
      ascSweep (m + 1) k (m - 1 - k) * (sigma (n := m + 1) ⟨m - 1, by omega⟩)⁻¹ *
        (ascSweep (m + 1) k (m - 1 - k))⁻¹ := by
  suffices h : ∀ d k (hk : k < m), m - 1 - k = d →
      (ascSweep (m + 1) (k + 1) (m - 1 - k))⁻¹ * (sigma (n := m + 1) ⟨k, hk⟩)⁻¹ *
          ascSweep (m + 1) (k + 1) (m - 1 - k) =
        ascSweep (m + 1) k (m - 1 - k) * (sigma (n := m + 1) ⟨m - 1, by omega⟩)⁻¹ *
          (ascSweep (m + 1) k (m - 1 - k))⁻¹ from h (m - 1 - k) k hk rfl
  intro d; induction d with
  | zero =>
    intro k hk hd; have hkm : k = m - 1 := by omega
    subst hkm; rw [hd, ascSweep_zero]; simp
  | succ d ih =>
    intro k hk hd; have hk1 : k + 1 < m := by omega
    have hlen : m - 1 - k = 1 + (m - 1 - (k + 1)) := by omega
    let s : BraidGroup (m + 1) := ascSweep (m + 1) (k + 2) (m - 1 - (k + 1))
    let a : BraidGroup (m + 1) := sigma ⟨k, hk⟩; let b : BraidGroup (m + 1) := sigma ⟨k + 1, hk1⟩
    have hswR : ascSweep (m + 1) (k + 1) (m - 1 - k) = b * s := by
      rw [hlen, ascSweep_add, ascSweep_one, sigmaNat_eq_sigma (by omega)]
    have hswL : ascSweep (m + 1) k (m - 1 - k) = a * ascSweep (m + 1) (k + 1) (m - 1 - (k + 1)) :=
      by rw [hlen, ascSweep_add, ascSweep_one, sigmaNat_eq_sigma (by omega)]
    have hcomm : Commute a s := by
      dsimp only [a]; rw [sigma_eq_sigmaNat]; exact commute_sigmaNat_ascSweep_of_lt (by simp)
    have hb : a * b * a = b * a * b := sigma_braid (Or.inl rfl)
    have hinv_b : b⁻¹ * a⁻¹ * b = a * b⁻¹ * a⁻¹ := by
      calc _ = b⁻¹ * a⁻¹ * (b * a * b) * b⁻¹ * a⁻¹ := by group
        _ = _ := by rw [← hb]; group
    rw [hswR, mul_inv_rev, hswL, mul_inv_rev]; change s⁻¹ * b⁻¹ * a⁻¹ * (b * s) = _
    calc _ = s⁻¹ * (a * b⁻¹ * a⁻¹) * s := by rw [← hinv_b]; group
      _ = (s⁻¹ * a) * b⁻¹ * (a⁻¹ * s) := by group
      _ = a * (s⁻¹ * b⁻¹ * s) * a⁻¹ := by rw [hcomm.inv_right.symm.eq, hcomm.inv_left.eq]; group
      _ = _ := by rw [ih (k + 1) hk1 (by omega)]; group

private def pivotE {n : ℕ} (q : Fin (n + 2)) (ε : ℤˣ) : BraidGroup (n + 3) :=
  strandIncl (ascSweep (n + 2) q.val (n + 1 - q.val)) * sigma (Fin.last (n + 1)) ^ (ε : ℤ) *
    (strandIncl (ascSweep (n + 2) q.val (n + 1 - q.val)))⁻¹

private theorem markovEquiv_mul_pivotE {n : ℕ} (b : BraidGroup (n + 2)) (q : Fin (n + 2))
    (ε : ℤˣ) : MarkovEquiv ⟨n + 2, strandIncl b * pivotE q ε⟩ ⟨n + 1, b⟩ := by
  let u : BraidGroup (n + 2) := ascSweep (n + 2) q.val (n + 1 - q.val)
  have hc1 := (IsMarkovMove.conj (strandIncl b * pivotE q ε) (strandIncl u)⁻¹).markovEquiv
  rw [show (strandIncl u)⁻¹ * (strandIncl b * pivotE q ε) * (strandIncl u)⁻¹⁻¹ =
      strandIncl (u⁻¹ * b * u) * sigma (Fin.last (n + 1)) ^ (ε : ℤ) by
    simp only [pivotE, u, map_mul, map_inv, inv_inv]; group] at hc1
  have hc2 := (IsMarkovMove.conj b u⁻¹).markovEquiv; rw [inv_inv] at hc2
  exact hc1.symm.trans ((MarkovBraid.markovEquiv_strandIncl_mul_sigma_last_zpow _ ε).trans hc2)

private theorem markovEquiv_mul_pivotE_mul_strandIncl {n : ℕ} (b d : BraidGroup (n + 2))
    (q : Fin (n + 2)) (ε : ℤˣ) :
    MarkovEquiv ⟨n + 2, strandIncl b * pivotE q ε * strandIncl d⟩ ⟨n + 1, b * d⟩ := by
  have hc1 := (IsMarkovMove.conj (strandIncl b * pivotE q ε * strandIncl d)
    (strandIncl d)).markovEquiv
  rw [show strandIncl d * (strandIncl b * pivotE q ε * strandIncl d) * (strandIncl d)⁻¹ =
      strandIncl (d * b) * pivotE q ε by rw [map_mul]; group] at hc1
  have hc2 := (IsMarkovMove.conj (d * b) b).markovEquiv
  rw [show b * (d * b) * b⁻¹ = b * d by group] at hc2
  exact hc1.symm.trans ((markovEquiv_mul_pivotE (d * b) q ε).trans hc2.symm)

private theorem pivotE_mul_claspTop_self {n : ℕ} (q : Fin (n + 2)) :
    pivotE q (-1) * claspTop (n + 1) q = pivotE q 1 := by
  have hstr : strandIncl (ascSweep (n + 2) q.val (n + 1 - q.val)) =
      ascSweep (n + 3) q.val (n + 1 - q.val) := strandIncl_ascSweep (by have := q.isLt; omega)
  simp only [pivotE, claspTop_def, hstr, Units.val_neg, Units.val_one, zpow_neg_one, zpow_one, sq]
  group

private theorem commute_ascSweep_claspTop_of_lt {n : ℕ} {p : Fin (n + 2)} {s len : ℕ}
    (hp : p.val < s) (hlen : s + len ≤ n + 1) :
    Commute (ascSweep (n + 3) s len) (claspTop (n + 1) p) := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [ascSweep_succ, sigmaNat_eq_sigma (by omega)]
    exact (ih (by omega)).mul_left
      (commute_sigma_claspTop_of_gt (r := ⟨s + len, by omega⟩) (by simp; omega))

private theorem commute_sigma_last_strandIncl_ascSweep {n s len : ℕ} (h : s + len ≤ n) :
    Commute (sigma (n := n + 3) (Fin.last n).succ) (strandIncl (ascSweep (n + 2) s len)) := by
  rw [strandIncl_ascSweep (by omega), sigma_eq_sigmaNat]
  exact commute_sigmaNat_ascSweep_of_gt (by simp; omega)

private theorem conj_pivot_eq_strandIncl {n : ℕ} {A M g : BraidGroup (n + 3)}
    {u v : BraidGroup (n + 2)}
    (huA : (strandIncl u)⁻¹ * A * strandIncl u = strandIncl v * M * (strandIncl v)⁻¹)
    (hvg : Commute g (strandIncl v)) (hM : g * M * g⁻¹ = sigma (Fin.last n).castSucc ^ 2) :
    (strandIncl u * g * (strandIncl u)⁻¹) * A * (strandIncl u * g * (strandIncl u)⁻¹)⁻¹ =
      strandIncl (u * (v * sigma (Fin.last n) ^ 2 * v⁻¹) * u⁻¹) := by
  simp only [map_mul, map_inv, map_pow, strandIncl_sigma]
  calc _ = strandIncl u * g * ((strandIncl u)⁻¹ * A * strandIncl u) * g⁻¹ * (strandIncl u)⁻¹ := by
        simp only [mul_inv_rev, inv_inv]; group
    _ = strandIncl u * (g * strandIncl v) * M * ((strandIncl v)⁻¹ * g⁻¹) * (strandIncl u)⁻¹ := by
        rw [huA]; group
    _ = strandIncl u * (strandIncl v * (g * M * g⁻¹) * (strandIncl v)⁻¹) * (strandIncl u)⁻¹ := by
        rw [hvg.eq, hvg.inv_left.inv_right.symm.eq]; group
    _ = _ := by rw [hM]

private theorem pivotE_conj_claspTop_of_lt {n : ℕ} {p q : Fin (n + 2)} (hlt : p.val < q.val) :
    let u : BraidGroup (n + 2) := ascSweep (n + 2) q.val (n + 1 - q.val)
    let v : BraidGroup (n + 2) := ascSweep (n + 2) p.val (n - p.val)
    claspTop (n + 1) p * pivotE q (-1) =
      pivotE q (-1) * strandIncl (u * (v * sigma (Fin.last n) ^ 2 * v⁻¹) * u⁻¹) ∧
    (strandIncl u)⁻¹ * claspTop (n + 1) p * strandIncl u =
      strandIncl v * (sigma (Fin.last n).castSucc * sigma (Fin.last n).succ ^ 2 *
        (sigma (Fin.last n).castSucc)⁻¹) * (strandIncl v)⁻¹ := by
  intro u v; let x : BraidGroup (n + 3) := sigma (Fin.last n).castSucc
  let y : BraidGroup (n + 3) := sigma (Fin.last n).succ
  have hp : p.val ≤ n := by have := q.isLt; omega
  have hcomm_u : Commute (strandIncl u) (claspTop (n + 1) p) := by
    rw [strandIncl_ascSweep (by have := q.isLt; omega)]
    exact commute_ascSweep_claspTop_of_lt hlt (by have := q.isLt; omega)
  have huA : (strandIncl u)⁻¹ * claspTop (n + 1) p * strandIncl u =
      strandIncl v * (x * y ^ 2 * x⁻¹) * (strandIncl v)⁻¹ := by
    have hsw : ascSweep (n + 3) p.val (n + 1 - p.val) = strandIncl v * x := by
      rw [strandIncl_ascSweep (by omega), show n + 1 - p.val = (n - p.val) + 1 by omega,
        ascSweep_succ, show p.val + (n - p.val) = n by omega, sigmaNat_eq_sigma (by omega)]; rfl
    rw [hcomm_u.inv_left.eq, mul_assoc, inv_mul_cancel, mul_one, claspTop_def, hsw, mul_inv_rev]
    change _ * y ^ 2 * _ = _; group
  refine ⟨?_, huA⟩
  have hxy : y * (x * y ^ 2 * x⁻¹) * y⁻¹ = x ^ 2 := by
    have hl : x * y ^ 2 * x⁻¹ = y⁻¹ * x ^ 2 * y := braid_conj_sq_left (Fin.last n); rw [hl]; group
  have hpE : (pivotE q (-1))⁻¹ = strandIncl u * y * (strandIncl u)⁻¹ := by
    simp only [pivotE, u, y, Units.val_neg, Units.val_one, zpow_neg_one, mul_inv_rev, inv_inv,
      mul_assoc]; rfl
  have hconj := conj_pivot_eq_strandIncl huA (commute_sigma_last_strandIncl_ascSweep (by omega)) hxy
  rw [← hpE, inv_inv] at hconj
  calc _ = pivotE q (-1) * ((pivotE q (-1))⁻¹ * claspTop (n + 1) p * pivotE q (-1)) := by group
    _ = _ := by rw [hconj]

private theorem edist_pivotE_comm {n : ℕ} (b : BraidGroup (n + 2)) {p q : Fin (n + 2)}
    (hpq : p ≠ q) :
    MarkovQuotient.deltaMoveGraph.edist
      (MarkovBraid.toMarkovQuotient ⟨n + 2, strandIncl b * pivotE q (-1) * claspTop (n + 1) p⟩)
      (MarkovBraid.toMarkovQuotient ⟨n + 2, strandIncl b * claspTop (n + 1) p * pivotE q (-1)⟩) ≤
      1 := by
  let u : BraidGroup (n + 2) := ascSweep (n + 2) q.val (n + 1 - q.val)
  let x : BraidGroup (n + 3) := sigma (Fin.last n).castSucc
  let y : BraidGroup (n + 3) := sigma (Fin.last n).succ
  have hpE : pivotE q (-1) = strandIncl u * y⁻¹ * (strandIncl u)⁻¹ := by simp [pivotE, u, y]
  have hswap (D : BraidGroup (n + 2)) : MarkovEquiv
      ⟨n + 2, strandIncl (b * D) * pivotE q (-1)⟩
      ⟨n + 2, strandIncl b * pivotE q (-1) * strandIncl D⟩ :=
    (markovEquiv_mul_pivotE (b * D) q (-1)).trans
      (markovEquiv_mul_pivotE_mul_strandIncl b D q (-1)).symm
  rcases lt_or_gt_of_ne (fun h ↦ hpq (Fin.ext h) : p.val ≠ q.val) with hlt | hgt
  · let v : BraidGroup (n + 2) := ascSweep (n + 2) p.val (n - p.val)
    let D : BraidGroup (n + 2) := u * (v * sigma (Fin.last n) ^ 2 * v⁻¹) * u⁻¹
    obtain ⟨hD_exact, huA⟩ := pivotE_conj_claspTop_of_lt hlt
    have hvy : Commute y (strandIncl v) :=
      commute_sigma_last_strandIncl_ascSweep (by have := q.isLt; omega)
    have hD_step : MarkovBraid.IsDeltaStep
        ⟨n + 2, strandIncl b * pivotE q (-1) * claspTop (n + 1) p⟩
        ⟨n + 2, strandIncl (b * D) * pivotE q (-1)⟩ := by
      have hb := (isDeltaStep_claspFlip (Fin.last n)).symm.mul_left_right
        (strandIncl b * strandIncl u * y⁻¹ * strandIncl v) ((strandIncl v)⁻¹ * (strandIncl u)⁻¹)
      rwa [show (strandIncl b * strandIncl u * y⁻¹ * strandIncl v) * (x * y ^ 2 * x⁻¹) *
            ((strandIncl v)⁻¹ * (strandIncl u)⁻¹) =
            strandIncl b * pivotE q (-1) * claspTop (n + 1) p by
          calc _ = strandIncl b * strandIncl u * y⁻¹ *
                ((strandIncl u)⁻¹ * claspTop (n + 1) p * strandIncl u) * (strandIncl u)⁻¹ := by
                  dsimp only [u, v, x, y]; rw [huA]; group
            _ = _ := by rw [hpE]; group,
        show (strandIncl b * strandIncl u * y⁻¹ * strandIncl v) * (x⁻¹ * y ^ 2 * x) *
            ((strandIncl v)⁻¹ * (strandIncl u)⁻¹) = strandIncl (b * D) * pivotE q (-1) by
          have hr : x⁻¹ * y ^ 2 * x = y * x ^ 2 * y⁻¹ := braid_conj_sq_right (Fin.last n)
          rw [hr, hpE]; simp only [D, map_mul, map_inv, map_pow, strandIncl_sigma]
          change _ = strandIncl b * (strandIncl u * (strandIncl v * x ^ 2 * (strandIncl v)⁻¹) *
            (strandIncl u)⁻¹) * (strandIncl u * y⁻¹ * (strandIncl u)⁻¹)
          calc _ = strandIncl b * strandIncl u * (y⁻¹ * strandIncl v) * y * x ^ 2 *
                (y⁻¹ * (strandIncl v)⁻¹) * (strandIncl u)⁻¹ := by group
            _ = _ := by rw [hvy.inv_left.eq, hvy.inv_left.inv_right.eq]; group] at hb
    have hmeq : MarkovEquiv ⟨n + 2, strandIncl (b * D) * pivotE q (-1)⟩
        ⟨n + 2, strandIncl b * claspTop (n + 1) p * pivotE q (-1)⟩ := by
      rw [show strandIncl b * claspTop (n + 1) p * pivotE q (-1) =
        strandIncl b * pivotE q (-1) * strandIncl D by rw [mul_assoc, hD_exact, ← mul_assoc]]
      exact hswap D
    rw [← MarkovBraid.toMarkovQuotient_eq_iff.mpr hmeq]
    exact MarkovQuotient.edist_le_one_of_isDeltaMove hD_step.isDeltaMove
  · let k : ℕ := p.val - 1; have hk : k < n + 1 := by have := p.isLt; omega
    let v : BraidGroup (n + 2) := ascSweep (n + 2) k (n - k)
    let D : BraidGroup (n + 2) := u * (v * sigma (Fin.last n) ^ 2 * v⁻¹) * u⁻¹
    have hvy : Commute y (strandIncl v) := commute_sigma_last_strandIncl_ascSweep (by omega)
    have hcl_conj : (strandIncl u)⁻¹ * claspTop (n + 1) p * strandIncl u =
        strandIncl v * (x⁻¹ * y ^ 2 * x) * (strandIncl v)⁻¹ := by
      let A0 : BraidGroup (n + 3) := ascSweep (n + 3) q.val (k - q.val)
      let B : BraidGroup (n + 3) := ascSweep (n + 3) (k + 1) (n - k)
      have hu_split : strandIncl u = A0 * sigma ⟨k, by omega⟩ * B := by
        rw [strandIncl_ascSweep (by have := q.isLt; omega),
          show n + 1 - q.val = (k - q.val) + 1 + (n - k) by omega, ascSweep_add, ascSweep_add,
          ascSweep_one, show q.val + (k - q.val) = k by omega,
          show q.val + (k - q.val + 1) = k + 1 by omega, sigmaNat_eq_sigma (by omega)]
      have hA0B : Commute A0 B := by
        have hgen : ∀ l, q.val + l ≤ k → Commute (ascSweep (n + 3) q.val l) B := fun l ↦ by
          induction l with
          | zero => intro _; simp
          | succ l ih =>
            intro hl; rw [ascSweep_succ]
            exact (ih (by omega)).mul_left (commute_sigmaNat_ascSweep_of_lt (by omega))
        exact hgen (k - q.val) (by omega)
      have hA0y : Commute A0 (y ^ 2) := by
        dsimp only [y]; rw [sigma_eq_sigmaNat]
        exact (commute_sigmaNat_ascSweep_of_gt (by simp; omega)).symm.pow_right 2
      have hB_conj : B⁻¹ * (sigma (n := n + 3) ⟨k, by omega⟩)⁻¹ * B =
          strandIncl v * x⁻¹ * (strandIncl v)⁻¹ := by
        have hs := congrArg (strandIncl (n := n + 1))
          (ascSweep_inv_mul_sigma_inv_mul_ascSweep (m := n + 1) k hk)
        rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv, map_inv,
          strandIncl_sigma, strandIncl_sigma] at hs
        rwa [show strandIncl (ascSweep (n + 1 + 1) (k + 1) (n + 1 - 1 - k)) = B by
            simpa only [B, Nat.add_sub_cancel] using
              strandIncl_ascSweep (n := n + 1) (i := k + 1) (len := n + 1 - 1 - k) (by omega),
          show strandIncl (ascSweep (n + 1 + 1) k (n + 1 - 1 - k)) = strandIncl v by
            simp only [v, Nat.add_sub_cancel]] at hs
      rw [hu_split, show claspTop (n + 1) p = B * y ^ 2 * B⁻¹ by
        rw [claspTop_def, show p.val = k + 1 by omega, Nat.add_sub_add_right]; rfl]
      calc _ = B⁻¹ * (sigma ⟨k, by omega⟩)⁻¹ * (A0⁻¹ * B) * y ^ 2 *
            (B⁻¹ * A0) * sigma ⟨k, by omega⟩ * B := by simp only [mul_inv_rev]; group
        _ = (B⁻¹ * (sigma ⟨k, by omega⟩)⁻¹ * B) * (A0⁻¹ * y ^ 2 * A0) *
            (B⁻¹ * sigma ⟨k, by omega⟩ * B) := by
              rw [hA0B.inv_left.eq, hA0B.inv_right.symm.eq]; group
        _ = (B⁻¹ * (sigma ⟨k, by omega⟩)⁻¹ * B) * y ^ 2 *
            (B⁻¹ * (sigma ⟨k, by omega⟩)⁻¹ * B)⁻¹ := by
              rw [hA0y.inv_left.eq]; simp only [mul_inv_rev, inv_inv]; group
        _ = strandIncl v * x⁻¹ * ((strandIncl v)⁻¹ * y ^ 2) * (strandIncl v * x * (strandIncl v)⁻¹)
              := by rw [hB_conj]; simp only [mul_inv_rev, inv_inv]; group
        _ = _ := by rw [(hvy.pow_left 2).inv_right.symm.eq]; group
    have hD_exact : pivotE q (-1) * claspTop (n + 1) p = strandIncl D * pivotE q (-1) := by
      have hxy : y⁻¹ * (x⁻¹ * y ^ 2 * x) * y⁻¹⁻¹ = x ^ 2 := by
        have hr : x⁻¹ * y ^ 2 * x = y * x ^ 2 * y⁻¹ := braid_conj_sq_right (Fin.last n)
        rw [hr]; group
      have hconj := conj_pivot_eq_strandIncl hcl_conj hvy.inv_left hxy; rw [← hpE] at hconj
      calc _ = (pivotE q (-1) * claspTop (n + 1) p * (pivotE q (-1))⁻¹) * pivotE q (-1) := by group
        _ = _ := by rw [hconj]
    have hD_step : MarkovBraid.IsDeltaStep
        ⟨n + 2, strandIncl b * claspTop (n + 1) p * pivotE q (-1)⟩
        ⟨n + 2, strandIncl b * pivotE q (-1) * strandIncl D⟩ := by
      have hb := (isDeltaStep_claspFlip (Fin.last n)).mul_left_right
        (strandIncl b * strandIncl u * strandIncl v) ((strandIncl v)⁻¹ * y⁻¹ * (strandIncl u)⁻¹)
      rwa [show (strandIncl b * strandIncl u * strandIncl v) * (x⁻¹ * y ^ 2 * x) *
            ((strandIncl v)⁻¹ * y⁻¹ * (strandIncl u)⁻¹) =
            strandIncl b * claspTop (n + 1) p * pivotE q (-1) by
          calc _ = strandIncl b * strandIncl u *
                ((strandIncl u)⁻¹ * claspTop (n + 1) p * strandIncl u) * y⁻¹ *
                (strandIncl u)⁻¹ := by rw [hcl_conj]; group
            _ = _ := by rw [hpE]; group,
        show (strandIncl b * strandIncl u * strandIncl v) * (x * y ^ 2 * x⁻¹) *
            ((strandIncl v)⁻¹ * y⁻¹ * (strandIncl u)⁻¹) =
            strandIncl b * pivotE q (-1) * strandIncl D by
          have hl : x * y ^ 2 * x⁻¹ = y⁻¹ * x ^ 2 * y := braid_conj_sq_left (Fin.last n)
          rw [hl, hpE]; simp only [D, map_mul, map_inv, map_pow, strandIncl_sigma]
          change _ = strandIncl b * (strandIncl u * y⁻¹ * (strandIncl u)⁻¹) *
            (strandIncl u * (strandIncl v * x ^ 2 * (strandIncl v)⁻¹) * (strandIncl u)⁻¹)
          calc _ = strandIncl b * strandIncl u * (strandIncl v * y⁻¹) * x ^ 2 *
                (y * (strandIncl v)⁻¹) * y⁻¹ * (strandIncl u)⁻¹ := by group
            _ = _ := by rw [hvy.inv_left.symm.eq, hvy.inv_right.eq]; group] at hb
    have hmeq : MarkovEquiv ⟨n + 2, strandIncl b * pivotE q (-1) * claspTop (n + 1) p⟩
        ⟨n + 2, strandIncl b * pivotE q (-1) * strandIncl D⟩ := by
      rw [show strandIncl b * pivotE q (-1) * claspTop (n + 1) p =
        strandIncl (b * D) * pivotE q (-1) by rw [mul_assoc, hD_exact, ← mul_assoc, ← map_mul]]
      exact hswap D
    rw [MarkovBraid.toMarkovQuotient_eq_iff.mpr hmeq]
    exact MarkovQuotient.edist_le_one_of_isDeltaMove hD_step.symm.isDeltaMove

private theorem markovEquiv_claspTop_castSucc_pivotE_succ {n : ℕ} (b : BraidGroup (n + 2))
    (i : Fin (n + 1)) :
    MarkovEquiv ⟨n + 2, strandIncl b * claspTop (n + 1) i.castSucc * pivotE i.succ (-1)⟩
      ⟨n + 1, b * sigma i ^ 2⟩ := by
  let u : BraidGroup (n + 2) := ascSweep (n + 2) (i.val + 1) (n - i.val)
  let v : BraidGroup (n + 2) := ascSweep (n + 2) i.val (n - i.val)
  have hD_eq : u * (v * sigma (Fin.last n) ^ 2 * v⁻¹) * u⁻¹ = sigma i ^ 2 := by
    have hinv := congrArg Inv.inv
      (ascSweep_inv_mul_sigma_inv_mul_ascSweep (m := n + 1) i.val i.isLt)
    simp only [mul_inv_rev, inv_inv, Nat.add_sub_cancel] at hinv
    have h1 : u⁻¹ * sigma i * u = v * sigma (Fin.last n) * v⁻¹ := by
      change u⁻¹ * (sigma (n := n + 2) i * u) = v * (sigma (n := n + 2) (Fin.last n) * v⁻¹) at hinv
      simpa only [mul_assoc] using hinv
    calc _ = u * ((u⁻¹ * sigma i * u) * (u⁻¹ * sigma i * u)) * u⁻¹ := by rw [h1, sq]; group
      _ = _ := by rw [sq]; group
  have hexact : claspTop (n + 1) i.castSucc * pivotE i.succ (-1) =
      pivotE i.succ (-1) * strandIncl (sigma i ^ 2) := by
    simpa only [Fin.val_castSucc, Fin.val_succ, Nat.add_sub_add_right, u, v, hD_eq] using
      (pivotE_conj_claspTop_of_lt (p := i.castSucc) (q := i.succ) (by simp)).1
  rw [mul_assoc, hexact, ← mul_assoc]
  exact markovEquiv_mul_pivotE_mul_strandIncl b (sigma i ^ 2) i.succ (-1)

/-- **Algebraic clasp-pushing lemma**: for any knot-presenting braid word $\alpha$ on $m + 1 \ge 2$
strands and any crossing index $i \in \mathrm{Fin}\, m$, inserting a full positive twist
$\sigma_i^2$ (a crossing change) changes the Markov class by at most $|\alpha| + (m - 1)$
$\Delta$-moves. -/
theorem edist_mul_sigma_sq_le {m : ℕ} (hm : 1 ≤ m) (α : BraidWord (m + 1))
    (hα : (⟨m, α.toBraid⟩ : MarkovBraid).IsKnot) (i : Fin m) :
    MarkovQuotient.deltaMoveGraph.edist
      (MarkovBraid.toMarkovQuotient ⟨m, α.toBraid * BraidGroup.sigma (n := m + 1) i ^ 2⟩)
      (MarkovBraid.toMarkovQuotient ⟨m, α.toBraid⟩) ≤ (α.length + (m - 1) : ℕ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let π : Equiv.Perm (Fin (n + 2)) := permHom (n + 2) α.toBraid
  have horb : orbitCount π = 1 := by
    simpa only [MarkovBraid.isKnot_iff, MarkovBraid.componentCount_eq_orbitCount, π] using hα
  have hex : ∃ k : ℕ, (π ^ k) i.castSucc = i.succ := by
    obtain ⟨z, hz⟩ := (orbitCount_le_one_iff.mp horb.le) i.castSucc i.succ
    refine ⟨(z % (orderOf π : ℤ)).toNat, ?_⟩
    have hmod : π ^ ((z % (orderOf π : ℤ)).toNat : ℤ) = π ^ z := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg z (Nat.cast_ne_zero.mpr (orderOf_pos π).ne'))]
      exact zpow_mod_orderOf π z
    simpa only [zpow_natCast] using (congrFun (congrArg DFunLike.coe hmod) i.castSucc).trans hz
  let t : ℕ := Nat.find hex
  have ht_eq : (π ^ t) i.castSucc = i.succ := Nat.find_spec hex
  have ht_min : ∀ j < t, (π ^ j) i.castSucc ≠ i.succ := fun j hj ↦ Nat.find_min hex hj
  have ht_pos : 1 ≤ t := by
    by_contra h0; have ht0 : t = 0 := by omega
    rw [ht0, pow_zero, Equiv.Perm.one_apply] at ht_eq
    exact (Fin.castSucc_lt_succ (i := i)).ne ht_eq
  have hinj : Set.InjOn (fun j ↦ (π ^ j) i.castSucc) (Finset.range t : Set ℕ) := by
    intro j1 hj1 j2 hj2 heq; rw [Finset.coe_range, Set.mem_Iio] at hj1 hj2
    wlog hle : j1 ≤ j2 generalizing j1 j2
    · exact (this hj2 hj1 heq.symm (by omega)).symm
    by_contra hne
    have hfix : (π ^ (j2 - j1)) i.castSucc = i.castSucc := (π ^ j1).injective <| by
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle]; exact heq.symm
    exact ht_min (t - (j2 - j1)) (by omega) <| by
      rw [← hfix, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega), ht_eq]
  have ht_le : t ≤ n + 1 := by
    let S : Finset (Fin (n + 2)) := (Finset.range t).image (fun j ↦ (π ^ j) i.castSucc)
    have hnm : i.succ ∉ S := by
      simp only [S, Finset.mem_image, Finset.mem_range, not_exists, not_and]; exact ht_min
    have hc := Finset.card_le_card (show S ⊆ Finset.univ.erase i.succ from
      fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hnm (h ▸ hx), Finset.mem_univ x⟩)
    rw [Finset.card_image_of_injOn hinj, Finset.card_range,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hc; omega
  have hsum_le : ∑ j ∈ Finset.range t, BraidWord.pushCost α ((π ^ j) i.castSucc) ≤ α.length := by
    rw [← Finset.sum_image (f := fun p ↦ BraidWord.pushCost α p) hinj]
    exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans_eq
      (BraidWord.sum_pushCost α)
  let q : Fin (n + 2) := i.succ
  let Φ (p : Fin (n + 2)) : MarkovQuotient :=
    MarkovBraid.toMarkovQuotient ⟨n + 2, strandIncl α.toBraid * claspTop (n + 1) p * pivotE q (-1)⟩
  let Ψ (p : Fin (n + 2)) : MarkovQuotient :=
    MarkovBraid.toMarkovQuotient ⟨n + 2, strandIncl α.toBraid * pivotE q (-1) * claspTop (n + 1) p⟩
  have hstepA (p : Fin (n + 2)) :
      MarkovQuotient.deltaMoveGraph.edist (Φ p) (Ψ (π p)) ≤ (BraidWord.pushCost α p : ℕ∞) := by
    have hpush := edist_push_word α p 1 (pivotE q (-1)); simp only [one_mul] at hpush
    have hc := (IsMarkovMove.conj (strandIncl α.toBraid * pivotE q (-1) * claspTop (n + 1) (π p))
      (claspTop (n + 1) (π p))).markovEquiv
    rw [show claspTop (n + 1) (π p) * (strandIncl α.toBraid * pivotE q (-1) *
        claspTop (n + 1) (π p)) * (claspTop (n + 1) (π p))⁻¹ =
        claspTop (n + 1) (π p) * strandIncl α.toBraid * pivotE q (-1) by group] at hc
    dsimp only [Φ, Ψ]; rwa [← MarkovBraid.toMarkovQuotient_eq_iff.mpr hc]
  have hwalk : ∀ k, 1 ≤ k → k ≤ t →
      MarkovQuotient.deltaMoveGraph.edist (Φ i.castSucc) (Ψ ((π ^ k) i.castSucc)) ≤
        ((∑ j ∈ Finset.range k, BraidWord.pushCost α ((π ^ j) i.castSucc)) + (k - 1) : ℕ) := by
    intro k hk1 hkt; induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; simpa [Finset.range_one] using hstepA i.castSucc
      · have hA := hstepA ((π ^ k) i.castSucc)
        rw [show π ((π ^ k) i.castSucc) = (π ^ (k + 1)) i.castSucc by
          rw [pow_succ', Equiv.Perm.mul_apply]] at hA
        have htri := (SimpleGraph.edist_triangle (G := MarkovQuotient.deltaMoveGraph)
          (u := Φ i.castSucc) (v := Ψ ((π ^ k) i.castSucc)) (w := Ψ ((π ^ (k + 1)) i.castSucc)))
        have htri2 := (SimpleGraph.edist_triangle (G := MarkovQuotient.deltaMoveGraph)
          (u := Ψ ((π ^ k) i.castSucc)) (v := Φ ((π ^ k) i.castSucc))
          (w := Ψ ((π ^ (k + 1)) i.castSucc)))
        refine (htri.trans (add_le_add_right htri2 _)).trans <|
          (add_le_add (ih (by omega) (by omega)) (add_le_add
            (edist_pivotE_comm α.toBraid (q := q) (ht_min k (by omega))) hA)).trans_eq ?_
        rw [Finset.sum_range_succ]; norm_cast; omega
  have hstart : Φ i.castSucc = MarkovBraid.toMarkovQuotient ⟨n + 1, α.toBraid * sigma i ^ 2⟩ :=
    MarkovBraid.toMarkovQuotient_eq_iff.mpr (markovEquiv_claspTop_castSucc_pivotE_succ α.toBraid i)
  have hend : Ψ ((π ^ t) i.castSucc) = MarkovBraid.toMarkovQuotient ⟨n + 1, α.toBraid⟩ := by
    rw [ht_eq]; refine MarkovBraid.toMarkovQuotient_eq_iff.mpr ?_
    change MarkovEquiv ⟨n + 2, strandIncl α.toBraid * pivotE q (-1) * claspTop (n + 1) q⟩ _
    rw [mul_assoc, pivotE_mul_claspTop_self]; exact markovEquiv_mul_pivotE α.toBraid q 1
  have hfinal := hwalk t ht_pos le_rfl
  rw [hstart, hend] at hfinal; exact hfinal.trans (Nat.cast_le.mpr (by omega))

end PaperLib

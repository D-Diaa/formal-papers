module

public import PaperLib.AlgebraicGeometry.Enumerative.PixtonLogDRCycleAlgebra.AlgebraicDoubleRamification

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.Curves.DualGraph.Basic

/-!
# Low-Genus Algebraic Double Ramification, Weight-Zero Hodge Cycles, and Separating Clutching

We establish the low-genus evaluations (`g = 0` and `g = 1`) of `algDoubleRamificationCycle`
in `StrataSpace g n`, construct the irreducible `g`-loop rose stratum `rosePrestableGraph g n`
and the weight-zero Hodge cycle `weightZeroHodgeCycle g n = ((-1/24)^g / g!) [rosePrestableGraph]`,
prove exact agreement at `g = 0`, `g = 1` (`k = 0, A = 0`), and at the `g`-loop rose stratum in all
genera, and construct the `ℚ`-linear separating clutching pullback `separatingClutchingPullback`
proving exact compatibility `ξ^*(Λ_0) = Λ_0 ⊗ₜ Λ_0` under standard Lean axioms.

## Main declarations

- `AlgebraicGeometry.LogChowDoubleRamif.algDoubleRamificationCycle_genusZero`,
  `AlgebraicGeometry.LogChowDoubleRamif.algDoubleRamificationCycle_genusOne_zeroRamif`:
  exact genus-0 and zero-ramification genus-1 evaluations of `algDoubleRamificationCycle`.
- `AlgebraicGeometry.LogChowDoubleRamif.roseFinGraph`,
  `AlgebraicGeometry.LogChowDoubleRamif.rosePrestableGraph`,
  `AlgebraicGeometry.LogChowDoubleRamif.weightZeroHodgeCycle`,
  `AlgebraicGeometry.LogChowDoubleRamif.algDoubleRamificationCycle_rose_coeff`:
  `g`-loop rose prestable strata, weight-zero Hodge cycle, and all-genera rose coefficient match.
- `AlgebraicGeometry.LogChowDoubleRamif.separatingClutchingPullback`,
  `AlgebraicGeometry.LogChowDoubleRamif.algebraicDR_weightZeroHodge_clutchingRestrict`,
  `AlgebraicGeometry.LogChowDoubleRamif.logDR_zeroRamification_genusOne_witness`:
  separating clutching pullback and unconditional non-degenerate genus-1/clutching witnesses.
-/

public section

namespace AlgebraicGeometry.LogChowDoubleRamif

open TauCeti.DualGraph

/-! ### 1. Low-genus algebraic double ramification evaluations -/

section LowGenusDR

private def singleVertexIso {g n : ℕ} {Γ₁ Γ₂ : DecoratedPrestableGraph g n}
    (hv₁ : Γ₁.nv = 1) (hv₂ : Γ₂.nv = 1) (ee : Fin Γ₁.ne ≃ Fin Γ₂.ne)
    (bp : Fin Γ₁.ne → Equiv.Perm (Fin 2))
    (hge : Γ₂.graph.genus ⟨0, Γ₂.graph.vertexPos⟩ = Γ₁.graph.genus ⟨0, Γ₁.graph.vertexPos⟩)
    (hk : ∀ v, Γ₁.decoration.kappa v = 0) (hk' : ∀ v, Γ₂.decoration.kappa v = 0)
    (hphe : ∀ e i, Γ₁.decoration.psiHalfEdge (e, i) = 0)
    (hphe' : ∀ e i, Γ₂.decoration.psiHalfEdge (e, i) = 0)
    (hpl : ∀ a, Γ₁.decoration.psiLeg a = 0) (hpl' : ∀ a, Γ₂.decoration.psiLeg a = 0) :
    Γ₁.Iso Γ₂ where
  toHalfEdgeIso :=
    { vertexEquiv := ⟨fun _ ↦ ⟨0, Γ₂.graph.vertexPos⟩, fun _ ↦ ⟨0, Γ₁.graph.vertexPos⟩,
        fun x ↦ Fin.ext (by omega), fun x ↦ Fin.ext (by omega)⟩
      edgeEquiv := ee
      branchPerm := bp
      endpoint_edgeEquiv := fun _ _ ↦ Fin.ext (by omega)
      genus_vertexEquiv := fun v ↦ by
        have hv0 : v = ⟨0, Γ₁.graph.vertexPos⟩ := Fin.ext (by omega)
        subst hv0; exact hge
      vertexEquiv_marking := fun _ ↦ Fin.ext (by omega) }
  kappa_vertexEquiv := fun v ↦ by rw [hk v, hk']
  psiHalfEdge_edgeEquiv := fun e i ↦ by rw [hphe e i, hphe']
  psiLeg_eq := fun a ↦ by rw [hpl a, hpl']

private lemma oneLoopBernoulliSumPoly_single_zero_one :
    oneLoopBernoulliSumPoly ![0] ![1] = (Polynomial.X ^ 2 - 1) * Polynomial.C (1 / 6 : ℚ) := by
  let p : Polynomial ℚ := (Polynomial.X ^ 2 - 1) * Polynomial.C (1 / 6 : ℚ)
  have hdp : p.degree < ((Finset.univ : Finset (Fin 3)).card : WithBot ℕ) := by
    have hp : p.natDegree ≤ 2 :=
      (Polynomial.natDegree_mul_C_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans (by simp))
    rw [Finset.card_univ, Fintype.card_fin]
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    simp_rw [Nat.cast_withBot]; exact WithBot.coe_lt_coe.2 (by omega)
  have hdq : (oneLoopBernoulliSumPoly ![0] ![1]).degree <
      ((Finset.univ : Finset (Fin 3)).card : WithBot ℕ) := by
    have hq : (oneLoopBernoulliSumPoly ![0] ![1]).natDegree ≤ 2 :=
      (natDegree_oneLoopBernoulliSumPoly_le ![0] ![1]).trans (by simp)
    rw [Finset.card_univ, Fintype.card_fin]
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    simp_rw [Nat.cast_withBot]; exact WithBot.coe_lt_coe.2 (by omega)
  refine Polynomial.eq_of_degrees_lt_of_eval_index_eq _
    (v := fun i : Fin 3 ↦ ((i.1 + 1 : ℕ) : ℚ)) (fun a _ b _ h ↦ Fin.ext (by
      have hn : a.1 + 1 = b.1 + 1 := Nat.cast_injective h
      omega)) hdq hdp fun i _ ↦ ?_
  have hsup : (Finset.univ : Finset (Fin 1)).sup ![0] = 0 := by rw [Finset.univ_unique]; simp
  fin_cases i
  · have h1 := eval_oneLoopBernoulliSumPoly_eq ![0] ![1] (r := 1) (by rw [hsup]; decide)
    dsimp only; rw [show ((0 + 1 : ℕ) : ℚ) = 1 from rfl]
    change Polynomial.eval (1 : ℚ) (oneLoopBernoulliSumPoly ![0] ![1]) = Polynomial.eval (1 : ℚ) p
    rw [Nat.cast_one] at h1; rw [h1]
    simp_rw [← Nat.cast_mul, ← Nat.cast_pow, ← Nat.cast_prod, ← Nat.cast_sum]
    rw [show (∑ a : ZMod 1, ∏ k : Fin 1, ((a + ↑((![0] : Fin 1 → ℕ) k)).val *
        (-(a + ↑((![0] : Fin 1 → ℕ) k))).val) ^ ![1] k) = 0 from by decide]
    simp [p]
  · have h2 := eval_oneLoopBernoulliSumPoly_eq ![0] ![1] (r := 2) (by rw [hsup]; decide)
    dsimp only; rw [show ((1 + 1 : ℕ) : ℚ) = 2 from rfl]
    change Polynomial.eval (2 : ℚ) (oneLoopBernoulliSumPoly ![0] ![1]) = Polynomial.eval (2 : ℚ) p
    rw [show ((2 : ℕ) : ℚ) = 2 from rfl] at h2; rw [h2]
    simp_rw [← Nat.cast_mul, ← Nat.cast_pow, ← Nat.cast_prod, ← Nat.cast_sum]
    rw [show (∑ a : ZMod 2, ∏ k : Fin 1, ((a + ↑((![0] : Fin 1 → ℕ) k)).val *
        (-(a + ↑((![0] : Fin 1 → ℕ) k))).val) ^ ![1] k) = 1 from by decide]
    simp [p]; norm_num
  · have h3 := eval_oneLoopBernoulliSumPoly_eq ![0] ![1] (r := 3) (by rw [hsup]; decide)
    dsimp only; rw [show ((2 + 1 : ℕ) : ℚ) = 3 from rfl]
    change Polynomial.eval (3 : ℚ) (oneLoopBernoulliSumPoly ![0] ![1]) = Polynomial.eval (3 : ℚ) p
    rw [show ((3 : ℕ) : ℚ) = 3 from rfl] at h3; rw [h3]
    simp_rw [← Nat.cast_mul, ← Nat.cast_pow, ← Nat.cast_prod, ← Nat.cast_sum]
    rw [show (∑ a : ZMod 3, ∏ k : Fin 1, ((a + ↑((![0] : Fin 1 → ℕ) k)).val *
        (-(a + ↑((![0] : Fin 1 → ℕ) k))).val) ^ ![1] k) = 4 from by decide]
    simp [p]; norm_num

/-- Genus-zero algebraic double ramification cycle: for `2 < n` and any `k`-balanced `A`,
`algDoubleRamificationCycle 0 n k A` equals the fundamental class `[trivialPrestableGraph 0 n]`. -/
theorem algDoubleRamificationCycle_genusZero {n : ℕ} (hn : 2 < n) {k : ℤ} {A : Fin n → ℤ}
    (hbal : IsKBalancedRamification 0 n k A) :
    algDoubleRamificationCycle 0 n k A =
      stratumBasis (DecoratedStratum.mk (trivialPrestableGraph 0 n)) := by
  classical
  let Γ₀ := trivialPrestableGraph 0 n
  have hnv₀ : Γ₀.nv = 1 := rfl
  have hne₀ : Γ₀.ne = 0 := rfl
  have hstab₀ : Γ₀.graph.toDualGraph.IsStable :=
    (isStable_trivialPrestableGraph_iff).2 (by simpa using hn)
  have hcod₀ : Γ₀.codimension = 0 := codimension_trivialPrestableGraph 0 n
  have hmem₀ : DecoratedStratum.mk Γ₀ ∈
      (stableDecoratedStrataUpTo 0 n 0).filter (fun s ↦ s.codimension = 0) :=
    Finset.mem_filter.2 ⟨mem_stableDecoratedStrataUpTo_iff hstab₀ hcod₀.le (fun v a h ↦ by
      simp [Γ₀, MonomialDecoration.zero_kappa] at h), by
      simpa [DecoratedStratum.codimension_mk] using hcod₀⟩
  have huniq : ∀ s ∈ (stableDecoratedStrataUpTo 0 n 0).filter (fun s ↦ s.codimension = 0),
      s = DecoratedStratum.mk Γ₀ := by
    intro s hs
    obtain ⟨hs_up, hs_cod⟩ := Finset.mem_filter.1 hs
    obtain ⟨Γ, rfl, _, _, hkap⟩ := exists_rep_of_mem_stableDecoratedStrataUpTo hs_up
    have hcodΓ : Γ.codimension = 0 := by simpa [DecoratedStratum.codimension_mk] using hs_cod
    have hne0 : Γ.ne = 0 := by rw [DecoratedPrestableGraph.codimension_def] at hcodΓ; omega
    have hnv1 : Γ.nv = 1 := by
      have hb1 := Γ.graph.toDualGraph.firstBetti_add_card_vertex
      have hgen := Γ.arithmeticGenus_eq; rw [arithmeticGenus_def] at hgen
      have hpos := Γ.graph.vertexPos; simp only [Fintype.card_fin] at hb1; omega
    have hkd0 : Γ.decoration.kappaDegree = 0 := by
      rw [DecoratedPrestableGraph.codimension_def] at hcodΓ; omega
    have hpd0 : Γ.decoration.psiDegree = 0 := by
      rw [DecoratedPrestableGraph.codimension_def] at hcodΓ; omega
    have hiso : Γ.Iso Γ₀ := singleVertexIso hnv1 rfl
      ⟨fun e ↦ absurd e.isLt (by omega), fun e ↦ absurd e.isLt (by omega),
        fun e ↦ absurd e.isLt (by omega), fun e ↦ absurd e.isLt (by omega)⟩
      (fun e ↦ absurd e.isLt (by omega))
      (by
        have hgen := Γ.arithmeticGenus_eq; rw [arithmeticGenus_def] at hgen
        change (∑ u : Fin Γ.nv, Γ.graph.genus u) + Γ.graph.toDualGraph.firstBetti = 0 at hgen
        have hle : Γ.graph.genus ⟨0, Γ.graph.vertexPos⟩ ≤ ∑ u : Fin Γ.nv, Γ.graph.genus u :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ (⟨0, Γ.graph.vertexPos⟩ : Fin Γ.nv))
        have hg0 : Γ.graph.genus ⟨0, Γ.graph.vertexPos⟩ = 0 := by omega
        exact hg0.symm)
      (fun v ↦ by
        ext a
        by_cases ha1 : a = 1
        · subst ha1
          have hle1 : Γ.decoration.kappa v 1 ≤ (Γ.decoration.kappa v).sum (fun b m ↦ b * m) := by
            by_cases hz : Γ.decoration.kappa v 1 = 0
            · rw [hz]; exact Nat.zero_le _
            · rw [Finsupp.sum]
              exact le_trans (by simp) (Finset.single_le_sum
                (f := fun b ↦ b * Γ.decoration.kappa v b) (fun _ _ ↦ Nat.zero_le _)
                (Finsupp.mem_support_iff.2 hz))
          have hle2 : (Γ.decoration.kappa v).sum (fun b m ↦ b * m) ≤
              Γ.decoration.kappaDegree := by
            rw [MonomialDecoration.kappaDegree_def]
            exact Finset.single_le_sum
              (f := fun u : Fin Γ.nv ↦ (Γ.decoration.kappa u).sum (fun b m ↦ b * m))
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
          have hk0 : Γ.decoration.kappa v 1 = 0 := by omega
          simp [hk0]
        · by_contra hnz; exact ha1 (hkap v a hnz))
      (fun _ ↦ MonomialDecoration.zero_kappa _)
      (fun e _ ↦ absurd e.isLt (by omega))
      (fun e _ ↦ absurd e.isLt (by omega))
      (fun a ↦ by
        have hle : Γ.decoration.psiLeg a ≤ Γ.decoration.psiDegree := by
          rw [MonomialDecoration.psiDegree_def]
          exact Nat.le_add_left_of_le
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a))
        omega)
      (fun _ ↦ MonomialDecoration.zero_psiLeg _)
    exact DecoratedStratum.sound hiso
  have hconst1 : pixtonStratumInterpPoly 0 n 0 k A (DecoratedStratum.mk Γ₀) = 1 := by
    refine pixtonStratumInterpPoly_eq_of_poly (q := 1) (by simp) fun r hr ↦ ?_
    have hrpos : 0 < r := lt_of_lt_of_le (pixtonThreshold_pos 0 n k A) hr
    have : NeZero r := ⟨hrpos.ne'⟩
    rw [pixtonModRStrataCycle_mk_of_kappa1 k A hstab₀ hcod₀.le
      (fun v a h ↦ by simp [Γ₀, MonomialDecoration.zero_kappa] at h),
      pixtonGraphModWeight_eq_of_isStable r k A hstab₀]
    have hcard_iso : Nat.card (Γ₀.Iso Γ₀) = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun a b ↦ ?_⟩, ⟨DecoratedPrestableGraph.Iso.refl Γ₀⟩⟩
      rcases a with ⟨⟨v₁, e₁, b₁, _, _, _⟩, _, _, _⟩
      rcases b with ⟨⟨v₂, e₂, b₂, _, _, _⟩, _, _, _⟩
      have hv : v₁ = v₂ := Equiv.ext fun x ↦ Fin.ext (by omega)
      have he : e₁ = e₂ := Equiv.ext fun e ↦ absurd (Fin.isLt e) (by omega)
      have hb : b₁ = b₂ := funext fun e ↦ absurd (Fin.isLt e) (by omega)
      subst hv; subst he; subst hb; rfl
    have hadm : admissibleKModWeightings Γ₀.graph r k A =
        {fun h ↦ absurd h.1.isLt (by omega)} := by
      have hb0 : Γ₀.graph.toDualGraph.firstBetti = 0 := by simp [Γ₀, firstBetti_def]
      have hbal' : IsKBalancedRamification Γ₀.graph.toDualGraph.arithmeticGenus n k A := by
        simpa [Γ₀.arithmeticGenus_eq] using hbal
      ext w
      simp only [mem_admissibleKModWeightings_iff, Finset.mem_singleton,
        isAdmissibleKModWeighting_iff_treeEdgeFlow hb0 r hbal']
      constructor
      · intro _; ext ⟨e, _⟩; exact absurd e.isLt (by omega)
      · intro hw; subst hw; intro e; exact absurd e.isLt (by omega)
    have hb0 : Γ₀.graph.toDualGraph.firstBetti = 0 := by simp [Γ₀, firstBetti_def]
    have hkp1 : (∏ v : Fin Γ₀.nv, pixtonKappaFactor k (Γ₀.decoration.kappa v)) = 1 :=
      Finset.prod_eq_one fun v _ ↦ by
        simp [Γ₀, MonomialDecoration.zero_kappa]
    have hlg1 : (∏ i : Fin n, pixtonLegFactor (A i) (Γ₀.decoration.psiLeg i)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by
        simp [Γ₀, MonomialDecoration.zero_psiLeg]
    rw [hcard_iso, Nat.cast_one, inv_one, hb0, pow_zero, one_mul, one_mul, hkp1, hlg1, mul_one,
      hadm, Finset.sum_singleton, one_mul, Polynomial.eval_one]
    symm
    exact Finset.prod_eq_one fun e _ ↦ Fin.elim0 (Fin.cast hne₀ e)
  ext s
  simp only [algDoubleRamificationCycle_apply, stratumBasis_def, Finsupp.single_apply]
  by_cases hs : s = DecoratedStratum.mk Γ₀
  · subst hs; rw [ite_eq_left hmem₀, hconst1, Polynomial.eval_one]; simp [Γ₀]
  · by_cases hmem : s ∈ (stableDecoratedStrataUpTo 0 n 0).filter (fun s ↦ s.codimension = 0)
    · exact absurd (huniq s hmem) hs
    · rw [ite_eq_right hmem, ite_eq_right fun h ↦ hs h.symm]

/-- Genus-one zero-ramification evaluation: for every `n ≥ 1`, `algDoubleRamificationCycle 1 n 0 0`
equals `-1/24` times the irreducible self-loop stratum `[oneLoopPrestableGraph 0 n]`. -/
theorem algDoubleRamificationCycle_genusOne_zeroRamif {n : ℕ} (hn : 0 < n) :
    algDoubleRamificationCycle 1 n 0 0 =
      (-(1 / 24 : ℚ)) • stratumBasis (DecoratedStratum.mk (oneLoopPrestableGraph 0 n)) := by
  classical
  let Γ₁ := oneLoopPrestableGraph 0 n
  have hnv₁ : Γ₁.nv = 1 := rfl
  have hne₁ : Γ₁.ne = 1 := rfl
  have hstab₁ : Γ₁.graph.toDualGraph.IsStable :=
    (isStable_oneLoopFinGraph_iff 0 n).2 (by simpa using hn)
  have hcod₁ : Γ₁.codimension = 1 := codimension_oneLoopPrestableGraph 0 n
  have hmem₁ : DecoratedStratum.mk Γ₁ ∈
      (stableDecoratedStrataUpTo 1 n 1).filter (fun s ↦ s.codimension = 1) :=
    Finset.mem_filter.2 ⟨mem_stableDecoratedStrataUpTo_iff hstab₁ hcod₁.le (fun v a h ↦ by
      simp [Γ₁, MonomialDecoration.zero_kappa] at h), by
      simpa [DecoratedStratum.codimension_mk] using hcod₁⟩
  have hcard_iso : Nat.card (Γ₁.Iso Γ₁) = 2 := by
    let eIso : Γ₁.Iso Γ₁ ≃ Equiv.Perm (Fin 2) := {
      toFun := fun f ↦ f.toHalfEdgeIso.branchPerm ⟨0, by omega⟩
      invFun := fun b ↦
        { toHalfEdgeIso :=
            { vertexEquiv := .refl _
              edgeEquiv := .refl _
              branchPerm := fun _ ↦ b
              endpoint_edgeEquiv := fun _ _ ↦ rfl
              genus_vertexEquiv := fun _ ↦ rfl
              vertexEquiv_marking := fun _ ↦ rfl }
          kappa_vertexEquiv := fun _ ↦ rfl
          psiHalfEdge_edgeEquiv := fun _ _ ↦ rfl
          psiLeg_eq := fun _ ↦ rfl }
      left_inv := fun f ↦ by
        rcases f with ⟨⟨v, e, b, _, _, _⟩, _, _, _⟩
        have hv : v = .refl _ := Equiv.ext fun x ↦ Fin.ext (by omega)
        have he : e = .refl _ := Equiv.ext fun x ↦ Fin.ext (by omega)
        have hb : (fun _ : Fin Γ₁.ne ↦ b ⟨0, by omega⟩) = b :=
          funext fun x ↦ congrArg b (Fin.ext (by omega))
        subst hv; subst he
        dsimp only
        simp only [hb]
      right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eIso, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hpoly₁ : pixtonStratumInterpPoly 1 n 1 0 0 (DecoratedStratum.mk Γ₁) =
      ((Polynomial.X ^ 2 - 1) * Polynomial.C (1 / 24 : ℚ)) := by
    refine pixtonStratumInterpPoly_eq_of_poly ?_ fun r hr ↦ ?_
    · exact (Polynomial.natDegree_mul_C_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans
        (by simp))
    · have hrpos : 0 < r := lt_of_lt_of_le (pixtonThreshold_pos 1 n 0 0) hr
      have : NeZero r := ⟨hrpos.ne'⟩
      rw [pixtonModRStrataCycle_mk_of_kappa1 0 0 hstab₁ hcod₁.le
        (fun v a h ↦ by simp [Γ₁, MonomialDecoration.zero_kappa] at h),
        pixtonGraphModWeight_eq_of_isStable r 0 0 hstab₁]
      have hsup : (Finset.univ : Finset (Fin 1)).sup ![0] = 0 := by rw [Finset.univ_unique]; simp
      have hev := eval_oneLoopBernoulliSumPoly_eq ![0] ![1] (r := r) (by rw [hsup]; exact hrpos)
      rw [oneLoopBernoulliSumPoly_single_zero_one] at hev
      have hbal₁ : IsKBalancedRamification (0 + 1) n 0 (0 : Fin n → ℤ) := by
        simp [isKBalancedRamification_iff]
      have hadm : (∑ w ∈ admissibleKModWeightings Γ₁.graph r 0 0,
          ∏ e : Fin Γ₁.ne, pixtonEdgeFactor (Γ₁.decoration.psiHalfEdge (e, 0))
            (Γ₁.decoration.psiHalfEdge (e, 1)) (w (e, 0)).val (w (e, 1)).val) =
          (1 / 2 : ℚ) * ∑ a : ZMod r, ((a.val : ℚ) * ((-a).val : ℚ)) := by
        let mkW : ZMod r → (Fin 1 × Fin 2 → ZMod r) := fun a ⟨_, i⟩ ↦ if i = 0 then a else -a
        have hmk : ∀ a : ZMod r, mkW a ∈ admissibleKModWeightings Γ₁.graph r 0 0 := fun a ↦ by
          rw [mem_admissibleKModWeightings_iff,
            isAdmissibleKModWeighting_oneLoopFinGraph_iff 0 n r hbal₁]
          simp [mkW]
        symm; rw [Finset.mul_sum]
        refine Finset.sum_bij (fun a _ ↦ mkW a) (fun a _ ↦ hmk a) (fun a₁ _ a₂ _ h ↦ ?_)
          (fun w hw ↦ ?_) (fun a _ ↦ ?_)
        · have h0 := congrFun h (0, 0); simpa [mkW] using h0
        · rw [mem_admissibleKModWeightings_iff,
            isAdmissibleKModWeighting_oneLoopFinGraph_iff 0 n r hbal₁] at hw
          refine ⟨w (0, 0), Finset.mem_univ _, funext fun ⟨e, i⟩ ↦ ?_⟩
          fin_cases e; fin_cases i
          · simp [mkW]
          · simp [mkW, eq_neg_of_add_eq_zero_right hw]
        · rw [Fin.prod_univ_one]
          have hp0 : Γ₁.decoration.psiHalfEdge (0, 0) = 0 := MonomialDecoration.zero_psiHalfEdge _
          have hp1 : Γ₁.decoration.psiHalfEdge (0, 1) = 0 := MonomialDecoration.zero_psiHalfEdge _
          rw [hp0, hp1, pixtonEdgeFactor_zero_zero]
          simp [mkW]; ring
      have hkp1 : (∏ v : Fin Γ₁.nv, pixtonKappaFactor 0 (Γ₁.decoration.kappa v)) = 1 :=
        Finset.prod_eq_one fun v _ ↦ by simp [Γ₁, MonomialDecoration.zero_kappa]
      have hlg1 : (∏ i : Fin n, pixtonLegFactor ((0 : Fin n → ℤ) i) (Γ₁.decoration.psiLeg i)) =
          1 := Finset.prod_eq_one fun i _ ↦ by simp [Γ₁, MonomialDecoration.zero_psiLeg]
      rw [hcard_iso, firstBetti_oneLoopFinGraph, pow_one, hkp1, hlg1, mul_one, mul_one, hadm]
      have hev' : ((r : ℚ) ^ 2 - 1) * (1 / 6 : ℚ) =
          (r : ℚ)⁻¹ * ∑ a : ZMod r, (a.val : ℚ) * ((-a).val : ℚ) := by
        simpa [Finset.univ_unique] using hev
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C, Nat.cast_ofNat]
      calc (((r : ℚ) ^ 2 - 1) * (1 / 24 : ℚ))
          = (1 / 2 : ℚ) * (1 / 2 : ℚ) * (((r : ℚ) ^ 2 - 1) * (1 / 6 : ℚ)) := by ring
        _ = (1 / 2 : ℚ) * (1 / 2 : ℚ) *
              ((r : ℚ)⁻¹ * ∑ a : ZMod r, (a.val : ℚ) * ((-a).val : ℚ)) := by rw [hev']
        _ = (2 : ℚ)⁻¹ * (r : ℚ)⁻¹ *
              ((1 / 2 : ℚ) * ∑ a : ZMod r, (a.val : ℚ) * ((-a).val : ℚ)) := by ring
  ext s
  simp only [algDoubleRamificationCycle_apply, Finsupp.smul_apply, smul_eq_mul,
    stratumBasis_def, Finsupp.single_apply]
  by_cases hs : s = DecoratedStratum.mk Γ₁
  · subst hs; rw [ite_eq_left hmem₁, hpoly₁]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C]
    simp [Γ₁]
  · simp only [mul_ite, mul_one, mul_zero]
    rw [ite_eq_right (Ne.symm hs)]
    by_cases hmem : s ∈ (stableDecoratedStrataUpTo 1 n 1).filter (fun s ↦ s.codimension = 1)
    · rw [ite_eq_left hmem]
      by_contra hnz
      have hex : ∃ Γ : DecoratedPrestableGraph 1 n, s = DecoratedStratum.mk Γ ∧
          Γ.graph.toDualGraph.IsBridgeFree ∧ Γ.decoration.kappaDegree = 0 ∧
          (∀ i : Fin n, Γ.decoration.psiLeg i = 0) ∧ Γ.codimension = 1 := by
        rcases Quotient.exists_rep s with ⟨Γ, rfl⟩
        have hmem' : DecoratedStratum.mk Γ ∈
            (stableDecoratedStrataUpTo 1 n 1).filter (fun s ↦ s.codimension = 1) := hmem
        have hbr := algDoubleRamificationCycle_zeroRamification_bridgeless (Γ := Γ) (by
          rw [algDoubleRamificationCycle_apply, ite_eq_left hmem']; exact hnz)
        exact ⟨Γ, rfl, hbr.1, hbr.2.1, hbr.2.2.1, hbr.2.2.2.1⟩
      obtain ⟨Γ, rfl, hbf, hkap0, hleg0, hcodΓ⟩ := hex
      obtain ⟨Γ', hΓeq, _, _, hkap1⟩ :=
        exists_rep_of_mem_stableDecoratedStrataUpTo (Finset.mem_filter.1 hmem).1
      have hne_pos : 0 < Γ.ne := by
        by_contra hle0
        have hne0 : Γ.ne = 0 := by omega
        have hpsi : Γ.decoration.psiDegree = 0 := by
          rw [MonomialDecoration.psiDegree_def]
          have h1 : (∑ h : Fin Γ.ne × Fin 2, Γ.decoration.psiHalfEdge h) = 0 := by
            rw [Fintype.sum_prod_type]
            exact Finset.sum_eq_zero fun e _ ↦ absurd e.isLt (by omega)
          have h2 : (∑ a : Fin n, Γ.decoration.psiLeg a) = 0 :=
            Finset.sum_eq_zero fun a _ ↦ hleg0 a
          omega
        have hcod0 : Γ.codimension = 0 := by
          rw [DecoratedPrestableGraph.codimension_def]; omega
        omega
      have hne1 : Γ.ne = 1 := by rw [DecoratedPrestableGraph.codimension_def] at hcodΓ; omega
      have hpsi0 : Γ.decoration.psiDegree = 0 := by
        rw [DecoratedPrestableGraph.codimension_def] at hcodΓ; omega
      have hbet_pos : 0 < Γ.graph.toDualGraph.firstBetti := by
        by_contra hb0'
        have hb0 : Γ.graph.toDualGraph.firstBetti = 0 := by omega
        exact (isBridgeFree_iff _).1 hbf _ (finDualGraph_isBridge_of_firstBetti_zero hb0 ⟨0,
          by omega⟩)
      have hnv1 : Γ.nv = 1 := by
        have hb1 := Γ.graph.toDualGraph.firstBetti_add_card_vertex
        have hpos := Γ.graph.vertexPos; simp only [Fintype.card_fin] at hb1; omega
      have hiso : Γ.Iso Γ₁ := singleVertexIso hnv1 rfl
        ⟨fun _ ↦ ⟨0, by omega⟩, fun _ ↦ ⟨0, hne_pos⟩,
          fun x ↦ Fin.ext (by omega), fun x ↦ Fin.ext (by omega)⟩
        (fun _ ↦ 1)
        (by
          have hgen := Γ.arithmeticGenus_eq; rw [arithmeticGenus_def] at hgen
          change (∑ u : Fin Γ.nv, Γ.graph.genus u) + Γ.graph.toDualGraph.firstBetti = 1 at hgen
          have hbet1 : Γ.graph.toDualGraph.firstBetti = 1 := by simp [firstBetti_def, hne1, hnv1]
          have hgv : Γ.graph.genus ⟨0, Γ.graph.vertexPos⟩ ≤ ∑ u : Fin Γ.nv, Γ.graph.genus u :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_univ (⟨0, Γ.graph.vertexPos⟩ : Fin Γ.nv))
          have hg0 : Γ.graph.genus ⟨0, Γ.graph.vertexPos⟩ = 0 := by omega
          exact hg0.symm)
        (fun v ↦ by
          obtain ⟨f⟩ := Quotient.exact hΓeq.symm
          ext a
          by_cases ha1 : a = 1
          · subst ha1
            have hle1 : Γ.decoration.kappa v 1 ≤ (Γ.decoration.kappa v).sum (fun b m ↦ b * m) := by
              by_cases hz : Γ.decoration.kappa v 1 = 0
              · rw [hz]; exact Nat.zero_le _
              · rw [Finsupp.sum]
                exact le_trans (by simp) (Finset.single_le_sum
                  (f := fun b ↦ b * Γ.decoration.kappa v b) (fun _ _ ↦ Nat.zero_le _)
                  (Finsupp.mem_support_iff.2 hz))
            have hle2 : (Γ.decoration.kappa v).sum (fun b m ↦ b * m) ≤
                Γ.decoration.kappaDegree := by
              rw [MonomialDecoration.kappaDegree_def]
              exact Finset.single_le_sum
                (f := fun u : Fin Γ.nv ↦ (Γ.decoration.kappa u).sum (fun b m ↦ b * m))
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
            have hk0 : Γ.decoration.kappa v 1 = 0 := by omega
            simp [hk0]
          · rw [← f.toHalfEdgeIso.vertexEquiv.apply_symm_apply v, f.kappa_vertexEquiv _]
            by_contra hnz; exact ha1 (hkap1 _ a hnz))
        (fun _ ↦ MonomialDecoration.zero_kappa _)
        (fun e i ↦ by
          have hle : Γ.decoration.psiHalfEdge (e, i) ≤ Γ.decoration.psiDegree := by
            rw [MonomialDecoration.psiDegree_def]
            exact Nat.le_add_right_of_le (Finset.single_le_sum
              (f := fun h : Fin Γ.ne × Fin 2 ↦ Γ.decoration.psiHalfEdge h)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (e, i)))
          omega)
        (fun _ _ ↦ MonomialDecoration.zero_psiHalfEdge _)
        hleg0 (fun _ ↦ MonomialDecoration.zero_psiLeg _)
      exact hs (DecoratedStratum.sound hiso)
    · rw [ite_eq_right hmem]

end LowGenusDR

/-! ### 2. Rose prestable graphs, weight-zero Hodge cycles, and separating clutching -/

section HodgeAndClutching

/-- Single-vertex `g`-loop prestable dual graph of arithmetic genus `g` with `n` markings. -/
@[expose] def roseFinGraph (g n : ℕ) : FinDualGraph 1 g n where
  vertexPos := Nat.one_pos
  endpoint _ _ := 0
  genus _ := 0
  marking _ := 0
  connected v w := Subsingleton.elim v w ▸ Relation.ReflTransGen.refl

@[simp] theorem firstBetti_roseFinGraph (g n : ℕ) :
    (roseFinGraph g n).toDualGraph.firstBetti = g := by
  rw [firstBetti_def]; simp [roseFinGraph]

@[simp] theorem arithmeticGenus_roseFinGraph (g n : ℕ) :
    (roseFinGraph g n).toDualGraph.arithmeticGenus = g := by
  rw [arithmeticGenus_def, firstBetti_roseFinGraph]; simp [roseFinGraph]

/-- Irreducible `g`-loop rose decorated prestable graph with zero `κ` and `ψ` monomials. -/
@[expose] def rosePrestableGraph (g n : ℕ) : DecoratedPrestableGraph g n where
  nv := 1
  ne := g
  graph := roseFinGraph g n
  arithmeticGenus_eq := arithmeticGenus_roseFinGraph g n
  decoration := 0

@[simp] theorem rosePrestableGraph_nv (g n : ℕ) : (rosePrestableGraph g n).nv = 1 := rfl
@[simp] theorem rosePrestableGraph_ne (g n : ℕ) : (rosePrestableGraph g n).ne = g := rfl

theorem arithmeticGenus_rosePrestableGraph (g n : ℕ) :
    (rosePrestableGraph g n).graph.toDualGraph.arithmeticGenus = g :=
  arithmeticGenus_roseFinGraph g n

theorem firstBetti_rosePrestableGraph (g n : ℕ) :
    (rosePrestableGraph g n).graph.toDualGraph.firstBetti = g :=
  firstBetti_roseFinGraph g n

@[simp] theorem codimension_rosePrestableGraph (g n : ℕ) :
    (rosePrestableGraph g n).codimension = g := by
  rw [DecoratedPrestableGraph.codimension_def]
  have hk : (rosePrestableGraph g n).decoration.kappaDegree = 0 :=
    MonomialDecoration.kappaDegree_zero 1 g n
  have hp : (rosePrestableGraph g n).decoration.psiDegree = 0 :=
    MonomialDecoration.psiDegree_zero 1 g n
  rw [hk, hp]; rfl

theorem isStable_rosePrestableGraph_iff (g n : ℕ) :
    (rosePrestableGraph g n).graph.toDualGraph.IsStable ↔ 2 < 2 * g + n := by
  rw [isStable_iff]
  have hlog : ∀ v : (rosePrestableGraph g n).graph.toDualGraph.Vertex,
      (rosePrestableGraph g n).graph.toDualGraph.logCanonicalDegree v = 2 * g + n - 2 := by
    intro v
    have hv_eq : ∀ u : (rosePrestableGraph g n).graph.toDualGraph.Vertex, u = v := fun u ↦
      Fin.ext (by
        have h1 : u.1 < (rosePrestableGraph g n).nv := u.isLt
        have h2 : v.1 < (rosePrestableGraph g n).nv := v.isLt
        have hnv : (rosePrestableGraph g n).nv = 1 := rfl
        omega)
    rw [logCanonicalDegree_eq_of_forall_eq _ hv_eq, (rosePrestableGraph g n).arithmeticGenus_eq,
      Fintype.card_fin]
    omega
  simp_rw [hlog]
  refine ⟨fun h ↦ by
    have h0 := h (⟨0, (rosePrestableGraph g n).graph.vertexPos⟩ :
      Fin (rosePrestableGraph g n).nv)
    omega, fun h _ ↦ by omega⟩

/-- Weight-zero Hodge cycle `((-1/24)^g / g!) [rosePrestableGraph g n]` in `StrataSpace g n`. -/
noncomputable def weightZeroHodgeCycle (g n : ℕ) : StrataSpace g n :=
  ((-1 / 24 : ℚ) ^ g / (g.factorial : ℚ)) •
    stratumBasis (DecoratedStratum.mk (rosePrestableGraph g n))

@[simp] theorem weightZeroHodgeCycle_apply (g n : ℕ) (s : DecoratedStratum g n)
    [Decidable (s = DecoratedStratum.mk (rosePrestableGraph g n))] :
    (weightZeroHodgeCycle g n) s =
      if s = DecoratedStratum.mk (rosePrestableGraph g n) then
        (-1 / 24 : ℚ) ^ g / (g.factorial : ℚ)
      else 0 := by
  classical
  rw [weightZeroHodgeCycle, Finsupp.smul_apply, smul_eq_mul, stratumBasis_def, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rw [mul_one]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · rw [mul_zero]

@[simp] theorem weightZeroHodgeCycle_self (g n : ℕ) :
    (weightZeroHodgeCycle g n) (DecoratedStratum.mk (rosePrestableGraph g n)) =
      (-1 / 24 : ℚ) ^ g / (g.factorial : ℚ) := by
  classical
  rw [weightZeroHodgeCycle_apply, ite_eq_left rfl]

theorem weightZeroHodgeCycle_zero_eq_algDR {n : ℕ} (hn : 2 < n) :
    algDoubleRamificationCycle 0 n 0 0 = weightZeroHodgeCycle 0 n := by
  have hbal : IsKBalancedRamification 0 n 0 (0 : Fin n → ℤ) := by
    simp [isKBalancedRamification_iff]
  rw [algDoubleRamificationCycle_genusZero hn hbal]
  have hiso : (trivialPrestableGraph 0 n).Iso (rosePrestableGraph 0 n) :=
    singleVertexIso rfl rfl (.refl _) (fun e ↦ Fin.elim0 e) rfl
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun e _ ↦ Fin.elim0 e) (fun e _ ↦ Fin.elim0 e)
      (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [weightZeroHodgeCycle, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
    DecoratedStratum.sound hiso]

theorem weightZeroHodgeCycle_one_eq_algDR {n : ℕ} (hn : 0 < n) :
    algDoubleRamificationCycle 1 n 0 0 = weightZeroHodgeCycle 1 n := by
  rw [algDoubleRamificationCycle_genusOne_zeroRamif hn]
  have hiso : (oneLoopPrestableGraph 0 n).Iso (rosePrestableGraph 1 n) :=
    singleVertexIso rfl rfl (.refl _) (fun _ ↦ 1) rfl
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [weightZeroHodgeCycle, DecoratedStratum.sound hiso]; norm_num

/-- All-genera rose evaluation: for all `g, n` with `2 < 2 * g + n`, the coefficient of the
`g`-loop rose stratum in `algDoubleRamificationCycle g n 0 0` equals `(-1/24)^g / g!`, matching
`weightZeroHodgeCycle g n`. -/
theorem algDoubleRamificationCycle_rose_coeff {g n : ℕ} (hgn : 2 < 2 * g + n) :
    (algDoubleRamificationCycle g n 0 0) (DecoratedStratum.mk (rosePrestableGraph g n)) =
      (weightZeroHodgeCycle g n) (DecoratedStratum.mk (rosePrestableGraph g n)) ∧
      (weightZeroHodgeCycle g n) (DecoratedStratum.mk (rosePrestableGraph g n)) =
        (-1 / 24 : ℚ) ^ g / (g.factorial : ℚ) := by
  classical
  let Γ := rosePrestableGraph g n
  have hnvΓ : Γ.nv = 1 := rfl
  have hneΓ : Γ.ne = g := rfl
  have hkap_z : ∀ v a, Γ.decoration.kappa v a = 0 := fun _ _ ↦ rfl
  have hstab : Γ.graph.toDualGraph.IsStable := (isStable_rosePrestableGraph_iff g n).2 hgn
  have hcod : Γ.codimension = g := codimension_rosePrestableGraph g n
  have hmem : DecoratedStratum.mk Γ ∈
      (stableDecoratedStrataUpTo g n g).filter (fun s ↦ s.codimension = g) :=
    Finset.mem_filter.2 ⟨mem_stableDecoratedStrataUpTo_iff hstab hcod.le
      (fun v a h ↦ absurd (hkap_z v a) h), by simpa [DecoratedStratum.codimension_mk] using hcod⟩
  have hcard_iso : Nat.card (Γ.Iso Γ) = g.factorial * 2 ^ g := by
    let eIso : Γ.Iso Γ ≃ Equiv.Perm (Fin g) × (Fin g → Equiv.Perm (Fin 2)) := {
      toFun := fun f ↦ (f.toHalfEdgeIso.edgeEquiv, f.toHalfEdgeIso.branchPerm)
      invFun := fun eb ↦
        { toHalfEdgeIso :=
            { vertexEquiv := .refl _
              edgeEquiv := eb.1
              branchPerm := eb.2
              endpoint_edgeEquiv := fun _ _ ↦ rfl
              genus_vertexEquiv := fun _ ↦ rfl
              vertexEquiv_marking := fun _ ↦ rfl }
          kappa_vertexEquiv := fun _ ↦ rfl
          psiHalfEdge_edgeEquiv := fun _ _ ↦ rfl
          psiLeg_eq := fun _ ↦ rfl }
      left_inv := fun f ↦ by
        rcases f with ⟨⟨v, e, b, _, _, _⟩, _, _, _⟩
        have hv : v = .refl _ := Equiv.ext fun x ↦ Fin.ext (by omega)
        subst hv; rfl
      right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eIso, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm,
      Fintype.card_pi, Fintype.card_fin]
    simp [Fintype.card_perm, Fintype.card_fin]
  let q : Polynomial ℚ :=
    ((Polynomial.X ^ 2 - 1) * Polynomial.C (1 / 24 : ℚ)) ^ g * Polynomial.C ((g.factorial : ℚ)⁻¹)
  have hdeg : q.natDegree ≤ 2 * g := by
    refine (Polynomial.natDegree_mul_C_le _ _).trans ((Polynomial.natDegree_pow_le).trans ?_)
    have h1 : ((Polynomial.X ^ 2 - 1) * Polynomial.C (1 / 24 : ℚ)).natDegree ≤ 2 :=
      (Polynomial.natDegree_mul_C_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans (by simp))
    exact (Nat.mul_le_mul_left g h1).trans_eq (mul_comm g 2)
  have hpoly : pixtonStratumInterpPoly g n g 0 0 (DecoratedStratum.mk Γ) = q := by
    refine pixtonStratumInterpPoly_eq_of_poly hdeg fun r hr ↦ ?_
    have hrpos : 0 < r := lt_of_lt_of_le (pixtonThreshold_pos g n 0 0) hr
    have : NeZero r := ⟨hrpos.ne'⟩
    rw [pixtonModRStrataCycle_mk_of_kappa1 0 0 hstab hcod.le
      (fun v a h ↦ absurd (hkap_z v a) h), pixtonGraphModWeight_eq_of_isStable r 0 0 hstab]
    let mkW : (Fin Γ.ne → ZMod r) → (Fin Γ.ne × Fin 2 → ZMod r) :=
      fun a ⟨e, i⟩ ↦ if i = 0 then a e else -(a e)
    have hadm_iff : ∀ w : Fin Γ.ne × Fin 2 → ZMod r,
        IsAdmissibleKModWeighting Γ.graph r 0 0 w ↔ ∀ e : Fin Γ.ne, w (e, 0) + w (e, 1) = 0 := by
      intro w
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun v ↦ ?_⟩⟩
      have hvt : vertexFlowTarget Γ.graph 0 0 v = 0 := by simp [vertexFlowTarget_def]
      rw [hvt, Int.cast_zero]
      have hfilt : (Finset.univ.filter fun x : Fin Γ.ne × Fin 2 ↦
          Γ.graph.endpoint x.1 x.2 = v) = Finset.univ := by
        ext ⟨e, i⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact Fin.ext (by dsimp only [Γ, rosePrestableGraph, roseFinGraph]; omega)
      rw [hfilt, Fintype.sum_prod_type]
      exact Finset.sum_eq_zero fun e _ ↦ by rw [Fin.sum_univ_two]; exact h e
    have hsum : (∑ w ∈ admissibleKModWeightings Γ.graph r 0 0,
        ∏ e : Fin Γ.ne, pixtonEdgeFactor (Γ.decoration.psiHalfEdge (e, 0))
          (Γ.decoration.psiHalfEdge (e, 1)) (w (e, 0)).val (w (e, 1)).val) =
        ((1 / 2 : ℚ) * ∑ a : ZMod r, ((a.val : ℚ) * ((-a).val : ℚ))) ^ g := by
      have hbij : (∑ w ∈ admissibleKModWeightings Γ.graph r 0 0,
          ∏ e : Fin Γ.ne, pixtonEdgeFactor (Γ.decoration.psiHalfEdge (e, 0))
            (Γ.decoration.psiHalfEdge (e, 1)) (w (e, 0)).val (w (e, 1)).val) =
          ∑ a : Fin Γ.ne → ZMod r,
            ∏ e : Fin Γ.ne, ((1 / 2 : ℚ) * ((a e).val : ℚ) * ((-(a e)).val : ℚ)) := by
        symm
        refine Finset.sum_bij (fun a _ ↦ mkW a) (fun a _ ↦ ?_) (fun a₁ _ a₂ _ h ↦ ?_)
          (fun w hw ↦ ?_) (fun a _ ↦ ?_)
        · rw [mem_admissibleKModWeightings_iff, hadm_iff]; intro e; simp [mkW]
        · funext e; exact congrFun h (e, 0)
        · rw [mem_admissibleKModWeightings_iff, hadm_iff] at hw
          refine ⟨fun e ↦ w (e, 0), Finset.mem_univ _, funext fun ⟨e, i⟩ ↦ ?_⟩
          fin_cases i
          · simp [mkW]
          · simp [mkW, eq_neg_of_add_eq_zero_right (hw e)]
        · refine Finset.prod_congr rfl fun e _ ↦ ?_
          have hp0 : Γ.decoration.psiHalfEdge (e, 0) = 0 := MonomialDecoration.zero_psiHalfEdge _
          have hp1 : Γ.decoration.psiHalfEdge (e, 1) = 0 := MonomialDecoration.zero_psiHalfEdge _
          rw [hp0, hp1, pixtonEdgeFactor_zero_zero]
          simp [mkW]; ring
      rw [hbij, ← Fintype.prod_sum (fun (_ : Fin Γ.ne) (x : ZMod r) ↦
        (1 / 2 : ℚ) * (x.val : ℚ) * ((-x).val : ℚ))]
      simp_rw [mul_assoc, ← Finset.mul_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hneΓ]
    have hbern := eval_oneLoopBernoulliSumPoly_eq ![0] ![1] (r := r) (by
      have hsup : (Finset.univ : Finset (Fin 1)).sup ![0] = 0 := by rw [Finset.univ_unique]; simp
      rw [hsup]; exact hrpos)
    rw [oneLoopBernoulliSumPoly_single_zero_one] at hbern
    have hbern' : (r : ℚ)⁻¹ * ∑ a : ZMod r, ((a.val : ℚ) * ((-a).val : ℚ)) =
        ((r : ℚ) ^ 2 - 1) * (1 / 6 : ℚ) := by simpa [Finset.univ_unique] using hbern.symm
    have hkp1 : (∏ v : Fin Γ.nv, pixtonKappaFactor 0 (Γ.decoration.kappa v)) = 1 :=
      Finset.prod_eq_one fun v _ ↦ by
        have hv0 : Γ.decoration.kappa v = 0 := by ext a; exact hkap_z v a
        rw [hv0, pixtonKappaFactor_zero_right]
    have hlg1 : (∏ i : Fin n, pixtonLegFactor ((0 : Fin n → ℤ) i) (Γ.decoration.psiLeg i)) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by
        have hl0 : Γ.decoration.psiLeg i = 0 := rfl
        rw [hl0, pixtonLegFactor_zero_right]
    rw [hcard_iso, firstBetti_rosePrestableGraph, hkp1, hlg1, mul_one, mul_one, hsum]
    dsimp only [q]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hrq : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hrpos.ne'
    have hbern_r : (∑ a : ZMod r, ((a.val : ℚ) * ((-a).val : ℚ))) =
        (r : ℚ) * (((r : ℚ) ^ 2 - 1) * (1 / 6 : ℚ)) := by
      calc ∑ a : ZMod r, ((a.val : ℚ) * ((-a).val : ℚ))
          = (r : ℚ) * ((r : ℚ)⁻¹ * ∑ a : ZMod r, ((a.val : ℚ) * ((-a).val : ℚ))) := by
            rw [mul_inv_cancel_left₀ hrq]
        _ = (r : ℚ) * (((r : ℚ) ^ 2 - 1) * (1 / 6 : ℚ)) := by rw [hbern']
    rw [hbern_r]
    have hbase : ((r : ℚ) ^ 2 - 1) * (1 / 24 : ℚ) = (2 : ℚ)⁻¹ * ((r : ℚ)⁻¹ *
        ((1 / 2 : ℚ) * ((r : ℚ) * (((r : ℚ) ^ 2 - 1) * (1 / 6 : ℚ))))) := by
      field_simp; ring
    rw [hbase, mul_pow, mul_pow, mul_inv, inv_pow]
    ring
  have heval_alg : (algDoubleRamificationCycle g n 0 0) (DecoratedStratum.mk Γ) =
      (-1 / 24 : ℚ) ^ g / (g.factorial : ℚ) := by
    rw [algDoubleRamificationCycle_apply, ite_eq_left hmem, hpoly]
    dsimp only [q]
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C]
    ring
  have heval_hodge : (weightZeroHodgeCycle g n) (DecoratedStratum.mk Γ) =
      (-1 / 24 : ℚ) ^ g / (g.factorial : ℚ) := weightZeroHodgeCycle_self g n
  exact ⟨heval_alg.trans heval_hodge.symm, heval_hodge⟩

private abbrev SepSplitRaw {g n : ℕ} (Γ : DecoratedPrestableGraph g n) : Type :=
  Σ (v₀ : Fin Γ.nv),
    Finset (Fin Γ.nv) × Finset (Fin Γ.ne) × Fin (Γ.graph.genus v₀ + 1) ×
      (Π a : (Γ.decoration.kappa v₀).support, Fin (Γ.decoration.kappa v₀ a.1 + 1))

private abbrev SepConn {g n : ℕ} (Γ : DecoratedPrestableGraph g n)
    (S : Finset (Fin Γ.nv)) (E : Finset (Fin Γ.ne)) (v w : ↥S) : Prop :=
  Relation.ReflTransGen (fun x y : ↥S ↦ ∃ e : ↥E,
    (Γ.graph.endpoint e.1 0 = x.1 ∧ Γ.graph.endpoint e.1 1 = y.1) ∨
    (Γ.graph.endpoint e.1 0 = y.1 ∧ Γ.graph.endpoint e.1 1 = x.1)) v w

private noncomputable def sepComponentDualGraph {g n : ℕ} (Γ : DecoratedPrestableGraph g n)
    (v₀ : Fin Γ.nv) (S : Finset (Fin Γ.nv)) (hv₀ : v₀ ∈ S) (E : Finset (Fin Γ.ne))
    (he : ∀ e ∈ E, ∀ i : Fin 2, Γ.graph.endpoint e i ∈ S)
    (k : ℕ) (legIdx : Fin k → Fin n) (hm : ∀ i : Fin k, Γ.graph.marking (legIdx i) ∈ S)
    (hc : ∀ v w : ↥S, SepConn Γ S E v w) (a₀ : ℕ) : TauCeti.DualGraph.{0, 0} (Fin (k + 1)) where
  Vertex := ↥S
  vertexNonempty := ⟨⟨v₀, hv₀⟩⟩
  Edge := ↥E
  endpoint e i := ⟨Γ.graph.endpoint e.1 i, he e.1 e.2 i⟩
  genus v := if v.1 = v₀ then a₀ else Γ.graph.genus v.1
  marking a := if h : a.1 < k then ⟨Γ.graph.marking (legIdx ⟨a.1, h⟩), hm ⟨a.1, h⟩⟩ else ⟨v₀, hv₀⟩
  connected v w := (hc v w).lift id fun _ _ ⟨e, hxy⟩ ↦ ⟨e, by
    rcases hxy with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left; exact ⟨Subtype.ext h0, Subtype.ext h1⟩
    · right; exact ⟨Subtype.ext h0, Subtype.ext h1⟩⟩

private lemma arithmeticGenus_eq_of_halfEdgeIso {ι : Type}
    {G₁ G₂ : TauCeti.DualGraph.{0, 0} ι} (h : HalfEdgeIso G₁ G₂) :
    G₁.arithmeticGenus = G₂.arithmeticGenus := by
  have hv : Fintype.card G₁.Vertex = Fintype.card G₂.Vertex := Fintype.card_congr h.vertexEquiv
  have he : Fintype.card G₁.Edge = Fintype.card G₂.Edge := Fintype.card_congr h.edgeEquiv
  have hb : G₁.firstBetti = G₂.firstBetti := by simp only [firstBetti_def, hv, he]
  have hg : (∑ v : G₁.Vertex, G₁.genus v) = ∑ v : G₂.Vertex, G₂.genus v :=
    Fintype.sum_equiv h.vertexEquiv _ _ fun v ↦ (h.genus_vertexEquiv v).symm
  simp only [arithmeticGenus_def, hb, hg]

private noncomputable def sepComponentGraph {g n : ℕ} (Γ : DecoratedPrestableGraph g n)
    (v₀ : Fin Γ.nv) (S : Finset (Fin Γ.nv)) (hv₀ : v₀ ∈ S) (E : Finset (Fin Γ.ne))
    (he : ∀ e ∈ E, ∀ i : Fin 2, Γ.graph.endpoint e i ∈ S)
    (k : ℕ) (legIdx : Fin k → Fin n) (hm : ∀ i : Fin k, Γ.graph.marking (legIdx i) ∈ S)
    (hc : ∀ v w : ↥S, SepConn Γ S E v w) (a₀ : ℕ) (κ₀ : ℕ →₀ ℕ) (g' : ℕ)
    (hg' : (sepComponentDualGraph Γ v₀ S hv₀ E he k legIdx hm hc a₀).arithmeticGenus = g') :
    DecoratedPrestableGraph g' (k + 1) := by
  classical
  let eV := S.equivFin
  let eE := E.equivFin
  let D := sepComponentDualGraph Γ v₀ S hv₀ E he k legIdx hm hc a₀
  let G := FinDualGraph.ofEquiv (G := D) eV eE
  have hgen : G.toDualGraph.arithmeticGenus = g' :=
    (arithmeticGenus_eq_of_halfEdgeIso (FinDualGraph.ofEquivIso (G := D) eV eE)).symm.trans hg'
  exact
    { nv := S.card
      ne := E.card
      graph := G
      arithmeticGenus_eq := hgen
      decoration :=
        { kappa := fun v ↦ if (eV.symm v).1 = v₀ then κ₀ else Γ.decoration.kappa (eV.symm v).1
          psiHalfEdge := fun h ↦ Γ.decoration.psiHalfEdge ((eE.symm h.1).1, h.2)
          psiLeg := fun a ↦ if h : a.1 < k then Γ.decoration.psiLeg (legIdx ⟨a.1, h⟩) else 0 } }

private lemma sepComponentGraph_iso {g n k g' : ℕ} {Γ₁ Γ₂ : DecoratedPrestableGraph g n}
    (f : Γ₁.Iso Γ₂) (legIdx : Fin k → Fin n)
    {v₀₁ : Fin Γ₁.nv} {S₁ : Finset (Fin Γ₁.nv)} {hv₀₁ : v₀₁ ∈ S₁} {E₁ : Finset (Fin Γ₁.ne)}
    {he₁ : ∀ e ∈ E₁, ∀ i : Fin 2, Γ₁.graph.endpoint e i ∈ S₁}
    {hm₁ : ∀ i : Fin k, Γ₁.graph.marking (legIdx i) ∈ S₁}
    {hc₁ : ∀ v w : ↥S₁, SepConn Γ₁ S₁ E₁ v w} {a₀₁ : ℕ} {κ₀₁ : ℕ →₀ ℕ}
    {hg₁ : (sepComponentDualGraph Γ₁ v₀₁ S₁ hv₀₁ E₁ he₁ k legIdx hm₁ hc₁ a₀₁).arithmeticGenus = g'}
    {v₀₂ : Fin Γ₂.nv} {S₂ : Finset (Fin Γ₂.nv)} {hv₀₂ : v₀₂ ∈ S₂} {E₂ : Finset (Fin Γ₂.ne)}
    {he₂ : ∀ e ∈ E₂, ∀ i : Fin 2, Γ₂.graph.endpoint e i ∈ S₂}
    {hm₂ : ∀ i : Fin k, Γ₂.graph.marking (legIdx i) ∈ S₂}
    {hc₂ : ∀ v w : ↥S₂, SepConn Γ₂ S₂ E₂ v w} {a₀₂ : ℕ} {κ₀₂ : ℕ →₀ ℕ}
    {hg₂ : (sepComponentDualGraph Γ₂ v₀₂ S₂ hv₀₂ E₂ he₂ k legIdx hm₂ hc₂ a₀₂).arithmeticGenus = g'}
    (hv₀ : v₀₂ = f.toHalfEdgeIso.vertexEquiv v₀₁)
    (hS : ∀ u, f.toHalfEdgeIso.vertexEquiv u ∈ S₂ ↔ u ∈ S₁)
    (hE : ∀ e, f.toHalfEdgeIso.edgeEquiv e ∈ E₂ ↔ e ∈ E₁)
    (ha₀ : a₀₂ = a₀₁) (hκ₀ : κ₀₂ = κ₀₁) :
    DecoratedStratum.mk
      (sepComponentGraph Γ₁ v₀₁ S₁ hv₀₁ E₁ he₁ k legIdx hm₁ hc₁ a₀₁ κ₀₁ g' hg₁) =
    DecoratedStratum.mk
      (sepComponentGraph Γ₂ v₀₂ S₂ hv₀₂ E₂ he₂ k legIdx hm₂ hc₂ a₀₂ κ₀₂ g' hg₂) := by
  classical
  apply DecoratedStratum.sound
  let fv := f.toHalfEdgeIso.vertexEquiv
  let fe := f.toHalfEdgeIso.edgeEquiv
  let eV₁ := S₁.equivFin; let eE₁ := E₁.equivFin
  let eV₂ := S₂.equivFin; let eE₂ := E₂.equivFin
  let D₁ := sepComponentDualGraph Γ₁ v₀₁ S₁ hv₀₁ E₁ he₁ k legIdx hm₁ hc₁ a₀₁
  let D₂ := sepComponentDualGraph Γ₂ v₀₂ S₂ hv₀₂ E₂ he₂ k legIdx hm₂ hc₂ a₀₂
  let hSub : HalfEdgeIso D₁ D₂ :=
    { vertexEquiv := ⟨fun x ↦ ⟨fv x.1, (hS x.1).2 x.2⟩,
        fun y ↦ ⟨fv.symm y.1, (hS _).1 (by rw [fv.apply_symm_apply]; exact y.2)⟩,
        fun x ↦ Subtype.ext (fv.symm_apply_apply x.1),
        fun y ↦ Subtype.ext (fv.apply_symm_apply y.1)⟩
      edgeEquiv := ⟨fun e ↦ ⟨fe e.1, (hE e.1).2 e.2⟩,
        fun e ↦ ⟨fe.symm e.1, (hE _).1 (by rw [fe.apply_symm_apply]; exact e.2)⟩,
        fun e ↦ Subtype.ext (fe.symm_apply_apply e.1),
        fun e ↦ Subtype.ext (fe.apply_symm_apply e.1)⟩
      branchPerm := fun e ↦ f.toHalfEdgeIso.branchPerm e.1
      endpoint_edgeEquiv := fun e i ↦ Subtype.ext (f.toHalfEdgeIso.endpoint_edgeEquiv e.1 i)
      genus_vertexEquiv := fun v ↦ by
        dsimp only [D₁, D₂, sepComponentDualGraph]
        split_ifs with h1 h2 h2
        · exact ha₀
        · exact absurd (fv.injective (h1.trans hv₀)) h2
        · exact absurd ((congrArg fv h2).trans hv₀.symm) h1
        · exact f.toHalfEdgeIso.genus_vertexEquiv v.1
      vertexEquiv_marking := fun a ↦ by
        dsimp only [D₁, D₂, sepComponentDualGraph]
        split_ifs with h
        · exact Subtype.ext (f.toHalfEdgeIso.vertexEquiv_marking _)
        · exact Subtype.ext hv₀.symm }
  let hiso : HalfEdgeIso
      (sepComponentGraph Γ₁ v₀₁ S₁ hv₀₁ E₁ he₁ k legIdx hm₁ hc₁ a₀₁ κ₀₁ g' hg₁).graph.toDualGraph
      (sepComponentGraph Γ₂ v₀₂ S₂ hv₀₂ E₂ he₂ k legIdx hm₂ hc₂ a₀₂ κ₀₂ g' hg₂).graph.toDualGraph :=
    ((FinDualGraph.ofEquivIso (G := D₁) eV₁ eE₁).symm.trans hSub).trans
      (FinDualGraph.ofEquivIso (G := D₂) eV₂ eE₂)
  refine
    { toHalfEdgeIso := hiso
      kappa_vertexEquiv := fun v ↦ by
        have hv : hiso.vertexEquiv v = eV₂ ⟨fv (eV₁.symm v).1, (hS _).2 (eV₁.symm v).2⟩ := rfl
        rw [hv]; dsimp only [sepComponentGraph]; rw [eV₂.symm_apply_apply]
        split_ifs with h1 h2 h2
        · exact hκ₀
        · exact absurd (fv.injective (h1.trans hv₀)) h2
        · exact absurd ((congrArg fv h2).trans hv₀.symm) h1
        · exact f.kappa_vertexEquiv (eV₁.symm v).1
      psiHalfEdge_edgeEquiv := fun e i ↦ by
        have he : hiso.edgeEquiv e = eE₂ ⟨fe (eE₁.symm e).1, (hE _).2 (eE₁.symm e).2⟩ := rfl
        have hb : hiso.branchPerm e = f.toHalfEdgeIso.branchPerm (eE₁.symm e).1 := by
          change (1 : Equiv.Perm (Fin 2)) *
            (f.toHalfEdgeIso.branchPerm (eE₁.symm e).1 * (1 : Equiv.Perm (Fin 2))⁻¹) = _
          simp
        rw [he, hb]; dsimp only [sepComponentGraph]; rw [eE₂.symm_apply_apply]
        exact f.psiHalfEdge_edgeEquiv (eE₁.symm e).1 i
      psiLeg_eq := fun a ↦ by
        dsimp only [sepComponentGraph]; split_ifs with h <;> [exact f.psiLeg_eq _; rfl] }

private structure SepSplitWitness (g₁ n₁ g₂ n₂ : ℕ)
    (Γ : DecoratedPrestableGraph (g₁ + g₂) (n₁ + n₂)) (d : SepSplitRaw Γ) : Prop where
  v₀_notMem : d.1 ∉ d.2.1
  edge_left : ∀ e ∈ d.2.2.1, ∀ i : Fin 2, Γ.graph.endpoint e i ∈ insert d.1 d.2.1
  edge_right : ∀ e ∈ (Finset.univ \ d.2.2.1), ∀ i : Fin 2,
    Γ.graph.endpoint e i ∈ Finset.univ \ d.2.1
  marking_left : ∀ i : Fin n₁, Γ.graph.marking (Fin.castAdd n₂ i) ∈ insert d.1 d.2.1
  marking_right : ∀ j : Fin n₂, Γ.graph.marking (Fin.natAdd n₁ j) ∈ Finset.univ \ d.2.1
  conn_left : ∀ v w : ↥(insert d.1 d.2.1), SepConn Γ (insert d.1 d.2.1) d.2.2.1 v w
  conn_right : ∀ v w : ↥(Finset.univ \ d.2.1),
    SepConn Γ (Finset.univ \ d.2.1) (Finset.univ \ d.2.2.1) v w
  genus_left : (sepComponentDualGraph Γ d.1 (insert d.1 d.2.1) (Finset.mem_insert_self _ _)
    d.2.2.1 edge_left n₁ (Fin.castAdd n₂) marking_left conn_left d.2.2.2.1.1).arithmeticGenus = g₁
  genus_right : (sepComponentDualGraph Γ d.1 (Finset.univ \ d.2.1)
    (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, v₀_notMem⟩)
    (Finset.univ \ d.2.2.1) edge_right n₂ (Fin.natAdd n₁) marking_right conn_right
    (Γ.graph.genus d.1 - d.2.2.2.1.1)).arithmeticGenus = g₂

private lemma sepComponentGraph_genus_eq_zero {g n k g' : ℕ} (Γ : DecoratedPrestableGraph g n)
    {v₀ : Fin Γ.nv} {S : Finset (Fin Γ.nv)} {hv₀ : v₀ ∈ S} {E : Finset (Fin Γ.ne)}
    {he : ∀ e ∈ E, ∀ i : Fin 2, Γ.graph.endpoint e i ∈ S}
    {legIdx : Fin k → Fin n} {hm : ∀ i : Fin k, Γ.graph.marking (legIdx i) ∈ S}
    {hc : ∀ v w : ↥S, SepConn Γ S E v w} {a₀ : ℕ} {κ₀ : ℕ →₀ ℕ}
    {hg' : (sepComponentDualGraph Γ v₀ S hv₀ E he k legIdx hm hc a₀).arithmeticGenus = g'}
    (ha₀ : a₀ = 0) (hΓg : ∀ u, Γ.graph.genus u = 0)
    (v : Fin (sepComponentGraph Γ v₀ S hv₀ E he k legIdx hm hc a₀ κ₀ g' hg').nv) :
    (sepComponentGraph Γ v₀ S hv₀ E he k legIdx hm hc a₀ κ₀ g' hg').graph.genus v = 0 := by
  have h := (FinDualGraph.ofEquivIso S.equivFin E.equivFin
    (G := sepComponentDualGraph Γ v₀ S hv₀ E he k legIdx hm hc a₀)).genus_vertexEquiv
    (S.equivFin.symm v)
  have hvv : (FinDualGraph.ofEquivIso
      (G := sepComponentDualGraph Γ v₀ S hv₀ E he k legIdx hm hc a₀)
      S.equivFin E.equivFin).vertexEquiv (S.equivFin.symm v) = v := S.equivFin.apply_symm_apply v
  have hgv : (sepComponentGraph Γ v₀ S hv₀ E he k legIdx hm hc a₀ κ₀ g' hg').graph.genus v =
      (sepComponentDualGraph Γ v₀ S hv₀ E he k legIdx hm hc a₀).genus (S.equivFin.symm v) :=
    (congrArg (sepComponentGraph Γ v₀ S hv₀ E he k legIdx hm hc a₀ κ₀ g' hg').graph.genus
      hvv).symm.trans h
  rw [hgv]; dsimp only [sepComponentDualGraph]; split_ifs <;> [exact ha₀; exact hΓg _]

private noncomputable def sepSplitLeftKappa {g n : ℕ} (Γ : DecoratedPrestableGraph g n)
    (v₀ : Fin Γ.nv)
    (κ₁ : Π a : (Γ.decoration.kappa v₀).support, Fin (Γ.decoration.kappa v₀ a.1 + 1)) :
    ℕ →₀ ℕ := by
  classical
  exact Finsupp.onFinset (Γ.decoration.kappa v₀).support
    (fun a ↦ if ha : a ∈ (Γ.decoration.kappa v₀).support then (κ₁ ⟨a, ha⟩).1 else 0)
    (fun _ ha ↦ by by_contra hnot; exact ha (dite_eq_right hnot))

private noncomputable def sepSplitRightKappa {g n : ℕ} (Γ : DecoratedPrestableGraph g n)
    (v₀ : Fin Γ.nv)
    (κ₁ : Π a : (Γ.decoration.kappa v₀).support, Fin (Γ.decoration.kappa v₀ a.1 + 1)) :
    ℕ →₀ ℕ := by
  classical
  exact Finsupp.onFinset (Γ.decoration.kappa v₀).support
    (fun a ↦ if ha : a ∈ (Γ.decoration.kappa v₀).support then
      Γ.decoration.kappa v₀ a - (κ₁ ⟨a, ha⟩).1 else 0)
    (fun _ ha ↦ by by_contra hnot; exact ha (dite_eq_right hnot))

private noncomputable def sepSplitCoeff {g₁ n₁ g₂ n₂ : ℕ}
    (Γ : DecoratedPrestableGraph (g₁ + g₂) (n₁ + n₂)) (d : SepSplitRaw Γ) : ℚ :=
  ∏ a : (Γ.decoration.kappa d.1).support, ((Γ.decoration.kappa d.1 a.1).choose (d.2.2.2.2 a).1 : ℚ)

private noncomputable def sepPullbackOnGraph (g₁ n₁ g₂ n₂ : ℕ)
    (Γ : DecoratedPrestableGraph (g₁ + g₂) (n₁ + n₂)) :
    TensorProduct ℚ (StrataSpace g₁ (n₁ + 1)) (StrataSpace g₂ (n₂ + 1)) := by
  classical
  exact ∑ d : {d : SepSplitRaw Γ // SepSplitWitness g₁ n₁ g₂ n₂ Γ d},
    sepSplitCoeff Γ d.1 •
      (stratumBasis (DecoratedStratum.mk (sepComponentGraph Γ d.1.1 (insert d.1.1 d.1.2.1)
        (Finset.mem_insert_self _ _) d.1.2.2.1 d.2.edge_left n₁ (Fin.castAdd n₂)
        d.2.marking_left d.2.conn_left d.1.2.2.2.1.1
        (sepSplitLeftKappa Γ d.1.1 d.1.2.2.2.2) g₁ d.2.genus_left)) ⊗ₜ[ℚ]
       stratumBasis (DecoratedStratum.mk (sepComponentGraph Γ d.1.1 (Finset.univ \ d.1.2.1)
        (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, d.2.v₀_notMem⟩) (Finset.univ \ d.1.2.2.1)
        d.2.edge_right n₂ (Fin.natAdd n₁) d.2.marking_right d.2.conn_right
        (Γ.graph.genus d.1.1 - d.1.2.2.2.1.1) (sepSplitRightKappa Γ d.1.1 d.1.2.2.2.2) g₂
        d.2.genus_right)))

private def mapSepSplitRaw {g n : ℕ} {Γ₁ Γ₂ : DecoratedPrestableGraph g n} (f : Γ₁.Iso Γ₂) :
    SepSplitRaw Γ₁ → SepSplitRaw Γ₂
  | ⟨v₀, V₁, E₁, a₁, κ₁⟩ =>
    ⟨f.toHalfEdgeIso.vertexEquiv v₀, V₁.image f.toHalfEdgeIso.vertexEquiv,
      E₁.image f.toHalfEdgeIso.edgeEquiv,
      Fin.cast (congrArg (· + 1) (f.toHalfEdgeIso.genus_vertexEquiv v₀).symm) a₁,
      fun ⟨a, ha⟩ ↦
        have ha' : a ∈ (Γ₁.decoration.kappa v₀).support := by
          simpa [Finsupp.mem_support_iff, f.kappa_vertexEquiv v₀] using ha
        Fin.cast (congrArg (fun φ : ℕ →₀ ℕ ↦ φ a + 1) (f.kappa_vertexEquiv v₀).symm)
          (κ₁ ⟨a, ha'⟩)⟩

private lemma sepSplitRaw_ext {g n : ℕ} {Γ : DecoratedPrestableGraph g n}
    {v₀ v₀' : Fin Γ.nv} {V₁ V₁' : Finset (Fin Γ.nv)} {E₁ E₁' : Finset (Fin Γ.ne)}
    {a₁ : Fin (Γ.graph.genus v₀ + 1)} {a₁' : Fin (Γ.graph.genus v₀' + 1)}
    {κ₁ : Π a : (Γ.decoration.kappa v₀).support, Fin (Γ.decoration.kappa v₀ a.1 + 1)}
    {κ₁' : Π a : (Γ.decoration.kappa v₀').support, Fin (Γ.decoration.kappa v₀' a.1 + 1)}
    (hv : v₀ = v₀') (hV : V₁ = V₁') (hE : E₁ = E₁') (ha : a₁.1 = a₁'.1)
    (hκ : ∀ a h₁ h₂, (κ₁ ⟨a, h₁⟩).1 = (κ₁' ⟨a, h₂⟩).1) :
    (⟨v₀, V₁, E₁, a₁, κ₁⟩ : SepSplitRaw Γ) = ⟨v₀', V₁', E₁', a₁', κ₁'⟩ := by
  subst hv; subst hV; subst hE
  congr 1; refine Prod.ext rfl (Prod.ext rfl (Prod.ext (Fin.ext ha) ?_))
  funext ⟨a, ha2⟩; exact Fin.ext (hκ a ha2 ha2)

private lemma mapSepSplitRaw_symm_left_apply {g n : ℕ} {Γ₁ Γ₂ : DecoratedPrestableGraph g n}
    (f : Γ₁.Iso Γ₂) (d : SepSplitRaw Γ₁) : mapSepSplitRaw f.symm (mapSepSplitRaw f d) = d := by
  rcases d with ⟨v₀, V₁, E₁, a₁, κ₁⟩
  let fv := f.toHalfEdgeIso.vertexEquiv; let fe := f.toHalfEdgeIso.edgeEquiv
  have hsymV : f.symm.toHalfEdgeIso.vertexEquiv = fv.symm := HalfEdgeIso.symm_vertexEquiv _
  have hsymE : f.symm.toHalfEdgeIso.edgeEquiv = fe.symm := HalfEdgeIso.symm_edgeEquiv _
  dsimp only [mapSepSplitRaw]
  exact sepSplitRaw_ext (by rw [hsymV]; exact fv.symm_apply_apply v₀)
    (by rw [hsymV, Finset.image_image]; simp [fv, Function.comp_def])
    (by rw [hsymE, Finset.image_image]; simp [fe, Function.comp_def])
    (by simp [Fin.val_cast]) (fun _ _ _ ↦ by simp [Fin.val_cast])

private lemma mapSepSplitRaw_symm_apply {g n : ℕ} {Γ₁ Γ₂ : DecoratedPrestableGraph g n}
    (f : Γ₁.Iso Γ₂) (d : SepSplitRaw Γ₂) : mapSepSplitRaw f (mapSepSplitRaw f.symm d) = d := by
  rcases d with ⟨v₀, V₁, E₁, a₁, κ₁⟩
  let fv := f.toHalfEdgeIso.vertexEquiv; let fe := f.toHalfEdgeIso.edgeEquiv
  have hsymV : f.symm.toHalfEdgeIso.vertexEquiv = fv.symm := HalfEdgeIso.symm_vertexEquiv _
  have hsymE : f.symm.toHalfEdgeIso.edgeEquiv = fe.symm := HalfEdgeIso.symm_edgeEquiv _
  dsimp only [mapSepSplitRaw]
  exact sepSplitRaw_ext (by rw [hsymV]; exact fv.apply_symm_apply v₀)
    (by rw [hsymV, Finset.image_image]; simp [fv, Function.comp_def])
    (by rw [hsymE, Finset.image_image]; simp [fe, Function.comp_def])
    (by simp [Fin.val_cast]) (fun _ _ _ ↦ by simp [Fin.val_cast])

private lemma mapSepSplitRaw_witness {g₁ n₁ g₂ n₂ : ℕ}
    {Γ₁ Γ₂ : DecoratedPrestableGraph (g₁ + g₂) (n₁ + n₂)} (f : Γ₁.Iso Γ₂)
    {d : SepSplitRaw Γ₁} (hd : SepSplitWitness g₁ n₁ g₂ n₂ Γ₁ d) :
    SepSplitWitness g₁ n₁ g₂ n₂ Γ₂ (mapSepSplitRaw f d) := by
  rcases d with ⟨v₀, V₁, E₁, a₁, κ₁⟩
  let fv := f.toHalfEdgeIso.vertexEquiv
  let fe := f.toHalfEdgeIso.edgeEquiv
  have hmemS1 : ∀ u, fv u ∈ insert (fv v₀) (V₁.image fv) ↔ u ∈ insert v₀ V₁ := fun u ↦ by
    simp [fv.injective.eq_iff]
  have hmemS2 : ∀ u, fv u ∈ Finset.univ \ V₁.image fv ↔ u ∈ Finset.univ \ V₁ := fun u ↦ by simp
  have hmemE1 : ∀ e, fe e ∈ E₁.image fe ↔ e ∈ E₁ := fun e ↦ by simp
  have hmemE2 : ∀ e, fe e ∈ Finset.univ \ E₁.image fe ↔ e ∈ Finset.univ \ E₁ := fun e ↦ by simp
  have hv0' : fv v₀ ∉ V₁.image fv := by simp [hd.v₀_notMem]
  have hend_map : ∀ {e₀ : Fin Γ₁.ne} {i : Fin 2}, ∃ j : Fin 2,
      Γ₂.graph.endpoint (fe e₀) i = fv (Γ₁.graph.endpoint e₀ j) := fun {e₀} {i} ↦ by
    obtain ⟨j, hj⟩ := (f.toHalfEdgeIso.branchPerm e₀).surjective i
    refine ⟨j, ?_⟩
    rw [← hj]
    exact f.toHalfEdgeIso.endpoint_edgeEquiv e₀ j
  have he1' : ∀ e ∈ E₁.image fe, ∀ i : Fin 2,
      Γ₂.graph.endpoint e i ∈ insert (fv v₀) (V₁.image fv) := fun e he i ↦ by
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨j, hj⟩ := hend_map (e₀ := e₀) (i := i)
    rw [hj]; exact (hmemS1 _).2 (hd.edge_left e₀ he₀ j)
  have he2' : ∀ e ∈ Finset.univ \ E₁.image fe, ∀ i : Fin 2,
      Γ₂.graph.endpoint e i ∈ Finset.univ \ V₁.image fv := fun e he i ↦ by
    obtain ⟨e₀, rfl⟩ := fe.surjective e
    have he₀ : e₀ ∈ Finset.univ \ E₁ := by simpa [hmemE2] using he
    obtain ⟨j, hj⟩ := hend_map (e₀ := e₀) (i := i)
    rw [hj]; exact (hmemS2 _).2 (hd.edge_right e₀ he₀ j)
  have hm1' : ∀ i : Fin n₁, Γ₂.graph.marking (Fin.castAdd n₂ i) ∈
      insert (fv v₀) (V₁.image fv) := fun i ↦ by
    have hm := f.toHalfEdgeIso.vertexEquiv_marking (Fin.castAdd n₂ i)
    change fv (Γ₁.graph.marking (Fin.castAdd n₂ i)) = Γ₂.graph.marking (Fin.castAdd n₂ i) at hm
    rw [← hm]; exact (hmemS1 _).2 (hd.marking_left i)
  have hm2' : ∀ j : Fin n₂, Γ₂.graph.marking (Fin.natAdd n₁ j) ∈
      Finset.univ \ V₁.image fv := fun j ↦ by
    have hm := f.toHalfEdgeIso.vertexEquiv_marking (Fin.natAdd n₁ j)
    change fv (Γ₁.graph.marking (Fin.natAdd n₁ j)) = Γ₂.graph.marking (Fin.natAdd n₁ j) at hm
    rw [← hm]; exact (hmemS2 _).2 (hd.marking_right j)
  have hconn_lift : ∀ {S₁' : Finset (Fin Γ₁.nv)} {S₂' : Finset (Fin Γ₂.nv)}
      {E₁' : Finset (Fin Γ₁.ne)} {E₂' : Finset (Fin Γ₂.ne)},
      (∀ u, fv u ∈ S₂' ↔ u ∈ S₁') → (∀ e, fe e ∈ E₂' ↔ e ∈ E₁') →
      (∀ v w : ↥S₁', SepConn Γ₁ S₁' E₁' v w) → (∀ v w : ↥S₂', SepConn Γ₂ S₂' E₂' v w) := by
    intro S₁' S₂' E₁' E₂' hS hE hc ⟨v, hv⟩ ⟨w, hw⟩
    obtain ⟨v₁, rfl⟩ := fv.surjective v; obtain ⟨w₁, rfl⟩ := fv.surjective w
    refine (hc ⟨v₁, (hS v₁).1 hv⟩ ⟨w₁, (hS w₁).1 hw⟩).lift
      (fun x : ↥S₁' ↦ (⟨fv x.1, (hS x.1).2 x.2⟩ : ↥S₂')) fun x y ⟨e, hxy⟩ ↦ ?_
    refine ⟨⟨fe e.1, (hE e.1).2 e.2⟩, ?_⟩
    have h0 := f.toHalfEdgeIso.endpoint_edgeEquiv e.1 0
    have h1 := f.toHalfEdgeIso.endpoint_edgeEquiv e.1 1
    change Γ₂.graph.endpoint (fe e.1) (f.toHalfEdgeIso.branchPerm e.1 0) =
      fv (Γ₁.graph.endpoint e.1 0) at h0
    change Γ₂.graph.endpoint (fe e.1) (f.toHalfEdgeIso.branchPerm e.1 1) =
      fv (Γ₁.graph.endpoint e.1 1) at h1
    have h01 : f.toHalfEdgeIso.branchPerm e.1 0 = 0 ∨ f.toHalfEdgeIso.branchPerm e.1 0 = 1 := by
      omega
    rcases h01 with hb0 | hb0
    · have hb1 : f.toHalfEdgeIso.branchPerm e.1 1 = 1 := by
        have := (f.toHalfEdgeIso.branchPerm e.1).injective.ne (by decide : (1 : Fin 2) ≠ 0)
        omega
      rw [hb0] at h0; rw [hb1] at h1
      rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · left; exact ⟨h0.trans (congrArg fv hx), h1.trans (congrArg fv hy)⟩
      · right; exact ⟨h0.trans (congrArg fv hx), h1.trans (congrArg fv hy)⟩
    · have hb1 : f.toHalfEdgeIso.branchPerm e.1 1 = 0 := by
        have := (f.toHalfEdgeIso.branchPerm e.1).injective.ne (by decide : (1 : Fin 2) ≠ 0)
        omega
      rw [hb0] at h0; rw [hb1] at h1
      rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · right; exact ⟨h1.trans (congrArg fv hy), h0.trans (congrArg fv hx)⟩
      · left; exact ⟨h1.trans (congrArg fv hy), h0.trans (congrArg fv hx)⟩
  have hc1' := hconn_lift hmemS1 hmemE1 hd.conn_left
  have hc2' := hconn_lift hmemS2 hmemE2 hd.conn_right
  let mkSubIso : ∀ {k' : ℕ} (legIdx : Fin k' → Fin (n₁ + n₂))
      {S₁' : Finset (Fin Γ₁.nv)} {S₂' : Finset (Fin Γ₂.nv)}
      {E₁' : Finset (Fin Γ₁.ne)} {E₂' : Finset (Fin Γ₂.ne)}
      {hv₁ : v₀ ∈ S₁'} {hv₂ : fv v₀ ∈ S₂'}
      {he₁' : ∀ e ∈ E₁', ∀ i, Γ₁.graph.endpoint e i ∈ S₁'}
      {he₂' : ∀ e ∈ E₂', ∀ i, Γ₂.graph.endpoint e i ∈ S₂'}
      {hm₁' : ∀ i, Γ₁.graph.marking (legIdx i) ∈ S₁'}
      {hm₂' : ∀ i, Γ₂.graph.marking (legIdx i) ∈ S₂'}
      {hc₁' : ∀ v w : ↥S₁', SepConn Γ₁ S₁' E₁' v w}
      {hc₂' : ∀ v w : ↥S₂', SepConn Γ₂ S₂' E₂' v w} {a₀₁ a₀₂ : ℕ},
      (∀ u, fv u ∈ S₂' ↔ u ∈ S₁') → (∀ e, fe e ∈ E₂' ↔ e ∈ E₁') → a₀₂ = a₀₁ →
      HalfEdgeIso
        (sepComponentDualGraph Γ₁ v₀ S₁' hv₁ E₁' he₁' k' legIdx hm₁' hc₁' a₀₁)
        (sepComponentDualGraph Γ₂ (fv v₀) S₂' hv₂ E₂' he₂' k' legIdx hm₂' hc₂' a₀₂) := by
    intro k' legIdx S₁' S₂' E₁' E₂' hv₁ hv₂ he₁' he₂' hm₁' hm₂' hc₁' hc₂' a₀₁ a₀₂ hS hE ha
    exact
      { vertexEquiv := ⟨fun x ↦ ⟨fv x.1, (hS x.1).2 x.2⟩,
          fun y ↦ ⟨fv.symm y.1, (hS _).1 (by rw [fv.apply_symm_apply]; exact y.2)⟩,
          fun x ↦ Subtype.ext (fv.symm_apply_apply x.1),
          fun y ↦ Subtype.ext (fv.apply_symm_apply y.1)⟩
        edgeEquiv := ⟨fun e ↦ ⟨fe e.1, (hE e.1).2 e.2⟩,
          fun e ↦ ⟨fe.symm e.1, (hE _).1 (by rw [fe.apply_symm_apply]; exact e.2)⟩,
          fun e ↦ Subtype.ext (fe.symm_apply_apply e.1),
          fun e ↦ Subtype.ext (fe.apply_symm_apply e.1)⟩
        branchPerm := fun e ↦ f.toHalfEdgeIso.branchPerm e.1
        endpoint_edgeEquiv := fun e i ↦ Subtype.ext (f.toHalfEdgeIso.endpoint_edgeEquiv e.1 i)
        genus_vertexEquiv := fun v ↦ by
          dsimp only [sepComponentDualGraph]
          split_ifs with h1 h2 h2
          · exact ha
          · exact absurd (fv.injective h1) h2
          · exact absurd (congrArg fv h2) h1
          · exact f.toHalfEdgeIso.genus_vertexEquiv v.1
        vertexEquiv_marking := fun a ↦ by
          dsimp only [sepComponentDualGraph]
          split_ifs with h
          · exact Subtype.ext (f.toHalfEdgeIso.vertexEquiv_marking _)
          · rfl }
  refine ⟨hv0', he1', he2', hm1', hm2', hc1', hc2', ?_, ?_⟩
  · exact (arithmeticGenus_eq_of_halfEdgeIso
      (mkSubIso (Fin.castAdd n₂) hmemS1 hmemE1 rfl)).symm.trans hd.genus_left
  · exact (arithmeticGenus_eq_of_halfEdgeIso (mkSubIso (Fin.natAdd n₁) hmemS2 hmemE2 (by
      dsimp only [mapSepSplitRaw]
      simp only [Fin.val_cast]
      exact congrArg (· - a₁.1) (f.toHalfEdgeIso.genus_vertexEquiv v₀)))).symm.trans
      hd.genus_right

private lemma sepPullbackOnGraph_congr (g₁ n₁ g₂ n₂ : ℕ)
    {Γ₁ Γ₂ : DecoratedPrestableGraph (g₁ + g₂) (n₁ + n₂)} (f : Γ₁.Iso Γ₂) :
    sepPullbackOnGraph g₁ n₁ g₂ n₂ Γ₁ = sepPullbackOnGraph g₁ n₁ g₂ n₂ Γ₂ := by
  classical
  let fv := f.toHalfEdgeIso.vertexEquiv
  let fe := f.toHalfEdgeIso.edgeEquiv
  refine Finset.sum_bij (fun d _ ↦ ⟨mapSepSplitRaw f d.1, mapSepSplitRaw_witness f d.2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun d₁ _ d₂ _ h ↦ Subtype.ext (by
      have h1 := congrArg (fun x ↦ mapSepSplitRaw f.symm x.1) h
      rwa [mapSepSplitRaw_symm_left_apply f d₁.1,
        mapSepSplitRaw_symm_left_apply f d₂.1] at h1))
    (fun d₂ _ ↦ ⟨⟨mapSepSplitRaw f.symm d₂.1, mapSepSplitRaw_witness f.symm d₂.2⟩,
      Finset.mem_univ _, Subtype.ext (mapSepSplitRaw_symm_apply f d₂.1)⟩)
    fun ⟨⟨v₀, V₁, E₁, a₁, κ₁⟩, hd⟩ _ ↦ ?_
  dsimp only
  have hd2 := mapSepSplitRaw_witness f hd
  have hkap_eq : Γ₂.decoration.kappa (fv v₀) = Γ₁.decoration.kappa v₀ :=
    f.kappa_vertexEquiv v₀
  have hcoeff : sepSplitCoeff Γ₁ ⟨v₀, V₁, E₁, a₁, κ₁⟩ =
      sepSplitCoeff Γ₂ (mapSepSplitRaw f ⟨v₀, V₁, E₁, a₁, κ₁⟩) := by
    simp only [sepSplitCoeff, mapSepSplitRaw]
    refine Finset.prod_bij (fun a _ ↦ ⟨a.1, by rw [f.kappa_vertexEquiv v₀]; exact a.2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun b _ ↦ ⟨⟨b.1, by
        rw [Finsupp.mem_support_iff, ← f.kappa_vertexEquiv v₀]
        exact Finsupp.mem_support_iff.1 b.2⟩, Finset.mem_univ _, rfl⟩)
      fun ⟨a, ha⟩ _ ↦ by
        simp only [Fin.val_cast]
        exact congrArg (fun m : ℕ ↦ ((m.choose (κ₁ ⟨a, ha⟩).1 : ℚ)))
          (congrArg (fun φ : ℕ →₀ ℕ ↦ φ a) (f.kappa_vertexEquiv v₀).symm)
  have hκL : sepSplitLeftKappa Γ₂ (fv v₀) (mapSepSplitRaw f ⟨v₀, V₁, E₁, a₁, κ₁⟩).2.2.2.2 =
      sepSplitLeftKappa Γ₁ v₀ κ₁ := by
    ext a
    simp only [sepSplitLeftKappa, Finsupp.onFinset_apply, mapSepSplitRaw]
    split_ifs with h1 h2 h2
    · simp
    · exact absurd (by rwa [hkap_eq] at h1) h2
    · exact absurd (by rwa [← hkap_eq] at h2) h1
    · rfl
  have hκR : sepSplitRightKappa Γ₂ (fv v₀) (mapSepSplitRaw f ⟨v₀, V₁, E₁, a₁, κ₁⟩).2.2.2.2 =
      sepSplitRightKappa Γ₁ v₀ κ₁ := by
    ext a
    simp only [sepSplitRightKappa, Finsupp.onFinset_apply, mapSepSplitRaw]
    split_ifs with h1 h2 h2
    · simp [hkap_eq]
    · exact absurd (by rwa [hkap_eq] at h1) h2
    · exact absurd (by rwa [← hkap_eq] at h2) h1
    · rfl
  have hL : DecoratedStratum.mk (sepComponentGraph Γ₁ v₀ (insert v₀ V₁)
        (Finset.mem_insert_self _ _) E₁ hd.edge_left n₁ (Fin.castAdd n₂) hd.marking_left
        hd.conn_left a₁.1 (sepSplitLeftKappa Γ₁ v₀ κ₁) g₁ hd.genus_left) =
      DecoratedStratum.mk (sepComponentGraph Γ₂ (mapSepSplitRaw f ⟨v₀, V₁, E₁, a₁, κ₁⟩).1
        (insert (mapSepSplitRaw f ⟨v₀, V₁, E₁, a₁, κ₁⟩).1
          (mapSepSplitRaw f ⟨v₀, V₁, E₁, a₁, κ₁⟩).2.1)
        (Finset.mem_insert_self _ _) (mapSepSplitRaw f ⟨v₀, V₁, E₁, a₁, κ₁⟩).2.2.1
        hd2.edge_left n₁ (Fin.castAdd n₂) hd2.marking_left hd2.conn_left
        (mapSepSplitRaw f ⟨v₀, V₁, E₁, a₁, κ₁⟩).2.2.2.1.1
        (sepSplitLeftKappa Γ₂ (mapSepSplitRaw f ⟨v₀, V₁, E₁, a₁, κ₁⟩).1
          (mapSepSplitRaw f ⟨v₀, V₁, E₁, a₁, κ₁⟩).2.2.2.2) g₁ hd2.genus_left) :=
    sepComponentGraph_iso f (Fin.castAdd n₂) (hg₁ := hd.genus_left) (hg₂ := hd2.genus_left) rfl
      (fun u ↦ by dsimp only [mapSepSplitRaw]; simp)
      (fun e ↦ by dsimp only [mapSepSplitRaw]; simp)
      (by dsimp only [mapSepSplitRaw]; simp [Fin.val_cast]) hκL
  have hR : DecoratedStratum.mk (sepComponentGraph Γ₁ v₀ (Finset.univ \ V₁)
        (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hd.v₀_notMem⟩) (Finset.univ \ E₁) hd.edge_right
        n₂ (Fin.natAdd n₁) hd.marking_right hd.conn_right (Γ₁.graph.genus v₀ - a₁.1)
        (sepSplitRightKappa Γ₁ v₀ κ₁) g₂ hd.genus_right) =
      DecoratedStratum.mk (sepComponentGraph Γ₂ (mapSepSplitRaw f ⟨v₀, V₁, E₁, a₁, κ₁⟩).1
        (Finset.univ \ (mapSepSplitRaw f ⟨v₀, V₁, E₁, a₁, κ₁⟩).2.1)
        (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hd2.v₀_notMem⟩)
        (Finset.univ \ (mapSepSplitRaw f ⟨v₀, V₁, E₁, a₁, κ₁⟩).2.2.1)
        hd2.edge_right n₂ (Fin.natAdd n₁) hd2.marking_right hd2.conn_right
        (Γ₂.graph.genus (mapSepSplitRaw f ⟨v₀, V₁, E₁, a₁, κ₁⟩).1 -
          (mapSepSplitRaw f ⟨v₀, V₁, E₁, a₁, κ₁⟩).2.2.2.1.1)
        (sepSplitRightKappa Γ₂ (mapSepSplitRaw f ⟨v₀, V₁, E₁, a₁, κ₁⟩).1
          (mapSepSplitRaw f ⟨v₀, V₁, E₁, a₁, κ₁⟩).2.2.2.2) g₂ hd2.genus_right) :=
    sepComponentGraph_iso f (Fin.natAdd n₁) (hg₁ := hd.genus_right) (hg₂ := hd2.genus_right) rfl
      (fun u ↦ by dsimp only [mapSepSplitRaw]; simp)
      (fun e ↦ by dsimp only [mapSepSplitRaw]; simp)
      (by
        dsimp only [mapSepSplitRaw]
        have hgv : Γ₂.graph.genus (f.toHalfEdgeIso.vertexEquiv v₀) = Γ₁.graph.genus v₀ :=
          f.toHalfEdgeIso.genus_vertexEquiv v₀
        simp only [Fin.val_cast, hgv]) hκR
  rw [hcoeff, hL, hR]

/-- Separating clutching pullback `ξ_{g₁, n₁; g₂, n₂}^*` on `StrataSpace (g₁ + g₂) (n₁ + n₂)`,
summing over all transversal separating vertex/edge/genus/decoration splits into
`StrataSpace g₁ (n₁ + 1) ⊗[ℚ] StrataSpace g₂ (n₂ + 1)`. -/
noncomputable def separatingClutchingPullback (g₁ n₁ g₂ n₂ : ℕ) :
    StrataSpace (g₁ + g₂) (n₁ + n₂) →ₗ[ℚ]
      TensorProduct ℚ (StrataSpace g₁ (n₁ + 1)) (StrataSpace g₂ (n₂ + 1)) :=
  Finsupp.lsum ℚ fun s ↦ LinearMap.toSpanSingleton ℚ _
    (Quotient.liftOn s (sepPullbackOnGraph g₁ n₁ g₂ n₂)
      fun _ _ ⟨f⟩ ↦ sepPullbackOnGraph_congr g₁ n₁ g₂ n₂ f)

/-- Separating clutching restriction of the weight-zero Hodge cycle:
`separatingClutchingPullback` sends `weightZeroHodgeCycle (g₁ + g₂) (n₁ + n₂)` to
`weightZeroHodgeCycle g₁ (n₁ + 1) ⊗ₜ[ℚ] weightZeroHodgeCycle g₂ (n₂ + 1)` (hence matching
`algDoubleRamificationCycle` whenever `g₁ + g₂ ≤ 1` with stable factors). -/
theorem algebraicDR_weightZeroHodge_clutchingRestrict (g₁ n₁ g₂ n₂ : ℕ) :
    separatingClutchingPullback g₁ n₁ g₂ n₂ (weightZeroHodgeCycle (g₁ + g₂) (n₁ + n₂)) =
      weightZeroHodgeCycle g₁ (n₁ + 1) ⊗ₜ[ℚ] weightZeroHodgeCycle g₂ (n₂ + 1) := by
  classical
  let Γ := rosePrestableGraph (g₁ + g₂) (n₁ + n₂)
  have hnvΓ : Γ.nv = 1 := rfl
  have hΓg : ∀ u : Fin Γ.nv, Γ.graph.genus u = 0 := fun _ ↦ rfl
  have hrose : sepPullbackOnGraph g₁ n₁ g₂ n₂ Γ =
      ((Nat.choose (g₁ + g₂) g₁ : ℚ)) •
        (stratumBasis (DecoratedStratum.mk (rosePrestableGraph g₁ (n₁ + 1))) ⊗ₜ[ℚ]
          stratumBasis (DecoratedStratum.mk (rosePrestableGraph g₂ (n₂ + 1)))) := by
    let mkDatum : {E₁ : Finset (Fin (g₁ + g₂)) // E₁.card = g₁} →
        {d : SepSplitRaw Γ // SepSplitWitness g₁ n₁ g₂ n₂ Γ d} := fun ⟨E₁, hE₁⟩ ↦
      ⟨⟨⟨0, Γ.graph.vertexPos⟩, ∅, E₁, ⟨0, Nat.zero_lt_succ _⟩,
        fun a ↦ absurd (Finsupp.mem_support_iff.1 a.2) (not_not.2 rfl)⟩,
        by
          have hcard2 : (Finset.univ \ E₁).card = g₂ := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hE₁]
            omega
          refine ⟨Finset.notMem_empty _, fun _ _ _ ↦ Finset.mem_insert_self _ _,
            fun _ _ _ ↦ Finset.mem_sdiff.2 ⟨Finset.mem_univ _, Finset.notMem_empty _⟩,
            fun _ ↦ Finset.mem_insert_self _ _,
            fun _ ↦ Finset.mem_sdiff.2 ⟨Finset.mem_univ _, Finset.notMem_empty _⟩,
            fun v w ↦ by
              have hv := v.1.isLt; have hw := w.1.isLt
              have hvw : v = w := Subtype.ext (Fin.ext (by omega))
              subst hvw; exact Relation.ReflTransGen.refl,
            fun v w ↦ by
              have hv := v.1.isLt; have hw := w.1.isLt
              have hvw : v = w := Subtype.ext (Fin.ext (by omega))
              subst hvw; exact Relation.ReflTransGen.refl, ?_, ?_⟩
          · rw [arithmeticGenus_def, firstBetti_def]
            let S₁ : Finset (Fin Γ.nv) := insert (⟨0, Γ.graph.vertexPos⟩ : Fin Γ.nv) ∅
            let E₁' : Finset (Fin Γ.ne) := E₁
            have hvc : Fintype.card ↥S₁ = 1 := by
              rw [Fintype.card_coe]; exact Finset.card_singleton _
            have hec : Fintype.card ↥E₁' = g₁ := by rw [Fintype.card_coe]; exact hE₁
            have hgs : ∀ v : ↥S₁,
                (if v.1 = ⟨0, Γ.graph.vertexPos⟩ then 0 else Γ.graph.genus v.1) = 0 := fun v ↦ by
              split_ifs <;> rfl
            change (∑ v : ↥S₁, if v.1 = ⟨0, Γ.graph.vertexPos⟩ then 0 else Γ.graph.genus v.1) +
              (Fintype.card ↥E₁' + 1 - Fintype.card ↥S₁) = g₁
            rw [Finset.sum_eq_zero (fun v _ ↦ hgs v), zero_add, hvc, hec]
            omega
          · rw [arithmeticGenus_def, firstBetti_def]
            let S₂ : Finset (Fin Γ.nv) := Finset.univ \ (∅ : Finset (Fin Γ.nv))
            let E₂' : Finset (Fin Γ.ne) := Finset.univ \ E₁
            have hvc : Fintype.card ↥S₂ = 1 := by
              rw [Fintype.card_coe]; dsimp [S₂]
              rw [Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin]; rfl
            have hec : Fintype.card ↥E₂' = g₂ := by rw [Fintype.card_coe]; exact hcard2
            have hgs : ∀ v : ↥S₂,
                (if v.1 = ⟨0, Γ.graph.vertexPos⟩ then Γ.graph.genus ⟨0, Γ.graph.vertexPos⟩ - 0
                  else Γ.graph.genus v.1) = 0 := fun v ↦ by
              split_ifs <;> rfl
            change (∑ v : ↥S₂, if v.1 = ⟨0, Γ.graph.vertexPos⟩ then
                Γ.graph.genus ⟨0, Γ.graph.vertexPos⟩ - 0 else Γ.graph.genus v.1) +
              (Fintype.card ↥E₂' + 1 - Fintype.card ↥S₂) = g₂
            rw [Finset.sum_eq_zero (fun v _ ↦ hgs v), zero_add, hvc, hec]
            omega⟩
    have hsum_bij : sepPullbackOnGraph g₁ n₁ g₂ n₂ Γ =
        ∑ _E₁ : {E₁ : Finset (Fin (g₁ + g₂)) // E₁.card = g₁},
          (stratumBasis (DecoratedStratum.mk (rosePrestableGraph g₁ (n₁ + 1))) ⊗ₜ[ℚ]
            stratumBasis (DecoratedStratum.mk (rosePrestableGraph g₂ (n₂ + 1)))) := by
      rw [sepPullbackOnGraph]
      symm
      refine Finset.sum_bij (fun E _ ↦ mkDatum E) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x ↦ x.1.2.2.1) h)) (fun d _ ↦ ?_)
        (fun E _ ↦ ?_)
      · rcases d with ⟨⟨v₀, V₁, E₁, a₁, κ₁⟩, hd⟩
        have hv0 : v₀ = ⟨0, Γ.graph.vertexPos⟩ := Fin.ext (by omega)
        have hV1 : V₁ = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦
          hd.v₀_notMem (by rwa [show x = v₀ from Fin.ext (by omega)] at hx)
        have ha1 : a₁.1 = 0 := by
          have := a₁.isLt; have hz : Γ.graph.genus v₀ = 0 := rfl; omega
        have hE1 : E₁.card = g₁ := by
          have hg := hd.genus_left; rw [arithmeticGenus_def, firstBetti_def] at hg
          let S₁ : Finset (Fin Γ.nv) := insert v₀ V₁
          have hvc : Fintype.card ↥S₁ = 1 := by
            rw [Fintype.card_coe]; dsimp [S₁]; rw [hv0, hV1]; exact Finset.card_singleton _
          have hec : Fintype.card ↥E₁ = E₁.card := Fintype.card_coe E₁
          have hgs : ∀ v : ↥S₁,
              (if v.1 = v₀ then a₁.1 else Γ.graph.genus v.1) = 0 := fun v ↦ by
            split_ifs <;> [exact ha1; rfl]
          change (∑ v : ↥S₁, if v.1 = v₀ then a₁.1 else Γ.graph.genus v.1) +
            (Fintype.card ↥E₁ + 1 - Fintype.card ↥S₁) = g₁ at hg
          rw [Finset.sum_eq_zero (fun v _ ↦ hgs v), zero_add, hvc, hec] at hg
          omega
        refine ⟨⟨E₁, hE1⟩, Finset.mem_univ _, Subtype.ext ?_⟩
        exact sepSplitRaw_ext hv0.symm hV1.symm rfl ha1.symm
          (fun _ h₁ _ ↦ absurd (Finsupp.mem_support_iff.1 h₁) (not_not.2 rfl))
      · have hcoeff : sepSplitCoeff Γ (mkDatum E).1 = 1 := Finset.prod_eq_one fun a _ ↦
          absurd (Finsupp.mem_support_iff.1 a.2) (not_not.2 rfl)
        have hrose_comp : ∀ {S : Finset (Fin Γ.nv)} {hv₀ : (mkDatum E).1.1 ∈ S}
            {E' : Finset (Fin Γ.ne)} {he : ∀ e ∈ E', ∀ i : Fin 2, Γ.graph.endpoint e i ∈ S}
            {k : ℕ} {legIdx : Fin k → Fin (n₁ + n₂)}
            {hm : ∀ i : Fin k, Γ.graph.marking (legIdx i) ∈ S}
            {hc : ∀ v w : ↥S, SepConn Γ S E' v w} {a₀ : ℕ} {κ₀ : ℕ →₀ ℕ} {g' : ℕ}
            {hg' : (sepComponentDualGraph Γ (mkDatum E).1.1 S hv₀ E' he k legIdx hm hc
              a₀).arithmeticGenus = g'},
            S.card = 1 → E'.card = g' → a₀ = 0 → κ₀ = 0 →
            DecoratedStratum.mk
              (sepComponentGraph Γ (mkDatum E).1.1 S hv₀ E' he k legIdx hm hc a₀ κ₀ g' hg') =
            DecoratedStratum.mk (rosePrestableGraph g' (k + 1)) := by
          intro S hv₀ E' he k legIdx hm hc a₀ κ₀ g' hg' hS hE ha₀ hκ₀
          apply DecoratedStratum.sound
          refine singleVertexIso hS rfl (Fin.castOrderIso hE).toEquiv (fun _ ↦ 1)
            ((sepComponentGraph_genus_eq_zero Γ ha₀ hΓg _).symm)
            (fun v ↦ by
              dsimp only [sepComponentGraph]
              split_ifs <;> [exact hκ₀; rfl])
            (fun _ ↦ MonomialDecoration.zero_kappa _) (fun _ _ ↦ rfl)
            (fun _ _ ↦ MonomialDecoration.zero_psiHalfEdge _)
            (fun a ↦ by dsimp only [sepComponentGraph]; split_ifs <;> rfl)
            (fun _ ↦ MonomialDecoration.zero_psiLeg _)
        have hL := hrose_comp (hg' := (mkDatum E).2.genus_left)
          (κ₀ := sepSplitLeftKappa Γ (mkDatum E).1.1 (mkDatum E).1.2.2.2.2)
          (Finset.card_singleton _) E.2 rfl
          (by ext a; dsimp only [sepSplitLeftKappa]; rw [Finsupp.onFinset_apply]
              split_ifs with h1 <;> [exact absurd (Finsupp.mem_support_iff.1 h1) (not_not.2 rfl);
                rfl])
        have hcard2 : (Finset.univ \ E.1).card = g₂ := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, E.2]; omega
        have hR := hrose_comp (hg' := (mkDatum E).2.genus_right)
          (κ₀ := sepSplitRightKappa Γ (mkDatum E).1.1 (mkDatum E).1.2.2.2.2)
          (by dsimp only [mkDatum]; rw [Finset.sdiff_empty, Finset.card_univ, Fintype.card_fin,
            hnvΓ])
          hcard2 rfl
          (by ext a; dsimp only [sepSplitRightKappa]; rw [Finsupp.onFinset_apply]
              split_ifs with h1 <;> [exact absurd (Finsupp.mem_support_iff.1 h1) (not_not.2 rfl);
                rfl])
        rw [hcoeff, one_smul, hL, hR]
    have hcard_pow : Fintype.card {E₁ : Finset (Fin (g₁ + g₂)) // E₁.card = g₁} =
        Nat.choose (g₁ + g₂) g₁ := by
      have heq : Fintype.card {E₁ : Finset (Fin (g₁ + g₂)) // E₁.card = g₁} =
          Fintype.card ↥(Finset.powersetCard g₁ (Finset.univ : Finset (Fin (g₁ + g₂)))) :=
        Fintype.card_congr
          ⟨fun E ↦ ⟨E.1, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, E.2⟩⟩,
            fun E ↦ ⟨E.1, (Finset.mem_powersetCard.1 E.2).2⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [heq, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hsum_bij, Finset.sum_const, Finset.card_univ, hcard_pow, ← Nat.cast_smul_eq_nsmul ℚ]
  rw [weightZeroHodgeCycle, map_smul, separatingClutchingPullback, Finsupp.lsum_apply,
    stratumBasis_def, Finsupp.sum_single_index (by simp), LinearMap.toSpanSingleton_apply,
    one_smul, show Quotient.liftOn (DecoratedStratum.mk Γ) (sepPullbackOnGraph g₁ n₁ g₂ n₂)
      (fun _ _ ⟨f⟩ ↦ sepPullbackOnGraph_congr g₁ n₁ g₂ n₂ f) = sepPullbackOnGraph g₁ n₁ g₂ n₂ Γ
      from rfl]
  rw [hrose, weightZeroHodgeCycle, weightZeroHodgeCycle, smul_smul, TensorProduct.smul_tmul_smul]
  congr 1
  have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right g₁ g₂)
  have hch_q : ((Nat.choose (g₁ + g₂) g₁ : ℚ) * (g₁.factorial : ℚ) * (g₂.factorial : ℚ)) =
      ((g₁ + g₂).factorial : ℚ) := by
    have h1 : g₁ + g₂ - g₁ = g₂ := by omega
    rw [h1] at hch; exact_mod_cast hch
  have hch_ne : (Nat.choose (g₁ + g₂) g₁ : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right g₁ g₂)).ne'
  have hf1 : (g₁.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  have hf2 : (g₂.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  have hf12 : ((g₁ + g₂).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_pos _).ne'
  rw [pow_add, ← hch_q]
  field_simp

/-- Non-degenerate unconditional witness at `(g, n) = (1, 1)` and genus-2 separating clutching:
`algDoubleRamificationCycle 1 1 0 0` matches `weightZeroHodgeCycle 1 1` with nonzero rose
coefficient `-1/24`, and `separatingClutchingPullback 1 0 1 0` splits `weightZeroHodgeCycle 2 0`
into `weightZeroHodgeCycle 1 1 ⊗ₜ weightZeroHodgeCycle 1 1`. -/
theorem logDR_zeroRamification_genusOne_witness :
    algDoubleRamificationCycle 1 1 0 0 = weightZeroHodgeCycle 1 1 ∧
      algDoubleRamificationCycle 1 1 0 0 ≠ 0 ∧
      (algDoubleRamificationCycle 1 1 0 0) (DecoratedStratum.mk (rosePrestableGraph 1 1)) =
        -(1 / 24 : ℚ) ∧
      separatingClutchingPullback 1 0 1 0 (weightZeroHodgeCycle 2 0) =
        weightZeroHodgeCycle 1 1 ⊗ₜ[ℚ] weightZeroHodgeCycle 1 1 ∧
      (weightZeroHodgeCycle 2 0) (DecoratedStratum.mk (rosePrestableGraph 2 0)) =
        (1 / 1152 : ℚ) := by
  have heq : algDoubleRamificationCycle 1 1 0 0 = weightZeroHodgeCycle 1 1 :=
    weightZeroHodgeCycle_one_eq_algDR Nat.one_pos
  have hcoeff1 : (algDoubleRamificationCycle 1 1 0 0)
      (DecoratedStratum.mk (rosePrestableGraph 1 1)) = -(1 / 24 : ℚ) := by
    rw [heq, weightZeroHodgeCycle_self]; norm_num
  have hne : algDoubleRamificationCycle 1 1 0 0 ≠ 0 := fun h0 ↦ by
    have h1 := congrFun (congrArg DFunLike.coe h0) (DecoratedStratum.mk (rosePrestableGraph 1 1))
    rw [hcoeff1, Finsupp.zero_apply] at h1
    norm_num at h1
  have hcoeff2 : (weightZeroHodgeCycle 2 0) (DecoratedStratum.mk (rosePrestableGraph 2 0)) =
      (1 / 1152 : ℚ) := by
    rw [weightZeroHodgeCycle_self]; norm_num
  exact ⟨heq, hne, hcoeff1, algebraicDR_weightZeroHodge_clutchingRestrict 1 0 1 0, hcoeff2⟩

end HodgeAndClutching

end AlgebraicGeometry.LogChowDoubleRamif

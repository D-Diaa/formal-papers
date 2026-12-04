module

public import PaperLib.AlgebraicGeometry.Enumerative.PixtonLogDRCycleAlgebra.PixtonRamificationFormula

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.Curves.DualGraph.Basic

/-!
# Pixton Strata Cycles, Lagrange Interpolation, and Algebraic Double Ramification

We construct Pixton's finite-`r` mixed-degree strata cycle `pixtonModRStrataCycle` in
`StrataSpace g n`, prove balanced harmonic conservation and explicit `h¹ ≤ 1` polynomiality via
`treeEdgeFlow` and `oneLoopBernoulliSumPoly`, define `pixtonStratumInterpPoly` via
`Lagrange.interpolate` and its `r = 0` specialization `algDoubleRamificationCycle`, and prove
reversal symmetry and zero-ramification bridgelessness under standard Lean axioms.

## Main declarations

- `AlgebraicGeometry.LogChowDoubleRamif.pixtonThreshold`,
  `AlgebraicGeometry.LogChowDoubleRamif.pixtonModRStrataCycle`,
  `AlgebraicGeometry.LogChowDoubleRamif.pixtonModRStrataCycle_balancedHarmonicSum`: finite-`r`
  mixed-degree Pixton strata cycle and `h¹ ≤ 1` polynomiality.
- `AlgebraicGeometry.LogChowDoubleRamif.pixtonStratumInterpPoly`,
  `AlgebraicGeometry.LogChowDoubleRamif.algDoubleRamificationCycle`,
  `AlgebraicGeometry.LogChowDoubleRamif.algDoubleRamificationCycle_reversal`,
  `AlgebraicGeometry.LogChowDoubleRamif.algDoubleRamificationCycle_zeroRamification_bridgeless`:
  polynomial interpolation at `r = 0`, reversal invariance, and bridgeless support at
  `k = 0, A = 0`.
-/

public section

namespace AlgebraicGeometry.LogChowDoubleRamif

open TauCeti.DualGraph

/-! ### 1. Finite-`r` Pixton strata cycle and `h¹ ≤ 1` polynomiality -/

section PixtonModRCycle

private lemma stable_nv_le {g n nv ne : ℕ} {G : FinDualGraph nv ne n}
    (hG : G.toDualGraph.IsStable) (hg : G.toDualGraph.arithmeticGenus = g) :
    nv ≤ 2 * g + n := by
  have hsum : (∑ v : Fin nv, G.toDualGraph.logCanonicalDegree v) = 2 * (g : ℤ) - 2 + (n : ℤ) := by
    simpa [hg] using sum_logCanonicalDegree_eq G
  have h1 : (nv : ℤ) ≤ ∑ v : Fin nv, G.toDualGraph.logCanonicalDegree v := by
    have hle : ∑ _v : Fin nv, (1 : ℤ) ≤ ∑ v : Fin nv, G.toDualGraph.logCanonicalDegree v :=
      Finset.sum_le_sum fun v _ ↦ by
        have hv : 0 < G.toDualGraph.logCanonicalDegree v :=
          (TauCeti.DualGraph.isStable_iff (G := G.toDualGraph)).1 hG v
        omega
    simpa [Finset.card_univ, Fintype.card_fin] using hle
  omega

private lemma stable_ne_le {g n nv ne : ℕ} {G : FinDualGraph nv ne n}
    (hG : G.toDualGraph.IsStable) (hg : G.toDualGraph.arithmeticGenus = g) :
    ne ≤ 3 * g + n := by
  have hnv : nv ≤ 2 * g + n := stable_nv_le hG hg
  have hb1 : G.toDualGraph.firstBetti + nv = ne + 1 := by
    simpa using G.toDualGraph.firstBetti_add_card_vertex
  have hgen : (∑ v : Fin nv, G.genus v) + G.toDualGraph.firstBetti = g := by
    simpa [arithmeticGenus_def] using hg
  omega

private lemma stable_genus_le {g n nv ne : ℕ} {G : FinDualGraph nv ne n}
    (hg : G.toDualGraph.arithmeticGenus = g) (v : Fin nv) : G.genus v ≤ g := by
  have hgen : (∑ u : Fin nv, G.genus u) + G.toDualGraph.firstBetti = g := by
    simpa [arithmeticGenus_def] using hg
  have hle : G.genus v ≤ ∑ u : Fin nv, G.genus u :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
  omega

private lemma iso_finite {g n : ℕ} (Γ : DecoratedPrestableGraph g n) : Finite (Γ.Iso Γ) := by
  let emb : Γ.Iso Γ →
      Equiv.Perm (Fin Γ.nv) × Equiv.Perm (Fin Γ.ne) × (Fin Γ.ne → Equiv.Perm (Fin 2)) :=
    fun f ↦ (f.toHalfEdgeIso.vertexEquiv, f.toHalfEdgeIso.edgeEquiv, f.toHalfEdgeIso.branchPerm)
  refine Finite.of_injective emb fun f₁ f₂ h ↦ ?_
  rcases f₁ with ⟨⟨v₁, e₁, b₁, _, _, _⟩, _, _, _⟩
  rcases f₂ with ⟨⟨v₂, e₂, b₂, _, _, _⟩, _, _, _⟩
  have hv : v₁ = v₂ := congrArg Prod.fst h
  have he : e₁ = e₂ := congrArg (fun x ↦ x.2.1) h
  have hb : b₁ = b₂ := congrArg (fun x ↦ x.2.2) h
  subst hv; subst he; subst hb; rfl

private lemma iso_natCard_pos {g n : ℕ} (Γ : DecoratedPrestableGraph g n) :
    0 < Nat.card (Γ.Iso Γ) := by
  have : Finite (Γ.Iso Γ) := iso_finite Γ
  have : Nonempty (Γ.Iso Γ) := ⟨DecoratedPrestableGraph.Iso.refl Γ⟩
  exact Nat.card_pos

private lemma iso_natCard_congr {g n : ℕ} {Γ₁ Γ₂ : DecoratedPrestableGraph g n}
    (f : Γ₁.Iso Γ₂) : Nat.card (Γ₁.Iso Γ₁) = Nat.card (Γ₂.Iso Γ₂) := by
  have hto : ∀ {A B C : DecoratedPrestableGraph g n} (p : A.Iso B) (q : B.Iso C),
      (p.trans q).toHalfEdgeIso = p.toHalfEdgeIso.trans q.toHalfEdgeIso := fun _ _ ↦ rfl
  have hsym : ∀ {A B : DecoratedPrestableGraph g n} (p : A.Iso B),
      p.symm.toHalfEdgeIso = p.toHalfEdgeIso.symm := fun _ ↦ rfl
  have hhe_eq : ∀ {G : TauCeti.DualGraph (Fin n)} (a b : HalfEdgeIso G G),
      a.vertexEquiv = b.vertexEquiv → a.edgeEquiv = b.edgeEquiv → a.branchPerm = b.branchPerm →
        a = b := by
    intro G a b hv he hb
    rcases a with ⟨va, ea, ba, _, _, _⟩
    rcases b with ⟨vb, eb, bb, _, _, _⟩
    subst hv; subst he; subst hb; rfl
  have hiso_eq : ∀ {Γ : DecoratedPrestableGraph g n} (a b : Γ.Iso Γ),
      a.toHalfEdgeIso = b.toHalfEdgeIso → a = b := by
    intro Γ a b h
    rcases a with ⟨ha, _, _, _⟩
    rcases b with ⟨hb, _, _, _⟩
    subst h; rfl
  refine Nat.card_congr ⟨fun α ↦ f.symm.trans (α.trans f), fun β ↦ f.trans (β.trans f.symm),
    fun α ↦ hiso_eq _ _ (hhe_eq _ _ ?_ ?_ ?_), fun β ↦ hiso_eq _ _ (hhe_eq _ _ ?_ ?_ ?_)⟩
  · simp_rw [hto, hsym, HalfEdgeIso.trans_vertexEquiv, HalfEdgeIso.symm_vertexEquiv]
    exact Equiv.ext fun x ↦ by simp
  · simp_rw [hto, hsym, HalfEdgeIso.trans_edgeEquiv, HalfEdgeIso.symm_edgeEquiv]
    exact Equiv.ext fun x ↦ by simp
  · ext x
    simp_rw [hto, hsym, HalfEdgeIso.trans_branchPerm, HalfEdgeIso.symm_branchPerm,
      HalfEdgeIso.trans_edgeEquiv, HalfEdgeIso.symm_edgeEquiv]
    simp [mul_assoc]
  · simp_rw [hto, hsym, HalfEdgeIso.trans_vertexEquiv, HalfEdgeIso.symm_vertexEquiv]
    exact Equiv.ext fun x ↦ by simp
  · simp_rw [hto, hsym, HalfEdgeIso.trans_edgeEquiv, HalfEdgeIso.symm_edgeEquiv]
    exact Equiv.ext fun x ↦ by simp
  · ext x
    simp_rw [hto, hsym, HalfEdgeIso.trans_branchPerm, HalfEdgeIso.symm_branchPerm,
      HalfEdgeIso.trans_edgeEquiv, HalfEdgeIso.symm_edgeEquiv]
    simp [mul_assoc]

private abbrev RawStratumCode (g n D : ℕ) : Type :=
  Σ (nv : Fin (2 * g + n + 1)) (ne : Fin (3 * g + n + 1)),
    ((Fin ne.1 → Fin 2 → Fin nv.1) × (Fin nv.1 → Fin (g + 1)) × (Fin n → Fin nv.1)) ×
      ((Fin nv.1 → Fin (D + 1)) × (Fin ne.1 × Fin 2 → Fin (D + 1)) × (Fin n → Fin (D + 1)))

private noncomputable def decodeRawStratum (g n D : ℕ) (c : RawStratumCode g n D) :
    Option (DecoratedStratum g n) := by
  classical
  rcases c with ⟨⟨nv, _⟩, ⟨ne, _⟩, ⟨ep, gen, mk⟩, ⟨k1, pHE, pLeg⟩⟩
  exact if hpos : 0 < nv then
    if hconn : ∀ v w : Fin nv, Relation.ReflTransGen
        (fun v w ↦ ∃ e : Fin ne, ep e 0 = v ∧ ep e 1 = w ∨ ep e 0 = w ∧ ep e 1 = v) v w then
      let G : FinDualGraph nv ne n := {
        vertexPos := hpos
        endpoint := ep
        genus := fun v ↦ (gen v).1
        marking := mk
        connected := hconn }
      if hgen : G.toDualGraph.arithmeticGenus = g then
        if hstab : G.toDualGraph.IsStable then
          let dec : MonomialDecoration nv ne n := {
            kappa := fun v ↦ Finsupp.single 1 (k1 v).1
            psiHalfEdge := fun h ↦ (pHE h).1
            psiLeg := fun i ↦ (pLeg i).1 }
          let Γ : DecoratedPrestableGraph g n := {
            nv := nv
            ne := ne
            graph := G
            arithmeticGenus_eq := hgen
            decoration := dec }
          if _hcod : Γ.codimension ≤ D then some (DecoratedStratum.mk Γ) else none
        else none
      else none
    else none
  else none

/-- Finite set of all stable `κ₁`-supported decorated `(g, n)` strata of codimension `≤ D`. -/
noncomputable def stableDecoratedStrataUpTo (g n D : ℕ) :
    Finset (DecoratedStratum g n) := by
  classical
  exact (Set.finite_range (decodeRawStratum g n D)).toFinset.biUnion Option.toFinset

theorem mem_stableDecoratedStrataUpTo_iff {g n D : ℕ} {Γ : DecoratedPrestableGraph g n}
    (hstab : Γ.graph.toDualGraph.IsStable) (hcod : Γ.codimension ≤ D)
    (hkap : ∀ v a, Γ.decoration.kappa v a ≠ 0 → a = 1) :
    DecoratedStratum.mk Γ ∈ stableDecoratedStrataUpTo g n D := by
  classical
  have hnv : Γ.nv ≤ 2 * g + n := stable_nv_le hstab Γ.arithmeticGenus_eq
  have hne : Γ.ne ≤ 3 * g + n := stable_ne_le hstab Γ.arithmeticGenus_eq
  have hgen : ∀ v, Γ.graph.genus v ≤ g := fun v ↦ stable_genus_le Γ.arithmeticGenus_eq v
  have hk1 : ∀ v, Γ.decoration.kappa v 1 ≤ D := fun v ↦ by
    have hsum1 : Γ.decoration.kappa v 1 = (Γ.decoration.kappa v).sum (fun a m ↦ a * m) := by
      rw [Finsupp.sum]
      by_cases hz : Γ.decoration.kappa v 1 = 0
      · rw [hz]; symm
        exact Finset.sum_eq_zero fun a ha ↦ by
          have ha1 := hkap v a (Finsupp.mem_support_iff.1 ha)
          subst ha1; simp [hz]
      · have hsupp : (Γ.decoration.kappa v).support = {1} := by
          ext a; constructor
          · intro ha; simpa using hkap v a (Finsupp.mem_support_iff.1 ha)
          · intro ha; simp only [Finset.mem_singleton] at ha; subst ha
            exact Finsupp.mem_support_iff.2 hz
        rw [hsupp, Finset.sum_singleton, one_mul]
    have hkd : (Γ.decoration.kappa v).sum (fun a m ↦ a * m) ≤ Γ.decoration.kappaDegree := by
      rw [MonomialDecoration.kappaDegree_def]
      exact Finset.single_le_sum
        (f := fun u : Fin Γ.nv ↦ (Γ.decoration.kappa u).sum (fun a m ↦ a * m))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
    have hc : Γ.decoration.kappaDegree ≤ Γ.codimension := by
      rw [DecoratedPrestableGraph.codimension_def]; omega
    omega
  have hpHE : ∀ h, Γ.decoration.psiHalfEdge h ≤ D := fun h ↦ by
    have h1 : Γ.decoration.psiHalfEdge h ≤ Γ.decoration.psiDegree := by
      rw [MonomialDecoration.psiDegree_def]
      exact Nat.le_add_right_of_le
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ h))
    have hc : Γ.decoration.psiDegree ≤ Γ.codimension := by
      rw [DecoratedPrestableGraph.codimension_def]; omega
    omega
  have hpLeg : ∀ i, Γ.decoration.psiLeg i ≤ D := fun i ↦ by
    have h1 : Γ.decoration.psiLeg i ≤ Γ.decoration.psiDegree := by
      rw [MonomialDecoration.psiDegree_def]
      exact Nat.le_add_left_of_le
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    have hc : Γ.decoration.psiDegree ≤ Γ.codimension := by
      rw [DecoratedPrestableGraph.codimension_def]; omega
    omega
  let c : RawStratumCode g n D :=
    ⟨⟨Γ.nv, by omega⟩, ⟨Γ.ne, by omega⟩,
      ⟨Γ.graph.endpoint, fun v ↦ ⟨Γ.graph.genus v, by have := hgen v; omega⟩, Γ.graph.marking⟩,
      ⟨fun v ↦ ⟨Γ.decoration.kappa v 1, by have := hk1 v; omega⟩,
        fun h ↦ ⟨Γ.decoration.psiHalfEdge h, by have := hpHE h; omega⟩,
        fun i ↦ ⟨Γ.decoration.psiLeg i, by have := hpLeg i; omega⟩⟩⟩
  have hkap_eq : (fun v ↦ Finsupp.single 1 (Γ.decoration.kappa v 1)) = Γ.decoration.kappa := by
    ext v a
    by_cases ha : a = 1
    · subst ha; simp
    · simp only [Finsupp.single_apply, ite_eq_right (Ne.symm ha)]
      by_contra hnz
      exact ha (hkap v a (Ne.symm hnz))
  let Γ' : DecoratedPrestableGraph g n :=
    ⟨Γ.nv, Γ.ne, ⟨Γ.graph.vertexPos, Γ.graph.endpoint, Γ.graph.genus,
      Γ.graph.marking, Γ.graph.connected⟩, Γ.arithmeticGenus_eq,
      ⟨fun v ↦ Finsupp.single 1 (Γ.decoration.kappa v 1), Γ.decoration.psiHalfEdge,
        Γ.decoration.psiLeg⟩⟩
  have hΓ_eq : Γ' = Γ := by
    rcases Γ with ⟨nv, ne, ⟨vp, ep, ge, mk, cn⟩, ag, ⟨kp, ph, pl⟩⟩
    dsimp only [Γ'] at hkap_eq ⊢
    rw [hkap_eq]
  have hdec : decodeRawStratum g n D c = some (DecoratedStratum.mk Γ) := by
    simp only [decodeRawStratum]
    rw [dite_eq_left Γ.graph.vertexPos, dite_eq_left Γ.graph.connected,
      dite_eq_left Γ.arithmeticGenus_eq]
    have hstab' : Γ'.graph.toDualGraph.IsStable := by simpa [Γ'] using hstab
    rw [dite_eq_left hstab']
    have hcod' : Γ'.codimension ≤ D := by simpa [hΓ_eq] using hcod
    rw [dite_eq_left hcod']
    exact congrArg (some ∘ DecoratedStratum.mk) hΓ_eq
  rw [stableDecoratedStrataUpTo, Finset.mem_biUnion]
  refine ⟨some (DecoratedStratum.mk Γ), ?_, by simp⟩
  exact (Set.Finite.mem_toFinset _).2 ⟨c, hdec⟩

theorem exists_rep_of_mem_stableDecoratedStrataUpTo {g n D : ℕ}
    {s : DecoratedStratum g n} (hs : s ∈ stableDecoratedStrataUpTo g n D) :
    ∃ Γ : DecoratedPrestableGraph g n, s = DecoratedStratum.mk Γ ∧
      Γ.graph.toDualGraph.IsStable ∧ Γ.codimension ≤ D ∧
      ∀ v a, Γ.decoration.kappa v a ≠ 0 → a = 1 := by
  classical
  rw [stableDecoratedStrataUpTo, Finset.mem_biUnion] at hs
  obtain ⟨opt, hopt, hsopt⟩ := hs
  rw [Set.Finite.mem_toFinset] at hopt
  obtain ⟨⟨⟨nv, _⟩, ⟨ne, _⟩, ⟨ep, gen, mk⟩, ⟨k1, pHE, pLeg⟩⟩, hdec⟩ := hopt
  rcases opt with _ | s'
  · simp at hsopt
  · have hss' : s = s' := by simpa using hsopt
    subst hss'
    simp only [decodeRawStratum] at hdec
    split_ifs at hdec with hpos hconn hgen hstab hcod
    · simp only [Option.some.injEq] at hdec
      refine ⟨_, hdec.symm, hstab, hcod, fun v a hne ↦ ?_⟩
      by_contra ha1
      exact hne (by simp [Ne.symm ha1])

/-- Upper bound `2 * (|k| * (2g + n) + ∑ |A_i|) + 1` above which all tree and 1-loop shifts lie
strictly inside `[0, r)`. -/
def pixtonThreshold (g n : ℕ) (k : ℤ) (A : Fin n → ℤ) : ℕ :=
  2 * (k.natAbs * (2 * g + n) + ∑ i : Fin n, (A i).natAbs) + 1

@[simp] theorem pixtonThreshold_neg (g n : ℕ) (k : ℤ) (A : Fin n → ℤ) :
    pixtonThreshold g n (-k) (-A) = pixtonThreshold g n k A := by
  simp [pixtonThreshold]

theorem pixtonThreshold_pos (g n : ℕ) (k : ℤ) (A : Fin n → ℤ) :
    0 < pixtonThreshold g n k A := by
  simp [pixtonThreshold]

/-- Leg exponential coefficient `((a^2 / 2)^m) / m!` in Pixton's cycle. -/
@[expose] def pixtonLegFactor (a : ℤ) (m : ℕ) : ℚ :=
  ((a : ℚ) ^ 2 / 2) ^ m / (m.factorial : ℚ)

/-- Vertex `κ₁` exponential coefficient `((-k^2 / 2)^m) / m!` for `κ₁`-supported decorations. -/
@[expose] noncomputable def pixtonKappaFactor (k : ℤ) (κv : ℕ →₀ ℕ) : ℚ :=
  by
    classical
    exact if ∀ a, κv a ≠ 0 → a = 1 then
      (-(k : ℚ) ^ 2 / 2) ^ (κv 1) / ((κv 1).factorial : ℚ)
    else 0

/-- Edge propagator coefficient of `ψ_h^{p₀} ψ_{h'}^{p₁}` in
`(1 - exp(-w₀ w₁ (ψ_h + ψ_{h'}) / 2)) / (ψ_h + ψ_{h'})`. -/
@[expose] def pixtonEdgeFactor (p₀ p₁ w₀ w₁ : ℕ) : ℚ :=
  ((-1 : ℚ) ^ (p₀ + p₁)) * ((w₀ : ℚ) * (w₁ : ℚ)) ^ (p₀ + p₁ + 1) /
    ((2 : ℚ) ^ (p₀ + p₁ + 1) * (p₀ + p₁ + 1 : ℚ) * (p₀.factorial : ℚ) * (p₁.factorial : ℚ))

@[simp] theorem pixtonLegFactor_neg (a : ℤ) (m : ℕ) :
    pixtonLegFactor (-a) m = pixtonLegFactor a m := by
  simp [pixtonLegFactor]

@[simp] theorem pixtonLegFactor_zero_right (a : ℤ) :
    pixtonLegFactor a 0 = 1 := by
  simp [pixtonLegFactor]

@[simp] theorem pixtonKappaFactor_neg (k : ℤ) (κv : ℕ →₀ ℕ) :
    pixtonKappaFactor (-k) κv = pixtonKappaFactor k κv := by
  classical
  simp [pixtonKappaFactor]

@[simp] theorem pixtonKappaFactor_zero_right (k : ℤ) :
    pixtonKappaFactor k 0 = 1 := by
  classical
  simp [pixtonKappaFactor]

theorem pixtonEdgeFactor_swap (p₀ p₁ w₀ w₁ : ℕ) :
    pixtonEdgeFactor p₁ p₀ w₁ w₀ = pixtonEdgeFactor p₀ p₁ w₀ w₁ := by
  simp only [pixtonEdgeFactor, add_comm p₁ p₀, mul_comm (w₁ : ℚ) (w₀ : ℚ)]
  ring

@[simp] theorem pixtonEdgeFactor_zero_left (p₀ p₁ w₁ : ℕ) :
    pixtonEdgeFactor p₀ p₁ 0 w₁ = 0 := by
  simp [pixtonEdgeFactor]

@[simp] theorem pixtonEdgeFactor_zero_zero (w₀ w₁ : ℕ) :
    pixtonEdgeFactor 0 0 w₀ w₁ = (w₀ : ℚ) * (w₁ : ℚ) / 2 := by
  simp [pixtonEdgeFactor]

/-- Weight of a decorated prestable graph `Γ` in Pixton's finite-`r` cycle `P_g^{k, r}(A)`. -/
@[expose] noncomputable def pixtonGraphModWeight {g n : ℕ} (r : ℕ) [NeZero r] (k : ℤ)
    (A : Fin n → ℤ) (Γ : DecoratedPrestableGraph g n) : ℚ :=
  by
    classical
    exact if Γ.graph.toDualGraph.IsStable then
      ((Nat.card (Γ.Iso Γ) : ℚ)⁻¹) * ((r : ℚ)⁻¹ ^ Γ.graph.toDualGraph.firstBetti) *
        (∏ v : Fin Γ.nv, pixtonKappaFactor k (Γ.decoration.kappa v)) *
        (∏ i : Fin n, pixtonLegFactor (A i) (Γ.decoration.psiLeg i)) *
        ∑ w ∈ admissibleKModWeightings Γ.graph r k A,
          ∏ e : Fin Γ.ne, pixtonEdgeFactor
            (Γ.decoration.psiHalfEdge (e, 0)) (Γ.decoration.psiHalfEdge (e, 1))
            (w (e, 0)).val (w (e, 1)).val
    else 0

theorem pixtonGraphModWeight_eq_of_isStable {g n : ℕ} (r : ℕ) [NeZero r] (k : ℤ) (A : Fin n → ℤ)
    {Γ : DecoratedPrestableGraph g n} (hstab : Γ.graph.toDualGraph.IsStable) :
    pixtonGraphModWeight r k A Γ =
      ((Nat.card (Γ.Iso Γ) : ℚ)⁻¹) * ((r : ℚ)⁻¹ ^ Γ.graph.toDualGraph.firstBetti) *
        (∏ v : Fin Γ.nv, pixtonKappaFactor k (Γ.decoration.kappa v)) *
        (∏ i : Fin n, pixtonLegFactor (A i) (Γ.decoration.psiLeg i)) *
        ∑ w ∈ admissibleKModWeightings Γ.graph r k A,
          ∏ e : Fin Γ.ne, pixtonEdgeFactor
            (Γ.decoration.psiHalfEdge (e, 0)) (Γ.decoration.psiHalfEdge (e, 1))
            (w (e, 0)).val (w (e, 1)).val := by
  classical
  rw [pixtonGraphModWeight]
  exact ite_eq_left hstab

private lemma iso_logCanonicalDegree_eq {g n : ℕ} {Γ₁ Γ₂ : DecoratedPrestableGraph g n}
    (f : Γ₁.Iso Γ₂) (v : Fin Γ₁.nv) :
    Γ₂.graph.toDualGraph.logCanonicalDegree (f.toHalfEdgeIso.vertexEquiv v) =
      Γ₁.graph.toDualGraph.logCanonicalDegree v := by
  have hval := Fintype.card_congr (f.toHalfEdgeIso.incidentHalfEdgesEquiv v)
  have hmk := Fintype.card_congr (f.toHalfEdgeIso.markingsAtEquiv v)
  rw [card_incidentHalfEdges, card_incidentHalfEdges] at hval
  rw [card_markingsAt, card_markingsAt] at hmk
  have hge : Γ₂.graph.genus (f.toHalfEdgeIso.vertexEquiv v) = Γ₁.graph.genus v :=
    f.toHalfEdgeIso.genus_vertexEquiv v
  simp only [logCanonicalDegree_def]
  have hval' : Γ₂.graph.toDualGraph.valence (f.toHalfEdgeIso.vertexEquiv v) =
      Γ₁.graph.toDualGraph.valence v := by simpa using hval.symm
  have hmk' : Γ₂.graph.toDualGraph.numMarkings (f.toHalfEdgeIso.vertexEquiv v) =
      Γ₁.graph.toDualGraph.numMarkings v := by simpa using hmk.symm
  rw [hge, hval', hmk']

private lemma iso_isStable_iff {g n : ℕ} {Γ₁ Γ₂ : DecoratedPrestableGraph g n}
    (f : Γ₁.Iso Γ₂) : Γ₁.graph.toDualGraph.IsStable ↔ Γ₂.graph.toDualGraph.IsStable := by
  simp only [isStable_iff]
  constructor
  · intro h w
    obtain ⟨v, rfl⟩ := f.toHalfEdgeIso.vertexEquiv.surjective w
    rw [iso_logCanonicalDegree_eq f v]
    exact h v
  · intro h v
    rw [← iso_logCanonicalDegree_eq f v]
    exact h _

private lemma iso_firstBetti_eq {g n : ℕ} {Γ₁ Γ₂ : DecoratedPrestableGraph g n}
    (f : Γ₁.Iso Γ₂) :
    Γ₁.graph.toDualGraph.firstBetti = Γ₂.graph.toDualGraph.firstBetti := by
  have hv : Γ₁.nv = Γ₂.nv := by
    simpa using Fintype.card_congr f.toHalfEdgeIso.vertexEquiv
  have he : Γ₁.ne = Γ₂.ne := f.ne_eq
  simp only [firstBetti_def, Fintype.card_fin, hv, he]

private lemma perm_fin2_cases (b : Equiv.Perm (Fin 2)) :
    (b 0 = 0 ∧ b 1 = 1) ∨ (b 0 = 1 ∧ b 1 = 0) := by
  have h0 : b 0 = 0 ∨ b 0 = 1 := by omega
  have h1 : b 1 = 0 ∨ b 1 = 1 := by omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · exact absurd (h0.trans h1.symm) (b.injective.ne (by decide))
  · left; exact ⟨h0, h1⟩
  · right; exact ⟨h0, h1⟩
  · exact absurd (h0.trans h1.symm) (b.injective.ne (by decide))

private lemma admissibleKModWeightings_map_of_iso {g n r : ℕ} [NeZero r] {k : ℤ} {A : Fin n → ℤ}
    {Γ₁ Γ₂ : DecoratedPrestableGraph g n} (f : Γ₁.Iso Γ₂)
    {w : Fin Γ₁.ne × Fin 2 → ZMod r} (hw : w ∈ admissibleKModWeightings Γ₁.graph r k A) :
    w ∘ f.toHalfEdgeIso.halfEdgeEquiv.symm ∈ admissibleKModWeightings Γ₂.graph r k A := by
  rw [mem_admissibleKModWeightings_iff] at hw ⊢
  refine ⟨fun e₂ ↦ ?_, fun v₂ ↦ ?_⟩
  · obtain ⟨e₁, rfl⟩ := f.toHalfEdgeIso.edgeEquiv.surjective e₂
    let b := f.toHalfEdgeIso.branchPerm e₁
    have h0 : f.toHalfEdgeIso.halfEdgeEquiv.symm (f.toHalfEdgeIso.edgeEquiv e₁, 0) =
        (e₁, b⁻¹ 0) := by
      simpa [b] using
        f.toHalfEdgeIso.halfEdgeEquiv_symm_apply (f.toHalfEdgeIso.edgeEquiv e₁) 0
    have h1 : f.toHalfEdgeIso.halfEdgeEquiv.symm (f.toHalfEdgeIso.edgeEquiv e₁, 1) =
        (e₁, b⁻¹ 1) := by
      simpa [b] using
        f.toHalfEdgeIso.halfEdgeEquiv_symm_apply (f.toHalfEdgeIso.edgeEquiv e₁) 1
    simp only [Function.comp_apply, h0, h1]
    rcases perm_fin2_cases b⁻¹ with ⟨h0', h1'⟩ | ⟨h0', h1'⟩
    · rw [h0', h1']; exact hw.1 e₁
    · rw [h0', h1', add_comm]; exact hw.1 e₁
  · obtain ⟨v₁, rfl⟩ := f.toHalfEdgeIso.vertexEquiv.surjective v₂
    have hvft : vertexFlowTarget Γ₂.graph k A (f.toHalfEdgeIso.vertexEquiv v₁) =
        vertexFlowTarget Γ₁.graph k A v₁ := by
      have hmk_sum :
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ Γ₂.graph.marking i =
              f.toHalfEdgeIso.vertexEquiv v₁), A i) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ Γ₁.graph.marking i = v₁), A i := by
        refine Finset.sum_bij (fun i _ ↦ i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ h)
          (fun i hi ↦ ⟨i, ?_, rfl⟩) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hm := f.toHalfEdgeIso.vertexEquiv_marking i
          change f.toHalfEdgeIso.vertexEquiv (Γ₁.graph.marking i) = Γ₂.graph.marking i at hm
          exact f.toHalfEdgeIso.vertexEquiv.injective (hm.trans hi)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hm := f.toHalfEdgeIso.vertexEquiv_marking i
          change f.toHalfEdgeIso.vertexEquiv (Γ₁.graph.marking i) = Γ₂.graph.marking i at hm
          rw [← hm, hi]
      rw [vertexFlowTarget_def, vertexFlowTarget_def, iso_logCanonicalDegree_eq f v₁, hmk_sum]
    rw [hvft, ← hw.2 v₁]
    refine Finset.sum_bij (fun h _ ↦ f.toHalfEdgeIso.halfEdgeEquiv.symm h)
      (fun h hh ↦ ?_) (fun _ _ _ _ h ↦ f.toHalfEdgeIso.halfEdgeEquiv.symm.injective h)
      (fun h hh ↦ ⟨f.toHalfEdgeIso.halfEdgeEquiv h, ?_, by simp⟩) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      have hend := f.toHalfEdgeIso.endpoint_edgeEquiv
        (f.toHalfEdgeIso.halfEdgeEquiv.symm h).1 (f.toHalfEdgeIso.halfEdgeEquiv.symm h).2
      have hpt : f.toHalfEdgeIso.halfEdgeEquiv (f.toHalfEdgeIso.halfEdgeEquiv.symm h) = h :=
        f.toHalfEdgeIso.halfEdgeEquiv.apply_symm_apply h
      rw [HalfEdgeIso.halfEdgeEquiv_apply] at hpt
      have hp1 := congrArg Prod.fst hpt
      have hp2 := congrArg Prod.snd hpt
      dsimp only at hp1 hp2
      change Γ₂.graph.endpoint (f.toHalfEdgeIso.edgeEquiv
        (f.toHalfEdgeIso.halfEdgeEquiv.symm h).1)
        (f.toHalfEdgeIso.branchPerm (f.toHalfEdgeIso.halfEdgeEquiv.symm h).1
          (f.toHalfEdgeIso.halfEdgeEquiv.symm h).2) =
        f.toHalfEdgeIso.vertexEquiv (Γ₁.graph.endpoint
          (f.toHalfEdgeIso.halfEdgeEquiv.symm h).1
          (f.toHalfEdgeIso.halfEdgeEquiv.symm h).2) at hend
      rw [hp1, hp2] at hend
      exact f.toHalfEdgeIso.vertexEquiv.injective (hend.symm.trans hh)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      rw [HalfEdgeIso.halfEdgeEquiv_apply]
      have hend := f.toHalfEdgeIso.endpoint_edgeEquiv h.1 h.2
      change Γ₂.graph.endpoint (f.toHalfEdgeIso.edgeEquiv h.1)
        (f.toHalfEdgeIso.branchPerm h.1 h.2) =
        f.toHalfEdgeIso.vertexEquiv (Γ₁.graph.endpoint h.1 h.2) at hend
      rw [hend, hh]

private lemma pixtonGraphModWeight_congr {g n : ℕ} (r : ℕ) [NeZero r] (k : ℤ) (A : Fin n → ℤ)
    {Γ₁ Γ₂ : DecoratedPrestableGraph g n} (f : Γ₁.Iso Γ₂) :
    pixtonGraphModWeight r k A Γ₁ = pixtonGraphModWeight r k A Γ₂ := by
  classical
  simp only [pixtonGraphModWeight]
  by_cases hs : Γ₁.graph.toDualGraph.IsStable
  · have hs₂ : Γ₂.graph.toDualGraph.IsStable := (iso_isStable_iff f).1 hs
    rw [ite_eq_left hs, ite_eq_left hs₂]
    have hcard : Nat.card (Γ₁.Iso Γ₁) = Nat.card (Γ₂.Iso Γ₂) := iso_natCard_congr f
    have hbetti : Γ₁.graph.toDualGraph.firstBetti = Γ₂.graph.toDualGraph.firstBetti :=
      iso_firstBetti_eq f
    have hkap : (∏ v : Fin Γ₁.nv, pixtonKappaFactor k (Γ₁.decoration.kappa v)) =
        ∏ v : Fin Γ₂.nv, pixtonKappaFactor k (Γ₂.decoration.kappa v) := by
      refine Fintype.prod_equiv f.toHalfEdgeIso.vertexEquiv _ _ fun v ↦ ?_
      rw [f.kappa_vertexEquiv v]
    have hleg : (∏ i : Fin n, pixtonLegFactor (A i) (Γ₁.decoration.psiLeg i)) =
        ∏ i : Fin n, pixtonLegFactor (A i) (Γ₂.decoration.psiLeg i) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [f.psiLeg_eq i]
    have hsum : (∑ w ∈ admissibleKModWeightings Γ₁.graph r k A,
        ∏ e : Fin Γ₁.ne, pixtonEdgeFactor
          (Γ₁.decoration.psiHalfEdge (e, 0)) (Γ₁.decoration.psiHalfEdge (e, 1))
          (w (e, 0)).val (w (e, 1)).val) =
        ∑ w ∈ admissibleKModWeightings Γ₂.graph r k A,
          ∏ e : Fin Γ₂.ne, pixtonEdgeFactor
            (Γ₂.decoration.psiHalfEdge (e, 0)) (Γ₂.decoration.psiHalfEdge (e, 1))
            (w (e, 0)).val (w (e, 1)).val := by
      refine Finset.sum_bij (fun w _ ↦ w ∘ f.toHalfEdgeIso.halfEdgeEquiv.symm)
        (fun _ hw ↦ admissibleKModWeightings_map_of_iso f hw) (fun w₁ _ w₂ _ h ↦ ?_)
        (fun w₂ hw₂ ↦ ?_) (fun w _ ↦ ?_)
      · ext x
        have := congrFun h (f.toHalfEdgeIso.halfEdgeEquiv x)
        simpa using this
      · have h' := admissibleKModWeightings_map_of_iso f.symm hw₂
        have heq : (f.toHalfEdgeIso.halfEdgeEquiv :
            (Fin Γ₁.ne × Fin 2) → (Fin Γ₂.ne × Fin 2)) =
            f.symm.toHalfEdgeIso.halfEdgeEquiv.symm := by
          funext ⟨e, i⟩
          rw [HalfEdgeIso.halfEdgeEquiv_apply, HalfEdgeIso.halfEdgeEquiv_symm_apply]
          have he : f.symm.toHalfEdgeIso.edgeEquiv.symm e = f.toHalfEdgeIso.edgeEquiv e := rfl
          have hb : (f.symm.toHalfEdgeIso.branchPerm (f.symm.toHalfEdgeIso.edgeEquiv.symm e))⁻¹ i =
              f.toHalfEdgeIso.branchPerm e i := by
            rw [he, show f.symm.toHalfEdgeIso.branchPerm = fun x ↦
              (f.toHalfEdgeIso.branchPerm (f.toHalfEdgeIso.edgeEquiv.symm x))⁻¹ from rfl]
            simp
          rw [← hb, he]
        rw [← heq] at h'
        exact ⟨w₂ ∘ f.toHalfEdgeIso.halfEdgeEquiv, h', by ext x; simp⟩
      · refine Fintype.prod_equiv f.toHalfEdgeIso.edgeEquiv _ _ fun e ↦ ?_
        let b := f.toHalfEdgeIso.branchPerm e
        have hp0 := f.psiHalfEdge_edgeEquiv e 0
        have hp1 := f.psiHalfEdge_edgeEquiv e 1
        have hs0 := f.toHalfEdgeIso.halfEdgeEquiv_symm_apply (f.toHalfEdgeIso.edgeEquiv e) 0
        have hs1 := f.toHalfEdgeIso.halfEdgeEquiv_symm_apply (f.toHalfEdgeIso.edgeEquiv e) 1
        simp only [Equiv.symm_apply_apply] at hs0 hs1
        rcases perm_fin2_cases b with ⟨hb0, hb1⟩ | ⟨hb0, hb1⟩
        · have hi0 : b⁻¹ 0 = 0 := b.symm_apply_eq.mpr hb0.symm
          have hi1 : b⁻¹ 1 = 1 := b.symm_apply_eq.mpr hb1.symm
          change _ = pixtonEdgeFactor (Γ₂.decoration.psiHalfEdge (f.toHalfEdgeIso.edgeEquiv e, 0))
            (Γ₂.decoration.psiHalfEdge (f.toHalfEdgeIso.edgeEquiv e, 1))
            (w (f.toHalfEdgeIso.halfEdgeEquiv.symm (f.toHalfEdgeIso.edgeEquiv e, 0))).val
            (w (f.toHalfEdgeIso.halfEdgeEquiv.symm (f.toHalfEdgeIso.edgeEquiv e, 1))).val
          rw [hs0, hs1]
          change pixtonEdgeFactor (Γ₁.decoration.psiHalfEdge (e, 0))
            (Γ₁.decoration.psiHalfEdge (e, 1)) (w (e, 0)).val (w (e, 1)).val =
            pixtonEdgeFactor (Γ₂.decoration.psiHalfEdge (f.toHalfEdgeIso.edgeEquiv e, 0))
            (Γ₂.decoration.psiHalfEdge (f.toHalfEdgeIso.edgeEquiv e, 1))
            (w (e, b⁻¹ 0)).val (w (e, b⁻¹ 1)).val
          rw [hi0, hi1, ← hp0, ← hp1, hb0, hb1]
        · have hi0 : b⁻¹ 0 = 1 := b.symm_apply_eq.mpr hb1.symm
          have hi1 : b⁻¹ 1 = 0 := b.symm_apply_eq.mpr hb0.symm
          change _ = pixtonEdgeFactor (Γ₂.decoration.psiHalfEdge (f.toHalfEdgeIso.edgeEquiv e, 0))
            (Γ₂.decoration.psiHalfEdge (f.toHalfEdgeIso.edgeEquiv e, 1))
            (w (f.toHalfEdgeIso.halfEdgeEquiv.symm (f.toHalfEdgeIso.edgeEquiv e, 0))).val
            (w (f.toHalfEdgeIso.halfEdgeEquiv.symm (f.toHalfEdgeIso.edgeEquiv e, 1))).val
          rw [hs0, hs1]
          change pixtonEdgeFactor (Γ₁.decoration.psiHalfEdge (e, 0))
            (Γ₁.decoration.psiHalfEdge (e, 1)) (w (e, 0)).val (w (e, 1)).val =
            pixtonEdgeFactor (Γ₂.decoration.psiHalfEdge (f.toHalfEdgeIso.edgeEquiv e, 0))
            (Γ₂.decoration.psiHalfEdge (f.toHalfEdgeIso.edgeEquiv e, 1))
            (w (e, b⁻¹ 0)).val (w (e, b⁻¹ 1)).val
          rw [hi0, hi1, ← hp0, ← hp1, hb0, hb1, pixtonEdgeFactor_swap]
    rw [hcard, hbetti, hkap, hleg, hsum]
  · have hs₂ : ¬ Γ₂.graph.toDualGraph.IsStable := fun h ↦ hs ((iso_isStable_iff f).2 h)
    rw [ite_eq_right hs, ite_eq_right hs₂]

private lemma pixtonGraphModWeight_neg {g n : ℕ} (r : ℕ) [NeZero r] (k : ℤ) (A : Fin n → ℤ)
    (Γ : DecoratedPrestableGraph g n) :
    pixtonGraphModWeight r (-k) (-A) Γ = pixtonGraphModWeight r k A Γ := by
  classical
  simp only [pixtonGraphModWeight]
  split_ifs with hs
  · have hkap : (∏ v : Fin Γ.nv, pixtonKappaFactor (-k) (Γ.decoration.kappa v)) =
        ∏ v : Fin Γ.nv, pixtonKappaFactor k (Γ.decoration.kappa v) :=
      Finset.prod_congr rfl fun v _ ↦ pixtonKappaFactor_neg k _
    have hleg : (∏ i : Fin n, pixtonLegFactor ((-A) i) (Γ.decoration.psiLeg i)) =
        ∏ i : Fin n, pixtonLegFactor (A i) (Γ.decoration.psiLeg i) :=
      Finset.prod_congr rfl fun i _ ↦ pixtonLegFactor_neg (A i) _
    have hsum : (∑ w ∈ admissibleKModWeightings Γ.graph r (-k) (-A),
        ∏ e : Fin Γ.ne, pixtonEdgeFactor
          (Γ.decoration.psiHalfEdge (e, 0)) (Γ.decoration.psiHalfEdge (e, 1))
          (w (e, 0)).val (w (e, 1)).val) =
        ∑ w ∈ admissibleKModWeightings Γ.graph r k A,
          ∏ e : Fin Γ.ne, pixtonEdgeFactor
            (Γ.decoration.psiHalfEdge (e, 0)) (Γ.decoration.psiHalfEdge (e, 1))
            (w (e, 0)).val (w (e, 1)).val := by
      refine Finset.sum_bij (fun w _ ↦ -w) (fun w hw ↦ ?_) (fun w₁ _ w₂ _ h ↦ neg_inj.1 h)
        (fun w hw ↦ ⟨-w, ?_, neg_neg w⟩) (fun w hw ↦ ?_)
      · rw [mem_admissibleKModWeightings_iff] at hw ⊢
        exact (isAdmissibleKModWeighting_neg_iff Γ.graph r k A (-w)).1 (by simpa using hw)
      · rw [mem_admissibleKModWeightings_iff] at hw ⊢
        exact (isAdmissibleKModWeighting_neg_iff Γ.graph r k A w).2 hw
      · refine Finset.prod_congr rfl fun e _ ↦ ?_
        rw [mem_admissibleKModWeightings_iff] at hw
        have hw' : IsAdmissibleKModWeighting Γ.graph r k A (-w) :=
          (isAdmissibleKModWeighting_neg_iff Γ.graph r k A (-w)).1 (by simpa using hw)
        have hmul := prod_val_neg_eq (-w) hw'.1 e
        simp only [neg_neg] at hmul
        have hmulq : ((((-w) (e, 0)).val : ℚ) * (((-w) (e, 1)).val : ℚ)) =
            ((w (e, 0)).val : ℚ) * ((w (e, 1)).val : ℚ) := by
          norm_cast; exact hmul.symm
        simp only [pixtonEdgeFactor]
        rw [hmulq]
    rw [hkap, hleg, hsum]
  · rfl

private lemma zero_weighting_at_bridge {nv ne n r : ℕ} (G : FinDualGraph nv ne n)
    {w : Fin ne × Fin 2 → ZMod r} (hw : IsAdmissibleKModWeighting G r 0 0 w)
    {e : Fin ne} (he : G.toDualGraph.IsBridge e) :
    w (e, 0) = 0 ∧ w (e, 1) = 0 := by
  classical
  obtain ⟨sep, hdiff, hother⟩ := (isBridge_iff_exists_sep G.toDualGraph e).1 he
  let S : Finset (Fin nv) := Finset.univ.filter fun v ↦ sep v = sep (G.endpoint e 0)
  have hsumS : (∑ v ∈ S, ∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦
      G.endpoint h.1 h.2 = v), w h) = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [hw.2 v]
    simp [vertexFlowTarget_def]
  have hfib : (∑ v ∈ S, ∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦
      G.endpoint h.1 h.2 = v), w h) =
      ∑ e' : Fin ne, ((if G.endpoint e' 0 ∈ S then w (e', 0) else 0) +
        (if G.endpoint e' 1 ∈ S then w (e', 1) else 0)) := by
    have h1 : (∑ v ∈ S, ∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦
        G.endpoint h.1 h.2 = v), w h) =
        ∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 ∈ S), w h := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2 ∈ S) (t := S)
        (g := fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2) (fun _ hh ↦ (Finset.mem_filter.1 hh).2)]
      refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hh ↦ ⟨hh ▸ hv, hh⟩, And.right⟩
    rw [h1, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e' _ ↦ ?_
    rw [Fin.sum_univ_two]
  have hsingle : (∑ e' : Fin ne, ((if G.endpoint e' 0 ∈ S then w (e', 0) else 0) +
      (if G.endpoint e' 1 ∈ S then w (e', 1) else 0))) = w (e, 0) := by
    rw [Finset.sum_eq_single e]
    · have h0 : G.endpoint e 0 ∈ S := by simp [S]
      have h1 : G.endpoint e 1 ∉ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hdiff.symm
      simp [h0, h1]
    · intro e' _ he'
      have hoth := hother e' he'
      by_cases hm0 : G.endpoint e' 0 ∈ S
      · have hm1 : G.endpoint e' 1 ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm0 ⊢
          exact hoth.symm.trans hm0
        simp [hm0, hm1, hw.1 e']
      · have hm1 : G.endpoint e' 1 ∉ S := fun hm1 ↦ hm0 (by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm1 ⊢
          exact hoth.trans hm1)
        simp [hm0, hm1]
    · intro hnot; exact absurd (Finset.mem_univ e) hnot
  have hw0 : w (e, 0) = 0 := by rw [← hsingle, ← hfib, hsumS]
  have hw1 : w (e, 1) = 0 := by have := hw.1 e; rw [hw0, zero_add] at this; exact this
  exact ⟨hw0, hw1⟩

theorem pixtonGraphModWeight_zero_of_isBridge {g n : ℕ} (r : ℕ) [NeZero r]
    {Γ : DecoratedPrestableGraph g n} {e : Fin Γ.ne} (he : Γ.graph.toDualGraph.IsBridge e) :
    pixtonGraphModWeight r 0 0 Γ = 0 := by
  classical
  simp only [pixtonGraphModWeight]
  split_ifs with hs
  · have hzero : ∀ w ∈ admissibleKModWeightings Γ.graph r 0 0,
        (∏ e' : Fin Γ.ne, pixtonEdgeFactor
          (Γ.decoration.psiHalfEdge (e', 0)) (Γ.decoration.psiHalfEdge (e', 1))
          (w (e', 0)).val (w (e', 1)).val) = 0 := fun w hw ↦ by
      rw [mem_admissibleKModWeightings_iff] at hw
      have hz := (zero_weighting_at_bridge Γ.graph hw he).1
      refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
      rw [hz, ZMod.val_zero, pixtonEdgeFactor_zero_left]
    rw [Finset.sum_eq_zero hzero, mul_zero]
  · rfl

private lemma admissibleKModWeightings_eq_empty_of_not_balanced {g n r nv ne : ℕ} [NeZero r]
    {k : ℤ} {A : Fin n → ℤ} (G : FinDualGraph nv ne n) (hg : G.toDualGraph.arithmeticGenus = g)
    (hnb : ¬ IsKBalancedRamification g n k A)
    (hr : (∑ i : Fin n, A i - k * (2 * (g : ℤ) - 2 + (n : ℤ))).natAbs < r) :
    admissibleKModWeightings G r k A = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [mem_admissibleKModWeightings_iff] at hw
  have hsumL : (∑ v : Fin nv, ∑ h ∈ Finset.univ.filter (fun h : Fin ne × Fin 2 ↦
      G.endpoint h.1 h.2 = v), w h) = 0 := by
    rw [Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin ne × Fin 2))) (t := Finset.univ)
      (g := fun h : Fin ne × Fin 2 ↦ G.endpoint h.1 h.2) (fun _ _ ↦ Finset.mem_univ _)]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_eq_zero fun e _ ↦ by rw [Fin.sum_univ_two]; exact hw.1 e
  have hsumR : (∑ v : Fin nv, (vertexFlowTarget G k A v : ZMod r)) =
      ((k * (2 * (g : ℤ) - 2 + (n : ℤ)) - ∑ i : Fin n, A i : ℤ) : ZMod r) := by
    rw [← Int.cast_sum]
    congr 1
    simp only [vertexFlowTarget_def, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_logCanonicalDegree_eq, hg]
    congr 1
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin n)) G.marking A]
  have h0 : ((k * (2 * (g : ℤ) - 2 + (n : ℤ)) - ∑ i : Fin n, A i : ℤ) : ZMod r) = 0 := by
    have hcon := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin nv)) = Finset.univ)
      (fun v _ ↦ hw.2 v)
    rw [hsumL, hsumR] at hcon
    exact hcon.symm
  have hdvd : (r : ℤ) ∣ (∑ i : Fin n, A i - k * (2 * (g : ℤ) - 2 + (n : ℤ))) := by
    rw [← dvd_neg, neg_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ r).1 h0
  have hnz : (∑ i : Fin n, A i - k * (2 * (g : ℤ) - 2 + (n : ℤ))) ≠ 0 := by
    intro hz; exact hnb ((isKBalancedRamification_iff g n k A).2 (sub_eq_zero.1 hz))
  have hle : r ≤ (∑ i : Fin n, A i - k * (2 * (g : ℤ) - 2 + (n : ℤ))).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.2 hnz) (Int.natCast_dvd.1 hdvd)
  omega

/-- Stratum-level mod-`r` weight invariant under decorated prestable graph isomorphism. -/
noncomputable def pixtonStratumModWeight (g n D r : ℕ) (k : ℤ) (A : Fin n → ℤ)
    (s : DecoratedStratum g n) : ℚ :=
  if h : r = 0 then 0 else
    if s.codimension ≤ D then
      let : NeZero r := ⟨h⟩
      Quotient.liftOn s (pixtonGraphModWeight r k A)
        (fun _ _ ⟨f⟩ ↦ pixtonGraphModWeight_congr r k A f)
    else 0

theorem pixtonStratumModWeight_mk {g n D r : ℕ} [NeZero r] (k : ℤ) (A : Fin n → ℤ)
    {Γ : DecoratedPrestableGraph g n} (hcod : Γ.codimension ≤ D) :
    pixtonStratumModWeight g n D r k A (DecoratedStratum.mk Γ) = pixtonGraphModWeight r k A Γ := by
  have hr : r ≠ 0 := NeZero.ne r
  have hcod' : (DecoratedStratum.mk Γ).codimension ≤ D := by
    simpa [DecoratedStratum.codimension_mk] using hcod
  simp only [pixtonStratumModWeight, dite_eq_right hr, ite_eq_left hcod']
  rfl

theorem pixtonStratumModWeight_neg (g n D r : ℕ) (k : ℤ) (A : Fin n → ℤ)
    (s : DecoratedStratum g n) :
    pixtonStratumModWeight g n D r (-k) (-A) s = pixtonStratumModWeight g n D r k A s := by
  rcases Quotient.exists_rep s with ⟨Γ, rfl⟩
  by_cases hr : r = 0
  · simp [pixtonStratumModWeight, hr]
  · have : NeZero r := ⟨hr⟩
    by_cases hc : Γ.codimension ≤ D
    · change pixtonStratumModWeight g n D r (-k) (-A) (DecoratedStratum.mk Γ) =
          pixtonStratumModWeight g n D r k A (DecoratedStratum.mk Γ)
      rw [pixtonStratumModWeight_mk (-k) (-A) hc, pixtonStratumModWeight_mk k A hc,
        pixtonGraphModWeight_neg]
    · change pixtonStratumModWeight g n D r (-k) (-A) (DecoratedStratum.mk Γ) =
          pixtonStratumModWeight g n D r k A (DecoratedStratum.mk Γ)
      have hc' : ¬ (DecoratedStratum.mk Γ).codimension ≤ D := by
        simpa [DecoratedStratum.codimension_mk] using hc
      simp only [pixtonStratumModWeight, dite_eq_right hr, ite_eq_right hc']

/-- Pixton's finite-`r` mixed-degree cycle `P_g^{≤ D, k, r}(A)` in `StrataSpace g n`. -/
noncomputable def pixtonModRStrataCycle (g n D r : ℕ) (k : ℤ) (A : Fin n → ℤ) :
    StrataSpace g n :=
  ∑ s ∈ stableDecoratedStrataUpTo g n D, pixtonStratumModWeight g n D r k A s • stratumBasis s

theorem pixtonModRStrataCycle_apply (g n D r : ℕ) (k : ℤ) (A : Fin n → ℤ)
    (s : DecoratedStratum g n) [Decidable (s ∈ stableDecoratedStrataUpTo g n D)] :
    (pixtonModRStrataCycle g n D r k A) s =
      if s ∈ stableDecoratedStrataUpTo g n D then pixtonStratumModWeight g n D r k A s else 0 := by
  classical
  simp only [pixtonModRStrataCycle, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul,
    stratumBasis_def, Finsupp.single_apply]
  split_ifs with hs
  · rw [Finset.sum_eq_single s]
    · simp
    · intro s' _ hne; simp [hne]
    · intro hnot; exact absurd hs hnot
  · refine Finset.sum_eq_zero fun s' hs' ↦ ?_
    have hne : s' ≠ s := fun h ↦ hs (h ▸ hs')
    simp [hne]

theorem pixtonModRStrataCycle_mk_of_kappa1 {g n D r : ℕ} [NeZero r] (k : ℤ) (A : Fin n → ℤ)
    {Γ : DecoratedPrestableGraph g n} (hstab : Γ.graph.toDualGraph.IsStable)
    (hcod : Γ.codimension ≤ D) (hkap : ∀ v a, Γ.decoration.kappa v a ≠ 0 → a = 1) :
    (pixtonModRStrataCycle g n D r k A) (DecoratedStratum.mk Γ) =
      pixtonGraphModWeight r k A Γ := by
  classical
  rw [pixtonModRStrataCycle_apply,
    ite_eq_left (mem_stableDecoratedStrataUpTo_iff hstab hcod hkap),
    pixtonStratumModWeight_mk k A hcod]

theorem pixtonModRStrataCycle_reversal (g n D r : ℕ) (k : ℤ) (A : Fin n → ℤ) :
    pixtonModRStrataCycle g n D r (-k) (-A) = pixtonModRStrataCycle g n D r k A := by
  classical
  ext s
  simp only [pixtonModRStrataCycle_apply, pixtonStratumModWeight_neg]

theorem pixtonModRStrataCycle_of_not_balanced {g n D r : ℕ} [NeZero r] {k : ℤ} {A : Fin n → ℤ}
    (hnb : ¬ IsKBalancedRamification g n k A)
    (hr : (∑ i : Fin n, A i - k * (2 * (g : ℤ) - 2 + (n : ℤ))).natAbs < r) :
    pixtonModRStrataCycle g n D r k A = 0 := by
  classical
  ext s
  simp only [pixtonModRStrataCycle_apply, Finsupp.zero_apply]
  split_ifs with hs
  · rcases Quotient.exists_rep s with ⟨Γ, rfl⟩
    by_cases hcod : Γ.codimension ≤ D
    · change pixtonStratumModWeight g n D r k A (DecoratedStratum.mk Γ) = 0
      rw [pixtonStratumModWeight_mk k A hcod]
      simp only [pixtonGraphModWeight]
      split_ifs with hst
      · rw [admissibleKModWeightings_eq_empty_of_not_balanced Γ.graph Γ.arithmeticGenus_eq hnb hr,
          Finset.sum_empty, mul_zero]
      · rfl
    · change pixtonStratumModWeight g n D r k A (DecoratedStratum.mk Γ) = 0
      have hc' : ¬ (DecoratedStratum.mk Γ).codimension ≤ D := by
        simpa [DecoratedStratum.codimension_mk] using hcod
      simp only [pixtonStratumModWeight, dite_eq_right (NeZero.ne r), ite_eq_right hc']
  · rfl

private lemma zmod_mul_neg_val_eq {t : ℤ} {r : ℕ} [NeZero r] (ht : t.natAbs < r) :
    (((t : ZMod r).val : ℚ) * (((-t : ℤ) : ZMod r).val : ℚ)) =
      (t.natAbs : ℚ) * (r : ℚ) - (t : ℚ) ^ 2 := by
  by_cases hz : t = 0
  · subst hz; simp
  · rcases lt_or_gt_of_ne hz with hlt | hgt
    · have hmlt : (-t).toNat < r := by omega
      have hteq : (-t : ℤ) = ((-t).toNat : ℤ) := by omega
      have hnt : ((-t : ℤ) : ZMod r).val = (-t).toNat := by
        conv_lhs => rw [hteq, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hmlt]
      have hne0 : ((-t : ℤ) : ZMod r) ≠ 0 := by
        intro h0
        have hv := congrArg ZMod.val h0
        rw [ZMod.val_zero, hnt] at hv
        omega
      have htneg : (t : ZMod r) = -((-t : ℤ) : ZMod r) := by simp
      have htval : (t : ZMod r).val = r - (-t).toNat := by
        rw [htneg, ZMod.neg_val, ite_eq_right hne0, hnt]
      have htabs : t.natAbs = (-t).toNat := by omega
      rw [htval, hnt, Nat.cast_sub hmlt.le, htabs]
      have hcast : (t : ℚ) = -(((-t).toNat : ℕ) : ℚ) := by
        have h' : ((-t).toNat : ℤ) = -t := by omega
        rw [← Int.cast_natCast, h']; simp
      rw [hcast]; ring
    · have hplt : t.toNat < r := by omega
      have hteq : t = (t.toNat : ℤ) := by omega
      have htval : (t : ZMod r).val = t.toNat := by
        conv_lhs => rw [hteq, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hplt]
      have hne0 : (t : ZMod r) ≠ 0 := by
        intro h0
        have hv := congrArg ZMod.val h0
        rw [ZMod.val_zero, htval] at hv
        omega
      have hnt : ((-t : ℤ) : ZMod r).val = r - t.toNat := by
        rw [Int.cast_neg, ZMod.neg_val, ite_eq_right hne0, htval]
      have htabs : t.natAbs = t.toNat := by omega
      rw [htval, hnt, Nat.cast_sub hplt.le, htabs]
      have hcast : (t : ℚ) = ((t.toNat : ℕ) : ℚ) := by
        have h' : (t.toNat : ℤ) = t := by omega
        rw [← Int.cast_natCast, h']
      rw [hcast]; ring

private noncomputable def treeEdgePoly (t : ℤ) (p₀ p₁ : ℕ) : Polynomial ℚ :=
  Polynomial.C (((-1 : ℚ) ^ (p₀ + p₁)) /
    ((2 : ℚ) ^ (p₀ + p₁ + 1) * (p₀ + p₁ + 1 : ℚ) * (p₀.factorial : ℚ) * (p₁.factorial : ℚ))) *
    (Polynomial.C (t.natAbs : ℚ) * Polynomial.X - Polynomial.C ((t : ℚ) ^ 2)) ^ (p₀ + p₁ + 1)

private lemma natDegree_treeEdgePoly_le (t : ℤ) (p₀ p₁ : ℕ) :
    (treeEdgePoly t p₀ p₁).natDegree ≤ p₀ + p₁ + 1 := by
  rw [treeEdgePoly]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_pow_le).trans ?_
  have h1 : (Polynomial.C (t.natAbs : ℚ) * Polynomial.X - Polynomial.C ((t : ℚ) ^ 2)).natDegree ≤
      1 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  exact (Nat.mul_le_mul_left (p₀ + p₁ + 1) h1).trans_eq (mul_one _)

private lemma eval_treeEdgePoly_eq {t : ℤ} (p₀ p₁ : ℕ) {r : ℕ} [NeZero r]
    (ht : t.natAbs < r) :
    (treeEdgePoly t p₀ p₁).eval (r : ℚ) =
      pixtonEdgeFactor p₀ p₁ (t : ZMod r).val ((-t : ℤ) : ZMod r).val := by
  simp only [treeEdgePoly, pixtonEdgeFactor, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  rw [zmod_mul_neg_val_eq ht]
  ring

private lemma eval_treeEdgePoly_zero (t : ℤ) (p₀ p₁ : ℕ) :
    (treeEdgePoly t p₀ p₁).eval 0 =
      ((-1 : ℚ) ^ (p₀ + p₁)) * (-((t : ℚ) ^ 2)) ^ (p₀ + p₁ + 1) /
        ((2 : ℚ) ^ (p₀ + p₁ + 1) * (p₀ + p₁ + 1 : ℚ) *
          (p₀.factorial : ℚ) * (p₁.factorial : ℚ)) := by
  simp only [treeEdgePoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_sub]
  ring

/-- Balanced harmonic conservation and explicit `h¹ ≤ 1` polynomiality of `pixtonModRStrataCycle`:
for any `k`-balanced `A` and any stable graph `Γ` with `firstBetti ≤ 1` and `codimension ≤ D`,
admissible mod-`r` weightings obey Kirchhoff balance and `pixtonModRStrataCycle` agrees for all
`r ≥ pixtonThreshold g n k A` with an explicit rational polynomial `q` of degree
`≤ 2 * Γ.codimension` computed from `treeEdgeFlow` (`h¹ = 0`) and
`oneLoopBernoulliSumPoly` (`h¹ = 1`). -/
theorem pixtonModRStrataCycle_balancedHarmonicSum {g n D : ℕ} {k : ℤ} {A : Fin n → ℤ}
    (hbal : IsKBalancedRamification g n k A) {Γ : DecoratedPrestableGraph g n}
    (hstab : Γ.graph.toDualGraph.IsStable) (hcod : Γ.codimension ≤ D)
    (hkap : ∀ v a, Γ.decoration.kappa v a ≠ 0 → a = 1)
    (hb : Γ.graph.toDualGraph.firstBetti ≤ 1) :
    (∀ (r : ℕ) [NeZero r] (w : Fin Γ.ne × Fin 2 → ZMod r),
      w ∈ admissibleKModWeightings Γ.graph r k A →
        (∀ e : Fin Γ.ne, w (e, 0) + w (e, 1) = 0) ∧
        (∀ v : Fin Γ.nv,
          (∑ h ∈ Finset.univ.filter (fun h : Fin Γ.ne × Fin 2 ↦ Γ.graph.endpoint h.1 h.2 = v),
            w h) = (vertexFlowTarget Γ.graph k A v : ZMod r))) ∧
    ∃ q : Polynomial ℚ, q.natDegree ≤ 2 * Γ.codimension ∧
      (∀ (r : ℕ), pixtonThreshold g n k A ≤ r →
        q.eval (r : ℚ) = (pixtonModRStrataCycle g n D r k A) (DecoratedStratum.mk Γ)) ∧
      (Γ.graph.toDualGraph.firstBetti = 0 →
        q.eval 0 =
          ((Nat.card (Γ.Iso Γ) : ℚ)⁻¹) *
            (∏ v : Fin Γ.nv, pixtonKappaFactor k (Γ.decoration.kappa v)) *
            (∏ i : Fin n, pixtonLegFactor (A i) (Γ.decoration.psiLeg i)) *
            ∏ e : Fin Γ.ne,
              ((-1 : ℚ) ^ (Γ.decoration.psiHalfEdge (e, 0) + Γ.decoration.psiHalfEdge (e, 1))) *
                (-((treeEdgeFlow Γ.graph k A e : ℚ) ^ 2)) ^
                  (Γ.decoration.psiHalfEdge (e, 0) + Γ.decoration.psiHalfEdge (e, 1) + 1) /
                ((2 : ℚ) ^ (Γ.decoration.psiHalfEdge (e, 0) + Γ.decoration.psiHalfEdge (e, 1) + 1) *
                  (Γ.decoration.psiHalfEdge (e, 0) + Γ.decoration.psiHalfEdge (e, 1) + 1 : ℚ) *
                  ((Γ.decoration.psiHalfEdge (e, 0)).factorial : ℚ) *
                  ((Γ.decoration.psiHalfEdge (e, 1)).factorial : ℚ))) := by
  classical
  refine ⟨fun r _ w hw ↦ (mem_admissibleKModWeightings_iff Γ.graph r k A w).1 hw, ?_⟩
  have hbal' : IsKBalancedRamification Γ.graph.toDualGraph.arithmeticGenus n k A := by
    simpa [Γ.arithmeticGenus_eq] using hbal
  have hB0 : (∑ v : Fin Γ.nv, (vertexFlowTarget Γ.graph k A v).natAbs) ≤
      k.natAbs * (2 * g + n) + ∑ i : Fin n, (A i).natAbs :=
    sum_natAbs_vertexFlowTarget_le hstab Γ.arithmeticGenus_eq k A
  have hcod_edge_sum : (∑ e : Fin Γ.ne,
      (Γ.decoration.psiHalfEdge (e, 0) + Γ.decoration.psiHalfEdge (e, 1) + 1)) ≤ Γ.codimension := by
    have hpsi : (∑ e : Fin Γ.ne, (Γ.decoration.psiHalfEdge (e, 0) +
        Γ.decoration.psiHalfEdge (e, 1))) ≤ Γ.decoration.psiDegree := by
      rw [MonomialDecoration.psiDegree_def]
      have heq : (∑ e : Fin Γ.ne, (Γ.decoration.psiHalfEdge (e, 0) +
          Γ.decoration.psiHalfEdge (e, 1))) =
          ∑ h : Fin Γ.ne × Fin 2, Γ.decoration.psiHalfEdge h := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun e _ ↦ by rw [Fin.sum_univ_two]
      rw [heq]; exact Nat.le_add_right _ _
    have hsum1 : (∑ e : Fin Γ.ne, (Γ.decoration.psiHalfEdge (e, 0) +
        Γ.decoration.psiHalfEdge (e, 1) + 1)) =
        (∑ e : Fin Γ.ne, (Γ.decoration.psiHalfEdge (e, 0) +
          Γ.decoration.psiHalfEdge (e, 1))) + Γ.ne := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one]
    rw [DecoratedPrestableGraph.codimension_def]
    omega
  rcases Nat.eq_or_lt_of_le hb with hb1 | hb0'
  · obtain ⟨e₀, u, γ, hγe₀, hγmem, _, hu_eq, hadm⟩ := oneLoopWeightingEquiv_data hb1 hbal'
    let B₀ := k.natAbs * (2 * g + n) + ∑ i : Fin n, (A i).natAbs
    let S : Finset (Fin Γ.ne) := Finset.univ.filter fun e : Fin Γ.ne ↦ γ e ≠ 0
    let eqv := S.equivFin
    let c : Fin S.card → ℕ := fun j ↦
      (γ (eqv.symm j).1 * u (eqv.symm j).1 + (B₀ : ℤ)).toNat
    let p : Fin S.card → ℕ := fun j ↦
      Γ.decoration.psiHalfEdge ((eqv.symm j).1, 0) +
        Γ.decoration.psiHalfEdge ((eqv.symm j).1, 1) + 1
    let edgeConst : Fin Γ.ne → ℚ := fun e ↦
      ((-1 : ℚ) ^ (Γ.decoration.psiHalfEdge (e, 0) + Γ.decoration.psiHalfEdge (e, 1))) /
        ((2 : ℚ) ^ (Γ.decoration.psiHalfEdge (e, 0) + Γ.decoration.psiHalfEdge (e, 1) + 1) *
          (Γ.decoration.psiHalfEdge (e, 0) + Γ.decoration.psiHalfEdge (e, 1) + 1 : ℚ) *
          ((Γ.decoration.psiHalfEdge (e, 0)).factorial : ℚ) *
          ((Γ.decoration.psiHalfEdge (e, 1)).factorial : ℚ))
    let pref : ℚ :=
      ((Nat.card (Γ.Iso Γ) : ℚ)⁻¹) *
        (∏ v : Fin Γ.nv, pixtonKappaFactor k (Γ.decoration.kappa v)) *
        (∏ i : Fin n, pixtonLegFactor (A i) (Γ.decoration.psiLeg i)) *
        (∏ e ∈ S, edgeConst e)
    let bridgeProd : Polynomial ℚ :=
      ∏ e ∈ Sᶜ, treeEdgePoly (u e) (Γ.decoration.psiHalfEdge (e, 0))
        (Γ.decoration.psiHalfEdge (e, 1))
    let q : Polynomial ℚ := Polynomial.C pref * bridgeProd * oneLoopBernoulliSumPoly c p
    have hu_le : ∀ e : Fin Γ.ne, (u e).natAbs ≤ B₀ := fun e ↦ by
      rw [hu_eq e]
      exact (natAbs_treeFlowOfTarget_le _ _ _ _).trans hB0
    have hc_le : ∀ j : Fin S.card, c j ≤ 2 * B₀ := fun j ↦ by
      have hγabs : (γ (eqv.symm j).1).natAbs ≤ 1 := by
        rcases hγmem (eqv.symm j).1 with h | h | h <;> simp [h]
      have hprod : (γ (eqv.symm j).1 * u (eqv.symm j).1).natAbs ≤ B₀ := by
        rw [Int.natAbs_mul]
        exact (Nat.mul_le_mul hγabs (hu_le _)).trans (by simp)
      dsimp only [c]; omega
    have hdeg_br : bridgeProd.natDegree ≤ ∑ e ∈ Sᶜ,
        (Γ.decoration.psiHalfEdge (e, 0) + Γ.decoration.psiHalfEdge (e, 1) + 1) := by
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      exact Finset.sum_le_sum fun e _ ↦ natDegree_treeEdgePoly_le (u e) _ _
    have hdeg_loop : (oneLoopBernoulliSumPoly c p).natDegree ≤ 2 * ∑ j : Fin S.card, p j :=
      natDegree_oneLoopBernoulliSumPoly_le c p
    have hsum_p : (∑ j : Fin S.card, p j) =
        ∑ e ∈ S, (Γ.decoration.psiHalfEdge (e, 0) + Γ.decoration.psiHalfEdge (e, 1) + 1) := by
      refine Finset.sum_bij (fun j _ ↦ (eqv.symm j).1) (fun j _ ↦ (eqv.symm j).2)
        (fun j₁ _ j₂ _ h ↦ eqv.symm.injective (Subtype.ext h))
        (fun e he ↦ ⟨eqv ⟨e, he⟩, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ rfl)
    refine ⟨q, ?_, fun r hr ↦ ?_, fun h0 ↦ absurd h0 (by omega)⟩
    · refine (Polynomial.natDegree_mul_le).trans ?_
      refine (Nat.add_le_add (Polynomial.natDegree_C_mul_le _ _) hdeg_loop).trans ?_
      rw [hsum_p]
      have htot : (∑ e ∈ S, (Γ.decoration.psiHalfEdge (e, 0) +
          Γ.decoration.psiHalfEdge (e, 1) + 1)) +
          ∑ e ∈ Sᶜ, (Γ.decoration.psiHalfEdge (e, 0) +
            Γ.decoration.psiHalfEdge (e, 1) + 1) =
          ∑ e : Fin Γ.ne, (Γ.decoration.psiHalfEdge (e, 0) +
            Γ.decoration.psiHalfEdge (e, 1) + 1) := Finset.sum_add_sum_compl _ _
      omega
    · have hrpos : 0 < r := lt_of_lt_of_le (pixtonThreshold_pos g n k A) hr
      have : NeZero r := ⟨hrpos.ne'⟩
      rw [pixtonModRStrataCycle_mk_of_kappa1 k A hstab hcod hkap]
      simp only [pixtonGraphModWeight, ite_eq_left hstab, hb1, pow_one]
      have hsup : (Finset.univ : Finset (Fin S.card)).sup c < r := by
        have hle : (Finset.univ : Finset (Fin S.card)).sup c ≤ 2 * B₀ :=
          Finset.sup_le fun j _ ↦ hc_le j
        have hth : pixtonThreshold g n k A = 2 * B₀ + 1 := rfl
        omega
      have heval_loop := eval_oneLoopBernoulliSumPoly_eq c p hsup
      have hbr_eval : bridgeProd.eval (r : ℚ) =
          ∏ e ∈ Sᶜ, pixtonEdgeFactor (Γ.decoration.psiHalfEdge (e, 0))
            (Γ.decoration.psiHalfEdge (e, 1)) (u e : ZMod r).val ((-u e : ℤ) : ZMod r).val := by
        simp only [bridgeProd, Polynomial.eval_prod]
        refine Finset.prod_congr rfl fun e _ ↦ eval_treeEdgePoly_eq _ _ (by
          have hth : pixtonThreshold g n k A = 2 * B₀ + 1 := rfl
          exact lt_of_le_of_lt (hu_le e) (by omega))
      let mkW : ZMod r → (Fin Γ.ne × Fin 2 → ZMod r) := fun a ⟨e, i⟩ ↦
        if i = 0 then (u e : ZMod r) + a * (γ e : ZMod r)
        else -((u e : ZMod r) + a * (γ e : ZMod r))
      have hmkW_mem : ∀ a : ZMod r, mkW a ∈ admissibleKModWeightings Γ.graph r k A := fun a ↦ by
        rw [mem_admissibleKModWeightings_iff, hadm r (mkW a)]
        exact ⟨a, fun e ↦ ⟨by simp [mkW], by simp [mkW]⟩⟩
      have hmkW_inj : Function.Injective mkW := fun a₁ a₂ h ↦ by
        have h0 := congrFun h (e₀, 0)
        simp only [mkW, ↓reduceIte, hγe₀, Int.cast_one, mul_one] at h0
        exact add_left_cancel h0
      have hmkW_surj : ∀ w ∈ admissibleKModWeightings Γ.graph r k A, ∃ a : ZMod r, mkW a = w := by
        intro w hw
        rw [mem_admissibleKModWeightings_iff, hadm r w] at hw
        obtain ⟨a, ha⟩ := hw
        refine ⟨a, funext fun ⟨e, i⟩ ↦ ?_⟩
        fin_cases i
        · simp [mkW, (ha e).1]
        · simp [mkW, (ha e).2]
      have hadm_sum : (∑ w ∈ admissibleKModWeightings Γ.graph r k A,
          ∏ e : Fin Γ.ne, pixtonEdgeFactor (Γ.decoration.psiHalfEdge (e, 0))
            (Γ.decoration.psiHalfEdge (e, 1)) (w (e, 0)).val (w (e, 1)).val) =
          ∑ a : ZMod r, ∏ e : Fin Γ.ne, pixtonEdgeFactor (Γ.decoration.psiHalfEdge (e, 0))
            (Γ.decoration.psiHalfEdge (e, 1))
            (((u e : ZMod r) + a * (γ e : ZMod r)).val)
            ((-((u e : ZMod r) + a * (γ e : ZMod r))).val) := by
        symm
        refine Finset.sum_bij (fun a _ ↦ mkW a) (fun a _ ↦ hmkW_mem a)
          (fun _ _ _ _ h ↦ hmkW_inj h) (fun w hw ↦ ?_) (fun a _ ↦ ?_)
        · obtain ⟨a, ha⟩ := hmkW_surj w hw
          exact ⟨a, Finset.mem_univ a, ha⟩
        · refine Finset.prod_congr rfl fun e _ ↦ ?_; simp [mkW]
      have hshift_sum : (∑ a : ZMod r, ∏ e : Fin Γ.ne, pixtonEdgeFactor
          (Γ.decoration.psiHalfEdge (e, 0)) (Γ.decoration.psiHalfEdge (e, 1))
          (((u e : ZMod r) + a * (γ e : ZMod r)).val)
          ((-((u e : ZMod r) + a * (γ e : ZMod r))).val)) =
          (∏ e ∈ Sᶜ, pixtonEdgeFactor (Γ.decoration.psiHalfEdge (e, 0))
            (Γ.decoration.psiHalfEdge (e, 1)) (u e : ZMod r).val ((-u e : ℤ) : ZMod r).val) *
          (∏ e ∈ S, edgeConst e) *
          ∑ a : ZMod r, ∏ j : Fin S.card,
            (((a + (c j : ZMod r)).val : ℚ) * ((-(a + (c j : ZMod r))).val : ℚ)) ^ (p j) := by
        have hshift : (∑ a : ZMod r, ∏ e : Fin Γ.ne, pixtonEdgeFactor
            (Γ.decoration.psiHalfEdge (e, 0)) (Γ.decoration.psiHalfEdge (e, 1))
            (((u e : ZMod r) + a * (γ e : ZMod r)).val)
            ((-((u e : ZMod r) + a * (γ e : ZMod r))).val)) =
            ∑ a : ZMod r, ∏ e : Fin Γ.ne, pixtonEdgeFactor
              (Γ.decoration.psiHalfEdge (e, 0)) (Γ.decoration.psiHalfEdge (e, 1))
              (((u e : ZMod r) + (a + (B₀ : ZMod r)) * (γ e : ZMod r)).val)
              ((-((u e : ZMod r) + (a + (B₀ : ZMod r)) * (γ e : ZMod r))).val) :=
          (Equiv.sum_comp (Equiv.addRight (B₀ : ZMod r)) fun a : ZMod r ↦
            ∏ e : Fin Γ.ne, pixtonEdgeFactor
              (Γ.decoration.psiHalfEdge (e, 0)) (Γ.decoration.psiHalfEdge (e, 1))
              (((u e : ZMod r) + a * (γ e : ZMod r)).val)
              ((-((u e : ZMod r) + a * (γ e : ZMod r))).val)).symm
        rw [hshift]
        have hterm : ∀ a : ZMod r,
            (∏ e : Fin Γ.ne, pixtonEdgeFactor (Γ.decoration.psiHalfEdge (e, 0))
              (Γ.decoration.psiHalfEdge (e, 1))
              (((u e : ZMod r) + (a + (B₀ : ZMod r)) * (γ e : ZMod r)).val)
              ((-((u e : ZMod r) + (a + (B₀ : ZMod r)) * (γ e : ZMod r))).val)) =
            (∏ e ∈ Sᶜ, pixtonEdgeFactor (Γ.decoration.psiHalfEdge (e, 0))
              (Γ.decoration.psiHalfEdge (e, 1)) (u e : ZMod r).val ((-u e : ℤ) : ZMod r).val) *
            (∏ e ∈ S, edgeConst e) *
            ∏ j : Fin S.card,
              (((a + (c j : ZMod r)).val : ℚ) * ((-(a + (c j : ZMod r))).val : ℚ)) ^ (p j) := by
          intro a
          rw [← Finset.prod_mul_prod_compl S]
          have hbr_term : (∏ e ∈ Sᶜ, pixtonEdgeFactor (Γ.decoration.psiHalfEdge (e, 0))
              (Γ.decoration.psiHalfEdge (e, 1))
              (((u e : ZMod r) + (a + (B₀ : ZMod r)) * (γ e : ZMod r)).val)
              ((-((u e : ZMod r) + (a + (B₀ : ZMod r)) * (γ e : ZMod r))).val)) =
              ∏ e ∈ Sᶜ, pixtonEdgeFactor (Γ.decoration.psiHalfEdge (e, 0))
                (Γ.decoration.psiHalfEdge (e, 1)) (u e : ZMod r).val
                ((-u e : ℤ) : ZMod r).val := by
            refine Finset.prod_congr rfl fun e he ↦ ?_
            have hγ0 : γ e = 0 := by simpa [S] using he
            simp [hγ0]
          have hS_term : (∏ e ∈ S, pixtonEdgeFactor (Γ.decoration.psiHalfEdge (e, 0))
              (Γ.decoration.psiHalfEdge (e, 1))
              (((u e : ZMod r) + (a + (B₀ : ZMod r)) * (γ e : ZMod r)).val)
              ((-((u e : ZMod r) + (a + (B₀ : ZMod r)) * (γ e : ZMod r))).val)) =
              (∏ e ∈ S, edgeConst e) *
              ∏ j : Fin S.card,
                (((a + (c j : ZMod r)).val : ℚ) * ((-(a + (c j : ZMod r))).val : ℚ)) ^
                  (p j) := by
            have hfac_S : ∀ e ∈ S, pixtonEdgeFactor (Γ.decoration.psiHalfEdge (e, 0))
                (Γ.decoration.psiHalfEdge (e, 1))
                (((u e : ZMod r) + (a + (B₀ : ZMod r)) * (γ e : ZMod r)).val)
                ((-((u e : ZMod r) + (a + (B₀ : ZMod r)) * (γ e : ZMod r))).val) =
                edgeConst e *
                  ((((a + (γ e * u e + (B₀ : ℤ) : ZMod r)).val : ℚ) *
                    ((-(a + (γ e * u e + (B₀ : ℤ) : ZMod r))).val : ℚ)) ^
                    (Γ.decoration.psiHalfEdge (e, 0) +
                      Γ.decoration.psiHalfEdge (e, 1) + 1)) := by
              intro e he
              have hγne : γ e ≠ 0 := (Finset.mem_filter.1 he).2
              have hval_prod :
                  (((u e : ZMod r) + (a + (B₀ : ZMod r)) * (γ e : ZMod r)).val : ℚ) *
                    ((-((u e : ZMod r) + (a + (B₀ : ZMod r)) * (γ e : ZMod r))).val : ℚ) =
                  ((a + (γ e * u e + (B₀ : ℤ) : ZMod r)).val : ℚ) *
                    ((-(a + (γ e * u e + (B₀ : ℤ) : ZMod r))).val : ℚ) := by
                rcases hγmem e with h1 | h0 | h1
                · have hz : (u e : ZMod r) + (a + (B₀ : ZMod r)) * (γ e : ZMod r) =
                      -(a + (γ e * u e + (B₀ : ℤ) : ZMod r)) := by
                    rw [h1]; push_cast; ring
                  rw [hz, neg_neg, mul_comm]
                · exact absurd h0 hγne
                · have hz : (u e : ZMod r) + (a + (B₀ : ZMod r)) * (γ e : ZMod r) =
                      a + (γ e * u e + (B₀ : ℤ) : ZMod r) := by
                    rw [h1]; push_cast; ring
                  rw [hz]
              simp only [pixtonEdgeFactor, edgeConst]
              rw [hval_prod]; ring
            rw [Finset.prod_congr rfl hfac_S, Finset.prod_mul_distrib]
            congr 1; symm
            refine Finset.prod_bij (fun j _ ↦ (eqv.symm j).1) (fun j _ ↦ (eqv.symm j).2)
              (fun j₁ _ j₂ _ h ↦ eqv.symm.injective (Subtype.ext h))
              (fun e he ↦ ⟨eqv ⟨e, he⟩, Finset.mem_univ _, by simp⟩) (fun j _ ↦ ?_)
            have hγabs : (γ (eqv.symm j).1).natAbs ≤ 1 := by
              rcases hγmem (eqv.symm j).1 with h | h | h <;> simp [h]
            have hnn : 0 ≤ γ (eqv.symm j).1 * u (eqv.symm j).1 + (B₀ : ℤ) := by
              have hp : (γ (eqv.symm j).1 * u (eqv.symm j).1).natAbs ≤ B₀ := by
                rw [Int.natAbs_mul]
                exact (Nat.mul_le_mul hγabs (hu_le _)).trans (by simp)
              omega
            have hceq : (c j : ZMod r) =
                (γ (eqv.symm j).1 * u (eqv.symm j).1 + (B₀ : ℤ) : ZMod r) := by
              dsimp only [c]
              rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
              push_cast; rfl
            rw [hceq]
          rw [hbr_term, hS_term]; ring
        simp_rw [hterm, ← Finset.mul_sum]
      simp only [q, Polynomial.eval_mul, Polynomial.eval_C, pref, hbr_eval, heval_loop,
        hadm_sum, hshift_sum]
      ring
  · have hb0 : Γ.graph.toDualGraph.firstBetti = 0 := by omega
    let edgeProd : Polynomial ℚ :=
      ∏ e : Fin Γ.ne, treeEdgePoly (treeEdgeFlow Γ.graph k A e)
        (Γ.decoration.psiHalfEdge (e, 0)) (Γ.decoration.psiHalfEdge (e, 1))
    let pref : ℚ :=
      ((Nat.card (Γ.Iso Γ) : ℚ)⁻¹) *
        (∏ v : Fin Γ.nv, pixtonKappaFactor k (Γ.decoration.kappa v)) *
        (∏ i : Fin n, pixtonLegFactor (A i) (Γ.decoration.psiLeg i))
    let q : Polynomial ℚ := Polynomial.C pref * edgeProd
    have hdeg : q.natDegree ≤ 2 * Γ.codimension := by
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      refine (Polynomial.natDegree_prod_le _ _).trans ?_
      have h1 : (∑ e : Fin Γ.ne, (treeEdgePoly (treeEdgeFlow Γ.graph k A e)
          (Γ.decoration.psiHalfEdge (e, 0)) (Γ.decoration.psiHalfEdge (e, 1))).natDegree) ≤
          ∑ e : Fin Γ.ne, (Γ.decoration.psiHalfEdge (e, 0) +
            Γ.decoration.psiHalfEdge (e, 1) + 1) :=
        Finset.sum_le_sum fun e _ ↦ natDegree_treeEdgePoly_le _ _ _
      exact h1.trans (hcod_edge_sum.trans (by omega))
    refine ⟨q, hdeg, fun r hr ↦ ?_, fun _ ↦ ?_⟩
    · have hrpos : 0 < r := lt_of_lt_of_le (pixtonThreshold_pos g n k A) hr
      have : NeZero r := ⟨hrpos.ne'⟩
      rw [pixtonModRStrataCycle_mk_of_kappa1 k A hstab hcod hkap]
      simp only [pixtonGraphModWeight, ite_eq_left hstab, hb0, pow_zero, mul_one]
      have hadm_uniq : admissibleKModWeightings Γ.graph r k A =
          {fun h ↦ if h.2 = 0 then (treeEdgeFlow Γ.graph k A h.1 : ZMod r)
            else -(treeEdgeFlow Γ.graph k A h.1 : ZMod r)} := by
        ext w
        simp only [mem_admissibleKModWeightings_iff, Finset.mem_singleton,
          isAdmissibleKModWeighting_iff_treeEdgeFlow hb0 r hbal']
        constructor
        · intro hw; ext ⟨e, i⟩; fin_cases i <;> simp [(hw e).1, (hw e).2]
        · intro hw e; subst hw; simp
      rw [hadm_uniq, Finset.sum_singleton]
      simp only [q, edgeProd, pref, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      congr 1
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      have hfl : (treeEdgeFlow Γ.graph k A e).natAbs < r := by
        have hle := (natAbs_treeFlowOfTarget_le Γ.graph Finset.univ
          (vertexFlowTarget Γ.graph k A) e).trans hB0
        have hth : pixtonThreshold g n k A = 2 * (k.natAbs * (2 * g + n) +
            ∑ i : Fin n, (A i).natAbs) + 1 := rfl
        rw [treeEdgeFlow_def]; omega
      simp [eval_treeEdgePoly_eq _ _ hfl]
    · simp only [q, edgeProd, pref, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      congr 1
      exact Finset.prod_congr rfl fun e _ ↦ eval_treeEdgePoly_zero _ _ _

end PixtonModRCycle

/-! ### 2. Lagrange interpolation at `r = 0` and `algDoubleRamificationCycle` -/

section AlgebraicDRCycle

/-- Lagrange interpolating polynomial `P_g^{≤ D, k}(A, s)(r) ∈ ℚ[X]` of degree `≤ 2D` determined
at `r = R₀, R₀ + 1, ..., R₀ + 2D` above `pixtonThreshold g n k A`. -/
noncomputable def pixtonStratumInterpPoly (g n D : ℕ) (k : ℤ) (A : Fin n → ℤ)
    (s : DecoratedStratum g n) : Polynomial ℚ :=
  Lagrange.interpolate (Finset.univ : Finset (Fin (2 * D + 1)))
    (fun i ↦ ((pixtonThreshold g n k A + i.1 : ℕ) : ℚ))
    (fun i ↦ (pixtonModRStrataCycle g n D (pixtonThreshold g n k A + i.1) k A) s)

theorem natDegree_pixtonStratumInterpPoly_le (g n D : ℕ) (k : ℤ) (A : Fin n → ℤ)
    (s : DecoratedStratum g n) :
    (pixtonStratumInterpPoly g n D k A s).natDegree ≤ 2 * D := by
  classical
  have hinj : Set.InjOn (fun i : Fin (2 * D + 1) ↦ ((pixtonThreshold g n k A + i.1 : ℕ) : ℚ))
      (Finset.univ : Finset (Fin (2 * D + 1))) := by
    intro a _ b _ h
    exact Fin.ext (by
      have hn : pixtonThreshold g n k A + a.1 = pixtonThreshold g n k A + b.1 :=
        Nat.cast_injective h
      omega)
  have hlt : (pixtonStratumInterpPoly g n D k A s).degree <
      ((Finset.univ : Finset (Fin (2 * D + 1))).card : WithBot ℕ) :=
    Lagrange.degree_interpolate_lt _ hinj
  rw [Finset.card_univ, Fintype.card_fin] at hlt
  by_cases hz : pixtonStratumInterpPoly g n D k A s = 0
  · simp [hz]
  · rw [Polynomial.degree_eq_natDegree hz] at hlt
    exact Nat.le_of_lt_succ (WithBot.coe_lt_coe.1 hlt)

theorem pixtonStratumInterpPoly_eq_of_poly {g n D : ℕ} {k : ℤ} {A : Fin n → ℤ}
    {s : DecoratedStratum g n} {q : Polynomial ℚ} (hdeg : q.natDegree ≤ 2 * D)
    (heval : ∀ r : ℕ, pixtonThreshold g n k A ≤ r →
      q.eval (r : ℚ) = (pixtonModRStrataCycle g n D r k A) s) :
    pixtonStratumInterpPoly g n D k A s = q := by
  have hinj : Set.InjOn (fun i : Fin (2 * D + 1) ↦ ((pixtonThreshold g n k A + i.1 : ℕ) : ℚ))
      (Finset.univ : Finset (Fin (2 * D + 1))) := by
    intro a _ b _ h
    exact Fin.ext (by
      have hn : pixtonThreshold g n k A + a.1 = pixtonThreshold g n k A + b.1 :=
        Nat.cast_injective h
      omega)
  have hqdeg : q.degree < ((Finset.univ : Finset (Fin (2 * D + 1))).card : WithBot ℕ) := by
    rw [Finset.card_univ, Fintype.card_fin]
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    simp_rw [Nat.cast_withBot]
    exact WithBot.coe_lt_coe.2 (by omega)
  symm
  refine Lagrange.eq_interpolate_of_eval_eq _ hinj hqdeg fun i _ ↦ ?_
  exact heval (pixtonThreshold g n k A + i.1) (Nat.le_add_right _ _)

theorem pixtonStratumInterpPoly_neg (g n D : ℕ) (k : ℤ) (A : Fin n → ℤ)
    (s : DecoratedStratum g n) :
    pixtonStratumInterpPoly g n D (-k) (-A) s = pixtonStratumInterpPoly g n D k A s := by
  simp only [pixtonStratumInterpPoly, pixtonThreshold_neg, pixtonModRStrataCycle_reversal]

/-- Algebraic double ramification cycle `DR_g^k(A)` in `StrataSpace g n`, obtained by evaluating
the interpolating polynomials `pixtonStratumInterpPoly` at `r = 0` in codimension `g`. -/
noncomputable def algDoubleRamificationCycle (g n : ℕ) (k : ℤ) (A : Fin n → ℤ) :
    StrataSpace g n :=
  ∑ s ∈ (stableDecoratedStrataUpTo g n g).filter (fun s ↦ s.codimension = g),
    (pixtonStratumInterpPoly g n g k A s).eval 0 • stratumBasis s

theorem algDoubleRamificationCycle_apply (g n : ℕ) (k : ℤ) (A : Fin n → ℤ)
    (s : DecoratedStratum g n)
    [Decidable (s ∈ (stableDecoratedStrataUpTo g n g).filter (fun s ↦ s.codimension = g))] :
    (algDoubleRamificationCycle g n k A) s =
      if s ∈ (stableDecoratedStrataUpTo g n g).filter (fun s ↦ s.codimension = g) then
        (pixtonStratumInterpPoly g n g k A s).eval 0
      else 0 := by
  classical
  simp only [algDoubleRamificationCycle, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul,
    stratumBasis_def, Finsupp.single_apply]
  split_ifs with hs
  · rw [Finset.sum_eq_single s]
    · simp
    · intro s' _ hne; simp [hne]
    · intro hnot; exact absurd hs hnot
  · refine Finset.sum_eq_zero fun s' hs' ↦ ?_
    have hne : s' ≠ s := fun h ↦ hs (h ▸ hs')
    simp [hne]

/-- Reversal symmetry: reversing the log-ramification `(k, A) ↦ (-k, -A)` preserves `k`-balance
if and only if `(-k, -A)` is `(-k)`-balanced, and leaves `algDoubleRamificationCycle g n k A`
invariant. -/
theorem algDoubleRamificationCycle_reversal (g n : ℕ) (k : ℤ) (A : Fin n → ℤ) :
    algDoubleRamificationCycle g n (-k) (-A) = algDoubleRamificationCycle g n k A ∧
      (IsKBalancedRamification g n k A ↔ IsKBalancedRamification g n (-k) (-A)) := by
  classical
  refine ⟨?_, ⟨isKBalancedRamification_neg, fun h ↦ by simpa using isKBalancedRamification_neg h⟩⟩
  ext s
  simp only [algDoubleRamificationCycle_apply, pixtonStratumInterpPoly_neg]

/-- Zero-ramification bridgelessness: every stratum `Γ` appearing with nonzero coefficient in
`algDoubleRamificationCycle g n 0 0` is stable, of codimension `g`, bridge-free (every edge lies in
a cycle), and carries zero `κ` and leg `ψ` decorations. -/
theorem algDoubleRamificationCycle_zeroRamification_bridgeless {g n : ℕ}
    {Γ : DecoratedPrestableGraph g n}
    (hsupp : (algDoubleRamificationCycle g n 0 0) (DecoratedStratum.mk Γ) ≠ 0) :
    Γ.graph.toDualGraph.IsBridgeFree ∧ Γ.decoration.kappaDegree = 0 ∧
      (∀ i : Fin n, Γ.decoration.psiLeg i = 0) ∧ Γ.codimension = g ∧
      Γ.graph.toDualGraph.IsStable := by
  classical
  have hmem : DecoratedStratum.mk Γ ∈
      (stableDecoratedStrataUpTo g n g).filter (fun s ↦ s.codimension = g) := by
    by_contra hnot
    exact hsupp (by rw [algDoubleRamificationCycle_apply, ite_eq_right hnot])
  have hcod : Γ.codimension = g := by
    simpa [DecoratedStratum.codimension_mk] using (Finset.mem_filter.1 hmem).2
  have hev0 : (pixtonStratumInterpPoly g n g 0 0 (DecoratedStratum.mk Γ)).eval 0 ≠ 0 := by
    simpa [algDoubleRamificationCycle_apply, hmem] using hsupp
  have hpoly_nz : pixtonStratumInterpPoly g n g 0 0 (DecoratedStratum.mk Γ) ≠ 0 := fun h ↦
    hev0 (by simp [h])
  have hex_r : ∃ r ≥ pixtonThreshold g n 0 0,
      (pixtonModRStrataCycle g n g r 0 0) (DecoratedStratum.mk Γ) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hzero : pixtonStratumInterpPoly g n g 0 0 (DecoratedStratum.mk Γ) = 0 :=
      pixtonStratumInterpPoly_eq_of_poly (q := 0) (by simp) fun r hr ↦ by
        simp [hnone r hr]
    exact hpoly_nz hzero
  obtain ⟨r, hr, hnz_r⟩ := hex_r
  have hrpos : 0 < r := lt_of_lt_of_le (pixtonThreshold_pos g n 0 0) hr
  have : NeZero r := ⟨hrpos.ne'⟩
  have hmem_up : DecoratedStratum.mk Γ ∈ stableDecoratedStrataUpTo g n g :=
    (Finset.mem_filter.1 hmem).1
  rw [pixtonModRStrataCycle_apply, ite_eq_left hmem_up,
    pixtonStratumModWeight_mk 0 0 hcod.le] at hnz_r
  have hstab : Γ.graph.toDualGraph.IsStable := by
    by_contra hns
    exact hnz_r (by simp [pixtonGraphModWeight, hns])
  have hbf : Γ.graph.toDualGraph.IsBridgeFree := by
    rw [isBridgeFree_iff]
    intro e he
    exact hnz_r (pixtonGraphModWeight_zero_of_isBridge r he)
  have hkap0 : Γ.decoration.kappaDegree = 0 := by
    have hv0 : ∀ v : Fin Γ.nv, (Γ.decoration.kappa v).sum (fun a m ↦ a * m) = 0 := fun v ↦ by
      by_contra hvnz
      have hfac0 : pixtonKappaFactor 0 (Γ.decoration.kappa v) = 0 := by
        simp only [pixtonKappaFactor]
        split_ifs with h1
        · have hk1nz : Γ.decoration.kappa v 1 ≠ 0 := by
            intro h0
            apply hvnz
            rw [Finsupp.sum]
            exact Finset.sum_eq_zero fun a ha ↦ by
              have := h1 a (Finsupp.mem_support_iff.1 ha)
              subst this; simp [h0]
          simp [hk1nz]
        · rfl
      have hprod0 : (∏ u : Fin Γ.nv, pixtonKappaFactor 0 (Γ.decoration.kappa u)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v) hfac0
      exact hnz_r (by simp [pixtonGraphModWeight, hstab, hprod0])
    rw [MonomialDecoration.kappaDegree_def]
    exact Finset.sum_eq_zero fun v _ ↦ hv0 v
  have hleg0 : ∀ i : Fin n, Γ.decoration.psiLeg i = 0 := fun i ↦ by
    by_contra hinz
    have hfac0 : pixtonLegFactor ((0 : Fin n → ℤ) i) (Γ.decoration.psiLeg i) = 0 := by
      simp [pixtonLegFactor, hinz]
    have hprod0 : (∏ j : Fin n, pixtonLegFactor 0 (Γ.decoration.psiLeg j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using hfac0)
    exact hnz_r (by simp [pixtonGraphModWeight, hstab, hprod0])
  exact ⟨hbf, hkap0, hleg0, hcod, hstab⟩

end AlgebraicDRCycle

end AlgebraicGeometry.LogChowDoubleRamif

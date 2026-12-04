module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.ChartPrime
public import PaperLib.AlgebraicGeometry.ParahoricFlag.CompleteIntersection
public import PaperLib.AlgebraicGeometry.ParahoricFlag.FiniteBertini
public import PaperLib.AlgebraicGeometry.ParahoricFlag.ProjectiveLift

import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.KrullDimension.Presentation
import TauCeti.RingTheory.SerreCondition.Basic

/-!
# Finite-Field Projective Schubert Models via Bertini Complete Intersections

This module constructs, over any finite field `k`, a coherent family of homogeneous ideals
`finiteSchubertIdeal k d N hvalid` in `k[X₀, …, X_M]` (with `M = schubertAmbientDim d N`) indexed
by admissible dimension-cardinality pairs `ValidDimCard (Nat.card k) d N`, such that:

1. For `(d, N) = (0, 1)` and `(1, |k| + 1)`, the ideal is `⊥` (giving `Spec k` and `ℙ¹_k`).
2. For every admissible `(d, N)`, `Proj (k[X₀, …, X_M] ⧸ I)` is projective over `k`, normal,
   Cohen–Macaulay, integral, and of topological Krull dimension `d`.
3. Its `k`-rational projective points are precisely the first `N` canonical points
   `globalPoint k M n _` (`n < N`).
4. Whenever `d₁ < d₂` and `N₁ < N₂`, the coordinate projection `ℙ^{M₁} ↪ ℙ^{M₂}` embeds the
   `(d₁, N₁)`-model as a closed subscheme of the `(d₂, N₂)`-model.

The inductive step (`2 ≤ d`, `|k| + 2 ≤ N`) applies `exists_bertini_hypersurface` sequentially
`N` times over the base locus containing all lower-dimensional models and the `N` rational points,
prescribing smooth transverse jets along every codimension-1 predecessor so that the resulting
complete intersection satisfies Serre's `(R₁)` and hence normality, integrality, and
Cohen–Macaulayness via `completeIntersection_properties`.
-/

public section

namespace AlgebraicGeometry.Parahoric

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-! ### 1. Inductive Step via Bertini Complete Intersections -/

section InductiveStep

private abbrev PrefixFamily (k : Type u) [Field k] (s : ℕ) :=
  ∀ (d N : ℕ), d + N < s → ValidDimCard (Nat.card k) d N →
    (Fin (schubertAmbientDim d N - d) → MvPolynomial (Fin (schubertAmbientDim d N + 1)) k) ×
    HomogeneousIdeal (homogeneousSubmodule (Fin (schubertAmbientDim d N + 1)) k)

private def PairInv {k : Type u} [Field k] [Finite k] {s : ℕ}
    (prev : PrefixFamily k s) (d N : ℕ) (hvalid : ValidDimCard (Nat.card k) d N)
    (fs : Fin (schubertAmbientDim d N - d) → MvPolynomial (Fin (schubertAmbientDim d N + 1)) k)
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (schubertAmbientDim d N + 1)) k)) : Prop :=
  let M := schubertAmbientDim d N
  (∀ j, ∃ e : ℕ, 0 < e ∧ (fs j).IsHomogeneous e) ∧
    I.toIdeal = Ideal.span (Set.range fs) ∧
    IsDomain (MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal) ∧
    (Proj I.quotientGrading).IsProjectiveOver k ∧
    TauCeti.AlgebraicGeometry.IsNormalScheme (Proj I.quotientGrading) ∧
    (Proj I.quotientGrading).IsCohenMacaulay ∧
    IsIntegral (Proj I.quotientGrading) ∧
    topologicalKrullDim (Proj I.quotientGrading) = (d : WithBot ℕ∞) ∧
    (∀ r : Fin (M + 1),
      ringKrullDim (MvPolynomial (Fin M) k ⧸ I.toIdeal.map (TauCeti.dehomogenize r)) ≤
        (d : WithBot ℕ∞)) ∧
    (∀ r : Fin (M + 1), X r ∉ I.toIdeal →
      ∃ col : Fin (M - d) ↪ Fin M,
        jacobianMinor (fun i => TauCeti.dehomogenize r (fs i)) col ∉
          I.toIdeal.map (TauCeti.dehomogenize r)) ∧
    (∀ P : ProjPt k M, P.Vanishes I ↔
      ∃ n : Fin N, P = globalPoint k M n.1 (validPointIndex_of_validDimCard hvalid n.2)) ∧
    (∀ (d₁ N₁ : ℕ) (h₁ : ValidDimCard (Nat.card k) d₁ N₁) (hd₁ : d₁ < d) (hN₁ : N₁ < N)
        (hsum₁ : d₁ + N₁ < s),
      I.toIdeal ≤ (liftIdeal (schubertAmbientDim_le_of_lt h₁ hvalid hd₁ hN₁)
        (prev d₁ N₁ hsum₁ h₁).2).toIdeal)

private def PrefixProp (k : Type u) [Field k] [Finite k] (s : ℕ) (f : PrefixFamily k s) : Prop :=
  ∀ (d N : ℕ) (hsum : d + N < s) (hvalid : ValidDimCard (Nat.card k) d N),
    PairInv f d N hvalid (f d N hsum hvalid).1 (f d N hsum hvalid).2

private abbrev PredIdx (k : Type u) (d N : ℕ) :=
  { p : Fin d × Fin N // ValidDimCard (Nat.card k) p.1.1 p.2.1 }

variable {k : Type u} [Field k] [Finite k]

private noncomputable instance instFintypePredIdx {d N : ℕ} : Fintype (PredIdx k d N) :=
  Fintype.ofFinite _

private noncomputable def stepBaseLocus {d N : ℕ}
    (hvalid : ValidDimCard (Nat.card k) d N) (prev : PrefixFamily k (d + N)) :
    HomogeneousIdeal (homogeneousSubmodule (Fin (schubertAmbientDim d N + 1)) k) :=
  let M := schubertAmbientDim d N
  let Ipred : PredIdx k d N → Ideal (MvPolynomial (Fin (M + 1)) k) := fun p =>
    (liftIdeal (schubertAmbientDim_le_of_lt p.2 hvalid p.1.1.2 p.1.2.2)
      (prev p.1.1.1 p.1.2.1 (by have := p.1.1.2; have := p.1.2.2; omega) p.2).2).toIdeal
  let Ipt : Fin N → Ideal (MvPolynomial (Fin (M + 1)) k) := fun n =>
    (pointHomogIdeal (globalPoint k M n.1 (validPointIndex_of_validDimCard hvalid n.2))).toIdeal
  ⟨(∏ p : PredIdx k d N, Ipred p) * (∏ n : Fin N, Ipt n),
    (finset_prod_homogeneousIdeal Finset.univ Ipred fun p _ =>
        (liftIdeal _ _).isHomogeneous).1.mul
      (finset_prod_homogeneousIdeal Finset.univ Ipt fun n _ =>
        (pointHomogIdeal _).isHomogeneous).1⟩

private theorem stepBaseLocus_le_liftIdeal {d N : ℕ}
    (hvalid : ValidDimCard (Nat.card k) d N) (prev : PrefixFamily k (d + N))
    (p : PredIdx k d N) :
    (stepBaseLocus hvalid prev).toIdeal ≤
      (liftIdeal (schubertAmbientDim_le_of_lt p.2 hvalid p.1.1.2 p.1.2.2)
        (prev p.1.1.1 p.1.2.1 (by have := p.1.1.2; have := p.1.2.2; omega) p.2).2).toIdeal := by
  refine Ideal.mul_le_left.trans ?_
  exact (finset_prod_homogeneousIdeal Finset.univ _ fun q _ =>
    (liftIdeal _ _).isHomogeneous).2.1 p (Finset.mem_univ p)

private theorem stepBaseLocus_le_pointHomogIdeal {d N : ℕ}
    (hvalid : ValidDimCard (Nat.card k) d N) (prev : PrefixFamily k (d + N))
    (n : Fin N) :
    (stepBaseLocus hvalid prev).toIdeal ≤
      (pointHomogIdeal (globalPoint k (schubertAmbientDim d N) n.1
        (validPointIndex_of_validDimCard hvalid n.2))).toIdeal := by
  refine Ideal.mul_le_right.trans ?_
  exact (finset_prod_homogeneousIdeal Finset.univ _ fun m _ =>
    (pointHomogIdeal _).isHomogeneous).2.1 n (Finset.mem_univ n)

private theorem exists_factor_le_of_stepBaseLocus_le {d N : ℕ}
    (hvalid : ValidDimCard (Nat.card k) d N) (prev : PrefixFamily k (d + N))
    {Q : Ideal (MvPolynomial (Fin (schubertAmbientDim d N + 1)) k)} [hQ : Q.IsPrime]
    (hle : (stepBaseLocus hvalid prev).toIdeal ≤ Q) :
    (∃ p : PredIdx k d N,
      (liftIdeal (schubertAmbientDim_le_of_lt p.2 hvalid p.1.1.2 p.1.2.2)
        (prev p.1.1.1 p.1.2.1 (by have := p.1.1.2; have := p.1.2.2; omega) p.2).2).toIdeal ≤ Q) ∨
    (∃ n : Fin N,
      (pointHomogIdeal (globalPoint k (schubertAmbientDim d N) n.1
        (validPointIndex_of_validDimCard hvalid n.2))).toIdeal ≤ Q) := by
  rcases hQ.mul_le.mp hle with hpred | hpt
  · left
    by_contra hall
    push Not at hall
    exact (finset_prod_homogeneousIdeal Finset.univ _ fun q _ =>
      (liftIdeal _ _).isHomogeneous).2.2 Q hQ (fun p _ => hall p) hpred
  · right
    by_contra hall
    push Not at hall
    exact (finset_prod_homogeneousIdeal Finset.univ _ fun m _ =>
      (pointHomogIdeal _).isHomogeneous).2.2 Q hQ (fun n _ => hall n) hpt

private theorem ringKrullDim_chart_liftIdeal_le {d N : ℕ}
    (hvalid : ValidDimCard (Nat.card k) d N) (prev : PrefixFamily k (d + N))
    (hprev : PrefixProp k (d + N) prev) (p : PredIdx k d N)
    (r : Fin (schubertAmbientDim d N + 1)) :
    ringKrullDim (MvPolynomial (Fin (schubertAmbientDim d N)) k ⧸
      (liftIdeal (schubertAmbientDim_le_of_lt p.2 hvalid p.1.1.2 p.1.2.2)
        (prev p.1.1.1 p.1.2.1 (by have := p.1.1.2; have := p.1.2.2; omega) p.2).2).toIdeal.map
          (TauCeti.dehomogenize r)) ≤ (p.1.1.1 : WithBot ℕ∞) := by
  let hM := schubertAmbientDim_le_of_lt p.2 hvalid p.1.1.2 p.1.2.2
  let I₁ := (prev p.1.1.1 p.1.2.1 (by have := p.1.1.2; have := p.1.2.2; omega) p.2).2
  by_cases hr : r.1 < schubertAmbientDim p.1.1.1 p.1.2.1 + 1
  · rw [ringKrullDim_eq_of_ringEquiv (liftChartEquiv hM I₁ r hr).toRingEquiv]
    exact (hprev p.1.1.1 p.1.2.1 (by have := p.1.1.2; have := p.1.2.2; omega) p.2).2.2.2.2.2.2.2.2.1
      ⟨r.1, hr⟩
  · rw [ringKrullDim_chart_liftIdeal_of_ge hM I₁ r hr]
    exact bot_le

private theorem dim_le_schubertAmbientDim {q d N : ℕ} (h : ValidDimCard q d N) :
    d ≤ schubertAmbientDim d N := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hd, _⟩
  · simp
  · simp
  · rw [schubertAmbientDim_of_two_le hd]; omega

private theorem ringKrullDim_chart_liftIdeal_eq {d N : ℕ}
    (hvalid : ValidDimCard (Nat.card k) d N) (prev : PrefixFamily k (d + N))
    (hprev : PrefixProp k (d + N) prev) (p : PredIdx k d N)
    (r : Fin (schubertAmbientDim d N + 1))
    (hX : X r ∉ (liftIdeal (schubertAmbientDim_le_of_lt p.2 hvalid p.1.1.2 p.1.2.2)
      (prev p.1.1.1 p.1.2.1 (by have := p.1.1.2; have := p.1.2.2; omega) p.2).2).toIdeal) :
    ringKrullDim (MvPolynomial (Fin (schubertAmbientDim d N)) k ⧸
      (liftIdeal (schubertAmbientDim_le_of_lt p.2 hvalid p.1.1.2 p.1.2.2)
        (prev p.1.1.1 p.1.2.1 (by have := p.1.1.2; have := p.1.2.2; omega) p.2).2).toIdeal.map
          (TauCeti.dehomogenize r)) = (p.1.1.1 : WithBot ℕ∞) ∧
    ((liftIdeal (schubertAmbientDim_le_of_lt p.2 hvalid p.1.1.2 p.1.2.2)
      (prev p.1.1.1 p.1.2.1 (by have := p.1.1.2; have := p.1.2.2; omega) p.2).2).toIdeal.map
        (TauCeti.dehomogenize r)).IsPrime := by
  let hM := schubertAmbientDim_le_of_lt p.2 hvalid p.1.1.2 p.1.2.2
  let hsum : p.1.1.1 + p.1.2.1 < d + N := by have := p.1.1.2; have := p.1.2.2; omega
  let fs₁ := (prev p.1.1.1 p.1.2.1 hsum p.2).1
  let I₁ := (prev p.1.1.1 p.1.2.1 hsum p.2).2
  have hinv := hprev p.1.1.1 p.1.2.1 hsum p.2
  have hr : r.1 < schubertAmbientDim p.1.1.1 p.1.2.1 + 1 := by
    by_contra hge
    exact hX (X_mem_liftIdeal_of_ge hM I₁ hge)
  have hX₁ : X ⟨r.1, hr⟩ ∉ I₁.toIdeal := by
    intro hm
    apply hX
    rw [liftIdeal_toIdeal, Ideal.mem_comap]
    change projCoordProjHom hM (X r) ∈ I₁.toIdeal
    rwa [projCoordProjHom_X_of_lt hM r hr]
  have hprime₁ : (I₁.toIdeal.map (TauCeti.dehomogenize ⟨r.1, hr⟩)).IsPrime :=
    isPrime_chart_of_isDomain I₁ hinv.2.2.1 ⟨r.1, hr⟩ hX₁
  have hdom₁ : IsDomain (MvPolynomial (Fin (schubertAmbientDim p.1.1.1 p.1.2.1)) k ⧸
      I₁.toIdeal.map (TauCeti.dehomogenize ⟨r.1, hr⟩)) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr hprime₁
  have hdom₂ : IsDomain (MvPolynomial (Fin (schubertAmbientDim d N)) k ⧸
      (liftIdeal hM I₁).toIdeal.map (TauCeti.dehomogenize r)) :=
    (liftChartEquiv hM I₁ r hr).injective.isDomain _
  refine ⟨?_, (Ideal.Quotient.isDomain_iff_prime _).mp hdom₂⟩
  rw [ringKrullDim_eq_of_ringEquiv (liftChartEquiv hM I₁ r hr).toRingEquiv]
  exact ringKrullDim_chart_eq_of_isDomain (dim_le_schubertAmbientDim p.2) fs₁ I₁
    hinv.2.1 hinv.2.2.1 ⟨r.1, hr⟩ hX₁ (hinv.2.2.2.2.2.2.2.2.1 ⟨r.1, hr⟩)

private theorem exists_target_smooth_setup {d N : ℕ} (hd : 2 ≤ d) (hN : Nat.card k + 2 ≤ N)
    (prev : PrefixFamily k (d + N)) (hprev : PrefixProp k (d + N) prev) :
    let hvalid : ValidDimCard (Nat.card k) d N := Or.inr (Or.inr ⟨hd, hN⟩)
    let M := schubertAmbientDim d N
    let IZ := stepBaseLocus hvalid prev
    ∃ (T : ℕ) (rS : Fin T → Fin (M + 1)) (mS : Fin T → Ideal (MvPolynomial (Fin M) k))
      (H' : Fin T → Fin N → MvPolynomial (Fin (M + 1)) k)
      (Hrest : Fin T → MvPolynomial (Fin (M + 1)) k)
      (col' : Fin T → Fin N ↪ Fin M),
      (∀ a, (mS a).IsMaximal) ∧
      (∀ a b, a ≠ b →
        (homogIdeal (rS a) (mS a)).toIdeal ≠ (homogIdeal (rS b) (mS b)).toIdeal) ∧
      (∀ a, IZ.toIdeal ≤ (homogIdeal (rS a) (mS a)).toIdeal) ∧
      (∀ a j, ∃ e : ℕ, (H' a j).IsHomogeneous e) ∧
      (∀ a, ∃ e : ℕ, (Hrest a).IsHomogeneous e) ∧
      (∀ a, TauCeti.dehomogenize (rS a) (Hrest a) ∉ mS a) ∧
      (∀ a j, TauCeti.dehomogenize (rS a) (H' a j) ∈ mS a) ∧
      (∀ a j, Hrest a * H' a j ∈ IZ.toIdeal) ∧
      (∀ a, jacobianMinor (fun j => TauCeti.dehomogenize (rS a) (H' a j)) (col' a) ∉ mS a) ∧
      (∀ (p : PredIdx k d N) (r : Fin (M + 1)),
        p.1.1.1 = d - 1 →
        X r ∉ (liftIdeal (schubertAmbientDim_le_of_lt p.2 hvalid p.1.1.2 p.1.2.2)
          (prev p.1.1.1 p.1.2.1 (by have := p.1.1.2; have := p.1.2.2; omega) p.2).2).toIdeal →
        ∃ a : Fin T, rS a = r ∧
          (liftIdeal (schubertAmbientDim_le_of_lt p.2 hvalid p.1.1.2 p.1.2.2)
            (prev p.1.1.1 p.1.2.1 (by have := p.1.1.2; have := p.1.2.2; omega) p.2).2).toIdeal.map
              (TauCeti.dehomogenize r) ≤ mS a) := by
  classical
  intro hvalid M IZ
  have hM_eq : M = d + N := schubertAmbientDim_of_two_le hd
  let L : PredIdx k d N → HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k) := fun p =>
    liftIdeal (schubertAmbientDim_le_of_lt p.2 hvalid p.1.1.2 p.1.2.2)
      (prev p.1.1.1 p.1.2.1 (by have := p.1.1.2; have := p.1.2.2; omega) p.2).2
  let Target := { x : PredIdx k d N × Fin (M + 1) // x.1.1.1.1 = d - 1 ∧ X x.2 ∉ (L x.1).toIdeal }
  let T := Fintype.card Target
  let eT : Fin T ≃ Target := (Fintype.equivFin Target).symm
  -- For each target `a`, prepare the codimension-1 ideal `P_a`, the `(N + 1)` lifted equations,
  -- a nonvanishing `(N + 1) × (N + 1)` Jacobian minor, and a homogeneous separator `Hrest_a`.
  have hL_prime : ∀ p : PredIdx k d N, (L p).toIdeal.IsPrime := fun p => by
    have hsum : p.1.1.1 + p.1.2.1 < d + N := by have := p.1.1.2; have := p.1.2.2; omega
    have hdom := (hprev p.1.1.1 p.1.2.1 hsum p.2).2.2.1
    have hprime : (prev p.1.1.1 p.1.2.1 hsum p.2).2.toIdeal.IsPrime :=
      (Ideal.Quotient.isDomain_iff_prime _).mp hdom
    rw [liftIdeal_toIdeal]
    exact hprime.comap _
  have hsep : ∀ a : Fin T,
      ∃ (e : ℕ) (Hrest : MvPolynomial (Fin (M + 1)) k),
        Hrest.IsHomogeneous e ∧
        Hrest ∈ (∏ q ∈ Finset.univ.erase (eT a).1.1, (L q).toIdeal) *
          (∏ n : Fin N,
            (pointHomogIdeal (globalPoint k M n.1
              (validPointIndex_of_validDimCard hvalid n.2))).toIdeal) ∧
        TauCeti.dehomogenize (eT a).1.2 Hrest ∉
          (L (eT a).1.1).toIdeal.map (TauCeti.dehomogenize (eT a).1.2) := fun a => by
    let p := (eT a).1.1
    let r := (eT a).1.2
    have hdp : p.1.1.1 = d - 1 := (eT a).2.1
    have hXr : X r ∉ (L p).toIdeal := (eT a).2.2
    have _ : (L p).toIdeal.IsPrime := hL_prime p
    obtain ⟨hdim_p, hprime_p⟩ := ringKrullDim_chart_liftIdeal_eq hvalid prev hprev p r hXr
    let Jrest : Ideal (MvPolynomial (Fin (M + 1)) k) :=
      (∏ q ∈ Finset.univ.erase p, (L q).toIdeal) *
        (∏ n : Fin N,
          (pointHomogIdeal (globalPoint k M n.1
            (validPointIndex_of_validDimCard hvalid n.2))).toIdeal)
    have hJrest_hom : Jrest.IsHomogeneous (homogeneousSubmodule (Fin (M + 1)) k) :=
      (finset_prod_homogeneousIdeal _ _ fun q _ => (L q).isHomogeneous).1.mul
        (finset_prod_homogeneousIdeal _ _ fun n _ => (pointHomogIdeal _).isHomogeneous).1
    have hJrest_not_le : ¬ Jrest ≤ (L p).toIdeal := by
      intro hle
      rcases (hL_prime p).mul_le.mp hle with hpred | hpt
      · refine (finset_prod_homogeneousIdeal _ _ fun q _ => (L q).isHomogeneous).2.2
          (L p).toIdeal (hL_prime p) (fun q hq hqp => ?_) hpred
        have hne : q ≠ p := (Finset.mem_erase.mp hq).1
        have hXrq : X r ∉ (L q).toIdeal := fun hm => hXr (hqp hm)
        obtain ⟨hdim_q, hprime_q⟩ := ringKrullDim_chart_liftIdeal_eq hvalid prev hprev q r hXrq
        have hmap_le : (L q).toIdeal.map (TauCeti.dehomogenize r) ≤
            (L p).toIdeal.map (TauCeti.dehomogenize r) := Ideal.map_mono hqp
        have hdim_le : ((d - 1 : ℕ) : WithBot ℕ∞) ≤ (q.1.1.1 : WithBot ℕ∞) := by
          rw [← hdp, ← hdim_p, ← hdim_q]
          exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hmap_le)
            (Ideal.Quotient.factor_surjective hmap_le)
        have hdq : q.1.1.1 = d - 1 := by
          have h1 : d - 1 ≤ q.1.1.1 := by exact_mod_cast hdim_le
          have h2 : q.1.1.1 < d := q.1.1.2
          omega
        have hchart_eq : (L q).toIdeal.map (TauCeti.dehomogenize r) =
            (L p).toIdeal.map (TauCeti.dehomogenize r) := by
          have _ : ((L q).toIdeal.map (TauCeti.dehomogenize r)).IsPrime := hprime_q
          have _ : ((L p).toIdeal.map (TauCeti.dehomogenize r)).IsPrime := hprime_p
          exact eq_of_isPrime_le_of_ringKrullDim_le hmap_le
            (by rw [hdim_q, hdq]) (by rw [hdim_p, hdp])
        have hL_eq : L q = L p := by
          apply HomogeneousIdeal.ext
          refine le_antisymm hqp ?_
          have _ : (L q).toIdeal.IsPrime := hL_prime q
          exact le_of_chart_le_of_isPrime (L p) (L q) r hXrq hchart_eq.ge
        have hN_ne : q.1.2.1 ≠ p.1.2.1 := fun hN_eq =>
          hne (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext hN_eq)))
        have hpts_eq : ∀ n : ℕ, n < q.1.2.1 ↔ n < p.1.2.1 := fun n => by
          have hchar : ∀ (u : PredIdx k d N) (hn : n < u.1.2.1),
              (globalPoint k M n (validPointIndex_of_validDimCard hvalid
                (hn.trans u.1.2.2))).Vanishes (L u) := fun u hn => by
            have hu_sum : u.1.1.1 + u.1.2.1 < d + N := by
              have := u.1.1.2; have := u.1.2.2; omega
            have hMu := schubertAmbientDim_le_of_lt u.2 hvalid u.1.1.2 u.1.2.2
            have hvi := validPointIndex_of_validDimCard u.2 hn
            rw [vanishes_liftIdeal_iff]
            refine ⟨globalPoint k (schubertAmbientDim u.1.1.1 u.1.2.1) n hvi, ?_, ?_⟩
            · exact (embed_globalPoint hMu hvi).symm
            · exact (hprev u.1.1.1 u.1.2.1 hu_sum u.2).2.2.2.2.2.2.2.2.2.2.1 _ |>.mpr
                ⟨⟨n, hn⟩, rfl⟩
          have hmem_of : ∀ (u : PredIdx k d N) (hn : n < N),
              (globalPoint k M n (validPointIndex_of_validDimCard hvalid hn)).Vanishes (L u) →
                n < u.1.2.1 := fun u hn hvan => by
            have hu_sum : u.1.1.1 + u.1.2.1 < d + N := by
              have := u.1.1.2; have := u.1.2.2; omega
            have hMu := schubertAmbientDim_le_of_lt u.2 hvalid u.1.1.2 u.1.2.2
            obtain ⟨P₁, hP₁_eq, hP₁_van⟩ := (vanishes_liftIdeal_iff hMu _ _).mp hvan
            obtain ⟨m, rfl⟩ :=
              (hprev u.1.1.1 u.1.2.1 hu_sum u.2).2.2.2.2.2.2.2.2.2.2.1 P₁ |>.mp hP₁_van
            rw [embed_globalPoint] at hP₁_eq
            have heq_n := globalPoint_injective _ _ hP₁_eq
            omega
          constructor
          · intro hnq
            have hvan := hchar q hnq
            rw [hL_eq] at hvan
            exact hmem_of p (hnq.trans q.1.2.2) hvan
          · intro hnp
            have hvan := hchar p hnp
            rw [← hL_eq] at hvan
            exact hmem_of q (hnp.trans p.1.2.2) hvan
        rcases lt_or_gt_of_ne hN_ne with hlt | hgt
        · exact absurd ((hpts_eq q.1.2.1).mpr hlt) (lt_irrefl _)
        · exact absurd ((hpts_eq p.1.2.1).mp hgt) (lt_irrefl _)
      · refine (finset_prod_homogeneousIdeal _ _ fun n _ =>
          (pointHomogIdeal _).isHomogeneous).2.2 (L p).toIdeal (hL_prime p) (fun n _ hnp => ?_) hpt
        have hdim_le : ((d - 1 : ℕ) : WithBot ℕ∞) ≤ (0 : WithBot ℕ∞) := by
          rw [← hdp, ← hdim_p]
          exact (ringKrullDim_le_of_surjective (Ideal.Quotient.factor (Ideal.map_mono hnp))
            (Ideal.Quotient.factor_surjective (Ideal.map_mono hnp))).trans
            (ringKrullDim_chart_pointHomogIdeal_le _ r)
        have hnat : d - 1 ≤ 0 := by exact_mod_cast hdim_le
        omega
    rw [IsConcreteLE.not_le_iff_exists] at hJrest_not_le
    obtain ⟨f, hfJ, hfp⟩ := hJrest_not_le
    have hex : ∃ e : ℕ, homogeneousComponent e f ∉ (L p).toIdeal := by
      by_contra hall
      push Not at hall
      apply hfp
      rw [← sum_homogeneousComponent f]
      exact (L p).toIdeal.sum_mem fun e _ => hall e
    obtain ⟨e, he⟩ := hex
    refine ⟨e, homogeneousComponent e f, homogeneousComponent_isHomogeneous e f,
      homogeneousComponent_mem_of_mem hJrest_hom hfJ e, fun hmem => he ?_⟩
    exact mem_of_dehomogenize_mem_of_isPrime (L p) r hXr
      (homogeneousComponent_isHomogeneous e f) hmem
  choose dRest Hrest hRest_hom hRest_mem hRest_not using hsep
  -- Build the `N + 1` lifted equations and nonvanishing Jacobian minor at each target `a`.
  have hlift_jac : ∀ a : Fin T,
      ∃ (eqns : Fin (N + 1) → MvPolynomial (Fin (M + 1)) k)
        (col : Fin (N + 1) ↪ Fin M),
        (∀ j, ∃ e, (eqns j).IsHomogeneous e) ∧
        (∀ j, eqns j ∈ (L (eT a).1.1).toIdeal) ∧
        jacobianMinor (fun j => TauCeti.dehomogenize (eT a).1.2 (eqns j)) col ∉
          (L (eT a).1.1).toIdeal.map (TauCeti.dehomogenize (eT a).1.2) := fun a => by
    let p := (eT a).1.1
    let r := (eT a).1.2
    have hdp : p.1.1.1 = d - 1 := (eT a).2.1
    have hXr : X r ∉ (L p).toIdeal := (eT a).2.2
    have hsum : p.1.1.1 + p.1.2.1 < d + N := by have := p.1.1.2; have := p.1.2.2; omega
    let M₁ := schubertAmbientDim p.1.1.1 p.1.2.1
    have hM₁_le : M₁ ≤ M := schubertAmbientDim_le_of_lt p.2 hvalid p.1.1.2 p.1.2.2
    have hd₁_le : p.1.1.1 ≤ M₁ := dim_le_schubertAmbientDim p.2
    have hcount : M₁ - p.1.1.1 + (M - M₁) = N + 1 := by omega
    have hr : r.1 < M₁ + 1 := by
      by_contra hge
      exact hXr (X_mem_liftIdeal_of_ge hM₁_le _ hge)
    have hinv := hprev p.1.1.1 p.1.2.1 hsum p.2
    let fs₁ := (prev p.1.1.1 p.1.2.1 hsum p.2).1
    let I₁ := (prev p.1.1.1 p.1.2.1 hsum p.2).2
    have hX₁ : X ⟨r.1, hr⟩ ∉ I₁.toIdeal := by
      intro hm
      apply hXr
      rw [liftIdeal_toIdeal, Ideal.mem_comap]
      change projCoordProjHom hM₁_le (X r) ∈ I₁.toIdeal
      rwa [projCoordProjHom_X_of_lt hM₁_le r hr]
    obtain ⟨col₁, hcol₁⟩ := hinv.2.2.2.2.2.2.2.2.2.1 ⟨r.1, hr⟩ hX₁
    obtain ⟨col₂, hcol₂⟩ := exists_jacobianMinor_liftEqns_notMem hM₁_le I₁ fs₁ r hr col₁ hcol₁
    let eqns : Fin (N + 1) → MvPolynomial (Fin (M + 1)) k :=
      fun j => liftEqns hM₁_le fs₁ (Fin.cast hcount.symm j)
    let col : Fin (N + 1) ↪ Fin M :=
      (finCongr hcount.symm).toEmbedding.trans col₂
    refine ⟨eqns, col, ?_, ?_, ?_⟩
    · intro j
      obtain ⟨e, _, he⟩ := liftEqns_isHomogeneous hM₁_le fs₁ hinv.1 (Fin.cast hcount.symm j)
      exact ⟨e, he⟩
    · intro j
      have hspan := liftIdeal_eq_span_liftEqns hM₁_le I₁ fs₁ hinv.2.1
      change eqns j ∈ (liftIdeal hM₁_le I₁).toIdeal
      rw [hspan]
      exact Ideal.subset_span ⟨_, rfl⟩
    · have hdet_eq : jacobianMinor (fun j => TauCeti.dehomogenize r (eqns j)) col =
          jacobianMinor (fun i => TauCeti.dehomogenize r (liftEqns hM₁_le fs₁ i)) col₂ := by
        rw [jacobianMinor_def, jacobianMinor_def]
        exact Matrix.det_reindex_self (finCongr hcount)
          (Matrix.of fun i j => pderiv (col₂ i) (TauCeti.dehomogenize r (liftEqns hM₁_le fs₁ j)))
      rw [hdet_eq]
      exact hcol₂
  choose eqnsS colS heqnsS_hom heqnsS_mem hcolS_not using hlift_jac
  -- Sequentially select pairwise distinct maximal ideals `mS a ≥ P_a` avoiding `Hrest a` and
  -- the Jacobian minor at `a`.
  have hseq : ∀ (n : ℕ) (hn : n ≤ T),
      ∃ mS : Fin n → Ideal (MvPolynomial (Fin M) k),
        (∀ a : Fin n, (mS a).IsMaximal) ∧
        (∀ a : Fin n,
          (L (eT ⟨a.1, by omega⟩).1.1).toIdeal.map
            (TauCeti.dehomogenize (eT ⟨a.1, by omega⟩).1.2) ≤ mS a) ∧
        (∀ a : Fin n, TauCeti.dehomogenize (eT ⟨a.1, by omega⟩).1.2
          (Hrest ⟨a.1, by omega⟩) ∉ mS a) ∧
        (∀ a : Fin n,
          jacobianMinor (fun j => TauCeti.dehomogenize (eT ⟨a.1, by omega⟩).1.2
            (eqnsS ⟨a.1, by omega⟩ j)) (colS ⟨a.1, by omega⟩) ∉ mS a) ∧
        (∀ a b : Fin n, a ≠ b →
          (homogIdeal (eT ⟨a.1, by omega⟩).1.2 (mS a)).toIdeal ≠
            (homogIdeal (eT ⟨b.1, by omega⟩).1.2 (mS b)).toIdeal) := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
        fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a⟩
    | succ n ih =>
      intro hn
      obtain ⟨mPrev, hmPrev_max, hmPrev_le, hmPrev_rest, hmPrev_jac, hmPrev_dist⟩ :=
        ih (by omega)
      let a₀ : Fin T := ⟨n, hn⟩
      let p := (eT a₀).1.1
      let r := (eT a₀).1.2
      have hdp : p.1.1.1 = d - 1 := (eT a₀).2.1
      have hXr : X r ∉ (L p).toIdeal := (eT a₀).2.2
      obtain ⟨hdim_p, hprime_p⟩ := ringKrullDim_chart_liftIdeal_eq hvalid prev hprev p r hXr
      let P₀ := (L p).toIdeal.map (TauCeti.dehomogenize r)
      have _ : P₀.IsPrime := hprime_p
      have _ : (L p).toIdeal.IsPrime := hL_prime p
      -- For each earlier `b : Fin n`, produce `g b ∉ P₀` separating `m` from `mPrev b`.
      have hsep_prev : ∀ b : Fin n, ∃ g : MvPolynomial (Fin M) k, g ∉ P₀ ∧
          ∀ m : Ideal (MvPolynomial (Fin M) k), P₀ ≤ m → g ∉ m →
            (homogIdeal r m).toIdeal ≠
              (homogIdeal (eT ⟨b.1, by omega⟩).1.2 (mPrev b)).toIdeal := fun b => by
        let rb := (eT ⟨b.1, by omega⟩).1.2
        by_cases hXrb : X rb ∈ (L p).toIdeal
        · refine ⟨1, fun h1 => hprime_p.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one),
            fun m hPm _ heq => ?_⟩
          have hmem : X rb ∈ (homogIdeal r m).toIdeal := by
            have hle_hom : (L p).toIdeal ≤ (homogIdeal r m).toIdeal := by
              rw [homogIdeal_le_iff]
              exact hPm
            exact hle_hom hXrb
          rw [heq] at hmem
          exact X_notMem_homogIdeal rb (hmPrev_max b).ne_top hmem
        · have hnot_le : ¬ (homogIdeal rb (mPrev b)).toIdeal ≤ (L p).toIdeal := by
            intro hle
            have hmap : mPrev b ≤ (L p).toIdeal.map (TauCeti.dehomogenize rb) := by
              rw [← map_dehomogenize_homogIdeal rb (mPrev b)]
              exact Ideal.map_mono hle
            obtain ⟨hdim_rb, _⟩ := ringKrullDim_chart_liftIdeal_eq hvalid prev hprev p rb hXrb
            have hle_dim : ((d - 1 : ℕ) : WithBot ℕ∞) ≤ (0 : WithBot ℕ∞) := by
              rw [← hdp, ← hdim_rb]
              have _ : (mPrev b).IsMaximal := hmPrev_max b
              let _ : Field (MvPolynomial (Fin M) k ⧸ mPrev b) := Ideal.Quotient.field (mPrev b)
              exact (ringKrullDim_le_of_surjective (Ideal.Quotient.factor hmap)
                (Ideal.Quotient.factor_surjective hmap)).trans
                (by rw [ringKrullDim_eq_zero_of_field])
            have hnat : d - 1 ≤ 0 := by exact_mod_cast hle_dim
            omega
          rw [IsConcreteLE.not_le_iff_exists] at hnot_le
          obtain ⟨F, hF_mem, hF_not⟩ := hnot_le
          have hex : ∃ e, homogeneousComponent e F ∉ (L p).toIdeal := by
            by_contra hall
            push Not at hall
            apply hF_not
            rw [← sum_homogeneousComponent F]
            exact (L p).toIdeal.sum_mem fun e _ => hall e
          obtain ⟨e, he⟩ := hex
          let F_e := homogeneousComponent e F
          have hFe_hom : F_e.IsHomogeneous e := homogeneousComponent_isHomogeneous e F
          have hFe_in : F_e ∈ (homogIdeal rb (mPrev b)).toIdeal :=
            homogeneousComponent_mem_of_mem (homogIdeal rb (mPrev b)).isHomogeneous hF_mem e
          refine ⟨TauCeti.dehomogenize r F_e, fun hmem => he
            (mem_of_dehomogenize_mem_of_isPrime (L p) r hXr hFe_hom hmem), fun m _ hg heq => ?_⟩
          have hFe_in_m : F_e ∈ (homogIdeal r m).toIdeal := heq.symm ▸ hFe_in
          exact hg ((mem_homogIdeal_iff_of_isHomogeneous r m hFe_hom).mp hFe_in_m)
      choose gS hgS_not hgS_sep using hsep_prev
      let prod_avoid : MvPolynomial (Fin M) k :=
        TauCeti.dehomogenize r (Hrest a₀) *
          jacobianMinor (fun j => TauCeti.dehomogenize r (eqnsS a₀ j)) (colS a₀) *
          ∏ b : Fin n, gS b
      have hprod_not : prod_avoid ∉ P₀ := by
        refine hprime_p.mul_notMem (hprime_p.mul_notMem (hRest_not a₀) (hcolS_not a₀)) ?_
        intro hmem
        obtain ⟨b, _, hb⟩ := (hprime_p.prod_mem_iff).mp hmem
        exact hgS_not b hb
      obtain ⟨m₀, hm₀_max, hP₀_le, hprod_m₀⟩ :=
        exists_maximal_not_le_of_not_le (P := P₀) (J := Ideal.span {prod_avoid})
          (fun hle => hprod_not (hle (Ideal.subset_span (Set.mem_singleton _))))
      have hprod_not_m₀ : prod_avoid ∉ m₀ := fun hm =>
        hprod_m₀ ((Ideal.span_singleton_le_iff_mem m₀).mpr hm)
      have hrest_m₀ : TauCeti.dehomogenize r (Hrest a₀) ∉ m₀ := fun hm =>
        hprod_not_m₀ (m₀.mul_mem_right _ (m₀.mul_mem_right _ hm))
      have hjac_m₀ : jacobianMinor (fun j => TauCeti.dehomogenize r (eqnsS a₀ j)) (colS a₀) ∉
          m₀ := fun hm =>
        hprod_not_m₀ (m₀.mul_mem_right _ (m₀.mul_mem_left _ hm))
      have hg_m₀ : ∀ b : Fin n, gS b ∉ m₀ := fun b hm => by
        have hgb : ∏ x : Fin n, gS x ∈ m₀ := by
          rw [← Finset.mul_prod_erase Finset.univ gS (Finset.mem_univ b)]
          exact m₀.mul_mem_right _ hm
        exact hprod_not_m₀ (m₀.mul_mem_left _ hgb)
      refine ⟨Fin.snoc (α := fun _ => Ideal (MvPolynomial (Fin M) k)) mPrev m₀,
        ?_, ?_, ?_, ?_, ?_⟩
      · intro a
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · simpa using hm₀_max
        · simpa using hmPrev_max a'
      · intro a
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · simpa [a₀, p, r, P₀] using hP₀_le
        · simpa using hmPrev_le a'
      · intro a
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · simpa [a₀, r] using hrest_m₀
        · simpa using hmPrev_rest a'
      · intro a
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · simpa [a₀, r] using hjac_m₀
        · simpa using hmPrev_jac a'
      · intro a b
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · refine Fin.lastCases (fun hab => absurd rfl hab) (fun b' _ => ?_) b
          simpa [a₀, r] using hgS_sep b' m₀ hP₀_le (hg_m₀ b')
        · refine Fin.lastCases (fun _ => ?_) (fun b' hab => ?_) b
          · simpa [a₀, r] using (hgS_sep a' m₀ hP₀_le (hg_m₀ a')).symm
          · have hab' : a' ≠ b' := fun h => hab (congrArg Fin.castSucc h)
            simpa using hmPrev_dist a' b' hab'
  obtain ⟨mS, hmS_max, hmS_le, hmS_rest, hmS_jac, hmS_dist⟩ := hseq T le_rfl
  -- Drop the last equation at each target via Laplace expansion to get `N` equations `H' a`
  -- with a nonvanishing `N × N` Jacobian minor outside `mS a`.
  have hdrop : ∀ a : Fin T, ∃ col' : Fin N ↪ Fin M,
      jacobianMinor (fun j : Fin N =>
        TauCeti.dehomogenize (eT a).1.2 (eqnsS a j.castSucc)) col' ∉ mS a := fun a =>
    exists_dropLast_jacobianMinor_notMem
      (fun j => TauCeti.dehomogenize (eT a).1.2 (eqnsS a j)) (colS a) (hmS_jac a)
  choose col' hcol' using hdrop
  refine ⟨T, fun a => (eT a).1.2, mS, fun a j => eqnsS a j.castSucc, Hrest, col',
    hmS_max, hmS_dist, ?_, fun a j => heqnsS_hom a j.castSucc,
    fun a => ⟨dRest a, hRest_hom a⟩, hmS_rest, ?_, ?_, hcol', ?_⟩
  · intro a
    rw [homogIdeal_le_iff]
    exact (Ideal.map_mono (stepBaseLocus_le_liftIdeal hvalid prev (eT a).1.1)).trans (hmS_le a)
  · intro a j
    exact hmS_le a (Ideal.mem_map_of_mem _ (heqnsS_mem a j.castSucc))
  · intro a j
    have hprod_eq : (∏ q : PredIdx k d N, (L q).toIdeal) =
        (L (eT a).1.1).toIdeal * ∏ q ∈ Finset.univ.erase (eT a).1.1, (L q).toIdeal :=
      (Finset.mul_prod_erase Finset.univ (fun q => (L q).toIdeal) (Finset.mem_univ _)).symm
    have hIZ_eq : IZ.toIdeal =
        ((∏ q ∈ Finset.univ.erase (eT a).1.1, (L q).toIdeal) *
          (∏ n : Fin N,
            (pointHomogIdeal (globalPoint k M n.1
              (validPointIndex_of_validDimCard hvalid n.2))).toIdeal)) *
          (L (eT a).1.1).toIdeal := by
      change (∏ q : PredIdx k d N, (L q).toIdeal) * _ = _
      rw [hprod_eq]
      ac_rfl
    rw [hIZ_eq]
    exact Ideal.mul_mem_mul (hRest_mem a) (heqnsS_mem a j.castSucc)
  · intro p r hdp hXr
    let t : Target := ⟨(p, r), hdp, hXr⟩
    refine ⟨eT.symm t, ?_, ?_⟩
    · simp [t]
    · have h := hmS_le (eT.symm t)
      have he : eT ⟨(eT.symm t).1, (eT.symm t).2⟩ = t := by simp [Fin.eta]
      rw [he] at h
      exact h

private theorem exists_bertini_chain {d N T : ℕ} (hd : 2 ≤ d) (hN : Nat.card k + 2 ≤ N)
    (prev : PrefixFamily k (d + N)) (hprev : PrefixProp k (d + N) prev)
    (rS : Fin T → Fin (schubertAmbientDim d N + 1))
    (mS : Fin T → Ideal (MvPolynomial (Fin (schubertAmbientDim d N)) k))
    (hmS : ∀ a, (mS a).IsMaximal)
    (hdistS : ∀ a b, a ≠ b →
      (homogIdeal (rS a) (mS a)).toIdeal ≠ (homogIdeal (rS b) (mS b)).toIdeal)
    (hIZ_S : ∀ a,
      (stepBaseLocus (Or.inr (Or.inr ⟨hd, hN⟩) : ValidDimCard (Nat.card k) d N) prev).toIdeal ≤
        (homogIdeal (rS a) (mS a)).toIdeal)
    (H' : Fin T → Fin N → MvPolynomial (Fin (schubertAmbientDim d N + 1)) k)
    (Hrest : Fin T → MvPolynomial (Fin (schubertAmbientDim d N + 1)) k)
    (hH'_hom : ∀ a j, ∃ e : ℕ, (H' a j).IsHomogeneous e)
    (hHrest_hom : ∀ a, ∃ e : ℕ, (Hrest a).IsHomogeneous e)
    (hHrest_not : ∀ a, TauCeti.dehomogenize (rS a) (Hrest a) ∉ mS a)
    (hH'_mem : ∀ a j, TauCeti.dehomogenize (rS a) (H' a j) ∈ mS a)
    (hG_IZ : ∀ a j, Hrest a * H' a j ∈
      (stepBaseLocus (Or.inr (Or.inr ⟨hd, hN⟩) : ValidDimCard (Nat.card k) d N) prev).toIdeal) :
    let hvalid : ValidDimCard (Nat.card k) d N := Or.inr (Or.inr ⟨hd, hN⟩)
    let M := schubertAmbientDim d N
    let IZ := stepBaseLocus hvalid prev
    ∃ F : Fin N → MvPolynomial (Fin (M + 1)) k,
      (∀ j, ∃ e : ℕ, 0 < e ∧ (F j).IsHomogeneous e) ∧
      (∀ j, F j ∈ IZ.toIdeal) ∧
      (∀ r : Fin (M + 1),
        ringKrullDim (MvPolynomial (Fin M) k ⧸
          Ideal.span (Set.range fun j : Fin N => TauCeti.dehomogenize r (F j))) ≤
            (d : WithBot ℕ∞)) ∧
      (∀ (r : Fin (M + 1)) (m : Ideal (MvPolynomial (Fin M) k)),
        m.IsMaximal → (∀ j : Fin N, TauCeti.dehomogenize r (F j) ∈ m) →
        ¬ IZ.toIdeal ≤ (homogIdeal r m).toIdeal →
        IsSmoothAtPoint (fun j => TauCeti.dehomogenize r (F j)) m) ∧
      (∀ (r : Fin (M + 1)) (m : Ideal (MvPolynomial (Fin M) k)),
        m.IsMaximal → Module.finrank k (MvPolynomial (Fin M) k ⧸ m) = 1 →
        ¬ IZ.toIdeal ≤ (homogIdeal r m).toIdeal →
        TauCeti.dehomogenize r (F ⟨0, by omega⟩) ∉ m) ∧
      (∀ a : Fin T, ∃ u : Fin N → MvPolynomial (Fin M) k, (∀ j, u j ∉ mS a) ∧
        ∀ (j : Fin N) (ℓ : Fin M),
          pderiv ℓ (TauCeti.dehomogenize (rS a) (F j)) -
            u j * pderiv ℓ (TauCeti.dehomogenize (rS a) (H' a j)) ∈ mS a) := by
  classical
  intro hvalid M IZ
  have hM_eq : M = d + N := schubertAmbientDim_of_two_le hd
  have hchain : ∀ (c : ℕ) (hc : c ≤ N),
      ∃ fs : Fin c → MvPolynomial (Fin (M + 1)) k,
        (∀ i, ∃ e : ℕ, 0 < e ∧ (fs i).IsHomogeneous e) ∧
        (∀ i, fs i ∈ IZ.toIdeal) ∧
        (∀ (r : Fin (M + 1)) (j : Fin (c + 1)),
          ringKrullDim (MvPolynomial (Fin M) k ⧸
            Ideal.span (Set.range fun i : Fin j.1 =>
              TauCeti.dehomogenize r (fs ⟨i.1, by omega⟩))) ≤ ((M - j.1 : ℕ) : WithBot ℕ∞)) ∧
        (∀ (r : Fin (M + 1)) (m : Ideal (MvPolynomial (Fin M) k)),
          m.IsMaximal → (∀ i : Fin c, TauCeti.dehomogenize r (fs i) ∈ m) →
          ¬ IZ.toIdeal ≤ (homogIdeal r m).toIdeal →
          IsSmoothAtPoint (fun i => TauCeti.dehomogenize r (fs i)) m) ∧
        (∀ (hc0 : 0 < c) (r : Fin (M + 1)) (m : Ideal (MvPolynomial (Fin M) k)),
          m.IsMaximal → Module.finrank k (MvPolynomial (Fin M) k ⧸ m) = 1 →
          ¬ IZ.toIdeal ≤ (homogIdeal r m).toIdeal →
          TauCeti.dehomogenize r (fs ⟨0, hc0⟩) ∉ m) ∧
        (∀ a : Fin T, ∃ u : Fin c → MvPolynomial (Fin M) k, (∀ i, u i ∉ mS a) ∧
          ∀ (i : Fin c) (ℓ : Fin M),
            pderiv ℓ (TauCeti.dehomogenize (rS a) (fs i)) -
              u i * pderiv ℓ (TauCeti.dehomogenize (rS a) (H' a ⟨i.1, by omega⟩)) ∈ mS a) := by
    intro c
    induction c with
    | zero =>
      intro _
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_, ?_,
        fun h => absurd h (lt_irrefl 0), fun _ => ⟨Fin.elim0, fun i => Fin.elim0 i,
          fun i => Fin.elim0 i⟩⟩
      · intro r j
        have hj0 : j.1 = 0 := by omega
        have hbot : Ideal.span (Set.range fun i : Fin j.1 =>
            TauCeti.dehomogenize r
              ((Fin.elim0 (⟨i.1, by omega⟩ : Fin 0)) : MvPolynomial (Fin (M + 1)) k)) = ⊥ := by
          rw [Ideal.span_eq_bot]
          rintro _ ⟨i, _⟩
          have := i.2
          omega
        rw [hbot, ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
          MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
          zero_add, Nat.card_fin, hj0, Nat.sub_zero]
      · intro r m hm _ _
        rw [isSmoothAtPoint_zero_iff]
        exact fun h1 => hm.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    | succ c ih =>
      intro hcN
      obtain ⟨fs, hfs_deg, hfs_IZ, hfs_dim, hfs_smooth, hfs_deg1, hfs_grad⟩ := ih (by omega)
      have hc_lt_M : c < M := by omega
      -- Verify `hIZ_avoid` for every minimal prime `Q` of `R ⧸ (dehom r ∘ fs)`:
      -- `dim (A_r ⧸ Q) = M - c ≥ d + 1 > d - 1 ≥ dim (every factor of IZ)`.
      have hIZ_avoid : ∀ (r : Fin (M + 1))
          (Q : Ideal (MvPolynomial (Fin M) k ⧸
            Ideal.span (Set.range fun i : Fin c => TauCeti.dehomogenize r (fs i)))),
          Q ∈ minimalPrimes _ → ¬ Q.IsMaximal →
          ¬ IZ.toIdeal.map (TauCeti.dehomogenize r) ≤ Q.comap (Ideal.Quotient.mk _) := by
        intro r Q hQ _ hle
        let J := Ideal.span (Set.range fun i : Fin c => TauCeti.dehomogenize r (fs i))
        have hdim_last : ringKrullDim (MvPolynomial (Fin M) k ⧸ J) ≤
            ((M - c : ℕ) : WithBot ℕ∞) := by
          have h := hfs_dim r (Fin.last c)
          have hrng : (Set.range fun i : Fin (Fin.last c).1 =>
              TauCeti.dehomogenize r (fs ⟨i.1, by omega⟩)) =
              Set.range (fun i : Fin c => TauCeti.dehomogenize r (fs i)) := by
            ext x; simp
          rwa [hrng] at h
        have hdimQ : ringKrullDim ((MvPolynomial (Fin M) k ⧸ J) ⧸ Q) =
            ((M - c : ℕ) : WithBot ℕ∞) := by
          have h := (chartPresentation fs r).ringKrullDim_quotient_of_mem_minimalPrimes
            (by rw [chartPresentation_dimension]; exact hdim_last) hQ
          rwa [chartPresentation_dimension] at h
        let P := Q.comap (Ideal.Quotient.mk J)
        have hP_prime : P.IsPrime := hQ.1.1.comap _
        have hJP : J ≤ P := Ideal.mk_ker.symm.trans_le (Ideal.ker_le_comap _)
        have hmapP : P.map (Ideal.Quotient.mk J) = Q :=
          Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective Q
        have hdimP : ringKrullDim (MvPolynomial (Fin M) k ⧸ P) =
            ((M - c : ℕ) : WithBot ℕ∞) := by
          rw [← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hJP), hmapP]
          exact hdimQ
        have hle_comap : IZ.toIdeal ≤ P.comap (TauCeti.dehomogenize r) :=
          Ideal.map_le_iff_le_comap.mp hle
        have _ : (P.comap (TauCeti.dehomogenize r)).IsPrime := hP_prime.comap _
        rcases exists_factor_le_of_stepBaseLocus_le hvalid prev hle_comap with
          ⟨p, hp⟩ | ⟨n, hn⟩
        · have hle_dim : ((M - c : ℕ) : WithBot ℕ∞) ≤ (p.1.1.1 : WithBot ℕ∞) := by
            rw [← hdimP]
            have hmp := Ideal.map_le_iff_le_comap.mpr hp
            exact (ringKrullDim_le_of_surjective (Ideal.Quotient.factor hmp)
              (Ideal.Quotient.factor_surjective hmp)).trans
              (ringKrullDim_chart_liftIdeal_le hvalid prev hprev p r)
          have hnat : M - c ≤ p.1.1.1 := by exact_mod_cast hle_dim
          have := p.1.1.2
          omega
        · have hle_dim : ((M - c : ℕ) : WithBot ℕ∞) ≤ (0 : WithBot ℕ∞) := by
            rw [← hdimP]
            have hmn := Ideal.map_le_iff_le_comap.mpr hn
            exact (ringKrullDim_le_of_surjective (Ideal.Quotient.factor hmn)
              (Ideal.Quotient.factor_surjective hmn)).trans
              (ringKrullDim_chart_pointHomogIdeal_le _ r)
          have hnat : M - c ≤ 0 := by exact_mod_cast hle_dim
          omega
      let c_fin : Fin N := ⟨c, hcN⟩
      let dGS : Fin T → ℕ := fun a =>
        Classical.choose (hHrest_hom a) + Classical.choose (hH'_hom a c_fin)
      let GS : Fin T → MvPolynomial (Fin (M + 1)) k := fun a => Hrest a * H' a c_fin
      have hGS_hom : ∀ a, (GS a).IsHomogeneous (dGS a) := fun a =>
        (Classical.choose_spec (hHrest_hom a)).mul (Classical.choose_spec (hH'_hom a c_fin))
      have hGS_IZ : ∀ a, GS a ∈ IZ.toIdeal := fun a => hG_IZ a c_fin
      have hGS_mem : ∀ a, GS a ∈ (homogIdeal (rS a) (mS a)).toIdeal := fun a =>
        hIZ_S a (hGS_IZ a)
      obtain ⟨dF, F, hdF, hF_hom, hF_IZ, hF_dim, hF_smooth, hF_deg1, hF_grad⟩ :=
        exists_bertini_hypersurface hc_lt_M fs hfs_dim IZ hIZ_avoid rS mS hmS hdistS hIZ_S
          GS hGS_hom hGS_IZ hGS_mem hfs_smooth
      let fs' : Fin (c + 1) → MvPolynomial (Fin (M + 1)) k :=
        Fin.snoc (α := fun _ => MvPolynomial (Fin (M + 1)) k) fs F
      refine ⟨fs', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · exact ⟨dF, hdF, by simpa [fs'] using hF_hom⟩
        · simpa [fs'] using hfs_deg i'
      · intro i
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · simpa [fs'] using hF_IZ
        · simpa [fs'] using hfs_IZ i'
      · intro r j
        by_cases hj : j.1 = c + 1
        · have hrng : (Set.range fun i : Fin j.1 =>
              TauCeti.dehomogenize r (fs' ⟨i.1, by omega⟩)) =
              Set.range (Fin.snoc (α := fun _ => MvPolynomial (Fin M) k)
                (fun i => TauCeti.dehomogenize r (fs i)) (TauCeti.dehomogenize r F)) := by
            ext x
            simp only [Set.mem_range]
            constructor
            · rintro ⟨i, rfl⟩
              refine ⟨⟨i.1, by omega⟩, ?_⟩
              by_cases hi : i.1 < c
              · simp [fs', Fin.snoc, hi]
              · simp [fs', Fin.snoc, hi]
            · rintro ⟨i, rfl⟩
              refine ⟨⟨i.1, by omega⟩, ?_⟩
              refine Fin.lastCases ?_ (fun i' => ?_) i
              · simp [fs', Fin.snoc]
              · simp [fs', Fin.snoc, i'.2]
          rw [hrng, hj]
          exact hF_dim r
        · have hj' : j.1 < c + 1 := by omega
          have hrng : (Set.range fun i : Fin j.1 =>
              TauCeti.dehomogenize r (fs' ⟨i.1, by omega⟩)) =
              Set.range fun i : Fin (⟨j.1, hj'⟩ : Fin (c + 1)).1 =>
                TauCeti.dehomogenize r (fs ⟨i.1, by omega⟩) := by
            ext x
            simp only [Set.mem_range]
            constructor <;> rintro ⟨i, rfl⟩ <;> refine ⟨i, ?_⟩
            · simp [fs', Fin.snoc, show i.1 < c by have := i.2; omega]
            · simp [fs', Fin.snoc, show i.1 < c by have := i.2; omega]
          rw [hrng]
          exact hfs_dim r ⟨j.1, hj'⟩
      · intro r m hm hmem hnot
        have hsnoc : (fun i : Fin (c + 1) => TauCeti.dehomogenize r (fs' i)) =
            Fin.snoc (α := fun _ => MvPolynomial (Fin M) k)
              (fun i => TauCeti.dehomogenize r (fs i)) (TauCeti.dehomogenize r F) := by
          ext i
          refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp [fs']
        rw [hsnoc]
        exact hF_smooth r m hm (fun i => by simpa [fs'] using hmem i.castSucc) hnot
          (by simpa [fs'] using hmem (Fin.last c))
      · intro _ r m hm hfin hnot
        cases c with
        | zero =>
          have h0 : (⟨0, Nat.succ_pos 0⟩ : Fin 1) = Fin.last 0 := rfl
          rw [h0]
          simp only [fs', Fin.snoc_last]
          exact hF_deg1 r m hm (fun i => Fin.elim0 i) hfin hnot
        | succ c' =>
          have h0 : (⟨0, Nat.succ_pos _⟩ : Fin (c' + 2)) =
              Fin.castSucc (⟨0, Nat.succ_pos c'⟩ : Fin (c' + 1)) := rfl
          rw [h0]
          simp only [fs', Fin.snoc_castSucc]
          exact hfs_deg1 (Nat.succ_pos c') r m hm hfin hnot
      · intro a
        obtain ⟨uPrev, huPrev_not, huPrev_grad⟩ := hfs_grad a
        obtain ⟨uF, huF_not, huF_grad⟩ := hF_grad a
        let uNew := uF * TauCeti.dehomogenize (rS a) (Hrest a)
        have huNew_not : uNew ∉ mS a := (hmS a).isPrime.mul_notMem huF_not (hHrest_not a)
        have huNew_grad : ∀ ℓ : Fin M,
            pderiv ℓ (TauCeti.dehomogenize (rS a) F) -
              uNew * pderiv ℓ (TauCeti.dehomogenize (rS a) (H' a c_fin)) ∈ mS a := by
          intro ℓ
          have hleib : pderiv ℓ (TauCeti.dehomogenize (rS a) (GS a)) =
              TauCeti.dehomogenize (rS a) (Hrest a) *
                pderiv ℓ (TauCeti.dehomogenize (rS a) (H' a c_fin)) +
              TauCeti.dehomogenize (rS a) (H' a c_fin) *
                pderiv ℓ (TauCeti.dehomogenize (rS a) (Hrest a)) := by
            simp only [GS, map_mul, Derivation.leibniz, smul_eq_mul]
          have h1 := huF_grad ℓ
          rw [hleib] at h1
          have h2 : uF * (TauCeti.dehomogenize (rS a) (H' a c_fin) *
              pderiv ℓ (TauCeti.dehomogenize (rS a) (Hrest a))) ∈ mS a :=
            (mS a).mul_mem_left _ ((mS a).mul_mem_right _ (hH'_mem a c_fin))
          have hsum := (mS a).add_mem h1 h2
          convert hsum using 1
          dsimp only [uNew]
          ring
        refine ⟨Fin.snoc (α := fun _ => MvPolynomial (Fin M) k) uPrev uNew, ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simpa using huNew_not
          · simpa using huPrev_not i'
        · intro i ℓ
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simpa [fs', c_fin] using huNew_grad ℓ
          · simpa [fs'] using huPrev_grad i' ℓ
  obtain ⟨F, hF_deg, hF_IZ, hF_dim, hF_smooth, hF_deg1, hF_grad⟩ := hchain N le_rfl
  refine ⟨F, hF_deg, hF_IZ, ?_, hF_smooth, hF_deg1 (by omega), hF_grad⟩
  intro r
  have h := hF_dim r (Fin.last N)
  have hrng : (Set.range fun i : Fin (Fin.last N).1 =>
      TauCeti.dehomogenize r (F ⟨i.1, by omega⟩)) =
      Set.range (fun j : Fin N => TauCeti.dehomogenize r (F j)) := by
    ext x; simp
  rw [hrng] at h
  have hsub : M - (Fin.last N).1 = d := by simp [hM_eq]
  rwa [hsub] at h

private theorem step_satisfiesSerreR_one {d N T : ℕ} (hd : 2 ≤ d) (hN : Nat.card k + 2 ≤ N)
    (prev : PrefixFamily k (d + N)) (hprev : PrefixProp k (d + N) prev)
    (F : Fin N → MvPolynomial (Fin (schubertAmbientDim d N + 1)) k)
    (hF_dim : ∀ r : Fin (schubertAmbientDim d N + 1),
      ringKrullDim (MvPolynomial (Fin (schubertAmbientDim d N)) k ⧸
        Ideal.span (Set.range fun j : Fin N => TauCeti.dehomogenize r (F j))) ≤
          (d : WithBot ℕ∞))
    (hF_smooth : ∀ (r : Fin (schubertAmbientDim d N + 1))
      (m : Ideal (MvPolynomial (Fin (schubertAmbientDim d N)) k)),
      m.IsMaximal → (∀ j : Fin N, TauCeti.dehomogenize r (F j) ∈ m) →
      ¬ (stepBaseLocus (Or.inr (Or.inr ⟨hd, hN⟩) : ValidDimCard (Nat.card k) d N) prev).toIdeal ≤
        (homogIdeal r m).toIdeal →
      IsSmoothAtPoint (fun j => TauCeti.dehomogenize r (F j)) m)
    (rS : Fin T → Fin (schubertAmbientDim d N + 1))
    (mS : Fin T → Ideal (MvPolynomial (Fin (schubertAmbientDim d N)) k))
    (hmS : ∀ a, (mS a).IsMaximal)
    (H' : Fin T → Fin N → MvPolynomial (Fin (schubertAmbientDim d N + 1)) k)
    (col' : Fin T → Fin N ↪ Fin (schubertAmbientDim d N))
    (hcol' : ∀ a, jacobianMinor (fun j => TauCeti.dehomogenize (rS a) (H' a j)) (col' a) ∉ mS a)
    (hgrad : ∀ a : Fin T, ∃ u : Fin N → MvPolynomial (Fin (schubertAmbientDim d N)) k,
      (∀ j, u j ∉ mS a) ∧
      ∀ (j : Fin N) (ℓ : Fin (schubertAmbientDim d N)),
        pderiv ℓ (TauCeti.dehomogenize (rS a) (F j)) -
          u j * pderiv ℓ (TauCeti.dehomogenize (rS a) (H' a j)) ∈ mS a)
    (hcover : ∀ (p : PredIdx k d N) (r : Fin (schubertAmbientDim d N + 1)),
      p.1.1.1 = d - 1 →
      X r ∉ (liftIdeal (schubertAmbientDim_le_of_lt p.2
          (Or.inr (Or.inr ⟨hd, hN⟩) : ValidDimCard (Nat.card k) d N) p.1.1.2 p.1.2.2)
        (prev p.1.1.1 p.1.2.1 (by have := p.1.1.2; have := p.1.2.2; omega) p.2).2).toIdeal →
      ∃ a : Fin T, rS a = r ∧
        (liftIdeal (schubertAmbientDim_le_of_lt p.2
            (Or.inr (Or.inr ⟨hd, hN⟩) : ValidDimCard (Nat.card k) d N) p.1.1.2 p.1.2.2)
          (prev p.1.1.1 p.1.2.1 (by have := p.1.1.2; have := p.1.2.2; omega) p.2).2).toIdeal.map
            (TauCeti.dehomogenize r) ≤ mS a)
    (r : Fin (schubertAmbientDim d N + 1)) :
    Ring.SatisfiesSerreR 1
      (MvPolynomial (Fin (schubertAmbientDim d N)) k ⧸
        Ideal.span (Set.range fun j : Fin N => TauCeti.dehomogenize r (F j))) := by
  let hvalid : ValidDimCard (Nat.card k) d N := Or.inr (Or.inr ⟨hd, hN⟩)
  let M := schubertAmbientDim d N
  have hM_eq : M = d + N := schubertAmbientDim_of_two_le hd
  let IZ := stepBaseLocus hvalid prev
  let J := Ideal.span (Set.range fun j : Fin N => TauCeti.dehomogenize r (F j))
  let A := MvPolynomial (Fin M) k ⧸ J
  rw [Ring.satisfiesSerreR_iff]
  intro p hp_prime hp_ht
  let P := p.comap (Ideal.Quotient.mk J)
  have _ : P.IsPrime := hp_prime.comap _
  have hJP : J ≤ P := Ideal.mk_ker.symm.trans_le (Ideal.ker_le_comap _)
  have hmapP : P.map (Ideal.Quotient.mk J) = p :=
    Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective p
  -- Lower bound `dim (R ⧸ P) ≥ d - 1` via a minimal prime `q ≤ p` of `A`.
  obtain ⟨q, hq_min, hqp⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal A) ≤ p)
  have hq_prime : q.IsPrime := hq_min.1.1
  have _ : IsDomain (A ⧸ q) := (Ideal.Quotient.isDomain_iff_prime q).mpr hq_prime
  have hPdim : (chartPresentation F r).dimension = d := by
    rw [chartPresentation_dimension]; omega
  have hdim_q : ringKrullDim (A ⧸ q) = (d : WithBot ℕ∞) := by
    have h := (chartPresentation F r).ringKrullDim_quotient_of_mem_minimalPrimes
      (by rw [hPdim]; exact hF_dim r) hq_min
    rwa [hPdim] at h
  let p' : Ideal (A ⧸ q) := p.map (Ideal.Quotient.mk q)
  have _ : p'.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hqp
  have hp'_ht : p'.height ≤ 1 := (Ideal.height_map_quotientMk_le hqp).trans hp_ht
  have hsum := Ideal.height_add_ringKrullDim_quotient_of_finiteType k p'
  rw [hdim_q, ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hqp)] at hsum
  have hdim_P_ge : ((d - 1 : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin M) k ⧸ P) := by
    have hdim_eq : ringKrullDim (A ⧸ p) = ringKrullDim (MvPolynomial (Fin M) k ⧸ P) := by
      rw [← hmapP, ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hJP)]
    rw [← hdim_eq]
    have hle1 : (p'.height : WithBot ℕ∞) ≤ (1 : WithBot ℕ∞) := by exact_mod_cast hp'_ht
    cases hdim_val : ringKrullDim (A ⧸ p) with
    | bot =>
      rw [hdim_val, WithBot.add_bot] at hsum
      exact absurd hsum (by simp)
    | coe x =>
      cases x with
      | top => exact le_top
      | coe m =>
        rw [hdim_val] at hsum
        have h1 : (p'.height : WithBot ℕ∞) + ((m : ℕ∞) : WithBot ℕ∞) ≤
            (1 : WithBot ℕ∞) + ((m : ℕ∞) : WithBot ℕ∞) := add_le_add hle1 le_rfl
        rw [hsum] at h1
        have h2 : (d : WithBot ℕ∞) ≤ ((1 + m : ℕ) : WithBot ℕ∞) := by
          simpa [Nat.cast_add] using h1
        have hnat : d ≤ 1 + m := by exact_mod_cast h2
        exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega))
  by_cases hIZ_P : IZ.toIdeal.map (TauCeti.dehomogenize r) ≤ P
  · -- `P` lies over `IZ`: dimension forces `P = (liftIdeal I_α)_r` for a codim-1 predecessor `α`.
    have hle_comap : IZ.toIdeal ≤ P.comap (TauCeti.dehomogenize r) :=
      Ideal.map_le_iff_le_comap.mp hIZ_P
    have _ : (P.comap (TauCeti.dehomogenize r)).IsPrime :=
      (hp_prime.comap _).comap _
    rcases exists_factor_le_of_stepBaseLocus_le hvalid prev hle_comap with ⟨α, hα⟩ | ⟨n, hn⟩
    · have hmap_α : (liftIdeal (schubertAmbientDim_le_of_lt α.2 hvalid α.1.1.2 α.1.2.2)
          (prev α.1.1.1 α.1.2.1 (by have := α.1.1.2; have := α.1.2.2; omega) α.2).2).toIdeal.map
            (TauCeti.dehomogenize r) ≤ P := Ideal.map_le_iff_le_comap.mpr hα
      have hdim_α_le : ((d - 1 : ℕ) : WithBot ℕ∞) ≤ (α.1.1.1 : WithBot ℕ∞) :=
        hdim_P_ge.trans ((ringKrullDim_le_of_surjective (Ideal.Quotient.factor hmap_α)
          (Ideal.Quotient.factor_surjective hmap_α)).trans
          (ringKrullDim_chart_liftIdeal_le hvalid prev hprev α r))
      have hdα : α.1.1.1 = d - 1 := by
        have h1 : d - 1 ≤ α.1.1.1 := by exact_mod_cast hdim_α_le
        have h2 : α.1.1.1 < d := α.1.1.2
        omega
      have hXr : X r ∉ (liftIdeal (schubertAmbientDim_le_of_lt α.2 hvalid α.1.1.2 α.1.2.2)
          (prev α.1.1.1 α.1.2.1 (by have := α.1.1.2; have := α.1.2.2; omega) α.2).2).toIdeal := by
        intro hmem
        have h1 : (1 : MvPolynomial (Fin M) k) ∈ P := by
          have := hmap_α (Ideal.mem_map_of_mem (TauCeti.dehomogenize r) hmem)
          simpa using this
        exact (hp_prime.comap _).ne_top (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one)
      obtain ⟨hdim_α, hprime_α⟩ := ringKrullDim_chart_liftIdeal_eq hvalid prev hprev α r hXr
      have hP_eq : (liftIdeal (schubertAmbientDim_le_of_lt α.2 hvalid α.1.1.2 α.1.2.2)
          (prev α.1.1.1 α.1.2.1 (by have := α.1.1.2; have := α.1.2.2; omega) α.2).2).toIdeal.map
            (TauCeti.dehomogenize r) = P := by
        have _ : ((liftIdeal _ _).toIdeal.map (TauCeti.dehomogenize r)).IsPrime := hprime_α
        exact eq_of_isPrime_le_of_ringKrullDim_le hmap_α (by rw [hdim_α, hdα]) hdim_P_ge
      obtain ⟨a, hra, hle_ma⟩ := hcover α r hdα hXr
      rw [hP_eq] at hle_ma
      obtain ⟨u, hu_not, hu_grad⟩ := hgrad a
      have _ : (mS a).IsPrime := (hmS a).isPrime
      have hjac_not_ma : jacobianMinor (fun j => TauCeti.dehomogenize (rS a) (F j)) (col' a) ∉
          mS a :=
        jacobianMinor_notMem_of_pderiv_congr u hu_not hu_grad (hcol' a)
      rw [hra] at hjac_not_ma
      exact isRegularLocalRing_of_jacobianMinor_notMem (fun j => TauCeti.dehomogenize r (F j))
        p (col' a) (fun hm => hjac_not_ma (hle_ma hm))
    · have hmn := Ideal.map_le_iff_le_comap.mpr hn
      have hdim_le : ((d - 1 : ℕ) : WithBot ℕ∞) ≤ (0 : WithBot ℕ∞) :=
        hdim_P_ge.trans ((ringKrullDim_le_of_surjective (Ideal.Quotient.factor hmn)
          (Ideal.Quotient.factor_surjective hmn)).trans
          (ringKrullDim_chart_pointHomogIdeal_le _ r))
      have hnat : d - 1 ≤ 0 := by exact_mod_cast hdim_le
      omega
  · -- `P` avoids `IZ`: Jacobson yields a maximal ideal `m ≥ P` outside `IZ`, where `F` is smooth.
    obtain ⟨m, hm_max, hPm, hIZ_m⟩ := exists_maximal_not_le_of_not_le hIZ_P
    have hnot_hom : ¬ IZ.toIdeal ≤ (homogIdeal r m).toIdeal := fun hle => by
      apply hIZ_m
      rw [← map_dehomogenize_homogIdeal r m]
      exact Ideal.map_mono hle
    have hF_in_m : ∀ j : Fin N, TauCeti.dehomogenize r (F j) ∈ m := fun j =>
      hPm (hJP (Ideal.subset_span ⟨j, rfl⟩))
    obtain ⟨col, hcol⟩ := (isSmoothAtPoint_iff _ _).mp (hF_smooth r m hm_max hF_in_m hnot_hom)
    exact isRegularLocalRing_of_jacobianMinor_notMem (fun j => TauCeti.dehomogenize r (F j))
      p col (fun hm => hcol (hPm hm))

private theorem exists_schubert_step {d N : ℕ} (hd : 2 ≤ d) (hN : Nat.card k + 2 ≤ N)
    (prev : PrefixFamily k (d + N)) (hprev : PrefixProp k (d + N) prev) :
    let hvalid : ValidDimCard (Nat.card k) d N := Or.inr (Or.inr ⟨hd, hN⟩)
    ∃ (fs : Fin (schubertAmbientDim d N - d) →
        MvPolynomial (Fin (schubertAmbientDim d N + 1)) k)
      (I : HomogeneousIdeal (homogeneousSubmodule (Fin (schubertAmbientDim d N + 1)) k)),
      PairInv prev d N hvalid fs I := by
  intro hvalid
  let M := schubertAmbientDim d N
  have hM_eq : M = d + N := schubertAmbientDim_of_two_le hd
  have hMN : M - d = N := by omega
  let IZ := stepBaseLocus hvalid prev
  obtain ⟨T, rS, mS, H', Hrest, col', hmS, hdistS, hIZ_S, hH'_hom, hHrest_hom,
    hHrest_not, hH'_mem, hG_IZ, hcol', hcover⟩ :=
    exists_target_smooth_setup hd hN prev hprev
  obtain ⟨F, hF_deg, hF_IZ, hF_dim, hF_smooth, hF_deg1, hF_grad⟩ :=
    exists_bertini_chain hd hN prev hprev rS mS hmS hdistS hIZ_S H' Hrest
      hH'_hom hHrest_hom hHrest_not hH'_mem hG_IZ
  let fs : Fin (M - d) → MvPolynomial (Fin (M + 1)) k := fun j => F (Fin.cast hMN j)
  have hfs_deg : ∀ j, ∃ e : ℕ, 0 < e ∧ (fs j).IsHomogeneous e := fun j => hF_deg _
  have hrange_eq : Set.range fs = Set.range F := by
    ext x
    simp only [Set.mem_range, fs]
    exact ⟨fun ⟨j, hj⟩ => ⟨Fin.cast hMN j, hj⟩,
      fun ⟨j, hj⟩ => ⟨Fin.cast hMN.symm j, by simpa using hj⟩⟩
  have hI_hom : (Ideal.span (Set.range fs)).IsHomogeneous
      (homogeneousSubmodule (Fin (M + 1)) k) := by
    rw [Ideal.IsHomogeneous.iff_exists]
    refine ⟨Set.range fun j : Fin (M - d) => ⟨fs j, by
      obtain ⟨e, _, he⟩ := hfs_deg j
      exact ⟨e, he⟩⟩, ?_⟩
    congr 1
    ext x
    simp
  let I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k) :=
    ⟨Ideal.span (Set.range fs), hI_hom⟩
  have hI_chart : ∀ r : Fin (M + 1),
      I.toIdeal.map (TauCeti.dehomogenize r) =
        Ideal.span (Set.range fun j : Fin N => TauCeti.dehomogenize r (F j)) := fun r => by
    change (Ideal.span (Set.range fs)).map (TauCeti.dehomogenize r) = _
    rw [hrange_eq, Ideal.map_span, ← Set.range_comp]
    rfl
  have hI_dim : ∀ r : Fin (M + 1),
      ringKrullDim (MvPolynomial (Fin M) k ⧸ I.toIdeal.map (TauCeti.dehomogenize r)) ≤
        (d : WithBot ℕ∞) := fun r => by
    rw [hI_chart r]
    exact hF_dim r
  have hI_R1 : ∀ r : Fin (M + 1),
      Ring.SatisfiesSerreR 1
        (MvPolynomial (Fin M) k ⧸ I.toIdeal.map (TauCeti.dehomogenize r)) := fun r => by
    rw [hI_chart r]
    exact step_satisfiesSerreR_one hd hN prev hprev F hF_dim hF_smooth rS mS hmS H' col'
      hcol' hF_grad hcover r
  obtain ⟨hProj, hNorm, hCM, hInt, hKdim, hDom⟩ :=
    completeIntersection_properties hd (by omega) fs hfs_deg I rfl hI_dim hI_R1
  have hI_le_IZ : I.toIdeal ≤ IZ.toIdeal := by
    change Ideal.span (Set.range fs) ≤ IZ.toIdeal
    rw [hrange_eq, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact hF_IZ j
  refine ⟨fs, I, hfs_deg, rfl, hDom, hProj, hNorm, hCM, hInt, hKdim, hI_dim, ?_, ?_, ?_⟩
  · -- Invariant (5): nonvanishing Jacobian minor on every nonempty chart `X r ∉ I`.
    intro r hXr
    have hprime_r : (I.toIdeal.map (TauCeti.dehomogenize r)).IsPrime :=
      isPrime_chart_of_isDomain I hDom r hXr
    have hdim_r : ringKrullDim (MvPolynomial (Fin M) k ⧸ I.toIdeal.map (TauCeti.dehomogenize r)) =
        (d : WithBot ℕ∞) :=
      ringKrullDim_chart_eq_of_isDomain (by omega) fs I rfl hDom r hXr (hI_dim r)
    have hIZ_not : ¬ IZ.toIdeal.map (TauCeti.dehomogenize r) ≤
        I.toIdeal.map (TauCeti.dehomogenize r) := by
      intro hle
      have _ : ((I.toIdeal.map (TauCeti.dehomogenize r)).comap (TauCeti.dehomogenize r)).IsPrime :=
        hprime_r.comap _
      rcases exists_factor_le_of_stepBaseLocus_le hvalid prev
          (Ideal.map_le_iff_le_comap.mp hle) with ⟨p, hp⟩ | ⟨n, hn⟩
      · have hle_dim : (d : WithBot ℕ∞) ≤ (p.1.1.1 : WithBot ℕ∞) := by
          rw [← hdim_r]
          have hmp := Ideal.map_le_iff_le_comap.mpr hp
          exact (ringKrullDim_le_of_surjective (Ideal.Quotient.factor hmp)
            (Ideal.Quotient.factor_surjective hmp)).trans
            (ringKrullDim_chart_liftIdeal_le hvalid prev hprev p r)
        have hnat : d ≤ p.1.1.1 := by exact_mod_cast hle_dim
        have := p.1.1.2
        omega
      · have hle_dim : (d : WithBot ℕ∞) ≤ (0 : WithBot ℕ∞) := by
          rw [← hdim_r]
          have hmn := Ideal.map_le_iff_le_comap.mpr hn
          exact (ringKrullDim_le_of_surjective (Ideal.Quotient.factor hmn)
            (Ideal.Quotient.factor_surjective hmn)).trans
            (ringKrullDim_chart_pointHomogIdeal_le _ r)
        have hnat : d ≤ 0 := by exact_mod_cast hle_dim
        omega
    have _ : (I.toIdeal.map (TauCeti.dehomogenize r)).IsPrime := hprime_r
    obtain ⟨m, hm_max, hIr_m, hIZ_m⟩ := exists_maximal_not_le_of_not_le hIZ_not
    have hnot_hom : ¬ IZ.toIdeal ≤ (homogIdeal r m).toIdeal := fun hle => by
      apply hIZ_m
      rw [← map_dehomogenize_homogIdeal r m]
      exact Ideal.map_mono hle
    have hF_in_m : ∀ j : Fin N, TauCeti.dehomogenize r (F j) ∈ m := fun j =>
      hIr_m (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨Fin.cast hMN.symm j, by simp [fs]⟩))
    obtain ⟨colF, hcolF⟩ := (isSmoothAtPoint_iff _ _).mp (hF_smooth r m hm_max hF_in_m hnot_hom)
    let col : Fin (M - d) ↪ Fin M := (finCongr hMN).toEmbedding.trans colF
    refine ⟨col, fun hmem => hcolF (hIr_m ?_)⟩
    have hdet_eq : jacobianMinor (fun i => TauCeti.dehomogenize r (fs i)) col =
        jacobianMinor (fun j => TauCeti.dehomogenize r (F j)) colF := by
      rw [jacobianMinor_def, jacobianMinor_def]
      exact Matrix.det_reindex_self (finCongr hMN).symm
        (Matrix.of fun i j => pderiv (colF i) (TauCeti.dehomogenize r (F j)))
    rwa [← hdet_eq]
  · -- Invariant (6): exact `k`-rational points are `globalPoint k M n _` (`n < N`).
    intro P
    constructor
    · intro hvan
      obtain ⟨r, m, hm_max, hfin, hpt_eq⟩ := pointHomogIdeal_eq_homogIdeal_finrank_one P
      have hI_le_m : I.toIdeal ≤ (homogIdeal r m).toIdeal := by
        rw [← hpt_eq]
        exact (vanishes_iff_le_pointHomogIdeal I P).mp hvan
      have hF0_mem : F ⟨0, by omega⟩ ∈ (homogIdeal r m).toIdeal :=
        hI_le_m (Ideal.subset_span ⟨Fin.cast hMN.symm ⟨0, by omega⟩, by simp [fs]⟩)
      obtain ⟨e0, _, hF0_hom⟩ := hF_deg ⟨0, by omega⟩
      have hF0_dehom : TauCeti.dehomogenize r (F ⟨0, by omega⟩) ∈ m :=
        (mem_homogIdeal_iff_of_isHomogeneous r m hF0_hom).mp hF0_mem
      have hIZ_le_pt : IZ.toIdeal ≤ (pointHomogIdeal P).toIdeal := by
        rw [hpt_eq]
        by_contra hnot
        exact hF_deg1 r m hm_max hfin hnot hF0_dehom
      have _ : (pointHomogIdeal P).toIdeal.IsPrime := isPrime_pointHomogIdeal P
      rcases exists_factor_le_of_stepBaseLocus_le hvalid prev hIZ_le_pt with ⟨p, hp⟩ | ⟨n, hn⟩
      · have hP_van : P.Vanishes (liftIdeal (schubertAmbientDim_le_of_lt p.2 hvalid p.1.1.2 p.1.2.2)
            (prev p.1.1.1 p.1.2.1 (by have := p.1.1.2; have := p.1.2.2; omega) p.2).2) :=
          (vanishes_iff_le_pointHomogIdeal _ P).mpr hp
        obtain ⟨P₁, rfl, hP₁_van⟩ := (vanishes_liftIdeal_iff _ _ P).mp hP_van
        have hsum : p.1.1.1 + p.1.2.1 < d + N := by have := p.1.1.2; have := p.1.2.2; omega
        obtain ⟨n₁, rfl⟩ :=
          (hprev p.1.1.1 p.1.2.1 hsum p.2).2.2.2.2.2.2.2.2.2.2.1 P₁ |>.mp hP₁_van
        refine ⟨⟨n₁.1, n₁.2.trans p.1.2.2⟩, ?_⟩
        exact embed_globalPoint _ _
      · refine ⟨n, ?_⟩
        exact (vanishes_pointHomogIdeal_iff _ P).mp ((vanishes_iff_le_pointHomogIdeal _ P).mpr hn)
    · rintro ⟨n, rfl⟩
      rw [vanishes_iff_le_pointHomogIdeal]
      exact hI_le_IZ.trans (stepBaseLocus_le_pointHomogIdeal hvalid prev n)
  · -- Invariant (7): closed immersion from every lower `(d₁, N₁)` predecessor.
    intro d₁ N₁ h₁ hd₁ hN₁ _
    exact hI_le_IZ.trans
      (stepBaseLocus_le_liftIdeal hvalid prev ⟨(⟨d₁, hd₁⟩, ⟨N₁, hN₁⟩), h₁⟩)

end InductiveStep

/-! ### 2. Coherent Recursion and Public Finite-Field Schubert Ideal API -/

section PublicAPI

private theorem base_pairInv_zero {k : Type u} [Field k] [Finite k] {s : ℕ}
    (prev : PrefixFamily k s) (hvalid : ValidDimCard (Nat.card k) 0 1) :
    PairInv prev 0 1 hvalid Fin.elim0 ⊥ := by
  have hbot := projBot_properties (k := k) 0
  refine ⟨fun j => Fin.elim0 j, ?_, ?_, hbot.1, hbot.2.1, hbot.2.2.1, hbot.2.2.2.1,
    hbot.2.2.2.2, ?_, ?_, ?_, ?_⟩
  · rw [HomogeneousIdeal.toIdeal_bot, eq_comm, Ideal.span_eq_bot]
    rintro _ ⟨i, _⟩
    exact Fin.elim0 i
  · change IsDomain (MvPolynomial (Fin 1) k ⧸ (⊥ : HomogeneousIdeal _).toIdeal)
    rw [HomogeneousIdeal.toIdeal_bot]
    exact (RingEquiv.quotientBot _).symm.injective.isDomain _
  · intro r
    rw [HomogeneousIdeal.toIdeal_bot, Ideal.map_bot,
      ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_fin]
    simp
  · intro r _
    refine ⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩, ?_⟩
    change jacobianMinor (fun i : Fin 0 => TauCeti.dehomogenize r (Fin.elim0 i))
      ⟨Fin.elim0, fun a => Fin.elim0 a⟩ ∉ _
    rw [jacobianMinor_zero, HomogeneousIdeal.toIdeal_bot, Ideal.map_bot, Ideal.mem_bot]
    exact one_ne_zero
  · intro P
    simp only [ProjPt.vanishes_bot, true_iff]
    exact exists_globalPoint_zero P
  · intro d₁ _ _ hd₁
    omega

private theorem base_pairInv_one {k : Type u} [Field k] [Finite k] {s : ℕ}
    (prev : PrefixFamily k s) (hvalid : ValidDimCard (Nat.card k) 1 (Nat.card k + 1)) :
    PairInv prev 1 (Nat.card k + 1) hvalid Fin.elim0 ⊥ := by
  have hbot := projBot_properties (k := k) 1
  refine ⟨fun j => Fin.elim0 j, ?_, ?_, hbot.1, hbot.2.1, hbot.2.2.1, hbot.2.2.2.1,
    hbot.2.2.2.2, ?_, ?_, ?_, ?_⟩
  · rw [HomogeneousIdeal.toIdeal_bot, eq_comm, Ideal.span_eq_bot]
    rintro _ ⟨i, _⟩
    exact Fin.elim0 i
  · change IsDomain (MvPolynomial (Fin 2) k ⧸ (⊥ : HomogeneousIdeal _).toIdeal)
    rw [HomogeneousIdeal.toIdeal_bot]
    exact (RingEquiv.quotientBot _).symm.injective.isDomain _
  · intro r
    rw [HomogeneousIdeal.toIdeal_bot, Ideal.map_bot,
      ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_fin]
    simp
  · intro r _
    refine ⟨⟨Fin.elim0, fun a => Fin.elim0 a⟩, ?_⟩
    change jacobianMinor (fun i : Fin 0 => TauCeti.dehomogenize r (Fin.elim0 i))
      ⟨Fin.elim0, fun a => Fin.elim0 a⟩ ∉ _
    rw [jacobianMinor_zero, HomogeneousIdeal.toIdeal_bot, Ideal.map_bot, Ideal.mem_bot]
    exact one_ne_zero
  · intro P
    simp only [ProjPt.vanishes_bot, true_iff]
    exact exists_globalPoint_one P
  · intro _ _ _ _ _ _
    rw [HomogeneousIdeal.toIdeal_bot]
    exact bot_le

private noncomputable def stepSliceZero {k : Type u} [Field k] [Finite k] {s : ℕ}
    (prev : PrefixFamily k s) {d N : ℕ} (hd0 : d = 0) (hN1 : N = 1)
    (hvalid : ValidDimCard (Nat.card k) d N) :
    { p : (Fin (schubertAmbientDim d N - d) → MvPolynomial (Fin (schubertAmbientDim d N + 1)) k) ×
      HomogeneousIdeal (homogeneousSubmodule (Fin (schubertAmbientDim d N + 1)) k) //
      PairInv prev d N hvalid p.1 p.2 } := by
  subst hd0
  subst hN1
  exact ⟨(Fin.elim0, ⊥), base_pairInv_zero prev hvalid⟩

private noncomputable def stepSliceOne {k : Type u} [Field k] [Finite k] {s : ℕ}
    (prev : PrefixFamily k s) {d N : ℕ} (hd1 : d = 1) (hNq : N = Nat.card k + 1)
    (hvalid : ValidDimCard (Nat.card k) d N) :
    { p : (Fin (schubertAmbientDim d N - d) → MvPolynomial (Fin (schubertAmbientDim d N + 1)) k) ×
      HomogeneousIdeal (homogeneousSubmodule (Fin (schubertAmbientDim d N + 1)) k) //
      PairInv prev d N hvalid p.1 p.2 } := by
  subst hd1
  subst hNq
  exact ⟨(Fin.elim0, ⊥), base_pairInv_one prev hvalid⟩

private noncomputable def stepSlice (k : Type u) [Field k] [Finite k] (s : ℕ)
    (prev : PrefixFamily k s) (hprev : PrefixProp k s prev)
    (d N : ℕ) (hsum : d + N = s) (hvalid : ValidDimCard (Nat.card k) d N) :
    { p : (Fin (schubertAmbientDim d N - d) → MvPolynomial (Fin (schubertAmbientDim d N + 1)) k) ×
      HomogeneousIdeal (homogeneousSubmodule (Fin (schubertAmbientDim d N + 1)) k) //
      PairInv prev d N hvalid p.1 p.2 } :=
  if hd0 : d = 0 then
    have hN1 : N = 1 := by rcases hvalid with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega
    stepSliceZero prev hd0 hN1 hvalid
  else if hd1 : d = 1 then
    have hNq : N = Nat.card k + 1 := by rcases hvalid with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;> omega
    stepSliceOne prev hd1 hNq hvalid
  else
    have hd2 : 2 ≤ d := by omega
    have hNq2 : Nat.card k + 2 ≤ N := by
      rcases hvalid with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h hd0
      · exact absurd h hd1
      · exact h
    have hex := exists_schubert_step hd2 hNq2 (hsum ▸ prev) (hsum ▸ hprev)
    ⟨(Classical.choose hex, Classical.choose (Classical.choose_spec hex)),
      hsum.symm ▸ Classical.choose_spec (Classical.choose_spec hex)⟩

private noncomputable def prefixRec (k : Type u) [Field k] [Finite k] :
    ∀ s : ℕ, { f : PrefixFamily k s // PrefixProp k s f }
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | s + 1 =>
    let prev := prefixRec k s
    let f : PrefixFamily k (s + 1) := fun d N hsum hvalid =>
      if hlt : d + N < s then prev.1 d N hlt hvalid
      else (stepSlice k s prev.1 prev.2 d N (by omega) hvalid).1
    ⟨f, fun d N hsum hvalid => by
      dsimp only [f]
      by_cases hlt : d + N < s
      · simp only [hlt, ↓reduceDIte]
        have hinv := prev.2 d N hlt hvalid
        refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1,
          hinv.2.2.2.2.2.1, hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.1,
          hinv.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.1,
          hinv.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
        intro d₁ N₁ h₁ hd₁ hN₁ _
        have hlt₁ : d₁ + N₁ < s := by omega
        dsimp only [f]
        simp only [hlt₁, ↓reduceDIte]
        exact hinv.2.2.2.2.2.2.2.2.2.2.2 d₁ N₁ h₁ hd₁ hN₁ hlt₁
      · simp only [hlt, ↓reduceDIte]
        have hinv := (stepSlice k s prev.1 prev.2 d N (by omega) hvalid).2
        refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, hinv.2.2.2.2.1,
          hinv.2.2.2.2.2.1, hinv.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.1,
          hinv.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.1,
          hinv.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
        intro d₁ N₁ h₁ hd₁ hN₁ _
        have hlt₁ : d₁ + N₁ < s := by omega
        dsimp only [f]
        simp only [hlt₁, ↓reduceDIte]
        exact hinv.2.2.2.2.2.2.2.2.2.2.2 d₁ N₁ h₁ hd₁ hN₁ hlt₁⟩

/-- The canonical homogeneous ideal in `k[X₀, …, X_M]` (`M = schubertAmbientDim d N`) cutting out
a normal, Cohen–Macaulay, integral projective complete intersection of dimension `d` with exactly
`N` `k`-rational points over a finite field `k`. -/
noncomputable def finiteSchubertIdeal (k : Type u) [Field k] [Finite k] (d N : ℕ)
    (hvalid : ValidDimCard (Nat.card k) d N) :
    HomogeneousIdeal (homogeneousSubmodule (Fin (schubertAmbientDim d N + 1)) k) :=
  ((prefixRec k (d + N + 1)).1 d N (Nat.lt_succ_self _) hvalid).2

variable {k : Type u} [Field k] [Finite k]

private theorem prefixRec_coherent {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂)
    (d N : ℕ) (hsum : d + N < s₁) (hvalid : ValidDimCard (Nat.card k) d N) :
    (prefixRec k s₂).1 d N (lt_of_lt_of_le hsum hle) hvalid =
      (prefixRec k s₁).1 d N hsum hvalid := by
  induction s₂ with
  | zero => omega
  | succ s₂ ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hle' : s₁ ≤ s₂ := by omega
      have hsum' : d + N < s₂ := lt_of_lt_of_le hsum hle'
      change (if h : d + N < s₂ then (prefixRec k s₂).1 d N h hvalid else _) = _
      simp only [hsum', ↓reduceDIte]
      exact ih hle'

@[simp]
theorem finiteSchubertIdeal_zero (hvalid : ValidDimCard (Nat.card k) 0 1) :
    finiteSchubertIdeal k 0 1 hvalid = ⊥ := by
  unfold finiteSchubertIdeal
  dsimp only [prefixRec]
  simp only [lt_irrefl, ↓reduceDIte]
  simp [stepSlice, stepSliceZero]

@[simp]
theorem finiteSchubertIdeal_one (hvalid : ValidDimCard (Nat.card k) 1 (Nat.card k + 1)) :
    finiteSchubertIdeal k 1 (Nat.card k + 1) hvalid = ⊥ := by
  unfold finiteSchubertIdeal
  dsimp only [prefixRec]
  simp only [lt_irrefl, ↓reduceDIte]
  simp [stepSlice, stepSliceOne]

/-- Every finite-field projective Schubert model is projective over `k`, normal, Cohen–Macaulay,
integral, and of topological Krull dimension `d`. -/
theorem finiteSchubertIdeal_properties (d N : ℕ) (hvalid : ValidDimCard (Nat.card k) d N) :
    let I := finiteSchubertIdeal k d N hvalid
    (Proj I.quotientGrading).IsProjectiveOver k ∧
      TauCeti.AlgebraicGeometry.IsNormalScheme (Proj I.quotientGrading) ∧
      (Proj I.quotientGrading).IsCohenMacaulay ∧
      IsIntegral (Proj I.quotientGrading) ∧
      topologicalKrullDim (Proj I.quotientGrading) = (d : WithBot ℕ∞) := by
  have hinv := (prefixRec k (d + N + 1)).2 d N (Nat.lt_succ_self _) hvalid
  exact ⟨hinv.2.2.2.1, hinv.2.2.2.2.1, hinv.2.2.2.2.2.1, hinv.2.2.2.2.2.2.1,
    hinv.2.2.2.2.2.2.2.1⟩

/-- The `k`-rational projective points of `finiteSchubertIdeal k d N hvalid` are precisely the
first `N` canonical points `globalPoint k (schubertAmbientDim d N) n _` (`n < N`). -/
theorem finiteSchubertIdeal_kPoints (d N : ℕ) (hvalid : ValidDimCard (Nat.card k) d N)
    (P : ProjPt k (schubertAmbientDim d N)) :
    P.Vanishes (finiteSchubertIdeal k d N hvalid) ↔
      ∃ n : Fin N, P = globalPoint k (schubertAmbientDim d N) n.1
        (validPointIndex_of_validDimCard hvalid n.2) :=
  ((prefixRec k (d + N + 1)).2 d N (Nat.lt_succ_self _) hvalid).2.2.2.2.2.2.2.2.2.2.1 P

/-- Whenever `d₁ < d₂` and `N₁ < N₂`, the coordinate projection
`k[X₀, …, X_{M₂}] → k[X₀, …, X_{M₁}]` maps `finiteSchubertIdeal k d₂ N₂ h₂` into
`finiteSchubertIdeal k d₁ N₁ h₁`, inducing a closed immersion of projective Schubert models over
`Spec (.of k)`. -/
theorem finiteSchubertIdeal_le_comap {d₁ N₁ d₂ N₂ : ℕ}
    (h₁ : ValidDimCard (Nat.card k) d₁ N₁) (h₂ : ValidDimCard (Nat.card k) d₂ N₂)
    (hd : d₁ < d₂) (hN : N₁ < N₂) :
    (finiteSchubertIdeal k d₂ N₂ h₂).toIdeal ≤
      (finiteSchubertIdeal k d₁ N₁ h₁).toIdeal.comap
        (projCoordProjHom (schubertAmbientDim_le_of_lt h₁ h₂ hd hN)).toRingHom := by
  have hinv := (prefixRec k (d₂ + N₂ + 1)).2 d₂ N₂ (Nat.lt_succ_self _) h₂
  have hle := hinv.2.2.2.2.2.2.2.2.2.2.2 d₁ N₁ h₁ hd hN (by omega)
  rw [liftIdeal_toIdeal] at hle
  have hcoh := prefixRec_coherent (k := k) (s₁ := d₁ + N₁ + 1) (s₂ := d₂ + N₂ + 1) (by omega)
    d₁ N₁ (Nat.lt_succ_self _) h₁
  have hI₁ : ((prefixRec k (d₂ + N₂ + 1)).1 d₁ N₁ (by omega) h₁).2 =
      finiteSchubertIdeal k d₁ N₁ h₁ := congrArg Prod.snd hcoh
  rwa [hI₁] at hle

end PublicAPI

end AlgebraicGeometry.Parahoric

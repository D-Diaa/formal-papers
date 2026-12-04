module

public import PaperLib.AlgebraicTopology.Cobordism.MorseComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.DiscreteGradientField
public import PaperLib.AlgebraicTopology.SimplicialComplex.DiscreteMorseComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import PaperLib.AlgebraicTopology.SimplicialComplex.GradientFlow
public import PaperLib.AlgebraicTopology.SimplicialComplex.Orientability
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.OrderedChainComplex

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.Homology.ComplexShape.Basic

/-!
# Discrete Morse Homology, Strong/Weak Morse Inequalities, and $\mathbb{RP}^2_6$ Witness

Develops Forman's homological discrete Morse theory under standard Lean axioms only:

1. **Discrete Morse homology and Morse inequalities**: canonical homology isomorphisms to ordered
   simplicial homology and singular homology of `|K|`, the signed gradient-path boundary formula,
   strong and weak discrete Morse inequalities, and the Morse Euler characteristic identities.
2. **Rank criterion for Hasse gradient acyclicity**: a strict-descent rank function on faces
   certifies acyclicity of the modified Hasse digraph of a simplicial matching.
3. **Six-vertex $\mathbb{RP}^2_6$ witness**: an optimal three-cell discrete gradient field on
   $\mathbb{RP}^2_6$ with $c_0 = c_1 = c_2 = 1$, explicit Morse differentials ($\partial_1 = 0$,
   $\partial_2 = \cdot 2$), integral Morse homology ($\mathbb{Z}$, $\mathbb{Z}/2\mathbb{Z}$, $0$),
   and Betti numbers over $\mathbb{Z}/2\mathbb{Z}$ (attaining equality in the weak Morse
   inequalities) and over $\mathbb{Q}$ (strict inequalities $b_1 < c_1$, $b_2 < c_2$).

## Main definitions

- `PaperLib.AlgebraicTopology.MorseBettiInequalities.criticalCount`: number of $V$-critical
  $q$-simplices of `K`.
- `PaperLib.AlgebraicTopology.MorseBettiInequalities.discreteMorseHomologyIso`,
  `PaperLib.AlgebraicTopology.MorseBettiInequalities.discreteMorseSingularHomologyIso`:
  canonical isomorphisms from discrete Morse homology to ordered simplicial homology and singular
  homology of `|K|`.
- `PaperLib.AlgebraicTopology.MorseBettiInequalities.rp2SixRawPairs`,
  `PaperLib.AlgebraicTopology.MorseBettiInequalities.rp2SixGradientField`,
  `PaperLib.AlgebraicTopology.MorseBettiInequalities.rp2SixCrit0`,
  `PaperLib.AlgebraicTopology.MorseBettiInequalities.rp2SixCrit1`,
  `PaperLib.AlgebraicTopology.MorseBettiInequalities.rp2SixCrit2`:
  optimal three-cell discrete gradient field on $\mathbb{RP}^2_6$.

## Main results

- `PaperLib.AlgebraicTopology.MorseBettiInequalities.morseBoundaryLinear_single_apply_eq_sum_paths`:
  signed gradient-path formula for Forman's discrete Morse boundary map.
- `PaperLib.AlgebraicTopology.MorseBettiInequalities.finrank_morseChain_eq_criticalCount`,
  `PaperLib.AlgebraicTopology.MorseBettiInequalities.finrank_discreteMorseHomology_eq_bettiNumber`:
  Morse chain rank and homology dimension identities over a division ring.
- `PaperLib.AlgebraicTopology.MorseBettiInequalities.strong_discrete_morse_inequality`,
  `PaperLib.AlgebraicTopology.MorseBettiInequalities.weak_discrete_morse_inequality`:
  strong and weak discrete Morse inequalities.
- `PaperLib.AlgebraicTopology.MorseBettiInequalities.eulerChar_eq_sum_criticalCount`,
  `PaperLib.AlgebraicTopology.MorseBettiInequalities.eulerChar_eq_finsum_criticalCount`:
  discrete Morse Euler characteristic identities.
- `PaperLib.AlgebraicTopology.MorseBettiInequalities.isAcyclic_hasseGradientDigraph_of_rank`:
  strict-descent rank criterion for Hasse gradient digraph acyclicity.
- `PaperLib.AlgebraicTopology.MorseBettiInequalities.rp2Six_morseHomology_int_zero`,
  `PaperLib.AlgebraicTopology.MorseBettiInequalities.rp2Six_morseHomology_int_one`,
  `PaperLib.AlgebraicTopology.MorseBettiInequalities.rp2Six_morseHomology_int_two_isZero`,
  `PaperLib.AlgebraicTopology.MorseBettiInequalities.bettiNumber_rp2Six_zmod2`,
  `PaperLib.AlgebraicTopology.MorseBettiInequalities.bettiNumber_rp2Six_rat`:
  integral Morse homology and Betti numbers of $\mathbb{RP}^2_6$ over $\mathbb{Z}/2\mathbb{Z}$
  and $\mathbb{Q}$.

## References

- R. Forman, *Morse theory for cell complexes*, Adv. Math. **134** (1998), no. 1, 90–145,
  `doi:10.1006/aima.1997.1650`.
- R. Forman, *A user's guide to discrete Morse theory*, Sém. Lothar. Combin. **48** (2002),
  Art. B48c.
- J. Milnor, *Morse Theory*, Princeton University Press, 1963, ISBN `0-691-08008-9`.
- D. N. Kozlov, *Combinatorial Algebraic Topology*, Springer-Verlag, Berlin, 2008,
  `doi:10.1007/978-3-540-71962-5`.
-/

public section

open AbstractSimplicialComplex CategoryTheory Limits TauCeti.SetLike

universe u v

namespace PaperLib.AlgebraicTopology.MorseBettiInequalities

/-! ### Section 1: Discrete Morse Homology, Signed Gradient Paths & Morse Inequalities -/

section MorseInequalities

variable {ι : Type u}

/-- The number of $V$-critical $q$-simplices of an abstract simplicial complex `K`. -/
noncomputable def criticalCount (K : AbstractSimplicialComplex ι)
    (V : K.DiscreteGradientField) (q : ℕ) : ℕ :=
  Nat.card (K.CriticalCell V q)

/-- Definitional unfolding of `criticalCount`. -/
theorem criticalCount_def (K : AbstractSimplicialComplex ι)
    (V : K.DiscreteGradientField) (q : ℕ) :
    criticalCount K V q = Nat.card (K.CriticalCell V q) := by rfl

/-- If every face of `K` has cardinality at most `d` and `d ≤ q`, then `K` has no critical
$q$-cells. -/
theorem isEmpty_criticalCell_of_bound {K : AbstractSimplicialComplex ι}
    (V : K.DiscreteGradientField) {d q : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d) (hq : d ≤ q) :
    IsEmpty (K.CriticalCell V q) :=
  ⟨fun c ↦ by have := hd c.1.1.1 c.1.1.2; have := c.1.2; omega⟩

/-- If every face of `K` has cardinality at most `d` and `d ≤ q`, then `criticalCount K V q = 0`.
-/
theorem criticalCount_eq_zero_of_bound {K : AbstractSimplicialComplex ι}
    (V : K.DiscreteGradientField) {d q : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d) (hq : d ≤ q) :
    criticalCount K V q = 0 := by
  have : IsEmpty (K.CriticalCell V q) := isEmpty_criticalCell_of_bound V hd hq
  simp [criticalCount_def]

/-- The vector-space dimension of `K.MorseChain 𝔽 V q` equals `criticalCount K V q`. -/
theorem finrank_morseChain_eq_criticalCount (K : AbstractSimplicialComplex ι)
    [Finite (Face K)] (𝔽 : Type v) [DivisionRing 𝔽] (V : K.DiscreteGradientField) (q : ℕ) :
    Module.finrank 𝔽 (K.MorseChain 𝔽 V q) = criticalCount K V q := by
  classical
  let _ : Fintype (K.CriticalCell V q) := Fintype.ofFinite _
  rw [criticalCount_def, Nat.card_eq_fintype_card,
    Module.finrank_eq_card_basis (Finsupp.basisSingleOne :
      Module.Basis (K.CriticalCell V q) 𝔽 (K.MorseChain 𝔽 V q))]

/-- The chain rank of the discrete Morse chain complex in degree `q` equals `criticalCount K V q`.
-/
@[simp]
theorem chainRank_discreteMorseChainComplex [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (Face K)] (𝔽 : Type v) [DivisionRing 𝔽] (V : K.DiscreteGradientField) (q : ℕ) :
    ChainComplex.chainRank 𝔽 (K.discreteMorseChainComplex 𝔽 V) q = criticalCount K V q := by
  rw [ChainComplex.chainRank_def, K.discreteMorseChainComplex_X 𝔽 V q]
  exact finrank_morseChain_eq_criticalCount K 𝔽 V q

/-- Canonical isomorphism between degree-$q$ discrete Morse homology and ordered simplicial
homology, induced by Forman's chain homotopy equivalence. -/
noncomputable def discreteMorseHomologyIso [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField) (q : ℕ) :
    (K.discreteMorseChainComplex R V).homology q ≅
      (TauCeti.orderedSimplicialChainComplex K R).homology q :=
  (K.discreteMorseChainComplexHomotopyEquiv R V).toHomologyIso q

/-- Characterization of `discreteMorseHomologyIso` as the homology isomorphism induced by
Forman's chain homotopy equivalence `K.discreteMorseChainComplexHomotopyEquiv R V`. -/
theorem discreteMorseHomologyIso_eq [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (Face K)] (R : Type v) [Ring R] (V : K.DiscreteGradientField) (q : ℕ) :
    discreteMorseHomologyIso K R V q =
      (K.discreteMorseChainComplexHomotopyEquiv R V).toHomologyIso q := by
  rfl

/-- Canonical isomorphism between degree-$q$ discrete Morse homology and singular homology of
the geometric realization `|K|`. -/
noncomputable def discreteMorseSingularHomologyIso [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (Face K)] (R : Type u) [Ring R]
    (V : K.DiscreteGradientField) (q : ℕ) :
    (K.discreteMorseChainComplex R V).homology q ≅
      ((AlgebraicTopology.singularHomologyFunctor.{u} (ModuleCat.{u} R) q).obj
        (ModuleCat.of R R)).obj (TopCat.of (K.Realization)) :=
  (discreteMorseHomologyIso K R V q).trans
    (TauCeti.orderedSimplicialHomologyIsoSingularHomology K R q)

/-- Factorization of `discreteMorseSingularHomologyIso` through `discreteMorseHomologyIso`
and `TauCeti.orderedSimplicialHomologyIsoSingularHomology`. -/
theorem discreteMorseSingularHomologyIso_eq [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (Face K)] (R : Type u) [Ring R]
    (V : K.DiscreteGradientField) (q : ℕ) :
    discreteMorseSingularHomologyIso K R V q =
      (discreteMorseHomologyIso K R V q).trans
        (TauCeti.orderedSimplicialHomologyIsoSingularHomology K R q) := by
  rfl

/-- Signed gradient-path formula for the matrix entries of Forman's discrete Morse boundary map. -/
theorem morseBoundaryLinear_single_apply_eq_sum_paths [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (Face K)] (R : Type v) [Ring R]
    (V : K.DiscreteGradientField) {q : ℕ}
    (σ : K.CriticalCell V (q + 1)) (α : K.CriticalCell V q) :
    (K.morseBoundaryLinear R V q (Finsupp.single σ 1)) α =
      by
        classical
        let _ := Fintype.ofFinite (K.MorseBoundaryPath V q σ.1 α.1)
        exact ∑ m : K.MorseBoundaryPath V q σ.1 α.1, m.weight R := by
  rw [K.morseBoundaryLinear_single_apply R V σ α,
    K.morseBoundaryCoeff_eq_sum_morseBoundaryPath R V σ.1 α.1]

/-- Over any division ring `𝔽`, the dimension of degree-$q$ discrete Morse homology equals the
simplicial Betti number `K.bettiNumber 𝔽 q`. -/
@[simp]
theorem finrank_discreteMorseHomology_eq_bettiNumber [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (Face K)] (𝔽 : Type v) [DivisionRing 𝔽]
    (V : K.DiscreteGradientField) (q : ℕ) :
    Module.finrank 𝔽 ((K.discreteMorseChainComplex 𝔽 V).homology q) = K.bettiNumber 𝔽 q := by
  have h := ChainComplex.bettiNumber_eq_of_homology_iso (discreteMorseHomologyIso K 𝔽 V q)
  rwa [ChainComplex.bettiNumber_def, ChainComplex.bettiNumber_def,
    K.finrank_orderedSimplicialChainComplex_homology 𝔽 q] at h

/-- The chain-complex Betti number of `K.discreteMorseChainComplex 𝔽 V` equals `K.bettiNumber 𝔽 q`.
-/
@[simp]
theorem bettiNumber_discreteMorseChainComplex [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (Face K)] (𝔽 : Type v) [DivisionRing 𝔽] (V : K.DiscreteGradientField) (q : ℕ) :
    ChainComplex.bettiNumber 𝔽 (K.discreteMorseChainComplex 𝔽 V) q = K.bettiNumber 𝔽 q := by
  rw [ChainComplex.bettiNumber_def, finrank_discreteMorseHomology_eq_bettiNumber]

private lemma instModuleFinite_discreteMorseChainComplex_X [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (Face K)] (𝔽 : Type v) [DivisionRing 𝔽]
    (V : K.DiscreteGradientField) (q : ℕ) :
    Module.Finite 𝔽 ((K.discreteMorseChainComplex 𝔽 V).X q) := by
  rw [K.discreteMorseChainComplex_X 𝔽 V q]
  let _ : Fintype (K.CriticalCell V q) := Fintype.ofFinite _
  exact Module.Finite.of_basis
    (Finsupp.basisSingleOne : Module.Basis (K.CriticalCell V q) 𝔽 (K.MorseChain 𝔽 V q))

/-- **Strong Discrete Morse Inequalities**: for every finite complex `K` on a linearly ordered
vertex set, division ring `𝔽`, discrete gradient field `V`, and degree `m`,
$$\sum_{q=0}^{m} (-1)^{m - q} b_q(K; \mathbb{F}) \le \sum_{q=0}^{m} (-1)^{m - q} c_q(V).$$ -/
theorem strong_discrete_morse_inequality [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (Face K)] (𝔽 : Type v) [DivisionRing 𝔽] (V : K.DiscreteGradientField) (m : ℕ) :
    ∑ q ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - q) * (K.bettiNumber 𝔽 q : ℤ) ≤
      ∑ q ∈ Finset.range (m + 1), (-1 : ℤ) ^ (m - q) * (criticalCount K V q : ℤ) := by
  have : ∀ i, Module.Finite 𝔽 ((K.discreteMorseChainComplex 𝔽 V).X i) :=
    instModuleFinite_discreteMorseChainComplex_X K 𝔽 V
  simpa only [bettiNumber_discreteMorseChainComplex, chainRank_discreteMorseChainComplex] using
    ChainComplex.strong_morse_inequality (K.discreteMorseChainComplex 𝔽 V) m

/-- **Weak Discrete Morse Inequalities**: $b_q(K; \mathbb{F}) \le c_q(V)$ for every degree `q`. -/
theorem weak_discrete_morse_inequality [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (Face K)] (𝔽 : Type v) [DivisionRing 𝔽] (V : K.DiscreteGradientField) (q : ℕ) :
    K.bettiNumber 𝔽 q ≤ criticalCount K V q := by
  have : Module.Finite 𝔽 ((K.discreteMorseChainComplex 𝔽 V).X q) :=
    instModuleFinite_discreteMorseChainComplex_X K 𝔽 V q
  simpa only [bettiNumber_discreteMorseChainComplex, chainRank_discreteMorseChainComplex] using
    ChainComplex.bettiNumber_le_chainRank (K.discreteMorseChainComplex 𝔽 V) q

/-- **Discrete Morse Euler Characteristic Identity (bounded form)**: when all faces of `K` have
cardinality at most `d`, $\chi(K) = \sum_{q = 0}^{d - 1} (-1)^q c_q(V)$. -/
theorem eulerChar_eq_sum_criticalCount [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (Face K)] (V : K.DiscreteGradientField) {d : ℕ} (hd : ∀ σ ∈ K, σ.card ≤ d) :
    K.eulerChar = ∑ q ∈ Finset.range d, (-1 : ℤ) ^ q * (criticalCount K V q : ℤ) := by
  have : ∀ i, Module.Finite ℚ ((K.discreteMorseChainComplex ℚ V).X i) :=
    instModuleFinite_discreteMorseChainComplex_X K ℚ V
  rw [K.eulerChar_eq_sum_bettiNumber ℚ hd]
  cases d with
  | zero => simp
  | succ N =>
    have hqN : ChainComplex.boundaryRank ℚ (K.discreteMorseChainComplex ℚ V) N = 0 := by
      have hcr : ChainComplex.chainRank ℚ (K.discreteMorseChainComplex ℚ V) (N + 1) = 0 := by
        rw [chainRank_discreteMorseChainComplex, criticalCount_eq_zero_of_bound V hd le_rfl]
      by_contra hne
      have := ChainComplex.one_le_chainRank_succ_of_one_le_boundaryRank
        (show 1 ≤ ChainComplex.boundaryRank ℚ (K.discreteMorseChainComplex ℚ V) N by omega)
      omega
    simpa only [bettiNumber_discreteMorseChainComplex, chainRank_discreteMorseChainComplex] using
      (ChainComplex.euler_poincare_identity (K := ℚ)
        (C := K.discreteMorseChainComplex ℚ V) hqN).symm

/-- **Discrete Morse Euler Characteristic Identity (finsum form)**:
$\chi(K) = \sum_{q \in \mathbb{N}} (-1)^q c_q(V)$. -/
theorem eulerChar_eq_finsum_criticalCount [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (Face K)] (V : K.DiscreteGradientField) :
    K.eulerChar = ∑ᶠ q : ℕ, (-1 : ℤ) ^ q * (criticalCount K V q : ℤ) := by
  have hfin : K.faces.Finite := Set.finite_coe_iff.mp ‹Finite (Face K)›
  let d : ℕ := hfin.toFinset.sup Finset.card
  have hd : ∀ σ ∈ K, σ.card ≤ d := fun σ hσ ↦
    Finset.le_sup (f := Finset.card) (hfin.mem_toFinset.mpr hσ)
  rw [eulerChar_eq_sum_criticalCount K V hd]
  symm
  refine finsum_eq_sum_of_support_subset _ fun q hq ↦ ?_
  rw [Finset.coe_range, Set.mem_Iio]
  by_contra hge
  simp [Function.mem_support, criticalCount_eq_zero_of_bound V hd (Nat.le_of_not_lt hge)] at hq

/-- A strict-descent rank function `rank : Finset ι → ℕ` along every directed edge of the Hasse
gradient digraph certifies acyclicity of `K.hasseGradientDigraph P`. -/
theorem isAcyclic_hasseGradientDigraph_of_rank {K : AbstractSimplicialComplex ι}
    (P : Set K.PrimitiveVectorField) (rank : Finset ι → ℕ)
    (hadj : ∀ {u v : Face K}, (K.hasseGradientDigraph P).Adj u v → rank v.1 < rank u.1) :
    (K.hasseGradientDigraph P).IsAcyclic := by
  rw [Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero]
  have hle : ∀ {u v : Face K} (w : TauCeti.ArrowWalk (K.hasseGradientDigraph P).AdjHom u v),
      rank v.1 + w.length ≤ rank u.1 := by
    intro u v w
    induction w with
    | nil => simp
    | cons q e ih =>
      have hlt : rank _ < rank _ := hadj e.down
      change rank _ + (TauCeti.ArrowWalk.length q + 1) ≤ rank _
      omega
  intro u w; have := hle w; omega

end MorseInequalities

/-! ### Section 2: Six-Vertex Minimal Triangulation of ℝP² Witness -/

section RP2Witness

private def mask6 (s : Finset (Fin 6)) : ℕ :=
  (if (0 : Fin 6) ∈ s then 1 else 0) + (if (1 : Fin 6) ∈ s then 1 else 0) * 2 +
  (if (2 : Fin 6) ∈ s then 1 else 0) * 4 + (if (3 : Fin 6) ∈ s then 1 else 0) * 8 +
  (if (4 : Fin 6) ∈ s then 1 else 0) * 16 + (if (5 : Fin 6) ∈ s then 1 else 0) * 32

private lemma mem_iff_mask6_div_mod (s : Finset (Fin 6)) (i : Fin 6) :
    (mask6 s / 2 ^ i.1) % 2 = if i ∈ s then 1 else 0 := by
  dsimp only [mask6]
  set b0 : ℕ := if (0 : Fin 6) ∈ s then 1 else 0
  set b1 : ℕ := if (1 : Fin 6) ∈ s then 1 else 0
  set b2 : ℕ := if (2 : Fin 6) ∈ s then 1 else 0
  set b3 : ℕ := if (3 : Fin 6) ∈ s then 1 else 0
  set b4 : ℕ := if (4 : Fin 6) ∈ s then 1 else 0
  set b5 : ℕ := if (5 : Fin 6) ∈ s then 1 else 0
  have hb0 : b0 ≤ 1 := by dsimp [b0]; split_ifs <;> omega
  have hb1 : b1 ≤ 1 := by dsimp [b1]; split_ifs <;> omega
  have hb2 : b2 ≤ 1 := by dsimp [b2]; split_ifs <;> omega
  have hb3 : b3 ≤ 1 := by dsimp [b3]; split_ifs <;> omega
  have hb4 : b4 ≤ 1 := by dsimp [b4]; split_ifs <;> omega
  have hb5 : b5 ≤ 1 := by dsimp [b5]; split_ifs <;> omega
  fin_cases i
  · change ((b0 + b1 * 2 + b2 * 4 + b3 * 8 + b4 * 16 + b5 * 32) / 1) % 2 = b0; omega
  · change ((b0 + b1 * 2 + b2 * 4 + b3 * 8 + b4 * 16 + b5 * 32) / 2) % 2 = b1; omega
  · change ((b0 + b1 * 2 + b2 * 4 + b3 * 8 + b4 * 16 + b5 * 32) / 4) % 2 = b2; omega
  · change ((b0 + b1 * 2 + b2 * 4 + b3 * 8 + b4 * 16 + b5 * 32) / 8) % 2 = b3; omega
  · change ((b0 + b1 * 2 + b2 * 4 + b3 * 8 + b4 * 16 + b5 * 32) / 16) % 2 = b4; omega
  · change ((b0 + b1 * 2 + b2 * 4 + b3 * 8 + b4 * 16 + b5 * 32) / 32) % 2 = b5; omega

private lemma mask6_injective : Function.Injective mask6 := fun s t h ↦ by
  ext i
  have h1 := mem_iff_mask6_div_mod s i
  have h2 := mem_iff_mask6_div_mod t i
  rw [h] at h1; rw [h1] at h2
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht] at h2 ⊢

private lemma exists_mask6_sub_pow {v u : Finset (Fin 6)} (hsub : v ⊆ u)
    (hcard : u.card = v.card + 1) :
    ∃ x : Fin 6, (mask6 u / 2 ^ x.1) % 2 = 1 ∧ mask6 v = mask6 u - 2 ^ x.1 := by
  have hsdiff : (u \ v).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard]; omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hsdiff
  have hxmem : x ∈ u \ v := by rw [hx]; exact Finset.mem_singleton_self x
  have hxu : x ∈ u := (Finset.mem_sdiff.mp hxmem).1
  have hxv : x ∉ v := (Finset.mem_sdiff.mp hxmem).2
  have hmem_iff : ∀ y : Fin 6, y ≠ x → (y ∈ u ↔ y ∈ v) := fun y hyx ↦
    ⟨fun hyu ↦ by_contra fun hyv ↦
      hyx (Finset.mem_singleton.mp (hx ▸ Finset.mem_sdiff.mpr ⟨hyu, hyv⟩)),
     fun hyv ↦ hsub hyv⟩
  have hu_eq : u = insert x v := by
    ext y
    by_cases hy : y = x
    · subst hy; simp [hxu]
    · simp [hy, hmem_iff y hy]
  refine ⟨x, by rw [mem_iff_mask6_div_mod]; simp [hxu], ?_⟩
  have hbit : ∀ k : Fin 6, (if k ∈ insert x v then 1 else 0) =
      (if k ∈ v then 1 else 0) + (if k = x then 1 else 0) := fun k ↦ by
    by_cases hkx : k = x
    · subst hkx; simp [hxv]
    · simp [hkx]
  have hadd : mask6 u = mask6 v + 2 ^ x.1 := by
    rw [hu_eq]; dsimp only [mask6]
    rw [hbit 0, hbit 1, hbit 2, hbit 3, hbit 4, hbit 5]
    set b0 : ℕ := if (0 : Fin 6) ∈ v then 1 else 0
    set b1 : ℕ := if (1 : Fin 6) ∈ v then 1 else 0
    set b2 : ℕ := if (2 : Fin 6) ∈ v then 1 else 0
    set b3 : ℕ := if (3 : Fin 6) ∈ v then 1 else 0
    set b4 : ℕ := if (4 : Fin 6) ∈ v then 1 else 0
    set b5 : ℕ := if (5 : Fin 6) ∈ v then 1 else 0
    fin_cases x <;> norm_num <;> omega
  omega

private def rp2SixFacesList : List (Finset (Fin 6)) :=
  [{0}, {1}, {2}, {3}, {4}, {5},
   {0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {1, 5},
   {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5},
   {0, 1, 2}, {0, 2, 3}, {0, 3, 4}, {0, 4, 5}, {0, 1, 5},
   {1, 2, 4}, {2, 3, 5}, {1, 3, 4}, {2, 4, 5}, {1, 3, 5}]

private def rp2SixFacesMasks : List ℕ :=
  [1, 2, 4, 8, 16, 32,
   3, 5, 9, 17, 33, 6, 10, 18, 34,
   12, 20, 36, 24, 40, 48,
   7, 13, 25, 49, 35,
   22, 44, 26, 52, 42]

private lemma rp2SixFaces_map_mask6 : rp2SixFacesList.map mask6 = rp2SixFacesMasks := by
  decide

private lemma mem_rp2Six_iff_mem_faces {σ : Finset (Fin 6)} :
    σ ∈ rp2Six ↔ σ ∈ rp2SixFacesList := by
  rw [mem_rp2Six_iff, rp2SixTriangles_def]; revert σ; decide

private lemma mem_rp2SixFaces_iff_mask {σ : Finset (Fin 6)} :
    σ ∈ rp2SixFacesList ↔ mask6 σ ∈ rp2SixFacesMasks := by
  rw [← rp2SixFaces_map_mask6, List.mem_map]
  exact ⟨fun h ↦ ⟨σ, h, rfl⟩, fun ⟨τ, hτ, heq⟩ ↦ mask6_injective heq ▸ hτ⟩

private def rp2SixRawPairsList : List (Finset (Fin 6) × Finset (Fin 6)) :=
  [({1}, {0, 1}), ({2}, {0, 2}), ({3}, {0, 3}), ({4}, {0, 4}), ({5}, {0, 5}),
   ({1, 2}, {0, 1, 2}), ({2, 3}, {0, 2, 3}), ({3, 4}, {0, 3, 4}),
   ({4, 5}, {0, 4, 5}), ({1, 5}, {0, 1, 5}),
   ({1, 4}, {1, 3, 4}), ({1, 3}, {1, 3, 5}), ({3, 5}, {2, 3, 5}), ({2, 5}, {2, 4, 5})]

private def rp2SixRawPairsMasks : List (ℕ × ℕ) :=
  [(2, 3), (4, 5), (8, 9), (16, 17), (32, 33),
   (6, 7), (12, 13), (24, 25), (48, 49), (34, 35),
   (18, 26), (10, 42), (40, 44), (36, 52)]

private lemma rp2SixRawPairs_map_mask6 :
    rp2SixRawPairsList.map (fun p ↦ (mask6 p.1, mask6 p.2)) = rp2SixRawPairsMasks := by
  decide

private lemma rp2SixRawPairsList_nodup : rp2SixRawPairsList.Nodup := by
  have h : (rp2SixRawPairsList.map (fun p ↦ (mask6 p.1, mask6 p.2))).Nodup := by
    rw [rp2SixRawPairs_map_mask6]; decide
  exact h.of_map _

/-- Explicit 14-pair discrete matching on $\mathbb{RP}^2_6$ leaving exactly three critical
simplices: `{0}`, `{2, 4}`, and `{1, 2, 4}`. -/
def rp2SixRawPairs : Finset (Finset (Fin 6) × Finset (Fin 6)) :=
  ⟨rp2SixRawPairsList, rp2SixRawPairsList_nodup⟩

private lemma mem_rp2SixRawPairs_iff {p : Finset (Fin 6) × Finset (Fin 6)} :
    p ∈ rp2SixRawPairs ↔ p ∈ rp2SixRawPairsList := Iff.rfl

private lemma mem_rp2SixRawPairs_iff_mask {p : Finset (Fin 6) × Finset (Fin 6)} :
    p ∈ rp2SixRawPairs ↔ (mask6 p.1, mask6 p.2) ∈ rp2SixRawPairsMasks := by
  rw [mem_rp2SixRawPairs_iff, ← rp2SixRawPairs_map_mask6, List.mem_map]
  refine ⟨fun h ↦ ⟨p, h, rfl⟩, fun ⟨r, hr, heq⟩ ↦ ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj heq
  have : r = p := Prod.ext (mask6_injective h1) (mask6_injective h2)
  exact this ▸ hr

private def rp2SixRankMask (m : ℕ) : ℕ :=
  if m = 1 then 0
  else if m ∈ [3, 5, 9, 17, 33] then 1
  else if m ∈ [2, 4, 8, 16, 32] then 2
  else if m ∈ [7, 13, 25, 49, 35] then 3
  else if m ∈ [6, 12, 24, 48, 34] then 4
  else if m = 20 then 5 else if m = 52 then 6 else if m = 36 then 7
  else if m = 44 then 8 else if m = 40 then 9 else if m = 42 then 10
  else if m = 10 then 11 else if m = 26 then 12 else if m = 18 then 13
  else 14

private lemma rp2SixRawPairsMasks_disjoint :
    ∀ a ∈ rp2SixRawPairsMasks, ∀ b ∈ rp2SixRawPairsMasks,
      a ≠ b → a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 := by decide

private lemma rp2SixRankMask_up :
    ∀ p ∈ rp2SixRawPairsMasks, rp2SixRankMask p.2 < rp2SixRankMask p.1 := by decide

private lemma rp2SixRankMask_down :
    ∀ um ∈ rp2SixFacesMasks, ∀ x : Fin 6, (um / 2 ^ x.1) % 2 = 1 →
      um - 2 ^ x.1 ∈ rp2SixFacesMasks → (um - 2 ^ x.1, um) ∉ rp2SixRawPairsMasks →
        rp2SixRankMask (um - 2 ^ x.1) < rp2SixRankMask um := by decide

private lemma rp2SixFacesMasks_unmatched :
    ∀ m ∈ rp2SixFacesMasks,
      (∀ q ∈ rp2SixRawPairsMasks, m ≠ q.1 ∧ m ≠ q.2) ↔ m = 1 ∨ m = 20 ∨ m = 22 := by decide

/-- Optimal discrete gradient field on $\mathbb{RP}^2_6$ with three critical simplices
`{0}`, `{2, 4}`, and `{1, 2, 4}`. -/
def rp2SixGradientField : rp2Six.DiscreteGradientField where
  pairs := {p : rp2Six.PrimitiveVectorField |
    (mask6 p.lower.1, mask6 p.upper.1) ∈ rp2SixRawPairsMasks}
  isMatching := rp2Six.isMatching_iff.mpr fun p hp q hq hne ↦ by
    have hneq : (mask6 p.lower.1, mask6 p.upper.1) ≠
        (mask6 q.lower.1, mask6 q.upper.1) := fun h ↦ by
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      have h1' := mask6_injective h1; have h2' := mask6_injective h2
      cases p; cases q; simp only at h1' h2'
      exact hne (by congr 1 <;> exact Subtype.ext (by assumption))
    obtain ⟨h1, h2, h3, h4⟩ := rp2SixRawPairsMasks_disjoint _ hp _ hq hneq
    exact ⟨fun h ↦ h1 (congrArg (fun x : Face rp2Six ↦ mask6 x.1) h),
      fun h ↦ h2 (congrArg (fun x : Face rp2Six ↦ mask6 x.1) h),
      fun h ↦ h3 (congrArg (fun x : Face rp2Six ↦ mask6 x.1) h),
      fun h ↦ h4 (congrArg (fun x : Face rp2Six ↦ mask6 x.1) h)⟩
  isAcyclic := isAcyclic_hasseGradientDigraph_of_rank _ (fun σ ↦ rp2SixRankMask (mask6 σ))
      fun {u v} hadj ↦ by
    rcases rp2Six.hasseGradientDigraph_adj.mp hadj with ⟨p, hp, h1, h2⟩ | ⟨hsub, hcard, hnot⟩
    · simpa [h1, h2] using rp2SixRankMask_up _ hp
    · obtain ⟨x, hxbit, hveq⟩ := exists_mask6_sub_pow hsub hcard
      rw [hveq]
      refine rp2SixRankMask_down (mask6 u.1)
        (mem_rp2SixFaces_iff_mask.mp (mem_rp2Six_iff_mem_faces.mp u.2)) x hxbit
        (hveq ▸ mem_rp2SixFaces_iff_mask.mp (mem_rp2Six_iff_mem_faces.mp v.2)) fun hm ↦ ?_
      exact hnot ⟨⟨v, u, hsub, hcard⟩,
        show (mask6 v.1, mask6 u.1) ∈ rp2SixRawPairsMasks from hveq ▸ hm, rfl, rfl⟩

/-- Membership characterization for `rp2SixGradientField.pairs`. -/
@[simp] theorem mem_rp2SixGradientField_pairs_iff {p : rp2Six.PrimitiveVectorField} :
    p ∈ rp2SixGradientField.pairs ↔ (p.lower.1, p.upper.1) ∈ rp2SixRawPairs :=
  (mem_rp2SixRawPairs_iff_mask (p := (p.lower.1, p.upper.1))).symm

private lemma rp2SixRawPairs_valid : ∀ q ∈ rp2SixRawPairsList,
    q.1 ∈ rp2SixFacesList ∧ q.2 ∈ rp2SixFacesList ∧ q.1 ⊆ q.2 ∧ q.2.card = q.1.card + 1 := by
  intro q hq
  simp only [rp2SixRawPairsList, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl <;> decide

private lemma rp2Six_isCritical_iff_val (σ : Face rp2Six) :
    rp2Six.IsCriticalFace rp2SixGradientField σ ↔
      σ.1 = {0} ∨ σ.1 = {2, 4} ∨ σ.1 = {1, 2, 4} := by
  have hcritM : (∀ q ∈ rp2SixRawPairsMasks, mask6 σ.1 ≠ q.1 ∧ mask6 σ.1 ≠ q.2) ↔
      σ.1 = {0} ∨ σ.1 = {2, 4} ∨ σ.1 = {1, 2, 4} := by
    rw [rp2SixFacesMasks_unmatched (mask6 σ.1)
      (mem_rp2SixFaces_iff_mask.mp (mem_rp2Six_iff_mem_faces.mp σ.2))]
    have h0 : mask6 ({0} : Finset (Fin 6)) = 1 := by decide
    have h1 : mask6 ({2, 4} : Finset (Fin 6)) = 20 := by decide
    have h2 : mask6 ({1, 2, 4} : Finset (Fin 6)) = 22 := by decide
    rw [← h0, ← h1, ← h2, mask6_injective.eq_iff, mask6_injective.eq_iff, mask6_injective.eq_iff]
  rw [rp2Six.isCriticalFace_iff, ← hcritM]
  constructor
  · intro h q hq
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (rp2SixRawPairs_map_mask6 ▸ hq)
    obtain ⟨h1, h2, hsub, hcard⟩ := rp2SixRawPairs_valid r hr
    have hp := h ⟨⟨r.1, mem_rp2Six_iff_mem_faces.mpr h1⟩,
      ⟨r.2, mem_rp2Six_iff_mem_faces.mpr h2⟩, hsub, hcard⟩
      (mem_rp2SixRawPairs_iff_mask.mp (mem_rp2SixRawPairs_iff.mpr hr))
    exact ⟨fun heq ↦ hp.1 (Subtype.ext (mask6_injective heq)),
      fun heq ↦ hp.2 (Subtype.ext (mask6_injective heq))⟩
  · intro h p hp
    have hq := h (mask6 p.lower.1, mask6 p.upper.1) hp
    exact ⟨fun heq ↦ hq.1 (congrArg (fun x : Face rp2Six ↦ mask6 x.1) heq),
      fun heq ↦ hq.2 (congrArg (fun x : Face rp2Six ↦ mask6 x.1) heq)⟩

/-- The unique critical $0$-cell `{0}` of `rp2SixGradientField`. -/
def rp2SixCrit0 : rp2Six.CriticalCell rp2SixGradientField 0 :=
  ⟨⟨⟨{0}, mem_rp2Six_iff_mem_faces.mpr (by decide)⟩, by decide⟩,
    (rp2Six_isCritical_iff_val _).mpr (.inl rfl)⟩

/-- The unique critical $1$-cell `{2, 4}` of `rp2SixGradientField`. -/
def rp2SixCrit1 : rp2Six.CriticalCell rp2SixGradientField 1 :=
  ⟨⟨⟨{2, 4}, mem_rp2Six_iff_mem_faces.mpr (by decide)⟩, by decide⟩,
    (rp2Six_isCritical_iff_val _).mpr (.inr (.inl rfl))⟩

/-- The unique critical $2$-cell `{1, 2, 4}` of `rp2SixGradientField`. -/
def rp2SixCrit2 : rp2Six.CriticalCell rp2SixGradientField 2 :=
  ⟨⟨⟨{1, 2, 4}, mem_rp2Six_iff_mem_faces.mpr (by decide)⟩, by decide⟩,
    (rp2Six_isCritical_iff_val _).mpr (.inr (.inr rfl))⟩

private lemma rp2SixCrit0_eq (c : rp2Six.CriticalCell rp2SixGradientField 0) :
    c = rp2SixCrit0 := by
  apply CriticalCell.ext
  have hc := (rp2Six_isCritical_iff_val c.1.1).mp c.2; have hcard := c.1.2
  rcases hc with h | h | h <;> rw [h] at hcard <;> simp_all [rp2SixCrit0]

private lemma rp2SixCrit1_eq (c : rp2Six.CriticalCell rp2SixGradientField 1) :
    c = rp2SixCrit1 := by
  apply CriticalCell.ext
  have hc := (rp2Six_isCritical_iff_val c.1.1).mp c.2; have hcard := c.1.2
  rcases hc with h | h | h <;> rw [h] at hcard <;> simp_all [rp2SixCrit1]

private lemma rp2SixCrit2_eq (c : rp2Six.CriticalCell rp2SixGradientField 2) :
    c = rp2SixCrit2 := by
  apply CriticalCell.ext
  have hc := (rp2Six_isCritical_iff_val c.1.1).mp c.2; have hcard := c.1.2
  rcases hc with h | h | h <;> rw [h] at hcard <;> simp_all [rp2SixCrit2]

/-- $\mathbb{RP}^2_6$ has $c_0 = 1$ critical vertex under `rp2SixGradientField`. -/
@[simp] theorem criticalCount_rp2Six_zero : criticalCount rp2Six rp2SixGradientField 0 = 1 := by
  have : Unique (rp2Six.CriticalCell rp2SixGradientField 0) := ⟨⟨rp2SixCrit0⟩, rp2SixCrit0_eq⟩
  simp [criticalCount_def]

/-- $\mathbb{RP}^2_6$ has $c_1 = 1$ critical edge under `rp2SixGradientField`. -/
@[simp] theorem criticalCount_rp2Six_one : criticalCount rp2Six rp2SixGradientField 1 = 1 := by
  have : Unique (rp2Six.CriticalCell rp2SixGradientField 1) := ⟨⟨rp2SixCrit1⟩, rp2SixCrit1_eq⟩
  simp [criticalCount_def]

/-- $\mathbb{RP}^2_6$ has $c_2 = 1$ critical triangle under `rp2SixGradientField`. -/
@[simp] theorem criticalCount_rp2Six_two : criticalCount rp2Six rp2SixGradientField 2 = 1 := by
  have : Unique (rp2Six.CriticalCell rp2SixGradientField 2) := ⟨⟨rp2SixCrit2⟩, rp2SixCrit2_eq⟩
  simp [criticalCount_def]

/-- $\mathbb{RP}^2_6$ has no critical cells in degree $d \ge 3$. -/
theorem criticalCount_rp2Six_of_ge_three (d : ℕ) (hd : 3 ≤ d) :
    criticalCount rp2Six rp2SixGradientField d = 0 :=
  criticalCount_eq_zero_of_bound rp2SixGradientField (d := 3) (fun σ hσ ↦
    (by decide : ∀ s ∈ rp2SixFacesList, s.card ≤ 3) σ (mem_rp2Six_iff_mem_faces.mp hσ)) hd

private def mkRP2Cell {q : ℕ} (s : Finset (Fin 6)) (hs : s ∈ rp2SixFacesList := by decide)
    (hc : s.card = q + 1 := by decide) : rp2Six.RealizationCell q :=
  ⟨⟨s, mem_rp2Six_iff_mem_faces.mpr hs⟩, hc⟩

private lemma rp2_pair_ex {q : ℕ} {a : rp2Six.RealizationCell q}
    {b : rp2Six.RealizationCell (q + 1)} (h : (a.1.1, b.1.1) ∈ rp2SixRawPairsList) :
    ∃ u ∈ rp2SixGradientField.pairs, u.lower = a.1 ∧ u.upper = b.1 :=
  ⟨⟨a.1, b.1, (rp2SixRawPairs_valid _ h).2.2.1, by rw [a.2, b.2]⟩,
    mem_rp2SixRawPairs_iff_mask.mp (mem_rp2SixRawPairs_iff.mpr h), rfl, rfl⟩

private lemma rp2_not_lower {q : ℕ} (a : rp2Six.RealizationCell q) {m : ℕ}
    (hm : mask6 a.1.1 = m) (h : ∀ p ∈ rp2SixRawPairsMasks, p.1 ≠ m) :
    ∀ u ∈ rp2SixGradientField.pairs, u.lower ≠ a.1 :=
  fun u hu heq ↦ h (mask6 u.lower.1, mask6 u.upper.1) hu
    (hm ▸ congrArg (fun x : Face rp2Six ↦ mask6 x.1) heq)

private lemma face_pair_vals {c : rp2Six.RealizationCell 1} {a b : Fin 6}
    (hab : a < b) (hc : c.1.1 = {a, b}) :
    (c.face 0).1.1 = {b} ∧ (c.face 1).1.1 = {a} := by
  have h01 := c.strictMono_vertexEmbedding (by decide : (0 : Fin 2) < 1)
  have hm0 : c.vertexEmbedding 0 ∈ ({a, b} : Finset (Fin 6)) := hc ▸ c.vertexEmbedding_mem 0
  have hm1 : c.vertexEmbedding 1 ∈ ({a, b} : Finset (Fin 6)) := hc ▸ c.vertexEmbedding_mem 1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  have hv0 : c.vertexEmbedding 0 = a := by omega
  have hv1 : c.vertexEmbedding 1 = b := by omega
  rw [RealizationCell.face_val, RealizationCell.face_val, hc, hv0, hv1]
  exact ⟨by ext x; simp; omega, by ext x; simp; omega⟩

private lemma face_triple_vals {c : rp2Six.RealizationCell 2} {a b d : Fin 6}
    (hab : a < b) (hbd : b < d) (hc : c.1.1 = {a, b, d}) :
    (c.face 0).1.1 = {b, d} ∧ (c.face 1).1.1 = {a, d} ∧ (c.face 2).1.1 = {a, b} := by
  have h01 := c.strictMono_vertexEmbedding (by decide : (0 : Fin 3) < 1)
  have h12 := c.strictMono_vertexEmbedding (by decide : (1 : Fin 3) < 2)
  have hm0 : c.vertexEmbedding 0 ∈ ({a, b, d} : Finset (Fin 6)) := hc ▸ c.vertexEmbedding_mem 0
  have hm1 : c.vertexEmbedding 1 ∈ ({a, b, d} : Finset (Fin 6)) := hc ▸ c.vertexEmbedding_mem 1
  have hm2 : c.vertexEmbedding 2 ∈ ({a, b, d} : Finset (Fin 6)) := hc ▸ c.vertexEmbedding_mem 2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
  have hv0 : c.vertexEmbedding 0 = a := by omega
  have hv1 : c.vertexEmbedding 1 = b := by omega
  have hv2 : c.vertexEmbedding 2 = d := by omega
  rw [RealizationCell.face_val, RealizationCell.face_val, RealizationCell.face_val, hc,
    hv0, hv1, hv2]
  exact ⟨by ext x; simp; omega, by ext x; simp; omega, by ext x; simp; omega⟩

private lemma rp2_inc_eq (R : Type v) [Ring R] {q : ℕ}
    (σ : rp2Six.RealizationCell (q + 1)) (α : rp2Six.RealizationCell q) (j : Fin (q + 2))
    (hj : (σ.face j).1.1 = α.1.1) : rp2Six.incidenceSign R σ α = (-1 : R) ^ (j : ℕ) := by
  rw [← RealizationCell.ext hj, rp2Six.incidenceSign_apply_face R σ j]

private lemma exists_face_of_subset {q : ℕ} {σ : rp2Six.RealizationCell (q + 1)}
    {δ : rp2Six.RealizationCell q} (hsub : δ.1.1 ⊆ σ.1.1) :
    ∃ j : Fin (q + 2), σ.face j = δ := by
  have hcard : (σ.1.1 \ δ.1.1).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, σ.2, δ.2]; omega
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
  have hxmem : x ∈ σ.1.1 \ δ.1.1 := by rw [hx]; exact Finset.mem_singleton_self x
  have hxσ : x ∈ σ.1.1 := (Finset.mem_sdiff.mp hxmem).1
  rw [← σ.image_vertexEmbedding, Finset.mem_image] at hxσ
  obtain ⟨j, _, hjx⟩ := hxσ
  refine ⟨j, RealizationCell.ext ?_⟩
  rw [RealizationCell.face_val, hjx]
  ext y; simp only [Finset.mem_erase]
  constructor
  · rintro ⟨hyx, hyσ⟩
    by_contra hyδ
    have : y ∈ σ.1.1 \ δ.1.1 := Finset.mem_sdiff.mpr ⟨hyσ, hyδ⟩
    rw [hx, Finset.mem_singleton] at this
    exact hyx this
  · intro hyδ
    exact ⟨fun hyx ↦ (Finset.mem_sdiff.mp hxmem).2 (hyx ▸ hyδ), hsub hyδ⟩

private lemma rp2_downUpStep_edge_pair (R : Type v) [Ring R]
    (e f1 f2 : rp2Six.RealizationCell 1) (t : rp2Six.RealizationCell 2)
    (hpair : (e.1.1, t.1.1) ∈ rp2SixRawPairsList) (j_e j_1 j_2 : Fin 3)
    (hje : (t.face j_e).1.1 = e.1.1) (hj1 : (t.face j_1).1.1 = f1.1.1)
    (hj2 : (t.face j_2).1.1 = f2.1.1) (hne1 : f1 ≠ e) (hne2 : f2 ≠ e) (hne12 : f1 ≠ f2) :
    rp2Six.downUpStep R rp2SixGradientField 1 (Finsupp.single e 1) =
      (-((-1 : R) ^ (j_e : ℕ) * (-1 : R) ^ (j_1 : ℕ))) • Finsupp.single f1 1 +
      (-((-1 : R) ^ (j_e : ℕ) * (-1 : R) ^ (j_2 : ℕ))) • Finsupp.single f2 1 := by
  ext δ
  rw [rp2Six.downUpStep_single_apply_of_pair R rp2SixGradientField (δ := δ) (rp2_pair_ex hpair),
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_apply,
    Finsupp.single_apply, smul_eq_mul, smul_eq_mul, mul_ite, mul_ite, mul_one, mul_one,
    mul_zero, mul_zero]
  by_cases hδ1 : δ = f1
  · rw [hδ1]; simp [hne1, hne12.symm, rp2_inc_eq R t e j_e hje, rp2_inc_eq R t f1 j_1 hj1]
  · by_cases hδ2 : δ = f2
    · rw [hδ2]; simp [hne2, hne12, rp2_inc_eq R t e j_e hje, rp2_inc_eq R t f2 j_2 hj2]
    · simp only [Ne.symm hδ1, Ne.symm hδ2, ↓reduceIte, add_zero]
      by_cases hδe : δ = e
      · simp [hδe]
      · simp only [hδe, ↓reduceIte]
        by_cases hsub : δ.1.1 ⊆ t.1.1
        · exfalso; obtain ⟨j, hj⟩ := exists_face_of_subset hsub
          have hset : ({j_e, j_1, j_2} : Finset (Fin 3)) = Finset.univ := by
            have h12 : j_1 ≠ j_2 := fun h ↦ hne12 (RealizationCell.ext (hj1.symm.trans (h ▸ hj2)))
            have h1e : j_1 ≠ j_e := fun h ↦ hne1 (RealizationCell.ext (hj1.symm.trans (h ▸ hje)))
            have h2e : j_2 ≠ j_e := fun h ↦ hne2 (RealizationCell.ext (hj2.symm.trans (h ▸ hje)))
            fin_cases j_e <;> fin_cases j_1 <;> fin_cases j_2 <;>
              first | exact absurd rfl h12 | exact absurd rfl h1e | exact absurd rfl h2e | decide
          have hjmem : j ∈ ({j_e, j_1, j_2} : Finset (Fin 3)) := by
            rw [hset]; exact Finset.mem_univ j
          simp only [Finset.mem_insert, Finset.mem_singleton] at hjmem
          rcases hjmem with rfl | rfl | rfl
          · exact hδe (hj.symm.trans (RealizationCell.ext hje))
          · exact hδ1 (hj.symm.trans (RealizationCell.ext hj1))
          · exact hδ2 (hj.symm.trans (RealizationCell.ext hj2))
        · simp [rp2Six.incidenceSign_eq_zero_of_not_subset R t δ hsub]

private lemma rp2_flow_step (R : Type v) [Ring R]
    (e f1 f2 : rp2Six.RealizationCell 1) (t : rp2Six.RealizationCell 2)
    (hpair : (e.1.1, t.1.1) ∈ rp2SixRawPairsList) (j_e j_1 j_2 : Fin 3)
    (hje : (t.face j_e).1.1 = e.1.1) (hj1 : (t.face j_1).1.1 = f1.1.1)
    (hj2 : (t.face j_2).1.1 = f2.1.1)
    (hne1 : f1.1.1 ≠ e.1.1) (hne2 : f2.1.1 ≠ e.1.1) (hne12 : f1.1.1 ≠ f2.1.1)
    (heC : e.1.1 ≠ rp2SixCrit1.1.1.1) :
    (rp2Six.downUpFlow R rp2SixGradientField 1 (Finsupp.single e 1)) rp2SixCrit1.1 =
      (-((-1 : R) ^ (j_e : ℕ) * (-1 : R) ^ (j_1 : ℕ))) *
        (rp2Six.downUpFlow R rp2SixGradientField 1 (Finsupp.single f1 1)) rp2SixCrit1.1 +
      (-((-1 : R) ^ (j_e : ℕ) * (-1 : R) ^ (j_2 : ℕ))) *
        (rp2Six.downUpFlow R rp2SixGradientField 1 (Finsupp.single f2 1)) rp2SixCrit1.1 := by
  have mkNe : ∀ {a b : rp2Six.RealizationCell 1}, a.1.1 ≠ b.1.1 → a ≠ b :=
    fun h heq ↦ h (congrArg (fun x ↦ x.1.1) heq)
  conv_lhs => rw [rp2Six.downUpFlow_eq_id_add_comp_step R rp2SixGradientField 1]
  rw [LinearMap.add_apply, LinearMap.id_apply, LinearMap.coe_comp, Function.comp_apply,
    rp2_downUpStep_edge_pair R e f1 f2 t hpair j_e j_1 j_2 hje hj1 hj2
      (mkNe hne1) (mkNe hne2) (mkNe hne12),
    map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
    Finsupp.single_eq_of_ne (mkNe heC).symm, zero_add]

/-- The degree-$0$ discrete Morse boundary map on $\mathbb{RP}^2_6$ vanishes identically for every
coefficient ring `R`. -/
theorem morseBoundaryLinear_rp2Six_zero (R : Type v) [Ring R] :
    rp2Six.morseBoundaryLinear R rp2SixGradientField 0 = 0 := by
  apply LinearMap.ext; intro x
  have hx : x = x rp2SixCrit1 • Finsupp.single rp2SixCrit1 1 := by
    ext c; rw [rp2SixCrit1_eq c]; simp
  rw [hx, map_smul, LinearMap.zero_apply]
  suffices h : rp2Six.morseBoundaryLinear R rp2SixGradientField 0 (Finsupp.single rp2SixCrit1 1) = 0
    by rw [h, smul_zero]
  ext α; rw [rp2SixCrit0_eq α, Finsupp.zero_apply, rp2Six.morseBoundaryLinear_single_apply,
    rp2Six.morseBoundaryCoeff_def]
  let v0 := mkRP2Cell (q := 0) {0}; let v2 := mkRP2Cell (q := 0) {2}
  let v4 := mkRP2Cell (q := 0) {4}; let e02 := mkRP2Cell (q := 1) {0, 2}
  let e04 := mkRP2Cell (q := 1) {0, 4}
  have hf24 := face_pair_vals (c := rp2SixCrit1.1) (by decide : (2 : Fin 6) < 4) rfl
  have hf0v : rp2SixCrit1.1.face 0 = v4 := RealizationCell.ext hf24.1
  have hf1v : rp2SixCrit1.1.face 1 = v2 := RealizationCell.ext hf24.2
  have hbc : TauCeti.OrderedSimplicialChain.boundaryCell R rp2SixCrit1.1 =
      Finsupp.single v4 1 - Finsupp.single v2 1 := by
    rw [TauCeti.OrderedSimplicialChain.boundaryCell_def, Fin.sum_univ_two, hf0v, hf1v]
    simp [sub_eq_add_neg]
  have hstep : ∀ (v : rp2Six.RealizationCell 0) (e : rp2Six.RealizationCell 1) (k : Fin 6),
      (0 : Fin 6) < k → v.1.1 = {k} → e.1.1 = {0, k} → (v.1.1, e.1.1) ∈ rp2SixRawPairsList →
      rp2Six.downUpFlow R rp2SixGradientField 0 (Finsupp.single v 1) v0 = 1 := by
    intro v e k h0k hv he hpe
    have hfe := face_pair_vals (c := e) h0k he
    have hf0 : (e.face 0).1.1 = v.1.1 := hfe.1.trans hv.symm
    have hf1 : (e.face 1).1.1 = v0.1.1 := hfe.2
    have hne' : v ≠ v0 := fun h ↦ by
      have := congrArg (fun z ↦ z.1.1) h; rw [hv] at this
      have hk : k = 0 := Finset.singleton_injective this; omega
    rw [rp2Six.downUpFlow_eq_id_add_comp_step R rp2SixGradientField 0, LinearMap.add_apply,
      LinearMap.id_apply, LinearMap.coe_comp, Function.comp_apply]
    have hdu : rp2Six.downUpStep R rp2SixGradientField 0 (Finsupp.single v 1) =
        Finsupp.single v0 1 := by
      ext δ
      rw [rp2Six.downUpStep_single_apply_of_pair R rp2SixGradientField (δ := δ) (rp2_pair_ex hpe),
        Finsupp.single_apply]
      by_cases hδ0 : δ = v0
      · rw [hδ0]; simp [hne'.symm, rp2_inc_eq R e v 0 hf0, rp2_inc_eq R e v0 1 hf1]
      · simp only [Ne.symm hδ0, ↓reduceIte]
        by_cases hδv : δ = v
        · simp [hδv]
        · simp only [hδv, ↓reduceIte]
          by_cases hsub : δ.1.1 ⊆ e.1.1
          · exfalso; obtain ⟨j, hj⟩ := exists_face_of_subset hsub
            fin_cases j
            · exact hδv (hj.symm.trans (RealizationCell.ext hf0))
            · exact hδ0 (hj.symm.trans (RealizationCell.ext hf1))
          · simp [rp2Six.incidenceSign_eq_zero_of_not_subset R e δ hsub]
    rw [hdu, rp2Six.downUpFlow_single_eq_self_of_not_lower R rp2SixGradientField
      (rp2_not_lower v0 (m := 1) (by decide) (by decide))]
    simp [hne']
  have hv0 : rp2SixCrit0.1 = v0 := RealizationCell.ext rfl
  rw [hv0, hbc, map_sub, Finsupp.sub_apply,
    hstep v4 e04 4 (by decide) rfl rfl (by decide),
    hstep v2 e02 2 (by decide) rfl rfl (by decide), sub_self]

/-- The degree-$1$ discrete Morse incidence coefficient between `{1, 2, 4}` and `{2, 4}` on
$\mathbb{RP}^2_6$ equals `2 : R` for every coefficient ring `R`. -/
theorem morseBoundaryCoeff_rp2Six_one (R : Type v) [Ring R] :
    rp2Six.morseBoundaryCoeff R rp2SixGradientField 1 rp2SixCrit2.1 rp2SixCrit1.1 = 2 := by
  let e12 := mkRP2Cell (q := 1) {1, 2}; let e14 := mkRP2Cell (q := 1) {1, 4}
  let e24 := mkRP2Cell (q := 1) {2, 4}; let e13 := mkRP2Cell (q := 1) {1, 3}
  let e34 := mkRP2Cell (q := 1) {3, 4}; let e15 := mkRP2Cell (q := 1) {1, 5}
  let e35 := mkRP2Cell (q := 1) {3, 5}; let e23 := mkRP2Cell (q := 1) {2, 3}
  let e25 := mkRP2Cell (q := 1) {2, 5}; let e45 := mkRP2Cell (q := 1) {4, 5}
  let e01 := mkRP2Cell (q := 1) {0, 1}; let e02 := mkRP2Cell (q := 1) {0, 2}
  let e03 := mkRP2Cell (q := 1) {0, 3}; let e04 := mkRP2Cell (q := 1) {0, 4}
  let e05 := mkRP2Cell (q := 1) {0, 5}
  let t012 := mkRP2Cell (q := 2) {0, 1, 2}; let t023 := mkRP2Cell (q := 2) {0, 2, 3}
  let t034 := mkRP2Cell (q := 2) {0, 3, 4}; let t045 := mkRP2Cell (q := 2) {0, 4, 5}
  let t015 := mkRP2Cell (q := 2) {0, 1, 5}; let t134 := mkRP2Cell (q := 2) {1, 3, 4}
  let t135 := mkRP2Cell (q := 2) {1, 3, 5}; let t235 := mkRP2Cell (q := 2) {2, 3, 5}
  let t245 := mkRP2Cell (q := 2) {2, 4, 5}
  have hdead0 : ∀ (e : rp2Six.RealizationCell 1) (m : ℕ),
      mask6 e.1.1 = m → (∀ p ∈ rp2SixRawPairsMasks, p.1 ≠ m) → e.1.1 ≠ rp2SixCrit1.1.1.1 →
      (rp2Six.downUpFlow R rp2SixGradientField 1 (Finsupp.single e 1)) rp2SixCrit1.1 = 0 :=
    fun e m hm hn hne ↦ by
      rw [rp2Six.downUpFlow_single_eq_self_of_not_lower R rp2SixGradientField
        (rp2_not_lower e hm hn),
        Finsupp.single_eq_of_ne (fun h ↦ hne (congrArg (fun x ↦ x.1.1) h.symm))]
  have h01 := hdead0 e01 3 (by decide) (by decide) (by decide)
  have h02 := hdead0 e02 5 (by decide) (by decide) (by decide)
  have h03 := hdead0 e03 9 (by decide) (by decide) (by decide)
  have h04 := hdead0 e04 17 (by decide) (by decide) (by decide)
  have h05 := hdead0 e05 33 (by decide) (by decide) (by decide)
  have ft012 := face_triple_vals (c := t012) (by decide : (0 : Fin 6) < 1) (by decide) rfl
  have ft023 := face_triple_vals (c := t023) (by decide : (0 : Fin 6) < 2) (by decide) rfl
  have ft034 := face_triple_vals (c := t034) (by decide : (0 : Fin 6) < 3) (by decide) rfl
  have ft045 := face_triple_vals (c := t045) (by decide : (0 : Fin 6) < 4) (by decide) rfl
  have ft015 := face_triple_vals (c := t015) (by decide : (0 : Fin 6) < 1) (by decide) rfl
  have ft134 := face_triple_vals (c := t134) (by decide : (1 : Fin 6) < 3) (by decide) rfl
  have ft135 := face_triple_vals (c := t135) (by decide : (1 : Fin 6) < 3) (by decide) rfl
  have ft235 := face_triple_vals (c := t235) (by decide : (2 : Fin 6) < 3) (by decide) rfl
  have ft245 := face_triple_vals (c := t245) (by decide : (2 : Fin 6) < 4) (by decide) rfl
  have hd12 : (rp2Six.downUpFlow R rp2SixGradientField 1 (Finsupp.single e12 1))
      rp2SixCrit1.1 = 0 := by
    rw [rp2_flow_step R e12 e02 e01 t012 (by decide) 0 1 2 ft012.1 ft012.2.1 ft012.2.2
      (by decide) (by decide) (by decide) (by decide), h02, h01]; simp
  have hd34 : (rp2Six.downUpFlow R rp2SixGradientField 1 (Finsupp.single e34 1))
      rp2SixCrit1.1 = 0 := by
    rw [rp2_flow_step R e34 e04 e03 t034 (by decide) 0 1 2 ft034.1 ft034.2.1 ft034.2.2
      (by decide) (by decide) (by decide) (by decide), h04, h03]; simp
  have hd15 : (rp2Six.downUpFlow R rp2SixGradientField 1 (Finsupp.single e15 1))
      rp2SixCrit1.1 = 0 := by
    rw [rp2_flow_step R e15 e05 e01 t015 (by decide) 0 1 2 ft015.1 ft015.2.1 ft015.2.2
      (by decide) (by decide) (by decide) (by decide), h05, h01]; simp
  have hd23 : (rp2Six.downUpFlow R rp2SixGradientField 1 (Finsupp.single e23 1))
      rp2SixCrit1.1 = 0 := by
    rw [rp2_flow_step R e23 e03 e02 t023 (by decide) 0 1 2 ft023.1 ft023.2.1 ft023.2.2
      (by decide) (by decide) (by decide) (by decide), h03, h02]; simp
  have hd45 : (rp2Six.downUpFlow R rp2SixGradientField 1 (Finsupp.single e45 1))
      rp2SixCrit1.1 = 0 := by
    rw [rp2_flow_step R e45 e05 e04 t045 (by decide) 0 1 2 ft045.1 ft045.2.1 ft045.2.2
      (by decide) (by decide) (by decide) (by decide), h05, h04]; simp
  have hf24 : (rp2Six.downUpFlow R rp2SixGradientField 1 (Finsupp.single e24 1))
      rp2SixCrit1.1 = 1 := by
    have he24 : e24 = rp2SixCrit1.1 := RealizationCell.ext rfl
    rw [rp2Six.downUpFlow_single_eq_self_of_not_lower R rp2SixGradientField
      (rp2_not_lower e24 (m := 20) (by decide) (by decide)),
      he24, Finsupp.single_eq_same]
  have hf25 : (rp2Six.downUpFlow R rp2SixGradientField 1 (Finsupp.single e25 1))
      rp2SixCrit1.1 = 1 := by
    rw [rp2_flow_step R e25 e45 e24 t245 (by decide) 1 0 2 ft245.2.1 ft245.1 ft245.2.2
      (by decide) (by decide) (by decide) (by decide), hd45, hf24]; simp
  have hf35 : (rp2Six.downUpFlow R rp2SixGradientField 1 (Finsupp.single e35 1))
      rp2SixCrit1.1 = 1 := by
    rw [rp2_flow_step R e35 e25 e23 t235 (by decide) 0 1 2 ft235.1 ft235.2.1 ft235.2.2
      (by decide) (by decide) (by decide) (by decide), hf25, hd23]; simp
  have hf13 : (rp2Six.downUpFlow R rp2SixGradientField 1 (Finsupp.single e13 1))
      rp2SixCrit1.1 = -1 := by
    rw [rp2_flow_step R e13 e35 e15 t135 (by decide) 2 0 1 ft135.2.2 ft135.1 ft135.2.1
      (by decide) (by decide) (by decide) (by decide), hf35, hd15]; simp
  have hf14 : (rp2Six.downUpFlow R rp2SixGradientField 1 (Finsupp.single e14 1))
      rp2SixCrit1.1 = -1 := by
    rw [rp2_flow_step R e14 e34 e13 t134 (by decide) 1 0 2 ft134.2.1 ft134.1 ft134.2.2
      (by decide) (by decide) (by decide) (by decide), hd34, hf13]; simp
  have ft124 := face_triple_vals (c := rp2SixCrit2.1) (by decide : (1 : Fin 6) < 2) (by decide) rfl
  have hf0 : rp2SixCrit2.1.face 0 = e24 := RealizationCell.ext ft124.1
  have hf1 : rp2SixCrit2.1.face 1 = e14 := RealizationCell.ext ft124.2.1
  have hf2 : rp2SixCrit2.1.face 2 = e12 := RealizationCell.ext ft124.2.2
  have hbc : TauCeti.OrderedSimplicialChain.boundaryCell R rp2SixCrit2.1 =
      Finsupp.single e24 1 - Finsupp.single e14 1 + Finsupp.single e12 1 := by
    rw [TauCeti.OrderedSimplicialChain.boundaryCell_def, Fin.sum_univ_three, hf0, hf1, hf2]
    simp [sub_eq_add_neg, add_assoc]
  rw [rp2Six.morseBoundaryCoeff_def, hbc, map_add, map_sub, Finsupp.add_apply, Finsupp.sub_apply,
    hf24, hf14, hd12]
  norm_num

/-- Explicit action of the degree-$1$ Morse boundary map on $\mathbb{RP}^2_6$: multiplication by
`2`. -/
theorem morseBoundaryLinear_rp2Six_one_apply (R : Type v) [Ring R]
    (x : rp2Six.MorseChain R rp2SixGradientField 2) :
    rp2Six.morseBoundaryLinear R rp2SixGradientField 1 x =
      Finsupp.single rp2SixCrit1 (x rp2SixCrit2 * 2) := by
  have hx : x = x rp2SixCrit2 • Finsupp.single rp2SixCrit2 1 := by
    ext c; rw [rp2SixCrit2_eq c]; simp
  rw [hx, map_smul]; ext c; rw [rp2SixCrit1_eq c]
  simp [rp2Six.morseBoundaryLinear_single_apply, morseBoundaryCoeff_rp2Six_one]

/-- Degree-$0$ integral Morse homology of $\mathbb{RP}^2_6$ is isomorphic to $\mathbb{Z}$. -/
theorem rp2Six_morseHomology_int_zero :
    Nonempty
      (((rp2Six.discreteMorseChainComplex ℤ rp2SixGradientField).homology 0 : Type) ≃ₗ[ℤ] ℤ) := by
  let C := rp2Six.discreteMorseChainComplex ℤ rp2SixGradientField
  let S := C.sc' 1 0 0
  have hprev : (ComplexShape.down ℕ).prev 0 = 1 := ChainComplex.prev ℕ 0
  have hnext : (ComplexShape.down ℕ).next 0 = 0 := ChainComplex.next_nat 0
  have hX0 : S.X₂ = ModuleCat.of ℤ (rp2Six.MorseChain ℤ rp2SixGradientField 0) :=
    rp2Six.discreteMorseChainComplex_X ℤ rp2SixGradientField 0
  let eH : (C.homology 0 : Type) ≃ₗ[ℤ] (LinearMap.ker S.g.hom ⧸ S.moduleCatToCycles.range) :=
    ((C.homologyIsoSc' 1 0 0 hprev hnext).trans S.moduleCatHomologyIso).toLinearEquiv
  let e0 : (S.X₂ : Type) ≃ₗ[ℤ] rp2Six.MorseChain ℤ rp2SixGradientField 0 :=
    (eqToIso hX0).toLinearEquiv
  have hSg : S.g = 0 := C.shape 0 0 (by simp)
  have hSf : S.f = 0 := by
    change C.d 1 0 = 0
    rw [rp2Six.discreteMorseChainComplex_d ℤ rp2SixGradientField 0,
      morseBoundaryLinear_rp2Six_zero ℤ, ModuleCat.ofHom_zero, Limits.zero_comp, Limits.comp_zero]
  let φ : LinearMap.ker S.g.hom →ₗ[ℤ] ℤ :=
    { toFun := fun x ↦ e0 x.1 rp2SixCrit0, map_add' := fun _ _ ↦ by simp,
      map_smul' := fun _ _ ↦ by simp }
  have hsurj : Function.Surjective φ := fun r ↦
    ⟨⟨e0.symm (Finsupp.single rp2SixCrit0 r), by simp [hSg]⟩, by simp [φ]⟩
  have hker : S.moduleCatToCycles.range = LinearMap.ker φ := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      have h0 : (S.moduleCatToCycles y).1 = 0 := by change S.f y = 0; rw [hSf]; rfl
      change e0 (S.moduleCatToCycles y).1 rp2SixCrit0 = 0; rw [h0, map_zero, Finsupp.zero_apply]
    · intro hx
      refine ⟨0, Subtype.ext ?_⟩
      apply e0.injective; ext c; rw [rp2SixCrit0_eq c]
      have h0 : (S.moduleCatToCycles 0).1 = 0 := by change S.f 0 = 0; simp
      rw [h0, map_zero, Finsupp.zero_apply]; exact hx.symm
  let ψ : (LinearMap.ker S.g.hom ⧸ S.moduleCatToCycles.range) →ₗ[ℤ] ℤ :=
    Submodule.liftQ S.moduleCatToCycles.range φ (le_of_eq hker)
  have hψ_bij : Function.Bijective ψ := by
    refine ⟨?_, fun r ↦ let ⟨x, hx⟩ := hsurj r; ⟨Submodule.Quotient.mk x, hx⟩⟩
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero, hker]
    exact hq
  exact ⟨eH.trans (LinearEquiv.ofBijective ψ hψ_bij)⟩

/-- Degree-$1$ integral Morse homology of $\mathbb{RP}^2_6$ is isomorphic to
$\mathbb{Z}/2\mathbb{Z}$ (2-torsion). -/
theorem rp2Six_morseHomology_int_one :
    Nonempty
      (((rp2Six.discreteMorseChainComplex ℤ rp2SixGradientField).homology 1 : Type) ≃ₗ[ℤ]
        ZMod 2) := by
  let C := rp2Six.discreteMorseChainComplex ℤ rp2SixGradientField
  let S := C.sc' 2 1 0
  have hprev : (ComplexShape.down ℕ).prev 1 = 2 := ChainComplex.prev ℕ 1
  have hnext : (ComplexShape.down ℕ).next 1 = 0 := ChainComplex.next_nat 1
  have hX1 : S.X₂ = ModuleCat.of ℤ (rp2Six.MorseChain ℤ rp2SixGradientField 1) :=
    rp2Six.discreteMorseChainComplex_X ℤ rp2SixGradientField 1
  have hX2 : S.X₁ = ModuleCat.of ℤ (rp2Six.MorseChain ℤ rp2SixGradientField 2) :=
    rp2Six.discreteMorseChainComplex_X ℤ rp2SixGradientField 2
  let eH : (C.homology 1 : Type) ≃ₗ[ℤ] (LinearMap.ker S.g.hom ⧸ S.moduleCatToCycles.range) :=
    ((C.homologyIsoSc' 2 1 0 hprev hnext).trans S.moduleCatHomologyIso).toLinearEquiv
  let e1 : (S.X₂ : Type) ≃ₗ[ℤ] rp2Six.MorseChain ℤ rp2SixGradientField 1 :=
    (eqToIso hX1).toLinearEquiv
  let e2 : (S.X₁ : Type) ≃ₗ[ℤ] rp2Six.MorseChain ℤ rp2SixGradientField 2 :=
    (eqToIso hX2).toLinearEquiv
  have hSg : S.g = 0 := by
    change C.d 1 0 = 0
    rw [rp2Six.discreteMorseChainComplex_d ℤ rp2SixGradientField 0,
      morseBoundaryLinear_rp2Six_zero ℤ, ModuleCat.ofHom_zero, Limits.zero_comp, Limits.comp_zero]
  have hSf_apply : ∀ y : S.X₁,
      e1 (S.f y) = Finsupp.single rp2SixCrit1 (e2 y rp2SixCrit2 * 2) := fun y ↦ by
    have hEq : S.f ≫ eqToHom hX1 =
        eqToHom hX2 ≫ ModuleCat.ofHom (rp2Six.morseBoundaryLinear ℤ rp2SixGradientField 1) := by
      change C.d 2 1 ≫ eqToHom hX1 = _
      rw [rp2Six.discreteMorseChainComplex_d ℤ rp2SixGradientField 1,
        Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have h1 : e1 (S.f y) = rp2Six.morseBoundaryLinear ℤ rp2SixGradientField 1 (e2 y) :=
      congrArg (fun f ↦ f y) hEq
    rw [h1, morseBoundaryLinear_rp2Six_one_apply]
  let φ : LinearMap.ker S.g.hom →ₗ[ℤ] ZMod 2 :=
    { toFun := fun x ↦ (e1 x.1 rp2SixCrit1 : ZMod 2), map_add' := fun _ _ ↦ by simp,
      map_smul' := fun _ _ ↦ by simp }
  have hsurj : Function.Surjective φ := fun z ↦ by
    obtain ⟨r, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨⟨e1.symm (Finsupp.single rp2SixCrit1 r), by simp [hSg]⟩, by simp [φ]⟩
  have hker : S.moduleCatToCycles.range = LinearMap.ker φ := by
    ext x
    change (∃ y, S.moduleCatToCycles y = x) ↔ (e1 x.1 rp2SixCrit1 : ZMod 2) = 0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨e2 y rp2SixCrit2, ?_⟩
      change e1 (S.f y) rp2SixCrit1 = 2 * e2 y rp2SixCrit2
      rw [hSf_apply]; simp [mul_comm]
    · rintro ⟨k, hk⟩
      refine ⟨e2.symm (Finsupp.single rp2SixCrit2 k), Subtype.ext ?_⟩
      apply e1.injective; ext c; rw [rp2SixCrit1_eq c]
      change e1 (S.f (e2.symm (Finsupp.single rp2SixCrit2 k))) rp2SixCrit1 = e1 x.1 rp2SixCrit1
      rw [hSf_apply, e2.apply_symm_apply]; simp [hk, mul_comm]
  let ψ : (LinearMap.ker S.g.hom ⧸ S.moduleCatToCycles.range) →ₗ[ℤ] ZMod 2 :=
    Submodule.liftQ S.moduleCatToCycles.range φ (le_of_eq hker)
  have hψ_bij : Function.Bijective ψ := by
    refine ⟨?_, fun z ↦ let ⟨x, hx⟩ := hsurj z; ⟨Submodule.Quotient.mk x, hx⟩⟩
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.Quotient.mk_eq_zero, hker]
    exact hq
  exact ⟨eH.trans (LinearEquiv.ofBijective ψ hψ_bij)⟩

/-- Degree-$2$ integral Morse homology of $\mathbb{RP}^2_6$ vanishes (`IsZero`). -/
theorem rp2Six_morseHomology_int_two_isZero :
    IsZero ((rp2Six.discreteMorseChainComplex ℤ rp2SixGradientField).homology 2) := by
  let C := rp2Six.discreteMorseChainComplex ℤ rp2SixGradientField
  let S := C.sc' 3 2 1
  have hprev : (ComplexShape.down ℕ).prev 2 = 3 := ChainComplex.prev ℕ 2
  have hnext : (ComplexShape.down ℕ).next 2 = 1 := ChainComplex.next_nat 2
  have hX1 : S.X₃ = ModuleCat.of ℤ (rp2Six.MorseChain ℤ rp2SixGradientField 1) :=
    rp2Six.discreteMorseChainComplex_X ℤ rp2SixGradientField 1
  have hX2 : S.X₂ = ModuleCat.of ℤ (rp2Six.MorseChain ℤ rp2SixGradientField 2) :=
    rp2Six.discreteMorseChainComplex_X ℤ rp2SixGradientField 2
  let e1 : (S.X₃ : Type) ≃ₗ[ℤ] rp2Six.MorseChain ℤ rp2SixGradientField 1 :=
    (eqToIso hX1).toLinearEquiv
  let e2 : (S.X₂ : Type) ≃ₗ[ℤ] rp2Six.MorseChain ℤ rp2SixGradientField 2 :=
    (eqToIso hX2).toLinearEquiv
  have hmul : ∀ x : S.X₂,
      e1 (S.g x) = Finsupp.single rp2SixCrit1 (e2 x rp2SixCrit2 * 2) := fun x ↦ by
    have hEq : S.g ≫ eqToHom hX1 =
        eqToHom hX2 ≫ ModuleCat.ofHom (rp2Six.morseBoundaryLinear ℤ rp2SixGradientField 1) := by
      change C.d 2 1 ≫ eqToHom hX1 = _
      rw [rp2Six.discreteMorseChainComplex_d ℤ rp2SixGradientField 1,
        Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have h1 : e1 (S.g x) = rp2Six.morseBoundaryLinear ℤ rp2SixGradientField 1 (e2 x) :=
      congrArg (fun f ↦ f x) hEq
    rw [h1, morseBoundaryLinear_rp2Six_one_apply]
  have hker_sub : Subsingleton (LinearMap.ker S.g.hom) := by
    refine ⟨fun a b ↦ Subtype.ext (e2.injective ?_)⟩
    ext c; rw [rp2SixCrit2_eq c]
    have ha : e2 a.1 rp2SixCrit2 * 2 = 0 := by
      have := congrArg (fun f ↦ f rp2SixCrit1) (hmul a.1)
      have ha0 : S.g a.1 = 0 := a.2; rw [ha0, map_zero] at this; simpa using this.symm
    have hb : e2 b.1 rp2SixCrit2 * 2 = 0 := by
      have := congrArg (fun f ↦ f rp2SixCrit1) (hmul b.1)
      have hb0 : S.g b.1 = 0 := b.2; rw [hb0, map_zero] at this; simpa using this.symm
    omega
  have hq_sub : Subsingleton (LinearMap.ker S.g.hom ⧸ S.moduleCatToCycles.range) :=
    ⟨fun x y ↦ Quotient.inductionOn₂' x y fun a b ↦ congrArg _ (Subsingleton.elim a b)⟩
  let eH : (C.homology 2 : Type) ≃ₗ[ℤ] (LinearMap.ker S.g.hom ⧸ S.moduleCatToCycles.range) :=
    ((C.homologyIsoSc' 3 2 1 hprev hnext).trans S.moduleCatHomologyIso).toLinearEquiv
  have : Subsingleton (C.homology 2) := eH.toEquiv.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

private lemma rp2Six_morseComplex_d_zero (𝔽 : Type v) [DivisionRing 𝔽] :
    (rp2Six.discreteMorseChainComplex 𝔽 rp2SixGradientField).d 1 0 = 0 := by
  rw [rp2Six.discreteMorseChainComplex_d 𝔽 rp2SixGradientField 0,
    morseBoundaryLinear_rp2Six_zero 𝔽, ModuleCat.ofHom_zero, Limits.zero_comp, Limits.comp_zero]

private lemma rp2Six_morseComplex_d_two (𝔽 : Type v) [DivisionRing 𝔽] :
    (rp2Six.discreteMorseChainComplex 𝔽 rp2SixGradientField).d 3 2 = 0 := by
  have : IsEmpty (rp2Six.CriticalCell rp2SixGradientField 3) :=
    isEmpty_criticalCell_of_bound rp2SixGradientField (d := 3) (fun σ hσ ↦
      (by decide : ∀ s ∈ rp2SixFacesList, s.card ≤ 3) σ (mem_rp2Six_iff_mem_faces.mp hσ)) le_rfl
  have hsub : Subsingleton ((rp2Six.discreteMorseChainComplex 𝔽 rp2SixGradientField).X 3) := by
    rw [rp2Six.discreteMorseChainComplex_X 𝔽 rp2SixGradientField 3]; exact inferInstance
  ext x; rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- Over $\mathbb{Z}/2\mathbb{Z}$, all three Betti numbers of $\mathbb{RP}^2_6$ equal `1`
(attaining equality in the weak Morse inequalities). -/
theorem bettiNumber_rp2Six_zmod2 :
    rp2Six.bettiNumber (ZMod 2) 0 = 1 ∧
      rp2Six.bettiNumber (ZMod 2) 1 = 1 ∧
      rp2Six.bettiNumber (ZMod 2) 2 = 1 := by
  let C := rp2Six.discreteMorseChainComplex (ZMod 2) rp2SixGradientField
  have : ∀ i, Module.Finite (ZMod 2) (C.X i) :=
    instModuleFinite_discreteMorseChainComplex_X rp2Six (ZMod 2) rp2SixGradientField
  have hd1 : C.d 2 1 = 0 := by
    rw [rp2Six.discreteMorseChainComplex_d (ZMod 2) rp2SixGradientField 1]
    have hm1 : rp2Six.morseBoundaryLinear (ZMod 2) rp2SixGradientField 1 = 0 := by
      apply LinearMap.ext; intro x; rw [morseBoundaryLinear_rp2Six_one_apply]
      have h2 : (2 : ZMod 2) = 0 := by decide
      simp [h2]
    rw [hm1, ModuleCat.ofHom_zero, Limits.zero_comp, Limits.comp_zero]
  have hr0 := ChainComplex.boundaryRank_eq_zero_of_d_eq_zero (rp2Six_morseComplex_d_zero (ZMod 2))
  have hr1 := ChainComplex.boundaryRank_eq_zero_of_d_eq_zero hd1
  have hr2 := ChainComplex.boundaryRank_eq_zero_of_d_eq_zero (rp2Six_morseComplex_d_two (ZMod 2))
  have hc0 := ChainComplex.chainRank_zero C
  have hc1 := ChainComplex.chainRank_succ C 0
  have hc2 := ChainComplex.chainRank_succ C 1
  simp only [C, chainRank_discreteMorseChainComplex,
    bettiNumber_discreteMorseChainComplex] at hc0 hc1 hc2
  rw [criticalCount_rp2Six_zero] at hc0
  rw [criticalCount_rp2Six_one] at hc1
  rw [criticalCount_rp2Six_two] at hc2
  dsimp only [C] at hr0 hr1 hr2
  norm_num at hc1 hc2
  omega

/-- Over $\mathbb{Q}$, the Betti numbers of $\mathbb{RP}^2_6$ are $(1, 0, 0)$ (strict weak Morse
inequalities $b_1 < c_1$ and $b_2 < c_2$). -/
theorem bettiNumber_rp2Six_rat :
    rp2Six.bettiNumber ℚ 0 = 1 ∧
      rp2Six.bettiNumber ℚ 1 = 0 ∧
      rp2Six.bettiNumber ℚ 2 = 0 := by
  let C := rp2Six.discreteMorseChainComplex ℚ rp2SixGradientField
  have : ∀ i, Module.Finite ℚ (C.X i) :=
    instModuleFinite_discreteMorseChainComplex_X rp2Six ℚ rp2SixGradientField
  have hd1_ne : C.d 2 1 ≠ 0 := by
    intro h0
    have hX2 := rp2Six.discreteMorseChainComplex_X ℚ rp2SixGradientField 2
    have hX1 := rp2Six.discreteMorseChainComplex_X ℚ rp2SixGradientField 1
    have hEq := rp2Six.discreteMorseChainComplex_d ℚ rp2SixGradientField 1
    rw [h0] at hEq
    have hm1 : ModuleCat.ofHom (rp2Six.morseBoundaryLinear ℚ rp2SixGradientField 1) = 0 := by
      have h1 := congrArg (fun f ↦ eqToHom hX2.symm ≫ f ≫ eqToHom hX1) hEq.symm
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp, Category.comp_id, Limits.zero_comp, Limits.comp_zero] using h1
    have hval := congrArg (fun f ↦ f.hom (Finsupp.single rp2SixCrit2 1) rp2SixCrit1) hm1
    simp [morseBoundaryLinear_rp2Six_one_apply] at hval
  have hr0 := ChainComplex.boundaryRank_eq_zero_of_d_eq_zero (rp2Six_morseComplex_d_zero ℚ)
  have hr1_ge : 1 ≤ ChainComplex.boundaryRank ℚ C 1 :=
    (ChainComplex.one_le_boundaryRank_iff (C := C)).mpr hd1_ne
  have hr2 := ChainComplex.boundaryRank_eq_zero_of_d_eq_zero (rp2Six_morseComplex_d_two ℚ)
  have hc0 := ChainComplex.chainRank_zero C
  have hc1 := ChainComplex.chainRank_succ C 0
  have hc2 := ChainComplex.chainRank_succ C 1
  simp only [C, chainRank_discreteMorseChainComplex,
    bettiNumber_discreteMorseChainComplex] at hc0 hc1 hc2
  rw [criticalCount_rp2Six_zero] at hc0
  rw [criticalCount_rp2Six_one] at hc1
  rw [criticalCount_rp2Six_two] at hc2
  dsimp only [C] at hr0 hr1_ge hr2
  norm_num at hc1 hc2
  omega

end RP2Witness

end PaperLib.AlgebraicTopology.MorseBettiInequalities

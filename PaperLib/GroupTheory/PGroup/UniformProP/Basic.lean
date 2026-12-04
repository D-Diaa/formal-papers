module

public import PaperLib.GroupTheory.PGroup.PowerfulProP
public import TauCeti.Topology.Algebra.Group.Profinite.Rank

import Mathlib.FieldTheory.Finiteness
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Rank

/-!
# Uniform Pro-`p` Groups, Dimension, and Graded Layer Isomorphisms

This module introduces uniform pro-`p` groups, their dimension, their graded `p`-power
$\mathbb{F}_p$-linear layer isomorphisms, and the cardinalities of their graded layers and
lower `p`-series quotients:

- `IsUniformProP p G` (topological finite generation, `IsPowerfulProP p G`, and bijectivity of
  every graded $p$-power operator $\psi_k : \mathrm{gr}_k(G) \to \mathrm{gr}_{k+1}(G)$), together
  with invariance under topological group isomorphism (`isUniformProP_congr`) and the dimension
  `uniformDimension p G` ($\dim_{\mathbb{F}_p} \mathrm{gr}_0(G)$, identified with
  `topologicalGeneratorRankNat` in the profinite case).
- Graded layer $\mathbb{F}_p$-linear isomorphisms `IsUniformProP.gradedPowLinearEquiv` and
  `IsUniformProP.gradedPowIterLinearEquiv`, yielding equal layer ranks
  $\dim_{\mathbb{F}_p} \mathrm{gr}_k(G) = d(G)$.
- Profinite graded-layer cardinalities $|\mathrm{gr}_k(G)| = p^{d(G)}$, lower $p$-series indices
  $[G : \lambda_n(G)] = p^{n d(G)}$, and subquotient cardinalities
  $|\lambda_k(G) / \lambda_m(G)| = p^{(m - k) d(G)}$.

## Main declarations

- `PaperLib.IsUniformProP`, `PaperLib.isUniformProP_iff`, `PaperLib.isUniformProP_congr`: uniform
  pro-$p$ groups and invariance under topological group isomorphism.
- `PaperLib.uniformDimension`, `PaperLib.uniformDimension_congr`,
  `PaperLib.uniformDimension_eq_of_basis`,
  `PaperLib.IsUniformProP.uniformDimension_eq_topologicalGeneratorRankNat`: dimension of a uniform
  pro-$p$ group and identification with its topological generator rank.
- `PaperLib.IsUniformProP.gradedPowLinearEquiv`,
  `PaperLib.IsUniformProP.bijective_gradedPowIterLinear`,
  `PaperLib.IsUniformProP.gradedPowIterLinearEquiv`,
  `PaperLib.IsUniformProP.finrank_gradedPiece`,
  `PaperLib.IsUniformProP.natCard_gradedPiece`,
  `PaperLib.IsUniformProP.index_pLowerCentralSeries`,
  `PaperLib.IsUniformProP.natCard_quotient_pLowerCentralSeries`,
  `PaperLib.IsUniformProP.natCard_quotient_pLowerCentralSeries_subquotient`: $\mathbb{F}_p$-linear
  layer isomorphisms and quotient cardinalities.
-/

public section

namespace PaperLib

open Subgroup TauCeti
open scoped commutatorElement

/-! ### Uniform pro-`p` groups, dimension, and graded linear isomorphisms -/

section Defs

variable {p : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (p G) in
/-- A topological group $G$ is a **uniform pro-$p$ group** if it is topologically finitely
generated, powerful as a pro-$p$ group, and every graded $p$-power map
$\psi_k : \mathrm{gr}_k(G) \to \mathrm{gr}_{k+1}(G)$ ($k \ge 0$) is bijective. -/
def IsUniformProP : Prop :=
  IsTopologicallyFinitelyGenerated G ∧ IsPowerfulProP p G ∧
    ∀ k : ℕ, Function.Bijective (gradedPow p G k)

variable (p G) in
/-- Definitional equation for `PaperLib.IsUniformProP`. -/
theorem isUniformProP_def :
    IsUniformProP p G =
      (IsTopologicallyFinitelyGenerated G ∧ IsPowerfulProP p G ∧
        ∀ k : ℕ, Function.Bijective (gradedPow p G k)) := by
  rfl

/-- Characterization of `IsUniformProP p G` by topological finite generation, `IsPowerfulProP p G`,
and bijectivity of `gradedPow p G k` in all degrees $k \in \mathbb{N}$. -/
@[grind =]
theorem isUniformProP_iff :
    IsUniformProP p G ↔
      IsTopologicallyFinitelyGenerated G ∧ IsPowerfulProP p G ∧
        ∀ k : ℕ, Function.Bijective (gradedPow p G k) :=
  Iff.rfl

/-- Every uniform pro-$p$ group is topologically finitely generated. -/
theorem IsUniformProP.isTopologicallyFinitelyGenerated (hG : IsUniformProP p G) :
    IsTopologicallyFinitelyGenerated G :=
  hG.1

/-- Every uniform pro-$p$ group is a powerful pro-$p$ group. -/
theorem IsUniformProP.isPowerfulProP (hG : IsUniformProP p G) : IsPowerfulProP p G :=
  hG.2.1

/-- Every uniform pro-$p$ group is a pro-$p$ group. -/
theorem IsUniformProP.isProP (hG : IsUniformProP p G) : IsProP p G :=
  hG.isPowerfulProP.isProP

/-- In a uniform pro-$p$ group, the graded $p$-power operator is bijective in every degree. -/
theorem IsUniformProP.bijective_gradedPow (hG : IsUniformProP p G) (k : ℕ) :
    Function.Bijective (gradedPow p G k) :=
  hG.2.2 k

/-- In a uniform pro-$p$ group, the graded $p$-power operator is injective in every degree. -/
theorem IsUniformProP.injective_gradedPow (hG : IsUniformProP p G) (k : ℕ) :
    Function.Injective (gradedPow p G k) :=
  (hG.bijective_gradedPow k).1

/-- In a uniform pro-$p$ group, the graded $p$-power operator is surjective in every degree. -/
theorem IsUniformProP.surjective_gradedPow (hG : IsUniformProP p G) (k : ℕ) :
    Function.Surjective (gradedPow p G k) :=
  (hG.bijective_gradedPow k).2

/-- In a uniform pro-$p$ group, the iterated graded $p$-power operator
$\psi^k : \mathrm{gr}_0(G) \to \mathrm{gr}_k(G)$ is bijective for every $k \in \mathbb{N}$. -/
theorem IsUniformProP.bijective_gradedPowIter (hG : IsUniformProP p G) (k : ℕ) :
    Function.Bijective (gradedPowIter p G k) := by
  induction k with
  | zero =>
    have h0 : gradedPowIter p G 0 = id := funext gradedPowIter_zero
    rw [h0]
    exact Function.bijective_id
  | succ k ih =>
    have hs : gradedPowIter p G (k + 1) = gradedPow p G k ∘ gradedPowIter p G k :=
      funext (gradedPowIter_succ k)
    rw [hs]
    exact (hG.bijective_gradedPow k).comp ih

/-- A topological group isomorphism carries `IsUniformProP` from source to target. -/
theorem IsUniformProP.of_equiv {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (hG : IsUniformProP p G) (e : G ≃ₜ* H) : IsUniformProP p H := by
  refine isUniformProP_iff.mpr
    ⟨(isTopologicallyFinitelyGenerated_congr e).mp hG.isTopologicallyFinitelyGenerated,
      hG.isPowerfulProP.of_equiv e, fun k ↦ ?_⟩
  let φ : ∀ m, gradedPiece p G m ≃ gradedPiece p H m := fun m ↦
    { toFun := gradedMap p (e : G →* H) (map_continuous e) m
      invFun := gradedMap p (e.symm : H →* G) (map_continuous e.symm) m
      left_inv := gradedMap_symm_gradedMap e m
      right_inv := gradedMap_symm_gradedMap e.symm m }
  have hcomp : gradedPow p H k = ⇑(φ (k + 1)) ∘ gradedPow p G k ∘ ⇑(φ k).symm := by
    funext y
    change gradedPow p H k y =
      gradedMap p (e : G →* H) (map_continuous e) (k + 1)
        (gradedPow p G k ((φ k).symm y))
    rw [gradedMap_gradedPow]
    exact congrArg (gradedPow p H k) ((φ k).apply_symm_apply y).symm
  rw [hcomp]
  exact (φ (k + 1)).bijective.comp ((hG.bijective_gradedPow k).comp (φ k).symm.bijective)

/-- `IsUniformProP` is invariant under topological group isomorphism. -/
theorem isUniformProP_congr {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (e : G ≃ₜ* H) : IsUniformProP p G ↔ IsUniformProP p H :=
  ⟨fun hG ↦ hG.of_equiv e, fun hH ↦ hH.of_equiv e.symm⟩

variable (p G) in
/-- The **dimension** $d(G) = \dim_{\mathbb{Z}/p\mathbb{Z}}(\mathrm{gr}_0(G))$ of a topological
group $G$ at $p$. For a profinite topologically finitely generated pro-$p$ group with $p$ prime,
$\mathrm{gr}_0(G)$ is a finite-dimensional $\mathbb{F}_p$-vector space and `uniformDimension p G`
agrees with the minimal number of topological generators `topologicalGeneratorRankNat`. -/
noncomputable def uniformDimension : ℕ :=
  Module.finrank (ZMod p) (gradedPiece p G 0)

variable (p G) in
/-- Definitional equation for `PaperLib.uniformDimension`. -/
theorem uniformDimension_def :
    uniformDimension p G = Module.finrank (ZMod p) (gradedPiece p G 0) := by
  rfl

/-- `uniformDimension` is invariant under topological group isomorphism. -/
theorem uniformDimension_congr {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] (e : G ≃ₜ* H) : uniformDimension p G = uniformDimension p H := by
  let eAdd : gradedPiece p G 0 ≃+ gradedPiece p H 0 :=
    { gradedMap p (e : G →* H) (map_continuous e) 0 with
      invFun := gradedMap p (e.symm : H →* G) (map_continuous e.symm) 0
      left_inv := gradedMap_symm_gradedMap e 0
      right_inv := gradedMap_symm_gradedMap e.symm 0 }
  let eLin : gradedPiece p G 0 ≃ₗ[ZMod p] gradedPiece p H 0 :=
    { eAdd with
      map_smul' := fun c x ↦
        map_smul ((gradedMap p (e : G →* H) (map_continuous e) 0).toZModLinearMap p) c x }
  rw [uniformDimension_def, uniformDimension_def]
  exact eLin.finrank_eq

/-- Any $\mathbb{Z}/p\mathbb{Z}$-basis of $\mathrm{gr}_0(G)$ indexed by `Fin d` witnesses
`uniformDimension p G = d` (for prime $p$, so $\mathbb{Z}/p\mathbb{Z}$ is a field). -/
theorem uniformDimension_eq_of_basis [Fact p.Prime] {d : ℕ}
    (b : Module.Basis (Fin d) (ZMod p) (gradedPiece p G 0)) :
    uniformDimension p G = d := by
  rw [uniformDimension_def, Module.finrank_eq_card_basis b, Fintype.card_fin]

/-- In a uniform pro-$p$ topological group,
$[\lambda_k(G), \lambda_k(G)] \le \lambda_{k + \varepsilon_p}(G)$ for every $k \in \mathbb{N}$. -/
theorem IsUniformProP.commutator_pLowerCentralSeries_le (hG : IsUniformProP p G) (k : ℕ) :
    ⁅pLowerCentralSeries p G k, pLowerCentralSeries p G k⁆ ≤
      pLowerCentralSeries p G (k + powerfulExponent p) :=
  hG.isPowerfulProP.commutator_pLowerCentralSeries_le k

/-- Bijectivity of the bundled linear map `IsPowerfulProP.gradedPowLinear` in a uniform pro-$p$
group ($p$ prime). -/
theorem IsUniformProP.bijective_gradedPowLinear (hG : IsUniformProP p G) (hp : p.Prime) (k : ℕ) :
    Function.Bijective (hG.isPowerfulProP.gradedPowLinear hp k) := by
  have heq : ⇑(hG.isPowerfulProP.gradedPowLinear hp k) = gradedPow p G k :=
    funext (hG.isPowerfulProP.gradedPowLinear_apply hp k)
  rw [heq]
  exact hG.bijective_gradedPow k

/-- In a uniform pro-$p$ topological group with $p$ prime, the graded $p$-power operator
$\psi_k : \mathrm{gr}_k(G) \xrightarrow{\sim} \mathrm{gr}_{k+1}(G)$ as a
$\mathbb{Z}/p\mathbb{Z}$-linear isomorphism. -/
noncomputable def IsUniformProP.gradedPowLinearEquiv (hG : IsUniformProP p G) (hp : p.Prime)
    (k : ℕ) : gradedPiece p G k ≃ₗ[ZMod p] gradedPiece p G (k + 1) :=
  LinearEquiv.ofBijective (hG.isPowerfulProP.gradedPowLinear hp k)
    (hG.bijective_gradedPowLinear hp k)

/-- Definitional equation for `PaperLib.IsUniformProP.gradedPowLinearEquiv`. -/
theorem IsUniformProP.gradedPowLinearEquiv_def (hG : IsUniformProP p G) (hp : p.Prime) (k : ℕ) :
    hG.gradedPowLinearEquiv hp k =
      LinearEquiv.ofBijective (hG.isPowerfulProP.gradedPowLinear hp k)
        (hG.bijective_gradedPowLinear hp k) := by
  rfl

/-- Evaluation of `IsUniformProP.gradedPowLinearEquiv` agrees with `gradedPow`. -/
@[simp, grind =]
theorem IsUniformProP.gradedPowLinearEquiv_apply (hG : IsUniformProP p G) (hp : p.Prime) (k : ℕ)
    (x : gradedPiece p G k) :
    hG.gradedPowLinearEquiv hp k x = gradedPow p G k x := by
  rw [gradedPowLinearEquiv_def, LinearEquiv.ofBijective_apply,
    IsPowerfulProP.gradedPowLinear_apply]

/-- Bijectivity of the bundled linear map `IsPowerfulProP.gradedPowIterLinear` in a uniform pro-$p$
group ($p$ prime). -/
theorem IsUniformProP.bijective_gradedPowIterLinear (hG : IsUniformProP p G) (hp : p.Prime)
    (k : ℕ) : Function.Bijective (hG.isPowerfulProP.gradedPowIterLinear hp k) := by
  have heq : ⇑(hG.isPowerfulProP.gradedPowIterLinear hp k) = gradedPowIter p G k :=
    funext (hG.isPowerfulProP.gradedPowIterLinear_apply hp k)
  rw [heq]
  exact hG.bijective_gradedPowIter k

/-- In a uniform pro-$p$ topological group with $p$ prime, the iterated graded $p$-power operator
$\psi^k : \mathrm{gr}_0(G) \xrightarrow{\sim} \mathrm{gr}_k(G)$ as a
$\mathbb{Z}/p\mathbb{Z}$-linear isomorphism. -/
noncomputable def IsUniformProP.gradedPowIterLinearEquiv (hG : IsUniformProP p G) (hp : p.Prime)
    (k : ℕ) : gradedPiece p G 0 ≃ₗ[ZMod p] gradedPiece p G k :=
  LinearEquiv.ofBijective (hG.isPowerfulProP.gradedPowIterLinear hp k)
    (hG.bijective_gradedPowIterLinear hp k)

/-- Definitional equation for `PaperLib.IsUniformProP.gradedPowIterLinearEquiv`. -/
theorem IsUniformProP.gradedPowIterLinearEquiv_def (hG : IsUniformProP p G) (hp : p.Prime)
    (k : ℕ) :
    hG.gradedPowIterLinearEquiv hp k =
      LinearEquiv.ofBijective (hG.isPowerfulProP.gradedPowIterLinear hp k)
        (hG.bijective_gradedPowIterLinear hp k) := by
  rfl

/-- Evaluation of `IsUniformProP.gradedPowIterLinearEquiv` agrees with `gradedPowIter`. -/
@[simp, grind =]
theorem IsUniformProP.gradedPowIterLinearEquiv_apply (hG : IsUniformProP p G) (hp : p.Prime)
    (k : ℕ) (x : gradedPiece p G 0) :
    hG.gradedPowIterLinearEquiv hp k x = gradedPowIter p G k x := by
  rw [gradedPowIterLinearEquiv_def, LinearEquiv.ofBijective_apply,
    IsPowerfulProP.gradedPowIterLinear_apply]

/-- In a uniform pro-$p$ topological group with $p$ prime, every graded piece $\mathrm{gr}_k(G)$
has the same $\mathbb{Z}/p\mathbb{Z}$-rank `uniformDimension p G`. -/
theorem IsUniformProP.finrank_gradedPiece (hG : IsUniformProP p G) (hp : p.Prime) (k : ℕ) :
    Module.finrank (ZMod p) (gradedPiece p G k) = uniformDimension p G := by
  rw [uniformDimension_def]
  exact (hG.gradedPowIterLinearEquiv hp k).symm.finrank_eq

end Defs

/-! ### Profinite graded-layer cardinalities and quotient orders -/

section ProfiniteLayers

variable {p : ℕ} {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

/-- For a profinite uniform pro-$p$ group with $p$ prime, `uniformDimension p G` equals the minimal
number of topological generators `topologicalGeneratorRankNat`. -/
theorem IsUniformProP.uniformDimension_eq_topologicalGeneratorRankNat [Fact p.Prime]
    (hG : IsUniformProP p G) :
    uniformDimension p G =
      topologicalGeneratorRankNat G hG.isTopologicallyFinitelyGenerated := by
  rw [uniformDimension_def,
    hG.isProP.topologicalGeneratorRankNat_eq_finrank_quotient_proPFrattini
      hG.isTopologicallyFinitelyGenerated]
  let eAdd : gradedPiece p G 0 ≃+ Additive (G ⧸ proPFrattini p G) :=
    (gradedPieceZeroEquiv p G).trans
      (MulEquiv.toAdditive
        (QuotientGroup.quotientMulEquivOfEq
          (pLowerCentralSeries_one_eq_proPFrattini (Fact.out : p.Prime))))
  let eLin : gradedPiece p G 0 ≃ₗ[ZMod p] Additive (G ⧸ proPFrattini p G) :=
    { eAdd with
      map_smul' := fun c x ↦ map_smul (eAdd.toAddMonoidHom.toZModLinearMap p) c x }
  exact eLin.finrank_eq

/-- In a profinite uniform pro-$p$ group with $p$ prime, the lower $p$-series has trivial
intersection: $\bigcap_{k \ge 0} \lambda_k(G) = \{1\}$. -/
theorem IsUniformProP.iInf_pLowerCentralSeries_eq_bot (hG : IsUniformProP p G) (hp : p.Prime) :
    ⨅ k, pLowerCentralSeries p G k = ⊥ :=
  hG.isProP.iInf_pLowerCentralSeries_eq_bot hp

/-- In a profinite uniform pro-$p$ group with $p$ prime, every term $\lambda_k(G)$ of the lower
$p$-series is an open subgroup of $G$. -/
theorem IsUniformProP.isOpen_pLowerCentralSeries (hG : IsUniformProP p G) (hp : p.Prime)
    (k : ℕ) : IsOpen (pLowerCentralSeries p G k : Set G) :=
  hG.isTopologicallyFinitelyGenerated.isOpen_pLowerCentralSeries hp k

/-- In a profinite uniform pro-$p$ group of dimension $d = d(G)$ ($p$ prime), every graded piece
$\mathrm{gr}_k(G)$ has cardinality $p^d$. -/
theorem IsUniformProP.natCard_gradedPiece (hG : IsUniformProP p G) (hp : p.Prime) (k : ℕ) :
    Nat.card (gradedPiece p G k) = p ^ uniformDimension p G := by
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (gradedPiece p G k) :=
    hG.isTopologicallyFinitelyGenerated.finite_gradedPiece hp k
  rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := gradedPiece p G k), Nat.card_zmod,
    hG.finrank_gradedPiece hp k]

/-- In a profinite uniform pro-$p$ group of dimension $d = d(G)$ ($p$ prime), the index of
$\lambda_n(G)$ in $G$ is $p^{n d}$ for every $n \in \mathbb{N}$. -/
theorem IsUniformProP.index_pLowerCentralSeries (hG : IsUniformProP p G) (hp : p.Prime)
    (n : ℕ) :
    (pLowerCentralSeries p G n).index = p ^ (n * uniformDimension p G) := by
  induction n with
  | zero =>
    rw [pLowerCentralSeries_zero, Subgroup.index_top, zero_mul, pow_zero]
  | succ n ih =>
    have hrel :
        (pLowerCentralSeries p G (n + 1)).relIndex (pLowerCentralSeries p G n) =
          p ^ uniformDimension p G := by
      rw [Subgroup.relIndex, Subgroup.index_eq_card,
        Nat.card_congr Additive.ofMul]
      exact hG.natCard_gradedPiece hp n
    rw [← Subgroup.relIndex_mul_index (pLowerCentralSeries_succ_le n), hrel, ih, ← pow_add,
      Nat.succ_mul, add_comm]

/-- In a profinite uniform pro-$p$ group of dimension $d = d(G)$ ($p$ prime), the quotient
$G / \lambda_n(G)$ has cardinality $p^{n d}$ for every $n \in \mathbb{N}$. -/
theorem IsUniformProP.natCard_quotient_pLowerCentralSeries (hG : IsUniformProP p G)
    (hp : p.Prime) (n : ℕ) :
    Nat.card (G ⧸ pLowerCentralSeries p G n) = p ^ (n * uniformDimension p G) := by
  rw [← Subgroup.index_eq_card, hG.index_pLowerCentralSeries hp n]

/-- In a profinite uniform pro-$p$ group of dimension $d = d(G)$ ($p$ prime), for $k \le m$ the
subquotient $\lambda_k(G) / \lambda_m(G)$ has cardinality $p^{(m - k) d}$. -/
theorem IsUniformProP.natCard_quotient_pLowerCentralSeries_subquotient (hG : IsUniformProP p G)
    (hp : p.Prime) {k m : ℕ} (hkm : k ≤ m) :
    Nat.card (pLowerCentralSeries p G k ⧸
        (pLowerCentralSeries p G m).subgroupOf (pLowerCentralSeries p G k)) =
      p ^ ((m - k) * uniformDimension p G) := by
  have hmul := Subgroup.relIndex_mul_index (pLowerCentralSeries_antitone (p := p) (G := G) hkm)
  rw [Subgroup.relIndex, Subgroup.index_eq_card, hG.index_pLowerCentralSeries hp k,
    hG.index_pLowerCentralSeries hp m] at hmul
  have hexp : m * uniformDimension p G =
      (m - k) * uniformDimension p G + k * uniformDimension p G := by
    rw [← add_mul, Nat.sub_add_cancel hkm]
  rw [hexp, pow_add] at hmul
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos _) hmul

end ProfiniteLayers

end PaperLib

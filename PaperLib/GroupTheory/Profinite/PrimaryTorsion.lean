/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Profinite.PrimeToP
public import PaperLib.GroupTheory.Torsion.JannsenSaitoDivisible

import TauCeti.Topology.Algebra.Group.Profinite.ProP.ElementaryAbelian
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Torsion

/-!
# Primary Torsion Decomposition and Topologically Finitely Generated Abelian Quotients

This module develops primary decomposition and torsion structure for commutative profinite groups,
together with permanence of topological finite generation across products and finite-index
extensions, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Primary decomposition of commutative profinite groups**: for a prime `p` and a commutative
   profinite group `G`, the pro-`p` kernel `TauCeti.proPKernel p G` and the prime-to-`p` kernel
   `ProfiniteGrp.primeToPKernel p G` intersect trivially, and the canonical continuous homomorphism
   `G →ₜ* TauCeti.maximalProPQuotient p G × ProfiniteGrp.maximalPrimeToPQuotient p G` is a
   topological group isomorphism.
2. **Prime-to-`p` and `p`-primary torsion splitting**: supplementary API for
   `CommGroup.primeToPTorsion` and `CommGroup.primaryComponent`, element-order constraints in
   pro-prime-to-`p` and pro-`p` profinite groups, and canonical torsion splitting isomorphisms
   identifying `G{p}` with `(G^(p))_tors` and `G{p'}` with `(G^(p'))_tors`.
3. **Ribes–Zalesskii finiteness and topological finite generation permanence**: finiteness of every
   primary component `CommGroup.primaryComponent H l` of a topologically finitely generated
   commutative profinite group `H`, topological finite generation of `TauCeti.zHat`, closure under
   binary and finite products and finite-index continuous ranges, and positive/negative witnesses on
   `TauCeti.zHat × Multiplicative (ZMod 6)` and `ℕ → Multiplicative (ZMod p)`.

## Main definitions

* `CommGroup.profinitePrimaryDecompositionHom`: canonical continuous homomorphism
  `G →ₜ* TauCeti.maximalProPQuotient p G × ProfiniteGrp.maximalPrimeToPQuotient p G`.
* `CommGroup.profinitePrimaryDecompositionEquiv`: canonical topological group isomorphism
  `G ≃ₜ* TauCeti.maximalProPQuotient p G × ProfiniteGrp.maximalPrimeToPQuotient p G`.
* `CommGroup.primeToPTorsionEquivOfProd`, `CommGroup.primaryComponentEquivOfProd`: torsion
  splitting isomorphisms from a decomposition `G ≃* G_P × G_p`.
* `CommGroup.primaryComponentEquivTorsionMaximalProPQuotient`,
  `CommGroup.primeToPTorsionEquivTorsionMaximalPrimeToPQuotient`: canonical identifications of the
  `p`-primary and prime-to-`p` torsion of `G` with the torsion of its maximal pro-`p` and
  prime-to-`p` quotients.
* `TauCeti.zHat.instCommGroup`: commutative group instance on `TauCeti.zHat`.

## Main results

* `CommGroup.proPKernel_inf_primeToPKernel_eq_bot`,
  `CommGroup.profinitePrimaryDecompositionHom_bijective`: trivial kernel intersection and
  bijectivity of `CommGroup.profinitePrimaryDecompositionHom`.
* `CommGroup.primeToPTorsion_le_torsion`, `CommGroup.primeToPTorsion_zero_eq_bot`,
  `CommGroup.primaryComponent_disjoint_primeToPTorsion`, `CommGroup.map_primeToPTorsion`,
  `CommGroup.map_primaryComponent`: basic API for `CommGroup.primeToPTorsion` and
  `CommGroup.primaryComponent`.
* `ProfiniteGrp.IsPrimeToP.coprime_orderOf`,
  `TauCeti.IsProP.exists_pow_pow_eq_one_of_isOfFinOrder`,
  `ProfiniteGrp.IsPrimeToP.primeToPTorsion_eq_torsion`,
  `ProfiniteGrp.IsPrimeToP.primaryComponent_eq_bot`,
  `TauCeti.IsProP.primaryComponent_eq_torsion`, `TauCeti.IsProP.primeToPTorsion_eq_bot`:
  element-order and torsion-component characterizations in profinite prime-to-`p` and pro-`p`
  groups.
* `TauCeti.IsTopologicallyFinitelyGenerated.finite_primaryComponent`: finiteness of `l`-primary
  torsion in topologically finitely generated commutative profinite groups.
* `TauCeti.isTopologicallyFinitelyGenerated_zHat`,
  `TauCeti.isTopologicallyFinitelyGenerated_multiplicative_additive_zHat`,
  `TauCeti.IsTopologicallyFinitelyGenerated.prod`,
  `TauCeti.IsTopologicallyFinitelyGenerated.pi`,
  `TauCeti.isTopologicallyFinitelyGenerated_pi_zHat`,
  `TauCeti.isTopologicallyFinitelyGenerated_pi_multiplicative_additive_zHat`,
  `TauCeti.IsTopologicallyFinitelyGenerated.of_finiteIndex_range`,
  `TauCeti.isTopologicallyFinitelyGenerated_finite_primaryComponent_of_zHat_pow`:
  permanence of topological finite generation and finiteness of primary torsion on quotients of
  finite-index `ℤ̂^r`-extensions.
* `CommGroup.nontrivial_finite_primaryComponent_zHat_prod_zmod_six`,
  `CommGroup.infinite_primaryComponent_nat_pi_zmod`: positive and negative sharpness witnesses.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, 2nd ed., Ergebnisse der Mathematik und ihrer
  Grenzgebiete. 3. Folge 40, Springer-Verlag, Berlin, 2010, Theorem 4.3.5,
  `doi:10.1007/978-3-642-01642-4`, `ISBN 978-3-642-01641-7`.
* J. S. Wilson, *Profinite Groups*, London Mathematical Society Monographs, New Series 19,
  Clarendon Press, Oxford, 1998, `doi:10.1093/oso/9780198500827.001.0001`, `ISBN 0-19-850082-3`.
* L. Fuchs, *Infinite Abelian Groups*, Academic Press, New York, 1970.

## Tags

profinite group, primary decomposition, pro-p group, prime-to-p torsion, topological finite
generation
-/

public section

open TauCeti ProfiniteGrp

universe u v w

/-! ### 1. Commutative Profinite $p$ / $p'$ Product Decomposition -/

namespace CommGroup

section FiniteDecomposition

private theorem isPGroup_quotient_ker_pow_ordCompl {Q : Type u} [CommGroup Q] (p : ℕ) :
    IsPGroup p (Q ⧸ (powMonoidHom (α := Q) (ordCompl[p] (Nat.card Q))).ker) := by
  let m := ordCompl[p] (Nat.card Q)
  let f : Q →* Q := powMonoidHom m
  refine IsPGroup.of_equiv ?_ (QuotientGroup.quotientKerEquivRange f).symm
  rintro ⟨_, q, rfl⟩
  refine ⟨(Nat.card Q).factorization p, Subtype.ext ?_⟩
  change (q ^ m) ^ p ^ (Nat.card Q).factorization p = 1
  rw [← pow_mul, mul_comm, Nat.ordProj_mul_ordCompl_eq_self, pow_card_eq_one']

private theorem coprime_card_quotient_ker_pow_ordProj {Q : Type u} [CommGroup Q] [Finite Q]
    (p : ℕ) [hp : Fact p.Prime] :
    Nat.Coprime (Nat.card (Q ⧸ (powMonoidHom (α := Q) (ordProj[p] (Nat.card Q))).ker)) p := by
  let pa := ordProj[p] (Nat.card Q)
  let m := ordCompl[p] (Nat.card Q)
  let f : Q →* Q := powMonoidHom pa
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
  refine (hp.out.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
  have : Fintype f.range := Fintype.ofFinite f.range
  rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨⟨_, q, rfl⟩, hord⟩ := exists_prime_orderOf_dvd_card p hdvd
  have hqm : (⟨q ^ pa, q, rfl⟩ : f.range) ^ m = 1 := by
    apply Subtype.ext
    change (q ^ pa) ^ m = 1
    rw [← pow_mul, Nat.ordProj_mul_ordCompl_eq_self, pow_card_eq_one']
  have hdvd_m : p ∣ m := hord ▸ orderOf_dvd_of_pow_eq_one hqm
  exact (hp.out.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hp.out Nat.card_pos.ne')) hdvd_m

private theorem eq_one_of_pow_eq_one_of_coprime {G : Type*} [Group G] {a b : ℕ}
    (hcop : Nat.Coprime a b) {g : G} (ha : g ^ a = 1) (hb : g ^ b = 1) : g = 1 :=
  orderOf_eq_one_iff.mp <|
    Nat.eq_one_of_dvd_coprimes hcop (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb)

private theorem bezout_quotient_prod_surjective {G : Type*} [CommGroup G]
    (U₁ U₂ : Subgroup G) [U₁.Normal] [U₂.Normal] {a b : ℕ} (hcop : Nat.Coprime a b)
    (h₁ : ∀ g : G, (g : G ⧸ U₁) ^ a = 1) (h₂ : ∀ g : G, (g : G ⧸ U₂) ^ b = 1) :
    Function.Surjective ((QuotientGroup.mk' U₁).prod (QuotientGroup.mk' U₂)) := by
  rintro ⟨q₁, q₂⟩
  obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  have hbez : (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b = 1 := by
    simpa [hcop.gcd_eq_one] using (Nat.gcd_eq_gcd_ab a b).symm
  let u : ℤ := Nat.gcdA a b
  let v : ℤ := Nat.gcdB a b
  refine ⟨x₁ ^ ((b : ℤ) * v) * x₂ ^ ((a : ℤ) * u), Prod.ext ?_ ?_⟩
  · change ((x₁ ^ ((b : ℤ) * v) * x₂ ^ ((a : ℤ) * u) : G) : G ⧸ U₁) = (x₁ : G ⧸ U₁)
    have hx₂ : ((x₂ : G ⧸ U₁) ^ (a : ℤ)) = 1 := by rw [zpow_natCast, h₁]
    have hx₁ : ((x₁ : G ⧸ U₁) ^ (a : ℤ)) = 1 := by rw [zpow_natCast, h₁]
    have hbv : (b : ℤ) * v = 1 - (a : ℤ) * u := by linarith
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_zpow, QuotientGroup.mk_zpow, zpow_mul _ (a : ℤ) u,
      hx₂, one_zpow, mul_one, hbv, zpow_sub, zpow_one, zpow_mul, hx₁, one_zpow, inv_one, mul_one]
  · change ((x₁ ^ ((b : ℤ) * v) * x₂ ^ ((a : ℤ) * u) : G) : G ⧸ U₂) = (x₂ : G ⧸ U₂)
    have hx₁ : ((x₁ : G ⧸ U₂) ^ (b : ℤ)) = 1 := by rw [zpow_natCast, h₂]
    have hx₂ : ((x₂ : G ⧸ U₂) ^ (b : ℤ)) = 1 := by rw [zpow_natCast, h₂]
    have hau : (a : ℤ) * u = 1 - (b : ℤ) * v := by linarith
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_zpow, QuotientGroup.mk_zpow, zpow_mul _ (b : ℤ) v,
      hx₁, one_zpow, one_mul, hau, zpow_sub, zpow_one, zpow_mul, hx₂, one_zpow, inv_one, mul_one]

end FiniteDecomposition

section DecompositionHom

variable (p : ℕ) (G : Type u) [Group G] [TopologicalSpace G]

/-- Canonical continuous homomorphism from `G` into the product of its maximal pro-`p` quotient
and its maximal prime-to-`p` quotient. -/
@[expose] def profinitePrimaryDecompositionHom :
    G →ₜ* TauCeti.maximalProPQuotient p G × ProfiniteGrp.maximalPrimeToPQuotient p G where
  toMonoidHom := (TauCeti.maximalProPQuotient.mk p G).prod
    (ProfiniteGrp.maximalPrimeToPQuotient.mk p G)
  continuous_toFun := (TauCeti.maximalProPQuotient.continuous_mk p G).prodMk
    (ProfiniteGrp.maximalPrimeToPQuotient.continuous_mk p G)

/-- Unfolding of the underlying monoid homomorphism of
`CommGroup.profinitePrimaryDecompositionHom`. -/
theorem profinitePrimaryDecompositionHom_def :
    (profinitePrimaryDecompositionHom p G).toMonoidHom =
      (TauCeti.maximalProPQuotient.mk p G).prod
        (ProfiniteGrp.maximalPrimeToPQuotient.mk p G) := rfl

/-- Evaluation of `CommGroup.profinitePrimaryDecompositionHom` on `g : G`. -/
@[simp, grind =]
theorem profinitePrimaryDecompositionHom_apply (g : G) :
    profinitePrimaryDecompositionHom p G g =
      (TauCeti.maximalProPQuotient.mk p G g, ProfiniteGrp.maximalPrimeToPQuotient.mk p G g) := rfl

end DecompositionHom

section ProfiniteDecomposition

variable (p : ℕ) [hp : Fact p.Prime] (G : Type u) [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- In a commutative profinite group `G` and for a prime `p`, the pro-`p` kernel and the
prime-to-`p` kernel intersect trivially. -/
theorem proPKernel_inf_primeToPKernel_eq_bot :
    TauCeti.proPKernel p G ⊓ ProfiniteGrp.primeToPKernel p G = ⊥ := by
  refine eq_bot_iff.mpr fun g ⟨hgP, hgP'⟩ ↦ Subgroup.mem_bot.mpr ?_
  refine Subgroup.eq_one_of_mem_iInf_openNormalSubgroup fun U ↦ ?_
  let Q := G ⧸ U.toSubgroup
  let π : G →* Q := QuotientGroup.mk' U.toSubgroup
  have hπcont : Continuous π := QuotientGroup.continuous_mk
  let Kp : Subgroup Q := (powMonoidHom (α := Q) (ordProj[p] (Nat.card Q))).ker
  let Kp' : Subgroup Q := (powMonoidHom (α := Q) (ordCompl[p] (Nat.card Q))).ker
  let V₁ : OpenNormalSubgroup G :=
    ⟨⟨Kp'.comap π, (isOpen_discrete (Kp' : Set Q)).preimage hπcont⟩, inferInstance⟩
  let V₂ : OpenNormalSubgroup G :=
    ⟨⟨Kp.comap π, (isOpen_discrete (Kp : Set Q)).preimage hπcont⟩, inferInstance⟩
  have hV₁ : IsPGroup p (G ⧸ V₁.toSubgroup) :=
    (isPGroup_quotient_ker_pow_ordCompl (Q := Q) p).quotient_comap π
  have heq₂ : G ⧸ V₂.toSubgroup ≃* Q ⧸ Kp :=
    (QuotientGroup.quotientMulEquivOfEq (by ext x; simp [V₂, Kp, π])).trans
      (QuotientGroup.quotientKerEquivOfSurjective ((QuotientGroup.mk' Kp).comp π)
        ((QuotientGroup.mk'_surjective Kp).comp (QuotientGroup.mk'_surjective U.toSubgroup)))
  have hV₂fin : Finite (G ⧸ V₂.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ V₂.isOpen
  have hV₂cop : Nat.Coprime (Nat.card (G ⧸ V₂.toSubgroup)) p := by
    rw [Nat.card_congr heq₂.toEquiv]
    exact coprime_card_quotient_ker_pow_ordProj (Q := Q) p
  have hg₁ : (π g) ^ ordCompl[p] (Nat.card Q) = 1 := mem_proPKernel_iff.mp hgP V₁ hV₁
  have hg₂ : (π g) ^ ordProj[p] (Nat.card Q) = 1 :=
    ProfiniteGrp.mem_primeToPKernel_iff.mp hgP' V₂ hV₂fin (Or.inr hV₂cop)
  have hcop : Nat.Coprime (ordProj[p] (Nat.card Q)) (ordCompl[p] (Nat.card Q)) :=
    (Nat.coprime_ordCompl hp.out Nat.card_pos.ne').pow_left _
  exact (QuotientGroup.eq_one_iff g).mp (eq_one_of_pow_eq_one_of_coprime hcop hg₂ hg₁)

/-- The canonical map `G → G^{(p)} × G^{(p')}` of a commutative profinite group is bijective. -/
theorem profinitePrimaryDecompositionHom_bijective :
    Function.Bijective (profinitePrimaryDecompositionHom p G) := by
  refine ⟨?_, ?_⟩
  -- Step 1: Injectivity from `proPKernel ⊓ primeToPKernel = ⊥`.
  · change Function.Injective (profinitePrimaryDecompositionHom p G).toMonoidHom
    rw [← MonoidHom.ker_eq_bot_iff, profinitePrimaryDecompositionHom_def, MonoidHom.ker_prod,
      QuotientGroup.ker_mk', QuotientGroup.ker_mk']
    exact proPKernel_inf_primeToPKernel_eq_bot p G
  -- Step 2: Surjectivity via finite discrete quotients and Bézout lifting.
  · refine TauCeti.surjective_of_forall_surjective_mk'_comp
      (φ := (profinitePrimaryDecompositionHom p G).toMonoidHom)
      (profinitePrimaryDecompositionHom p G).continuous fun W ↦ ?_
    let W₁ := OpenNormalSubgroup.comap W
      (ContinuousMonoidHom.inl (TauCeti.maximalProPQuotient p G)
        (ProfiniteGrp.maximalPrimeToPQuotient p G)).toMonoidHom
      (ContinuousMonoidHom.inl _ _).continuous
    let W₂ := OpenNormalSubgroup.comap W
      (ContinuousMonoidHom.inr (TauCeti.maximalProPQuotient p G)
        (ProfiniteGrp.maximalPrimeToPQuotient p G)).toMonoidHom
      (ContinuousMonoidHom.inr _ _).continuous
    have hWle : W₁.toSubgroup.prod W₂.toSubgroup ≤ W.toSubgroup :=
      Subgroup.prod_le_iff.mpr
        ⟨Subgroup.map_le_iff_le_comap.mpr fun _ hx ↦ by simpa [W₁] using hx,
         Subgroup.map_le_iff_le_comap.mpr fun _ hy ↦ by simpa [W₂] using hy⟩
    let U₁ := OpenNormalSubgroup.comap W₁ (TauCeti.maximalProPQuotient.mk p G)
      (TauCeti.maximalProPQuotient.continuous_mk p G)
    let U₂ := OpenNormalSubgroup.comap W₂ (ProfiniteGrp.maximalPrimeToPQuotient.mk p G)
      (ProfiniteGrp.maximalPrimeToPQuotient.continuous_mk p G)
    have hU₁P : IsPGroup p (G ⧸ U₁.toSubgroup) :=
      (TauCeti.isProP_iff.mp (TauCeti.isProP_maximalProPQuotient (p := p) (G := G))
        W₁).quotient_comap _
    obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hU₁P
    let q₂ : G →* ProfiniteGrp.maximalPrimeToPQuotient p G ⧸ W₂.toSubgroup :=
      (QuotientGroup.mk' W₂.toSubgroup).comp (ProfiniteGrp.maximalPrimeToPQuotient.mk p G)
    have hq₂surj : Function.Surjective q₂ :=
      (QuotientGroup.mk'_surjective W₂.toSubgroup).comp
        (ProfiniteGrp.maximalPrimeToPQuotient.mk_surjective p G)
    have hker₂ : q₂.ker = U₂.toSubgroup := by ext x; simp [q₂, U₂]
    have hcard₂ : Nat.card (G ⧸ U₂.toSubgroup) =
        Nat.card (ProfiniteGrp.maximalPrimeToPQuotient p G ⧸ W₂.toSubgroup) := by
      rw [← hker₂]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q₂ hq₂surj).toEquiv
    have hW₂cop : Nat.Coprime (Nat.card (G ⧸ U₂.toSubgroup)) p := by
      rw [hcard₂]
      exact ((ProfiniteGrp.isPrimeToP_iff.mp
        (ProfiniteGrp.isPrimeToP_maximalPrimeToPQuotient (p := p) (G := G)) W₂).2).resolve_left
        hp.out.ne_zero
    have hcop : Nat.Coprime (p ^ b) (Nat.card (G ⧸ U₂.toSubgroup)) := (hW₂cop.symm).pow_left b
    have hsurjU : Function.Surjective
        ((QuotientGroup.mk' U₁.toSubgroup).prod (QuotientGroup.mk' U₂.toSubgroup)) :=
      bezout_quotient_prod_surjective U₁.toSubgroup U₂.toSubgroup hcop
        (fun g ↦ by rw [← hb]; exact pow_card_eq_one')
        (fun _ ↦ pow_card_eq_one')
    intro z
    obtain ⟨⟨w₁, w₂⟩, rfl⟩ := QuotientGroup.mk_surjective z
    obtain ⟨x₁, rfl⟩ := TauCeti.maximalProPQuotient.mk_surjective p G w₁
    obtain ⟨x₂, rfl⟩ := ProfiniteGrp.maximalPrimeToPQuotient.mk_surjective p G w₂
    obtain ⟨g, hg⟩ := hsurjU (QuotientGroup.mk x₁, QuotientGroup.mk x₂)
    refine ⟨g, ?_⟩
    have hgU₁ : g⁻¹ * x₁ ∈ U₁.toSubgroup := QuotientGroup.eq.mp (Prod.mk.inj hg).1
    have hgU₂ : g⁻¹ * x₂ ∈ U₂.toSubgroup := QuotientGroup.eq.mp (Prod.mk.inj hg).2
    have hgW₁ : (TauCeti.maximalProPQuotient.mk p G g)⁻¹ *
        TauCeti.maximalProPQuotient.mk p G x₁ ∈ W₁.toSubgroup := by
      simpa [U₁] using hgU₁
    have hgW₂ : (ProfiniteGrp.maximalPrimeToPQuotient.mk p G g)⁻¹ *
        ProfiniteGrp.maximalPrimeToPQuotient.mk p G x₂ ∈ W₂.toSubgroup := by
      simpa [U₂] using hgU₂
    change QuotientGroup.mk (profinitePrimaryDecompositionHom p G g) =
      QuotientGroup.mk (TauCeti.maximalProPQuotient.mk p G x₁,
        ProfiniteGrp.maximalPrimeToPQuotient.mk p G x₂)
    exact QuotientGroup.eq.mpr (hWle ⟨hgW₁, hgW₂⟩)

/-- **Primary decomposition of a commutative profinite group**: for a prime `p`, `G` is
canonically topologically isomorphic to the product of its maximal pro-`p` quotient and its
maximal prime-to-`p` quotient. -/
@[expose] noncomputable def profinitePrimaryDecompositionEquiv :
    G ≃ₜ* TauCeti.maximalProPQuotient p G × ProfiniteGrp.maximalPrimeToPQuotient p G :=
  let e := MulEquiv.ofBijective (profinitePrimaryDecompositionHom p G).toMonoidHom
    (profinitePrimaryDecompositionHom_bijective p G)
  ContinuousMulEquiv.mk e (profinitePrimaryDecompositionHom p G).continuous
    ((profinitePrimaryDecompositionHom p G).continuous.continuous_symm_of_equiv_compact_to_t2
      (f := e.toEquiv))

/-- Evaluation of `CommGroup.profinitePrimaryDecompositionEquiv` on `g : G`. -/
@[simp, grind =]
theorem profinitePrimaryDecompositionEquiv_apply (g : G) :
    profinitePrimaryDecompositionEquiv p G g =
      (TauCeti.maximalProPQuotient.mk p G g, ProfiniteGrp.maximalPrimeToPQuotient.mk p G g) := rfl

/-- The underlying continuous homomorphism of `CommGroup.profinitePrimaryDecompositionEquiv`
equals `CommGroup.profinitePrimaryDecompositionHom`. -/
@[simp]
theorem profinitePrimaryDecompositionEquiv_toContinuousMonoidHom :
    (profinitePrimaryDecompositionEquiv p G :
      G →ₜ* TauCeti.maximalProPQuotient p G × ProfiniteGrp.maximalPrimeToPQuotient p G) =
      profinitePrimaryDecompositionHom p G := by
  ext g <;> rfl

/-- For a prime `p` and commutative profinite group `G`, the maximal pro-`p` quotient projection
of `(profinitePrimaryDecompositionEquiv p G).symm x` equals `x.1`. -/
@[grind =]
theorem mk_profinitePrimaryDecompositionEquiv_symm_fst
    (x : TauCeti.maximalProPQuotient p G × ProfiniteGrp.maximalPrimeToPQuotient p G) :
    TauCeti.maximalProPQuotient.mk p G ((profinitePrimaryDecompositionEquiv p G).symm x) = x.1 :=
  congrArg Prod.fst ((profinitePrimaryDecompositionEquiv p G).apply_symm_apply x)

/-- For a prime `p` and commutative profinite group `G`, the maximal prime-to-`p` quotient
projection of `(profinitePrimaryDecompositionEquiv p G).symm x` equals `x.2`. -/
@[grind =]
theorem mk_profinitePrimaryDecompositionEquiv_symm_snd
    (x : TauCeti.maximalProPQuotient p G × ProfiniteGrp.maximalPrimeToPQuotient p G) :
    ProfiniteGrp.maximalPrimeToPQuotient.mk p G
      ((profinitePrimaryDecompositionEquiv p G).symm x) = x.2 :=
  congrArg Prod.snd ((profinitePrimaryDecompositionEquiv p G).apply_symm_apply x)

end ProfiniteDecomposition

end CommGroup

/-! ### 2. Prime-to-$p$ Torsion and Torsion in Pro-$p$ / Pro-$p'$ Groups -/

namespace CommGroup

section PrimeToPTorsion

variable {G : Type*} [CommGroup G] {p : ℕ}

/-- Every prime-to-`p` torsion element is a torsion element. -/
theorem primeToPTorsion_le_torsion : primeToPTorsion G p ≤ torsion G :=
  fun g hg ↦ (CommGroup.mem_torsion g).mpr (mem_primeToPTorsion_iff.mp hg).1

/-- At `p = 0`, the prime-to-`0` torsion subgroup is trivial (`Nat.Coprime n 0 ↔ n = 1`). -/
@[simp]
theorem primeToPTorsion_zero_eq_bot : primeToPTorsion G 0 = ⊥ := by
  ext g
  refine ⟨fun hg ↦ Subgroup.mem_bot.mpr
      (orderOf_eq_one_iff.mp ((Nat.coprime_zero_right _).mp (mem_primeToPTorsion_iff.mp hg).2)),
    fun hg ↦ ?_⟩
  rw [Subgroup.mem_bot.mp hg]
  exact one_mem _

/-- For a prime `p`, the `p`-primary torsion component and the prime-to-`p` torsion subgroup
intersect trivially. -/
theorem primaryComponent_disjoint_primeToPTorsion [hp : Fact p.Prime] :
    Disjoint (primaryComponent G p) (primeToPTorsion G p) := by
  refine Subgroup.disjoint_def.mpr fun {g} hgP hgP' ↦ ?_
  obtain ⟨k, hk⟩ := (mem_primaryComponent_iff_orderOf (p := p)).mp hgP
  have hcop := (mem_primeToPTorsion_iff.mp hgP').2
  rw [hk] at hcop
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact orderOf_eq_one_iff.mp (by simpa using hk)
  · exfalso
    exact hp.out.not_dvd_one
      (Nat.dvd_gcd (dvd_pow_self p hkpos.ne') dvd_rfl |>.trans (by rw [hcop]))

/-- Group isomorphisms transport `primeToPTorsion` to `primeToPTorsion`. -/
theorem map_primeToPTorsion {H : Type*} [CommGroup H] (e : G ≃* H) (p : ℕ) :
    (primeToPTorsion G p).map e.toMonoidHom = primeToPTorsion H p := by
  ext h
  refine ⟨?_, fun hh ↦ ⟨e.symm h, ?_, e.apply_symm_apply h⟩⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨hfin, hcop⟩ := mem_primeToPTorsion_iff.mp hg
    exact mem_primeToPTorsion_iff.mpr
      ⟨e.toMonoidHom.isOfFinOrder hfin, by simpa [MulEquiv.orderOf_eq] using hcop⟩
  · obtain ⟨hfin, hcop⟩ := mem_primeToPTorsion_iff.mp hh
    exact mem_primeToPTorsion_iff.mpr
      ⟨e.symm.toMonoidHom.isOfFinOrder hfin, by simpa [MulEquiv.orderOf_eq] using hcop⟩

/-- Group isomorphisms transport `primaryComponent` to `primaryComponent`. -/
theorem map_primaryComponent {H : Type*} [CommGroup H] (e : G ≃* H) (p : ℕ) :
    (primaryComponent G p).map e.toMonoidHom = primaryComponent H p := by
  ext h
  refine ⟨?_, fun hh ↦ ⟨e.symm h, ?_, e.apply_symm_apply h⟩⟩
  · rintro ⟨g, ⟨k, hk⟩, rfl⟩
    exact ⟨k, by rw [← map_pow, hk, map_one]⟩
  · obtain ⟨k, hk⟩ := hh
    exact ⟨k, by rw [← map_pow, hk, map_one]⟩

end PrimeToPTorsion

end CommGroup

section ProfiniteElementOrders

private theorem exists_openNormalSubgroup_disjoint_zpowers {H : Type u} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
    {h : H} (hfin : IsOfFinOrder h) :
    ∃ U : OpenNormalSubgroup H, Disjoint (Subgroup.zpowers h) U.toSubgroup := by
  classical
  have hSfin : Finite (Subgroup.zpowers h) := hfin.finite_zpowers
  let S : Set H := {x : H | x ∈ Subgroup.zpowers h ∧ x ≠ 1}
  have hfinS : S.Finite := ((Set.finite_coe_iff.mp hSfin).subset fun _ hx ↦ hx.1)
  have hex : ∀ x : S, ∃ V : OpenNormalSubgroup H, x.1 ∉ V.toSubgroup := fun x ↦ by
    by_contra! hall
    exact x.2.2 (Subgroup.eq_one_of_mem_iInf_openNormalSubgroup hall)
  choose V hV using hex
  have : Fintype S := hfinS.fintype
  let U : OpenNormalSubgroup H := Finset.univ.inf V
  refine ⟨U, Subgroup.disjoint_def.mpr fun {x} hxZ hxU ↦ ?_⟩
  by_contra hx1
  let xs : S := ⟨x, hxZ, hx1⟩
  have hle : U ≤ V xs := Finset.inf_le (Finset.mem_univ xs)
  exact hV xs (hle hxU)

private theorem orderOf_dvd_card_openNormalSubgroup_of_disjoint {H : Type u} [Group H]
    [TopologicalSpace H] {h : H} (hfin : IsOfFinOrder h) {U : OpenNormalSubgroup H}
    (hdisj : Disjoint (Subgroup.zpowers h) U.toSubgroup) :
    orderOf h ∣ Nat.card (H ⧸ U.toSubgroup) := by
  let f : Subgroup.zpowers h →* H ⧸ U.toSubgroup :=
    (QuotientGroup.mk' U.toSubgroup).domRestrict (Subgroup.zpowers h)
  have hfinj : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff]
    refine eq_bot_iff.mpr fun z hfz ↦ Subgroup.mem_bot.mpr (Subtype.ext ?_)
    have hzU : z.1 ∈ U.toSubgroup := (QuotientGroup.eq_one_iff z.1).mp hfz
    exact Subgroup.disjoint_def.mp hdisj z.2 hzU
  have : Finite (Subgroup.zpowers h) := hfin.finite_zpowers
  have hcard_eq : Nat.card (Subgroup.zpowers h) = Nat.card f.range :=
    Nat.card_congr (Equiv.ofInjective f hfinj)
  have hdvd : Nat.card (Subgroup.zpowers h) ∣ Nat.card (H ⧸ U.toSubgroup) := by
    rw [hcard_eq]
    exact Subgroup.card_subgroup_dvd_card f.range
  rwa [Nat.card_zpowers] at hdvd

/-- In a profinite prime-to-`p` group (`p ≠ 0`), every element of finite order has order coprime
to `p`. -/
theorem ProfiniteGrp.IsPrimeToP.coprime_orderOf {p : ℕ} {H : Type u} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
    (hH : ProfiniteGrp.IsPrimeToP p H) (hp : p ≠ 0) {h : H} (hfin : IsOfFinOrder h) :
    Nat.Coprime (orderOf h) p := by
  obtain ⟨U, hdisj⟩ := exists_openNormalSubgroup_disjoint_zpowers hfin
  have hcop := ((ProfiniteGrp.isPrimeToP_iff.mp hH U).2).resolve_left hp
  exact hcop.coprime_dvd_left (orderOf_dvd_card_openNormalSubgroup_of_disjoint hfin hdisj)

/-- In a profinite pro-`p` group (`p` prime), every element of finite order has `p`-power order. -/
theorem TauCeti.IsProP.exists_pow_pow_eq_one_of_isOfFinOrder {p : ℕ} [Fact p.Prime]
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [TotallyDisconnectedSpace H] (hH : TauCeti.IsProP p H) {h : H} (hfin : IsOfFinOrder h) :
    ∃ k : ℕ, h ^ (p ^ k) = 1 := by
  obtain ⟨U, hdisj⟩ := exists_openNormalSubgroup_disjoint_zpowers hfin
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (TauCeti.isProP_iff.mp hH U)
  have hdvd : orderOf h ∣ p ^ k :=
    hk ▸ orderOf_dvd_card_openNormalSubgroup_of_disjoint hfin hdisj
  exact ⟨k, orderOf_dvd_iff_pow_eq_one.mp hdvd⟩

/-- In a commutative profinite prime-to-`p` group (`p ≠ 0`), the prime-to-`p` torsion subgroup
coincides with the full torsion subgroup. -/
theorem ProfiniteGrp.IsPrimeToP.primeToPTorsion_eq_torsion {p : ℕ} {H : Type u} [CommGroup H]
    [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H]
    (hH : ProfiniteGrp.IsPrimeToP p H) (hp : p ≠ 0) :
    CommGroup.primeToPTorsion H p = CommGroup.torsion H := by
  refine le_antisymm CommGroup.primeToPTorsion_le_torsion fun h hh ↦ ?_
  have hfin : IsOfFinOrder h := (CommGroup.mem_torsion h).mp hh
  exact CommGroup.mem_primeToPTorsion_iff.mpr ⟨hfin, hH.coprime_orderOf hp hfin⟩

/-- In a commutative profinite prime-to-`p` group (`p` prime), the `p`-primary torsion component
is trivial. -/
theorem ProfiniteGrp.IsPrimeToP.primaryComponent_eq_bot {p : ℕ} [hp : Fact p.Prime]
    {H : Type u} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [TotallyDisconnectedSpace H] (hH : ProfiniteGrp.IsPrimeToP p H) :
    CommGroup.primaryComponent H p = ⊥ := by
  refine eq_bot_iff.mpr fun h hh ↦ Subgroup.mem_bot.mpr ?_
  have hfin : IsOfFinOrder h := by
    obtain ⟨n, hn⟩ := (CommGroup.mem_primaryComponent_iff_orderOf (p := p)).mp hh
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ n, pow_pos hp.out.pos n,
      by rw [← hn, pow_orderOf_eq_one]⟩
  have hP' : h ∈ CommGroup.primeToPTorsion H p :=
    CommGroup.mem_primeToPTorsion_iff.mpr ⟨hfin, hH.coprime_orderOf hp.out.ne_zero hfin⟩
  exact Subgroup.disjoint_def.mp (CommGroup.primaryComponent_disjoint_primeToPTorsion (p := p))
    hh hP'

/-- In a commutative profinite pro-`p` group (`p` prime), the `p`-primary torsion component
coincides with the full torsion subgroup. -/
theorem TauCeti.IsProP.primaryComponent_eq_torsion {p : ℕ} [hp : Fact p.Prime]
    {H : Type u} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [TotallyDisconnectedSpace H] (hH : TauCeti.IsProP p H) :
    CommGroup.primaryComponent H p = CommGroup.torsion H := by
  ext h
  refine ⟨fun ⟨k, hk⟩ ↦ (CommGroup.mem_torsion h).mpr
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ k, pow_pos hp.out.pos k, hk⟩),
    fun hh ↦ hH.exists_pow_pow_eq_one_of_isOfFinOrder ((CommGroup.mem_torsion h).mp hh)⟩

/-- In a commutative profinite pro-`p` group (`p` prime), the prime-to-`p` torsion subgroup is
trivial. -/
theorem TauCeti.IsProP.primeToPTorsion_eq_bot {p : ℕ} [Fact p.Prime]
    {H : Type u} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [TotallyDisconnectedSpace H] (hH : TauCeti.IsProP p H) :
    CommGroup.primeToPTorsion H p = ⊥ := by
  refine eq_bot_iff.mpr fun h hh ↦ Subgroup.mem_bot.mpr ?_
  have hP : h ∈ CommGroup.primaryComponent H p :=
    hH.exists_pow_pow_eq_one_of_isOfFinOrder (CommGroup.mem_primeToPTorsion_iff.mp hh).1
  exact Subgroup.disjoint_def.mp (CommGroup.primaryComponent_disjoint_primeToPTorsion (p := p))
    hP hh

end ProfiniteElementOrders

namespace CommGroup

section ProductTorsionSplitting

/-- Under a product decomposition `e : G ≃* G_P × G_p` with `G_P` profinite prime-to-`p` and
`G_p` profinite pro-`p` (`p` prime), the prime-to-`p` torsion subgroup `G{p'}` is canonically
isomorphic to `torsion G_P`. -/
@[expose] def primeToPTorsionEquivOfProd {p : ℕ} [hp : Fact p.Prime] {G : Type u} [CommGroup G]
    {G_P : Type v} [CommGroup G_P] [TopologicalSpace G_P] [IsTopologicalGroup G_P]
    [CompactSpace G_P] [TotallyDisconnectedSpace G_P]
    {G_p : Type w} [CommGroup G_p] [TopologicalSpace G_p] [IsTopologicalGroup G_p]
    [CompactSpace G_p] [TotallyDisconnectedSpace G_p]
    (e : G ≃* G_P × G_p) (hGP : ProfiniteGrp.IsPrimeToP p G_P) (hGp : TauCeti.IsProP p G_p) :
    primeToPTorsion G p ≃* torsion G_P where
  toFun x := ⟨(e x.1).1,
    (CommGroup.mem_torsion _).mpr
      (IsOfFinOrder.prod_iff.mp
        (e.toMonoidHom.isOfFinOrder (mem_primeToPTorsion_iff.mp x.2).1)).1⟩
  invFun y := ⟨e.symm (y.1, 1), by
    have hy : y.1 ∈ primeToPTorsion G_P p := by
      rw [hGP.primeToPTorsion_eq_torsion hp.out.ne_zero]
      exact y.2
    obtain ⟨hyfin, hycop⟩ := mem_primeToPTorsion_iff.mp hy
    let hinl : G_P →* G_P × G_p := MonoidHom.inl G_P G_p
    have hinl_inj : Function.Injective hinl := fun _ _ h ↦ (Prod.mk.inj h).1
    have hord : orderOf (y.1, (1 : G_p)) = orderOf y.1 :=
      orderOf_injective hinl hinl_inj y.1
    have hcop_prod : Nat.Coprime (orderOf (y.1, (1 : G_p))) p := hord.symm ▸ hycop
    exact mem_primeToPTorsion_iff.mpr
      ⟨e.symm.toMonoidHom.isOfFinOrder (hinl.isOfFinOrder hyfin),
       by simpa [MulEquiv.orderOf_eq] using hcop_prod⟩⟩
  left_inv x := by
    apply Subtype.ext
    have h2 : (e x.1).2 = 1 := by
      obtain ⟨hxfin, hxcop⟩ := mem_primeToPTorsion_iff.mp x.2
      have hfin_prod : IsOfFinOrder (e x.1) := e.toMonoidHom.isOfFinOrder hxfin
      have hcop_prod : Nat.Coprime (orderOf (e x.1)) p := by
        simpa [MulEquiv.orderOf_eq] using hxcop
      have hmem2 : (e x.1).2 ∈ primeToPTorsion G_p p :=
        mem_primeToPTorsion_iff.mpr
          ⟨(IsOfFinOrder.prod_iff.mp hfin_prod).2,
           hcop_prod.coprime_dvd_left (orderOf_map_dvd (MonoidHom.snd G_P G_p) (e x.1))⟩
      rwa [hGp.primeToPTorsion_eq_bot, Subgroup.mem_bot] at hmem2
    have hpair : ((e x.1).1, (1 : G_p)) = e x.1 := Prod.ext rfl h2.symm
    exact (congrArg e.symm hpair).trans (e.symm_apply_apply x.1)
  right_inv _ := by apply Subtype.ext; simp
  map_mul' _ _ := by apply Subtype.ext; simp

/-- Forward evaluation of `CommGroup.primeToPTorsionEquivOfProd` onto the first factor. -/
@[simp, grind =]
theorem primeToPTorsionEquivOfProd_apply {p : ℕ} [Fact p.Prime] {G : Type u} [CommGroup G]
    {G_P : Type v} [CommGroup G_P] [TopologicalSpace G_P] [IsTopologicalGroup G_P]
    [CompactSpace G_P] [TotallyDisconnectedSpace G_P]
    {G_p : Type w} [CommGroup G_p] [TopologicalSpace G_p] [IsTopologicalGroup G_p]
    [CompactSpace G_p] [TotallyDisconnectedSpace G_p]
    (e : G ≃* G_P × G_p) (hGP : ProfiniteGrp.IsPrimeToP p G_P) (hGp : TauCeti.IsProP p G_p)
    (x : primeToPTorsion G p) :
    (primeToPTorsionEquivOfProd e hGP hGp x : G_P) = (e x.1).1 := rfl

/-- Inverse evaluation of `CommGroup.primeToPTorsionEquivOfProd` into `G`. -/
@[simp, grind =]
theorem primeToPTorsionEquivOfProd_symm_apply {p : ℕ} [Fact p.Prime] {G : Type u} [CommGroup G]
    {G_P : Type v} [CommGroup G_P] [TopologicalSpace G_P] [IsTopologicalGroup G_P]
    [CompactSpace G_P] [TotallyDisconnectedSpace G_P]
    {G_p : Type w} [CommGroup G_p] [TopologicalSpace G_p] [IsTopologicalGroup G_p]
    [CompactSpace G_p] [TotallyDisconnectedSpace G_p]
    (e : G ≃* G_P × G_p) (hGP : ProfiniteGrp.IsPrimeToP p G_P) (hGp : TauCeti.IsProP p G_p)
    (y : torsion G_P) :
    ((primeToPTorsionEquivOfProd e hGP hGp).symm y : G) = e.symm (y.1, 1) := rfl

/-- Under a product decomposition `e : G ≃* G_P × G_p` with `G_P` profinite prime-to-`p` and
`G_p` profinite pro-`p` (`p` prime), the `p`-primary torsion component `G{p}` is canonically
isomorphic to `torsion G_p`. -/
@[expose] def primaryComponentEquivOfProd {p : ℕ} [hp : Fact p.Prime] {G : Type u} [CommGroup G]
    {G_P : Type v} [CommGroup G_P] [TopologicalSpace G_P] [IsTopologicalGroup G_P]
    [CompactSpace G_P] [TotallyDisconnectedSpace G_P]
    {G_p : Type w} [CommGroup G_p] [TopologicalSpace G_p] [IsTopologicalGroup G_p]
    [CompactSpace G_p] [TotallyDisconnectedSpace G_p]
    (e : G ≃* G_P × G_p) (hGP : ProfiniteGrp.IsPrimeToP p G_P) (hGp : TauCeti.IsProP p G_p) :
    primaryComponent G p ≃* torsion G_p where
  toFun x := ⟨(e x.1).2, by
    obtain ⟨k, hk⟩ := x.2
    have hk2 : (e x.1).2 ^ p ^ k = 1 :=
      congrArg Prod.snd ((map_pow e x.1 (p ^ k)).symm.trans (hk.symm ▸ map_one e))
    exact (CommGroup.mem_torsion _).mpr
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨p ^ k, pow_pos hp.out.pos k, hk2⟩)⟩
  invFun y := ⟨e.symm (1, y.1), by
    obtain ⟨k, hk⟩ : y.1 ∈ primaryComponent G_p p := by
      rw [hGp.primaryComponent_eq_torsion]
      exact y.2
    refine ⟨k, ?_⟩
    have hpow : ((1 : G_P), y.1) ^ p ^ k = 1 := Prod.ext (one_pow _) hk
    rw [← map_pow, hpow, map_one]⟩
  left_inv x := by
    apply Subtype.ext
    have h1 : (e x.1).1 = 1 := by
      obtain ⟨k, hk⟩ := x.2
      have hk1 : (e x.1).1 ^ p ^ k = 1 :=
        congrArg Prod.fst ((map_pow e x.1 (p ^ k)).symm.trans (hk.symm ▸ map_one e))
      have hmem1 : (e x.1).1 ∈ primaryComponent G_P p := ⟨k, hk1⟩
      rwa [hGP.primaryComponent_eq_bot, Subgroup.mem_bot] at hmem1
    have hpair : ((1 : G_P), (e x.1).2) = e x.1 := Prod.ext h1.symm rfl
    exact (congrArg e.symm hpair).trans (e.symm_apply_apply x.1)
  right_inv _ := by apply Subtype.ext; simp
  map_mul' _ _ := by apply Subtype.ext; simp

/-- Forward evaluation of `CommGroup.primaryComponentEquivOfProd` onto the second factor. -/
@[simp, grind =]
theorem primaryComponentEquivOfProd_apply {p : ℕ} [Fact p.Prime] {G : Type u} [CommGroup G]
    {G_P : Type v} [CommGroup G_P] [TopologicalSpace G_P] [IsTopologicalGroup G_P]
    [CompactSpace G_P] [TotallyDisconnectedSpace G_P]
    {G_p : Type w} [CommGroup G_p] [TopologicalSpace G_p] [IsTopologicalGroup G_p]
    [CompactSpace G_p] [TotallyDisconnectedSpace G_p]
    (e : G ≃* G_P × G_p) (hGP : ProfiniteGrp.IsPrimeToP p G_P) (hGp : TauCeti.IsProP p G_p)
    (x : primaryComponent G p) :
    (primaryComponentEquivOfProd e hGP hGp x : G_p) = (e x.1).2 := rfl

/-- Inverse evaluation of `CommGroup.primaryComponentEquivOfProd` into `G`. -/
@[simp, grind =]
theorem primaryComponentEquivOfProd_symm_apply {p : ℕ} [Fact p.Prime] {G : Type u} [CommGroup G]
    {G_P : Type v} [CommGroup G_P] [TopologicalSpace G_P] [IsTopologicalGroup G_P]
    [CompactSpace G_P] [TotallyDisconnectedSpace G_P]
    {G_p : Type w} [CommGroup G_p] [TopologicalSpace G_p] [IsTopologicalGroup G_p]
    [CompactSpace G_p] [TotallyDisconnectedSpace G_p]
    (e : G ≃* G_P × G_p) (hGP : ProfiniteGrp.IsPrimeToP p G_P) (hGp : TauCeti.IsProP p G_p)
    (y : torsion G_p) :
    ((primaryComponentEquivOfProd e hGP hGp).symm y : G) = e.symm (1, y.1) := rfl

end ProductTorsionSplitting

section CanonicalQuotientTorsion

variable (p : ℕ) [Fact p.Prime] (G : Type u) [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]

/-- For any commutative profinite group `G` and prime `p`, the `p`-primary torsion component of
`G` is canonically isomorphic to the torsion subgroup of its maximal pro-`p` quotient. -/
@[expose] noncomputable def primaryComponentEquivTorsionMaximalProPQuotient :
    primaryComponent G p ≃* torsion (TauCeti.maximalProPQuotient p G) :=
  primaryComponentEquivOfProd
    ((profinitePrimaryDecompositionEquiv p G).toMulEquiv.trans
      (MulEquiv.prodComm (M := _) (N := _)))
    (ProfiniteGrp.isPrimeToP_maximalPrimeToPQuotient (p := p) (G := G))
    (TauCeti.isProP_maximalProPQuotient (p := p) (G := G))

/-- Forward evaluation of `CommGroup.primaryComponentEquivTorsionMaximalProPQuotient`. -/
@[simp, grind =]
theorem primaryComponentEquivTorsionMaximalProPQuotient_apply (x : primaryComponent G p) :
    (primaryComponentEquivTorsionMaximalProPQuotient p G x : TauCeti.maximalProPQuotient p G) =
      TauCeti.maximalProPQuotient.mk p G x.1 := by
  simp [primaryComponentEquivTorsionMaximalProPQuotient]

/-- Inverse evaluation of `CommGroup.primaryComponentEquivTorsionMaximalProPQuotient`. -/
@[simp, grind =]
theorem primaryComponentEquivTorsionMaximalProPQuotient_symm_apply
    (y : torsion (TauCeti.maximalProPQuotient p G)) :
    ((primaryComponentEquivTorsionMaximalProPQuotient p G).symm y : G) =
      (profinitePrimaryDecompositionEquiv p G).symm (y.1, 1) := by
  simp [primaryComponentEquivTorsionMaximalProPQuotient]
  rfl

/-- For any commutative profinite group `G` and prime `p`, the prime-to-`p` torsion subgroup of
`G` is canonically isomorphic to the torsion subgroup of its maximal prime-to-`p` quotient. -/
@[expose] noncomputable def primeToPTorsionEquivTorsionMaximalPrimeToPQuotient :
    primeToPTorsion G p ≃* torsion (ProfiniteGrp.maximalPrimeToPQuotient p G) :=
  primeToPTorsionEquivOfProd
    ((profinitePrimaryDecompositionEquiv p G).toMulEquiv.trans
      (MulEquiv.prodComm (M := _) (N := _)))
    (ProfiniteGrp.isPrimeToP_maximalPrimeToPQuotient (p := p) (G := G))
    (TauCeti.isProP_maximalProPQuotient (p := p) (G := G))

/-- Forward evaluation of `CommGroup.primeToPTorsionEquivTorsionMaximalPrimeToPQuotient`. -/
@[simp, grind =]
theorem primeToPTorsionEquivTorsionMaximalPrimeToPQuotient_apply (x : primeToPTorsion G p) :
    (primeToPTorsionEquivTorsionMaximalPrimeToPQuotient p G x :
      ProfiniteGrp.maximalPrimeToPQuotient p G) =
      ProfiniteGrp.maximalPrimeToPQuotient.mk p G x.1 := by
  simp [primeToPTorsionEquivTorsionMaximalPrimeToPQuotient]

/-- Inverse evaluation of `CommGroup.primeToPTorsionEquivTorsionMaximalPrimeToPQuotient`. -/
@[simp, grind =]
theorem primeToPTorsionEquivTorsionMaximalPrimeToPQuotient_symm_apply
    (y : torsion (ProfiniteGrp.maximalPrimeToPQuotient p G)) :
    ((primeToPTorsionEquivTorsionMaximalPrimeToPQuotient p G).symm y : G) =
      (profinitePrimaryDecompositionEquiv p G).symm (1, y.1) := by
  simp [primeToPTorsionEquivTorsionMaximalPrimeToPQuotient]
  rfl

end CanonicalQuotientTorsion

end CommGroup

/-! ### 3. Finiteness of Primary Torsion & Permanence of Topological Finite Generation -/

namespace TauCeti

/-- **Ribes–Zalesskii finiteness theorem for primary torsion**: for any topologically finitely
generated commutative profinite group `H` and any prime `l`, the `l`-primary torsion subgroup
`CommGroup.primaryComponent H l` is finite. -/
theorem IsTopologicallyFinitelyGenerated.finite_primaryComponent
    {H : Type u} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H]
    (hfg : IsTopologicallyFinitelyGenerated H) (l : ℕ) [Fact l.Prime] :
    Finite (CommGroup.primaryComponent H l) := by
  have hQfg : IsTopologicallyFinitelyGenerated (maximalProPQuotient l H) :=
    hfg.quotient (proPKernel l H)
  have hfin : Finite (CommGroup.torsion (maximalProPQuotient l H)) :=
    (isProP_maximalProPQuotient (p := l) (G := H)).finite_torsion hQfg
  exact Finite.of_equiv _
    (CommGroup.primaryComponentEquivTorsionMaximalProPQuotient l H).symm.toEquiv

/-- Commutative group structure on `TauCeti.zHat` induced by its commutative profinite group
multiplication. -/
noncomputable instance zHat.instCommGroup : CommGroup zHat.{u} :=
  { (inferInstance : Group zHat.{u}) with
    mul_comm := fun a b ↦ mul_comm' a b }

private lemma topologicalClosure_singleton_zHat_gen_eq_top :
    (Subgroup.closure ({(zHat.gen : zHat.{u})} : Set zHat.{u})).topologicalClosure = ⊤ :=
  top_unique fun x _ ↦ closure_mono (by
    rintro _ ⟨z, rfl⟩
    exact Subgroup.mem_closure_singleton.mpr ⟨z.toAdd, by rw [← zHat.ofInt_ofAdd, ofAdd_toAdd]⟩)
    (zHat.denseRange_ofInt.closure_eq ▸ Set.mem_univ x)

private lemma map_mem_topologicalClosure_closure_of_image_subset
    {A : Type*} {B : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    {s : Set A} {T : Set B} (f : A →* B) (hf : Continuous f) (hsub : f '' s ⊆ T)
    {x : A} (hx : x ∈ (Subgroup.closure s).topologicalClosure) :
    f x ∈ (Subgroup.closure T).topologicalClosure := by
  have hmap : f x ∈ ((Subgroup.closure s).map f).topologicalClosure :=
    MonoidHom.map_topologicalClosure_le f hf (Subgroup.closure s) ⟨x, hx, rfl⟩
  refine Subgroup.topologicalClosure_mono ?_ hmap
  rw [MonoidHom.map_closure]
  exact Subgroup.closure_mono hsub

/-- The profinite integer group `TauCeti.zHat` is topologically finitely generated
(by `zHat.gen`). -/
theorem isTopologicallyFinitelyGenerated_zHat :
    IsTopologicallyFinitelyGenerated zHat.{u} :=
  (Set.finite_singleton (zHat.gen : zHat.{u})).isTopologicallyFinitelyGenerated
    topologicalClosure_singleton_zHat_gen_eq_top

/-- `Multiplicative (Additive zHat)` is topologically finitely generated. -/
theorem isTopologicallyFinitelyGenerated_multiplicative_additive_zHat :
    IsTopologicallyFinitelyGenerated (Multiplicative (Additive zHat.{u})) := by
  let e : zHat.{u} ≃ₜ* Multiplicative (Additive zHat.{u}) :=
    { toFun := fun x ↦ Multiplicative.ofAdd (Additive.ofMul x)
      invFun := fun y ↦ Additive.toMul (Multiplicative.toAdd y)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_ofAdd.comp continuous_ofMul
      continuous_invFun := continuous_toMul.comp continuous_toAdd }
  exact (isTopologicallyFinitelyGenerated_congr e).mp isTopologicallyFinitelyGenerated_zHat

/-- Binary product of topologically finitely generated topological groups is topologically
finitely generated. -/
theorem IsTopologicallyFinitelyGenerated.prod {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (hG : IsTopologicallyFinitelyGenerated G) (hH : IsTopologicallyFinitelyGenerated H) :
    IsTopologicallyFinitelyGenerated (G × H) := by
  obtain ⟨sG, hsG⟩ := isTopologicallyFinitelyGenerated_iff.mp hG
  obtain ⟨sH, hsH⟩ := isTopologicallyFinitelyGenerated_iff.mp hH
  let S : Set (G × H) :=
    ((fun g ↦ (g, (1 : H))) '' (sG : Set G)) ∪ ((fun h ↦ ((1 : G), h)) '' (sH : Set H))
  have hSfin : S.Finite := (sG.finite_toSet.image _).union (sH.finite_toSet.image _)
  refine hSfin.isTopologicallyFinitelyGenerated (eq_top_iff.mpr fun ⟨g, h⟩ _ ↦ ?_)
  set E := (Subgroup.closure S).topologicalClosure
  have hG_le : ∀ x : G, (x, (1 : H)) ∈ E := fun x ↦
    map_mem_topologicalClosure_closure_of_image_subset (MonoidHom.inl G H)
      (continuous_id.prodMk continuous_const) Set.subset_union_left
      (hsG ▸ Subgroup.mem_top x)
  have hH_le : ∀ y : H, ((1 : G), y) ∈ E := fun y ↦
    map_mem_topologicalClosure_closure_of_image_subset (MonoidHom.inr G H)
      (continuous_const.prodMk continuous_id) Set.subset_union_right
      (hsH ▸ Subgroup.mem_top y)
  have hprod : (g, h) = (g, (1 : H)) * ((1 : G), h) := by simp
  rw [hprod]
  exact E.mul_mem (hG_le g) (hH_le h)

/-- Finite indexed product of topologically finitely generated topological groups is topologically
finitely generated. -/
theorem IsTopologicallyFinitelyGenerated.pi {ι : Type u} [Finite ι] {G : ι → Type v}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
    (hG : ∀ i, IsTopologicallyFinitelyGenerated (G i)) :
    IsTopologicallyFinitelyGenerated (∀ i, G i) := by
  classical
  choose s hs using fun i ↦ isTopologicallyFinitelyGenerated_iff.mp (hG i)
  let S : Set (∀ i, G i) := ⋃ i : ι, (MonoidHom.mulSingle G i) '' (s i : Set (G i))
  have hSfin : S.Finite := Set.finite_iUnion fun i ↦ (s i).finite_toSet.image _
  refine hSfin.isTopologicallyFinitelyGenerated ?_
  refine eq_top_iff.mpr (topologicalClosure_iSup_range_mulSingle_eq_top.ge.trans
    (Subgroup.topologicalClosure_minimal _ (iSup_le fun i ↦ ?_)
      (Subgroup.isClosed_topologicalClosure _)))
  rintro _ ⟨x, rfl⟩
  exact map_mem_topologicalClosure_closure_of_image_subset (MonoidHom.mulSingle G i)
    (continuous_mulSingle i)
    (Set.subset_iUnion (fun j : ι ↦ (MonoidHom.mulSingle G j) '' (s j : Set (G j))) i)
    (hs i ▸ Subgroup.mem_top x)

/-- Every finite Cartesian power `Fin r → zHat` of the profinite integers is topologically
finitely generated. -/
theorem isTopologicallyFinitelyGenerated_pi_zHat (r : ℕ) :
    IsTopologicallyFinitelyGenerated (Fin r → zHat.{u}) := by
  have hfin : (Set.range fun i : Fin r ↦ Pi.mulSingle i (zHat.gen : zHat.{u})).Finite :=
    Set.finite_range _
  refine hfin.isTopologicallyFinitelyGenerated ?_
  refine topologicalClosure_closure_range_mulSingle_eq_top ?_
  rw [Subgroup.zpowers_eq_closure]
  exact topologicalClosure_singleton_zHat_gen_eq_top

/-- Every finite Cartesian power `Fin r → Multiplicative (Additive zHat)` is topologically
finitely generated. -/
theorem isTopologicallyFinitelyGenerated_pi_multiplicative_additive_zHat (r : ℕ) :
    IsTopologicallyFinitelyGenerated (Fin r → Multiplicative (Additive zHat.{u})) := by
  let e : (Fin r → zHat.{u}) ≃ₜ* (Fin r → Multiplicative (Additive zHat.{u})) :=
    { toFun := fun f i ↦ Multiplicative.ofAdd (Additive.ofMul (f i))
      invFun := fun g i ↦ Additive.toMul (Multiplicative.toAdd (g i))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_pi fun i ↦
        continuous_ofAdd.comp (continuous_ofMul.comp (continuous_apply i))
      continuous_invFun := continuous_pi fun i ↦
        continuous_toMul.comp (continuous_toAdd.comp (continuous_apply i)) }
  exact (isTopologicallyFinitelyGenerated_congr e).mp (isTopologicallyFinitelyGenerated_pi_zHat r)

/-- **Finite-index range ascent for topological finite generation**: if `M` is a topologically
finitely generated topological group and `f : M →* G` is a continuous homomorphism into a
topological group `G` whose range has finite index (`[f.range.FiniteIndex]`), then `G` is
topologically finitely generated. -/
theorem IsTopologicallyFinitelyGenerated.of_finiteIndex_range
    {M : Type u} {G : Type v} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (hM : IsTopologicallyFinitelyGenerated M) (f : M →* G) (hf : Continuous f)
    [f.range.FiniteIndex] : IsTopologicallyFinitelyGenerated G := by
  have hrange : IsTopologicallyFinitelyGenerated f.range :=
    hM.of_surjective (f := f.rangeRestrict) (continuous_induced_rng.mpr hf)
      f.rangeRestrict_surjective
  obtain ⟨s, hs⟩ := isTopologicallyFinitelyGenerated_iff.mp hrange
  have : Finite (G ⧸ f.range) := Subgroup.finite_quotient_of_finiteIndex
  let S : Set G := (Subtype.val '' (s : Set f.range)) ∪ Set.range (fun q : G ⧸ f.range ↦ q.out)
  have hSfin : S.Finite := (s.finite_toSet.image Subtype.val).union (Set.finite_range _)
  refine hSfin.isTopologicallyFinitelyGenerated (eq_top_iff.mpr fun g _ ↦ ?_)
  set E := (Subgroup.closure S).topologicalClosure
  have hK_le : f.range ≤ E := fun k hk ↦
    map_mem_topologicalClosure_closure_of_image_subset f.range.subtype continuous_subtype_val
      Set.subset_union_left (hs ▸ Subgroup.mem_top (⟨k, hk⟩ : f.range))
  let q : G ⧸ f.range := QuotientGroup.mk g
  have hq_out : q.out ∈ E :=
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure (Or.inr ⟨q, rfl⟩))
  have hq_coset : q.out⁻¹ * g ∈ E :=
    hK_le (QuotientGroup.eq.mp (Quotient.out_eq q))
  simpa [mul_assoc] using E.mul_mem hq_out hq_coset

/-- **Combined finiteness theorem for quotients of finite-cokernel `ℤ̂^r`-extensions**: if there
is a continuous homomorphism `f : (Fin r → zHat) →ₜ* G` onto a finite-index subgroup of a
topological group `G`, and `q : G →ₜ* H` is a continuous surjective homomorphism onto a
commutative profinite group `H`, then both `G` and `H` are topologically finitely generated and
`CommGroup.primaryComponent H l` is finite for every prime `l`. -/
theorem isTopologicallyFinitelyGenerated_finite_primaryComponent_of_zHat_pow
    {r : ℕ} {G : Type v} {H : Type w}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H]
    (f : (Fin r → zHat.{u}) →ₜ* G) [f.toMonoidHom.range.FiniteIndex]
    (q : G →ₜ* H) (hqsurj : Function.Surjective q) :
    IsTopologicallyFinitelyGenerated G ∧
      IsTopologicallyFinitelyGenerated H ∧
      ∀ (l : ℕ) [Fact l.Prime], Finite (CommGroup.primaryComponent H l) := by
  have hG : IsTopologicallyFinitelyGenerated G :=
    (isTopologicallyFinitelyGenerated_pi_zHat.{u} r).of_finiteIndex_range
      f.toMonoidHom f.continuous
  have hH : IsTopologicallyFinitelyGenerated H :=
    hG.of_surjective q.continuous hqsurj
  exact ⟨hG, hH, fun l _ ↦ hH.finite_primaryComponent l⟩

end TauCeti

/-! ### 4. Nontrivial Positive and Negative Sharpness Witnesses -/

namespace CommGroup

/-- **Positive witness**: `TauCeti.zHat × Multiplicative (ZMod 6)` is a nontrivial topologically
finitely generated commutative profinite group whose `2`-primary and `3`-primary torsion
components are both finite and nontrivial. -/
theorem nontrivial_finite_primaryComponent_zHat_prod_zmod_six :
    Nontrivial (TauCeti.zHat.{0} × Multiplicative (ZMod 6)) ∧
      TauCeti.IsTopologicallyFinitelyGenerated (TauCeti.zHat.{0} × Multiplicative (ZMod 6)) ∧
      Finite (primaryComponent (TauCeti.zHat.{0} × Multiplicative (ZMod 6)) 2) ∧
      Nontrivial (primaryComponent (TauCeti.zHat.{0} × Multiplicative (ZMod 6)) 2) ∧
      Finite (primaryComponent (TauCeti.zHat.{0} × Multiplicative (ZMod 6)) 3) ∧
      Nontrivial (primaryComponent (TauCeti.zHat.{0} × Multiplicative (ZMod 6)) 3) := by
  let W := TauCeti.zHat.{0} × Multiplicative (ZMod 6)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hfg : TauCeti.IsTopologicallyFinitelyGenerated W :=
    TauCeti.isTopologicallyFinitelyGenerated_zHat.prod
      TauCeti.isTopologicallyFinitelyGenerated_of_fg
  let x₂ : W := (1, Multiplicative.ofAdd (3 : ZMod 6))
  have hx₂_ne : x₂ ≠ 1 := fun h ↦ by
    have h2 : (3 : ZMod 6) = 0 := congrArg Multiplicative.toAdd (Prod.mk.inj h).2
    revert h2; decide
  have hx₂_mem : x₂ ∈ primaryComponent W 2 := by
    refine ⟨1, ?_⟩
    have h0 : (2 ^ 1 : ℕ) • (3 : ZMod 6) = 0 := by decide
    have hpow : (Multiplicative.ofAdd (3 : ZMod 6)) ^ (2 ^ 1) = 1 := by
      rw [← ofAdd_nsmul, h0, ofAdd_zero]
    exact Prod.ext (one_pow _) hpow
  let x₃ : W := (1, Multiplicative.ofAdd (2 : ZMod 6))
  have hx₃_ne : x₃ ≠ 1 := fun h ↦ by
    have h2 : (2 : ZMod 6) = 0 := congrArg Multiplicative.toAdd (Prod.mk.inj h).2
    revert h2; decide
  have hx₃_mem : x₃ ∈ primaryComponent W 3 := by
    refine ⟨1, ?_⟩
    have h0 : (3 ^ 1 : ℕ) • (2 : ZMod 6) = 0 := by decide
    have hpow : (Multiplicative.ofAdd (2 : ZMod 6)) ^ (3 ^ 1) = 1 := by
      rw [← ofAdd_nsmul, h0, ofAdd_zero]
    exact Prod.ext (one_pow _) hpow
  refine ⟨⟨⟨1, x₂, hx₂_ne.symm⟩⟩, hfg,
    hfg.finite_primaryComponent 2,
    ⟨⟨1, ⟨x₂, hx₂_mem⟩, fun h ↦ hx₂_ne (congrArg Subtype.val h).symm⟩⟩,
    hfg.finite_primaryComponent 3,
    ⟨⟨1, ⟨x₃, hx₃_mem⟩, fun h ↦ hx₃_ne (congrArg Subtype.val h).symm⟩⟩⟩

/-- **Negative sharpness witness**: for any prime `p`, the countable product
`ℕ → Multiplicative (ZMod p)` is a commutative profinite pro-`p` group that is not topologically
finitely generated and whose `p`-primary torsion component is infinite. -/
theorem infinite_primaryComponent_nat_pi_zmod (p : ℕ) [hp : Fact p.Prime] :
    TauCeti.IsProP p (ℕ → Multiplicative (ZMod p)) ∧
      ¬ TauCeti.IsTopologicallyFinitelyGenerated (ℕ → Multiplicative (ZMod p)) ∧
      Infinite (primaryComponent (ℕ → Multiplicative (ZMod p)) p) := by
  classical
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hProP : TauCeti.IsProP p (ℕ → Multiplicative (ZMod p)) :=
    TauCeti.IsProP.pi fun _ ↦
      TauCeti.isProP_iff.mpr fun U ↦ by
        have hP : IsPGroup p (Multiplicative (ZMod p)) := fun g ↦ by
          refine ⟨1, ?_⟩
          rw [pow_one, ← ofAdd_toAdd g, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
            ofAdd_zero]
        exact hP.to_quotient U.toSubgroup
  have hnotFG : ¬ TauCeti.IsTopologicallyFinitelyGenerated (ℕ → Multiplicative (ZMod p)) := by
    rw [TauCeti.isTopologicallyFinitelyGenerated_pi_multiplicative_zmod_iff]
    exact not_finite_iff_infinite.mpr inferInstance
  let e : ℕ → primaryComponent (ℕ → Multiplicative (ZMod p)) p := fun n ↦
    ⟨Pi.mulSingle n (Multiplicative.ofAdd (1 : ZMod p)), ⟨1, funext fun m ↦ by
      rw [Pi.pow_apply, pow_one]
      by_cases hmn : m = n
      · subst hmn
        rw [Pi.mulSingle_eq_same, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
          ofAdd_zero, Pi.one_apply]
      · rw [Pi.mulSingle_eq_of_ne hmn, one_pow, Pi.one_apply]⟩⟩
  have he_inj : Function.Injective e := by
    intro m n hmn
    by_contra hne
    have hval := congrFun (congrArg Subtype.val hmn) m
    simp only [e, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hne] at hval
    exact one_ne_zero (congrArg (Multiplicative.toAdd (α := ZMod p)) hval)
  exact ⟨hProP, hnotFG, Infinite.of_injective e he_inj⟩

end CommGroup

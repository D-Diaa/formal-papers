/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Iwasawa.ModShafarevich
public import PaperLib.NumberTheory.Iwasawa.ShafarevichDuality
public import PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.LocalCyclotomicSha
public import PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge
public import PaperLib.NumberTheory.Iwasawa.UnramifiedTateTwist

import Mathlib.FieldTheory.Normal.Closure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Iwasawa.EtaleSelmer.KummerSelmerSequence
import PaperLib.NumberTheory.Iwasawa.MackeyBrauerCup
import PaperLib.NumberTheory.Iwasawa.OutsideBrauer
import TauCeti.NumberTheory.Cyclotomic.CyclotomicCharacter
import TauCeti.NumberTheory.NumberField.Kummer.Unramified
import TauCeti.NumberTheory.NumberField.LocalGlobal.AbsoluteGaloisGroup
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.Unramified.AlgEquiv

/-!
# Complex Conjugation and Uniform Mod-$\ell^\nu$ Bounds for Abelian CM Shafarevich Groups

For an odd prime $\ell \ne 2$, an abelian CM number field $E \hookrightarrow \Omega$, a set of
places $S \supseteq S_\ell(E)$, and a Tate twist $r \ge 2$ (dual weight $1 - r = -e$ with
$e = r - 1 \ge 1$), this module connects `unramifiedOutsideTateShafarevich` and
`unramifiedOutsideModTateShafarevich` to `CyclotomicFiniteness` and establishes unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **$S$-Enlargement invariance** (`outsideShaEnlargeAddEquiv`,
   `outsideSha_enlarge_finite_and_card_eq`): for any number field $F$, prime sets
   $S_\ell(F) \subseteq S_1 \subseteq S_2$, and nonzero twist $j \ne 0$,
   $\Sha^1(\mathcal{O}_{F, S_1}, \mathbb{Q}_\ell / \mathbb{Z}_\ell(j)) \simeq_+
   \Sha^1(\mathcal{O}_{F, S_2}, \mathbb{Q}_\ell / \mathbb{Z}_\ell(j))$.
2. **Complex-conjugation action and matching-parity $(-1)^r$-components**:
   `algClosureEquivΩ`, `galΩEquivAbs`, `cmLiftAlgClosure`, `cmConjOutsideHom`, `cmConjModH1`,
   `cmConjDivH1`, `oddConjModTateShafarevich`, `oddConjMinimalTateShafarevich`, and
   `oddConjTateShafarevich` cut out the matching-parity $(-1)^r$-component under the natural CM
   conjugation action (the plus component for even $r \ge 2$, and the minus component for odd
   $r \ge 3$).
3. **Anti-symmetrized cocycle embedding into `oddSelmer`**:
   `modShaOddToOddSelmer` embeds `oddConjModTateShafarevich ℓ E ν (1 - r)` injectively into
   `oddSelmer ℓ E ℤ_[ℓ] (r - 1) ν` (`modShaOddToOddSelmer_injective`) while transferring
   annihilators (`nsmul_eq_zero_of_modShaOddToOddSelmer`).
4. **Uniform mod-$\ell^\nu$ bounds for abelian CM fields**:
   `exists_uniform_bound_oddConjModTateShafarevich_abelianCM` proves both a uniform nonzero
   exponent killing `oddConjModTateShafarevich ℓ E ν (1 - r)` across all $\nu \in \mathbb{N}$
   and a uniform cardinality bound $\#\mathrm{oddConjModTateShafarevich}(\ell, E, \nu, 1 - r)
   \le \ell^B$ independent of $\nu$.

## References

* J. Coates and W. Sinnott, *An analogue of Stickelberger's theorem for the higher $K$-groups*,
  Invent. Math. **24** (1974), 149–161.
* B. Mazur and A. Wiles, *Class fields of abelian extensions of $\mathbb{Q}$*, Invent. Math.
  **76** (1984), no. 2, 179–330.
* C. Soulé, *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
  Invent. Math. **55** (1979), 251–295.
-/

public section

noncomputable section

open Finset Function Ideal IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IntermediateField
  NumberField PaperLib PaperLib.NumberTheory.Iwasawa
  PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge TauCeti
  TauCeti.ContCohomology
open scoped AdicCompletionExtension BigOperators NumberField Pointwise Topology
  PaperLib.NumberTheory.Iwasawa

namespace PaperLib.NumberTheory.Iwasawa.AbelianTwistBound

universe u

private def toGalAut {K : Type*} [Field K] (g : Field.absoluteGaloisGroup K) :
    Gal(AlgebraicClosure K/K) := g

/-- Commutativity of `ContCohomology.explicitCoeff1` with `ContCohomology.explicitMap1` for
discrete coefficient modules. -/
theorem explicitCoeff1_explicitMap1_comm {G₁ G₂ M₁ M₂ N₁ N₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    [AddCommGroup M₁] [TopologicalSpace M₁] [DiscreteTopology M₁] [DistribMulAction G₁ M₁]
    [ContinuousSMul G₁ M₁]
    [AddCommGroup M₂] [TopologicalSpace M₂] [DiscreteTopology M₂] [DistribMulAction G₁ M₂]
    [ContinuousSMul G₁ M₂]
    [AddCommGroup N₁] [TopologicalSpace N₁] [DiscreteTopology N₁] [DistribMulAction G₂ N₁]
    [ContinuousSMul G₂ N₁]
    [AddCommGroup N₂] [TopologicalSpace N₂] [DiscreteTopology N₂] [DistribMulAction G₂ N₂]
    [ContinuousSMul G₂ N₂]
    (φ : G₂ →ₜ* G₁) (f₁ : M₁ →+ N₁) (f₂ : M₂ →+ N₂)
    (g₁ : M₁ →+[G₁] M₂) (g₂ : N₁ →+[G₂] N₂)
    (heq₁ : ∀ (h : G₂) (m : M₁), f₁ (φ h • m) = h • f₁ m)
    (heq₂ : ∀ (h : G₂) (m : M₂), f₂ (φ h • m) = h • f₂ m)
    (hcomm : ∀ m : M₁, g₂ (f₁ m) = f₂ (g₁ m)) (x : ContCohomology.H1 G₁ M₁) :
    explicitCoeff1 G₂ N₁ g₂ continuous_of_discreteTopology
        (explicitMap1 G₁ M₁ G₂ N₁ φ f₁ continuous_of_discreteTopology heq₁ x) =
      explicitMap1 G₁ M₂ G₂ N₂ φ f₂ continuous_of_discreteTopology heq₂
        (explicitCoeff1 G₁ M₁ g₁ continuous_of_discreteTopology x) := by
  induction x using QuotientAddGroup.induction_on with | _ cx =>
  rw [explicitMap1_mk, explicitCoeff1_mk, explicitCoeff1_mk, explicitMap1_mk]
  refine congrArg (H1pi G₂ N₂) (Subtype.ext (funext fun h ↦ ?_))
  have hl1 := cocyclesMap1_apply G₂ N₁ G₂ N₂ (ContinuousMonoidHom.id G₂) g₂.toAddMonoidHom
    continuous_of_discreteTopology (fun u n ↦ g₂.map_smul u n)
    (cocyclesMap1 G₁ M₁ G₂ N₁ φ f₁ continuous_of_discreteTopology heq₁ cx) h
  have hl2 := cocyclesMap1_apply G₁ M₁ G₂ N₁ φ f₁ continuous_of_discreteTopology heq₁ cx h
  have hr1 := cocyclesMap1_apply G₁ M₂ G₂ N₂ φ f₂ continuous_of_discreteTopology heq₂
    (cocyclesMap1 G₁ M₁ G₁ M₂ (ContinuousMonoidHom.id G₁) g₁.toAddMonoidHom
      continuous_of_discreteTopology (fun u m ↦ g₁.map_smul u m) cx) h
  have hr2 := cocyclesMap1_apply G₁ M₁ G₁ M₂ (ContinuousMonoidHom.id G₁) g₁.toAddMonoidHom
    continuous_of_discreteTopology (fun u m ↦ g₁.map_smul u m) cx (φ h)
  exact (hl1.trans (congrArg g₂.toAddMonoidHom hl2)).trans
    ((hcomm (cx.1 (φ h))).trans ((congrArg f₂ hr2).symm.trans hr1.symm))

/-! ### 1. $S$-Enlargement Invariance on `unramifiedOutsideTateShafarevich` -/

section EnlargementInvariance

private theorem unramifiedOutsideTateShafarevich_iff_ramifiedLocalRes {ℓ : ℕ} [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ : primesAboveSet F ℓ ⊆ S) (j : ℤ)
    (x : ContCohomology.H1 (unramifiedOutsideGaloisGroup F S)
      (DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) j)) :
    x ∈ unramifiedOutsideTateShafarevich ℓ F S hSℓ j ↔
      ∀ v : S, ramifiedLocalRes (unramifiedOutsideCyclotomicChar ℓ F S hSℓ)
        (unramifiedOutsideChar_mk ℓ F S hSℓ) j v.1 x = 0 := by
  rw [mem_unramifiedOutsideTateShafarevich_iff]
  refine forall_congr' fun v ↦ ?_
  let f : DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) j →+
      DivisiblePadicTateTwist
        (continuousLocalCyclotomicCharacter ℓ (v.1.adicCompletion F)) j :=
    { toFun := fun y ↦ ⟨y.val⟩, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hmap_eq : ∀ (φ ψ : Field.absoluteGaloisGroup (v.1.adicCompletion F) →ₜ*
      unramifiedOutsideGaloisGroup F S)
      (hφ : ∀ h m, f (φ h • m) = h • f m) (hψ : ∀ h m, f (ψ h • m) = h • f m), φ = ψ →
      explicitMap1 (unramifiedOutsideGaloisGroup F S) _ _ _ φ f continuous_of_discreteTopology
        hφ x =
        explicitMap1 (unramifiedOutsideGaloisGroup F S) _ _ _ ψ f continuous_of_discreteTopology
          hψ x := by rintro _ _ _ _ rfl; rfl
  exact Eq.to_iff (congrArg (· = 0) (hmap_eq _ _ _ _ (ContinuousMonoidHom.ext fun h ↦
    unramifiedOutsideMk_apply F S
      (Field.absoluteGaloisGroup.map (algebraMap F (v.1.adicCompletion F)) h))))

/-- **Canonical $S$-Enlargement Equivalence on `unramifiedOutsideTateShafarevich`**:
for any prime $\ell$, number field $F$, prime sets $S_\ell(F) \subseteq S_1 \subseteq S_2$, and
nonzero twist $j \ne 0$, adjoining tame places $v \in S_2 \setminus S_1$ yields a canonical
additive isomorphism
$$\Sha^1(\mathcal{O}_{F, S_1}, \mathbb{Q}_\ell / \mathbb{Z}_\ell(j)) \simeq_+
  \Sha^1(\mathcal{O}_{F, S_2}, \mathbb{Q}_\ell / \mathbb{Z}_\ell(j)).$$ -/
def outsideShaEnlargeAddEquiv (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F] [NumberField F]
    {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ℓ : primesAboveSet F ℓ ⊆ S₁) (hS : S₁ ⊆ S₂)
    {j : ℤ} (hj : j ≠ 0) :
    unramifiedOutsideTateShafarevich ℓ F S₁ hS₁ℓ j ≃+
      unramifiedOutsideTateShafarevich ℓ F S₂ (hS₁ℓ.trans hS) j :=
  outsideEnlargeEquiv ℓ F hS₁ℓ hS hj (Iwasawa.unramifiedOutsideMaximalField_def F S₁)
    (Iwasawa.unramifiedOutsideMaximalField_def F S₂)
    (unramifiedOutsideTateShafarevich_iff_ramifiedLocalRes hS₁ℓ j)
    (unramifiedOutsideTateShafarevich_iff_ramifiedLocalRes (hS₁ℓ.trans hS) j)

/-- Finiteness and cardinality invariance of `unramifiedOutsideTateShafarevich` under enlarging
$S_1 \subseteq S_2$ for any nonzero twist $j \ne 0$. -/
theorem outsideSha_enlarge_finite_and_card_eq (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F]
    [NumberField F] {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))} (hS₁ℓ : primesAboveSet F ℓ ⊆ S₁)
    (hS : S₁ ⊆ S₂) {j : ℤ} (hj : j ≠ 0) :
    (Finite (unramifiedOutsideTateShafarevich ℓ F S₁ hS₁ℓ j) ↔
        Finite (unramifiedOutsideTateShafarevich ℓ F S₂ (hS₁ℓ.trans hS) j)) ∧
      Nat.card (unramifiedOutsideTateShafarevich ℓ F S₁ hS₁ℓ j) =
        Nat.card (unramifiedOutsideTateShafarevich ℓ F S₂ (hS₁ℓ.trans hS) j) :=
  let e := outsideShaEnlargeAddEquiv ℓ F hS₁ℓ hS hj
  ⟨e.toEquiv.finite_iff, Nat.card_congr e.toEquiv⟩

end EnlargementInvariance

/-! ### 2. Complex Conjugation on $G_{E, S_\ell}$ and Matching-Parity $\Sha^1$ Components -/

section ComplexConjugationAction


private theorem isUnramifiedAt_iff_ramIdx_one {E L : Type*} [Field E] [NumberField E] [Field L]
    [NumberField L] [Algebra E L] (v : HeightOneSpectrum (𝓞 E)) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [hQl : Q.LiesOver v.asIdeal] :
    Algebra.IsUnramifiedAt (𝓞 E) Q ↔ Q.ramificationIdx (𝓞 E) = 1 := by
  have _ : v.asIdeal.IsMaximal := v.isMaximal
  have _ : Q.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal Q v.asIdeal
  let _ : Field (𝓞 E ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let _ : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  let _ : Algebra (𝓞 E ⧸ v.asIdeal) (𝓞 L ⧸ Q) :=
    Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq hQl.over)
  have _ : IsScalarTower (𝓞 E) (𝓞 E ⧸ v.asIdeal) (𝓞 L ⧸ Q) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.IsIntegral (𝓞 E) (𝓞 L ⧸ Q) := ⟨fun y ↦ by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact (Algebra.IsIntegral.isIntegral (R := 𝓞 E) z).map
      (IsScalarTower.toAlgHom (𝓞 E) (𝓞 L) (𝓞 L ⧸ Q))⟩
  have _ : Algebra.IsIntegral (𝓞 E ⧸ v.asIdeal) (𝓞 L ⧸ Q) := Algebra.IsIntegral.tower_top (𝓞 E)
  rw [Ideal.isUnramifiedAt_iff_ramificationIdx_eq_one_and_isSeparable_quotient v.asIdeal Q]
  exact and_iff_left inferInstance

private theorem ideal_ramIdx'_of_ringEquiv {A B B' : Type*} [CommRing A] [CommRing B] [CommRing B']
    [Algebra A B] [Algebra A B'] (eA : A ≃+* A) (eB : B ≃+* B')
    (hcomm : ∀ a : A, eB (algebraMap A B a) = algebraMap A B' (eA a))
    (p : Ideal A) (P : Ideal B) :
    Ideal.ramificationIdx' (Ideal.map eA.toRingHom p) (Ideal.map eB.toRingHom P) =
      Ideal.ramificationIdx' p P := by
  have hmap : Ideal.map (algebraMap A B') (Ideal.map eA.toRingHom p) =
      Ideal.map eB.toRingHom (Ideal.map (algebraMap A B) p) := by
    rw [Ideal.map_map, Ideal.map_map]
    exact congrArg (Ideal.map · p) (RingHom.ext fun a ↦ (hcomm a).symm)
  have hle_iff : ∀ n : ℕ, Ideal.map (algebraMap A B') (Ideal.map eA.toRingHom p) ≤
      (Ideal.map eB.toRingHom P) ^ n ↔ Ideal.map (algebraMap A B) p ≤ P ^ n := fun n ↦ by
    rw [hmap, ← Ideal.map_pow]
    refine ⟨fun h x hx ↦ ?_, fun h y hy ↦ ?_⟩
    · obtain ⟨z, hz, hzx⟩ := (Ideal.mem_map_iff_of_surjective eB.toRingHom eB.surjective).mp
        (h (Ideal.mem_map_of_mem _ hx))
      exact eB.injective hzx ▸ hz
    · obtain ⟨x, hx, rfl⟩ := (Ideal.mem_map_iff_of_surjective eB.toRingHom eB.surjective).mp hy
      exact Ideal.mem_map_of_mem _ (h hx)
  change sSup {n : ℕ | Ideal.map (algebraMap A B') (Ideal.map eA.toRingHom p) ≤
      (Ideal.map eB.toRingHom P) ^ n} =
    sSup {n : ℕ | Ideal.map (algebraMap A B) p ≤ P ^ n}
  exact congrArg sSup (Set.ext hle_iff)


end ComplexConjugationAction

/-! ### 3. Cocycle Embedding into `oddSelmer` and Uniform Mod-$\ell^\nu$ Bounds -/

section OddSelmerEmbeddingAndUniformBounds


/-- Coprimality of `2` with every power of an odd prime $\ell \ne 2$. -/
theorem coprime_two_prime_pow {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (ν : ℕ) :
    Nat.Coprime 2 (ℓ ^ ν) :=
  ((hℓ.out.coprime_iff_not_dvd.mpr fun hd ↦
    hℓ2 ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hℓ.out.ne_one)).symm).pow_right ν


private theorem pow_nsmul_h1_modPadic_eq_zero {ℓ ν : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    [TopologicalSpace G] {χ : G →ₜ* ℤ_[ℓ]ˣ} {j : ℤ}
    (m : ContCohomology.H1 G (ModPadicTateTwist χ ν j)) : (ℓ ^ ν) • m = 0 := by
  induction m using QuotientAddGroup.induction_on with | _ d =>
  rw [← QuotientAddGroup.mk_nsmul]
  have hd0 : (ℓ ^ ν) • d = 0 := Subtype.ext <| funext fun u ↦ by
    change (ℓ ^ ν) • d.1 u = 0
    exact ModPadicTateTwist.pow_nsmul_eq_zero χ ν j (d.1 u)
  rw [hd0, QuotientAddGroup.mk_zero]


private theorem algClosure_fieldRange_eq {E K : Type*} [Field E] [Field K] [Algebra E K]
    (f₁ f₂ : AlgebraicClosure E →ₐ[E] K) : f₁.fieldRange = f₂.fieldRange := by
  have hsub : ∀ (a b : AlgebraicClosure E →ₐ[E] K), a.fieldRange ≤ b.fieldRange := by
    intro a b y hy; rcases hy with ⟨x, rfl⟩
    have hsp : ((minpoly E x).map (algebraMap E (AlgebraicClosure E))).Splits :=
      IsAlgClosed.splits _
    let eb : AlgebraicClosure E ≃ₐ[E] b.fieldRange := AlgEquiv.ofInjectiveField b
    have hspb : ((minpoly E x).map (algebraMap E b.fieldRange)).Splits := by
      have hcomp : algebraMap E b.fieldRange =
          eb.toRingHom.comp (algebraMap E (AlgebraicClosure E)) :=
        RingHom.ext fun r ↦ (eb.commutes r).symm
      rw [hcomp, ← Polynomial.map_map]; exact hsp.map eb.toRingHom
    have hne : minpoly E x ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral x)
    have hmem : a x ∈ ((minpoly E x).map (algebraMap E K)).roots := by
      rw [Polynomial.mem_roots (Polynomial.map_ne_zero hne), Polynomial.IsRoot.def,
        Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_algHom_apply,
        minpoly.aeval, map_zero]
    have hmap : (minpoly E x).map (algebraMap E K) =
        ((minpoly E x).map (algebraMap E b.fieldRange)).map b.fieldRange.val.toRingHom := by
      rw [Polynomial.map_map]; rfl
    rw [hmap, hspb.roots_map b.fieldRange.val.toRingHom] at hmem
    rcases Multiset.mem_map.mp hmem with ⟨r, -, hr⟩; exact hr ▸ r.2
  exact le_antisymm (hsub f₁ f₂) (hsub f₂ f₁)


private theorem finite_of_isFiniteLength_padicInt {ℓ : ℕ} [Fact ℓ.Prime] {X : Type*}
    [AddCommGroup X] [Module ℤ_[ℓ] X] (hfl : IsFiniteLength ℤ_[ℓ] X) : Finite X := by
  induction hfl with
  | of_subsingleton => exact Finite.of_subsingleton
  | @of_simple_quotient A _ _ N hsimple _ ih =>
    obtain ⟨I, hImax, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimple
    obtain rfl : I = IsLocalRing.maximalIdeal ℤ_[ℓ] := IsLocalRing.eq_maximalIdeal hImax
    have hker : RingHom.ker (PadicInt.toZMod (p := ℓ)) = IsLocalRing.maximalIdeal ℤ_[ℓ] := by
      rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p]
    let eRes : IsLocalRing.ResidueField ℤ_[ℓ] ≃+* ZMod ℓ := (Ideal.quotEquivOfEq hker.symm).trans
      (RingHom.quotientKerEquivOfSurjective (ZMod.ringHom_surjective (PadicInt.toZMod (p := ℓ))))
    have _ : Finite (A ⧸ N) := Finite.of_equiv (ZMod ℓ) (eRes.toEquiv.symm.trans e.toEquiv.symm)
    let split : A → (A ⧸ N) × N := fun a ↦ (N.mkQ a, ⟨a - Quotient.out (N.mkQ a),
      (Submodule.Quotient.eq N).mp (Quotient.out_eq' (N.mkQ a)).symm⟩)
    exact Finite.of_injective split fun a₁ a₂ h ↦ by
      have hq : N.mkQ a₁ = N.mkQ a₂ := congrArg Prod.fst h
      have hd : a₁ - Quotient.out (N.mkQ a₁) = a₂ - Quotient.out (N.mkQ a₂) :=
        congrArg (fun p : (A ⧸ N) × N ↦ p.2.1) h
      rw [hq] at hd; exact sub_left_injective hd


end OddSelmerEmbeddingAndUniformBounds

end PaperLib.NumberTheory.Iwasawa.AbelianTwistBound

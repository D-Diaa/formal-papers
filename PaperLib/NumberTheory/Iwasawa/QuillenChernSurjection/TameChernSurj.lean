module

public import PaperLib.NumberTheory.Iwasawa.InverseLimitChern.GlobalChernSurjection
public import PaperLib.NumberTheory.Iwasawa.OddPrimeEtaleTwist.IwasawaTwistFiniteness
public import PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection.BassTateFg
public import PaperLib.NumberTheory.Iwasawa.TateChernBijection.GlobalSymbolExactness
public import PaperLib.NumberTheory.Iwasawa.TateChernBijection.HermiteMilnorLimit
public import PaperLib.NumberTheory.Iwasawa.UnramifiedTateTwist

/-!
# Odd-Prime Étale Tate-Twist Finiteness and Surjective $\mathbb{Z}_\ell$-Tensored Tame Chern Maps

Following J. Coates and S. Lichtenbaum (*Ann. of Math.* (2) **98** (1973), 498–550, §2), J. Tate
(*Invent. Math.* **36** (1976), 257–274, Theorems 3.1, 5.1, 6.2), H. Bass and J. Tate (*Lecture
Notes in Math.* **342**, Springer, 1973, Ch. II), and C. Soulé (*Invent. Math.* **55** (1979),
251–295, Theorems 1 and 5), this module proves unconditionally from standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`):

1. **Étale Tate-Twist Bridges, Hermite–Minkowski ${\varprojlim}^1 = 0$, Inflation & Weight-$j \ge 2$
   Finiteness**: canonical universe-polymorphic equivalence `padicTateTwistH2AddEquivLine` on
   `SouleEtaleChern`'s `PadicTateTwist`, unconditional Milnor projective-limit isomorphism
   `sRamifiedPadicTwistH2EquivInverseLimit`, place-enlargement inflation injectivity & Lagrange
   `Nat.card` divisibility, Coates–Lichtenbaum–Soulé weight-$j \ge 2$ finiteness & cardinality
   bounds directly on `H2 G (PadicTateTwist χ (j : ℤ))` (`finite_padicTwistH2_of_iwasawa`,
   `finite_sRamifiedPadicTwistH2_of_iwasawa`), and unconditional weight-$2$ finiteness on
   $\mathbb{Z}_\ell \times \mathbb{Z}_\ell$ (`finite_padicAbelian_padicTwistH2_weight_two`).
2. **Unconditional Rational Rank, Tate's Single-Prime $\ell$-Adic Criterion & Surjective
   $\mathbb{Z}_\ell$-Tensored Tame Chern Class**: combining `BassTateFg` with `DedekindRank` and
   `GlobalChernSurjection` yields unconditional finite-dimensionality of
   $\mathbb{Q} \otimes_{\mathbb{Z}} K_2(F)$, Tate's single-prime $\ell$-adic finiteness equivalence
   `finite_integralTameKernel_iff_finite_padicTensor`, all-prime-power odd-prime Galois symbol
   surjectivity `surjective_algebraicK2ModGaloisSymbol_oddPrimePow`, unconditional
   $\mathbb{Z}_\ell$-tensored tame-kernel Chern surjectivity `surjective_padicChern_numberField`
   and `surjective_unramifiedPadicChern_of_oddPrime`, and Nakayama / untensored descent onto
   `SouleEtaleChern`'s weight-$2$ étale cohomology group.
3. **Closed Ground Realizations & Sharpness Counterexamples**: ground evaluations on
   $\mathbb{Z}_3^2$, $\mathbb{Q}$, $\mathbb{Z}[i]$, and $S = \{(3), (7)\}$, alongside weight $i = 1$
   Kummer infinitude, dyadic $\ell = 2$ failures, and divisible-cokernel snake sharpness.
-/

public section

open PaperLib.Algebra.KTheory

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField PowerSeries
open TauCeti TauCeti.ClassFieldTheory TauCeti.ContCohomology
open PaperLib PaperLib.Algebra.KTheory PaperLib.Iwasawa
open PaperLib.NumberTheory.Iwasawa.MatsumotoSteinberg
open PaperLib.NumberTheory.Iwasawa.InverseLimitChern
open PaperLib.NumberTheory.Iwasawa.OddPrimeEtaleTwist
open PaperLib.NumberTheory.Iwasawa.TameKernelFinite
open PaperLib.NumberTheory.Iwasawa.TameKernelSequence
open scoped NumberField Pointwise Polynomial PowerSeries TensorProduct Topology

namespace PaperLib.NumberTheory.Iwasawa

universe u

/-! ### 1. Étale Tate-Twist Bridges, Milnor ${\varprojlim}^1 = 0$, Inflation & $H^2$ Finiteness -/

section EtaleTateTwistFiniteness

open IsLocalRing PaperLib.Iwasawa.CoatesLichtenbaumTorsion PaperLib.Iwasawa.LambdaTorsionFiniteness
open PaperLib.Iwasawa.ProcyclicBase PaperLib.Iwasawa.ProcyclicDescent
open scoped PaperLib.EtaleCohomology.SouleChernSurjectivity PaperLib.Iwasawa.TateChernBijection

/-- Universe-polymorphic degree-$2$ continuous cohomology isomorphism identifying
`SouleEtaleChern`'s `H2 G (PadicTateTwist χ r)` with `H2 G (CyclotomicTwist.PadicTateLine χ r)`
for any topological group `G : Type u` (`\label{def:skce-tcs-twist-bridges}`). -/
def padicTateTwistH2AddEquivLine {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (r : ℤ) :
    H2 G (PadicTateTwist χ r) ≃+ H2 G (CyclotomicTwist.PadicTateLine χ r) :=
  let e : PadicTateTwist χ r ≃+ CyclotomicTwist.PadicTateLine χ r :=
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  explicitCoeff2Equiv G (PadicTateTwist χ r) e
    ((CyclotomicTwist.PadicTateLine.isInducing_val χ r).continuous_iff.mpr
      (PadicTateTwist.isInducing_val χ r).continuous)
    ((PadicTateTwist.isInducing_val χ r).continuous_iff.mpr
      (CyclotomicTwist.PadicTateLine.isInducing_val χ r).continuous)
    (fun g x ↦ CyclotomicTwist.PadicTateLine.ext <| by simp [e])

/-- Carrier identity equating `primesAboveSet F ℓ` with the prime-above-$\ell$ sets across
`QuillenChernSurjection`, `TateChernBijection`, and `OddPrimeEtaleTwist`
(`\label{def:skce-tcs-twist-bridges}`). -/
theorem primesAboveSet_eq_carriers (F : Type u) [Field F] (ℓ : ℕ) :
    primesAboveSet F ℓ = QuillenChernSurjection.primesAbovePrimeSet F ℓ ∧
      primesAboveSet F ℓ = TateChernBijection.sPrimesAboveSet F ℓ ∧
      primesAboveSet F ℓ = OddPrimeEtaleTwist.primesAbovePrime F ℓ :=
  ⟨Set.ext fun _ ↦ mem_primesAboveSet_iff.trans Iff.rfl,
    Set.ext fun _ ↦ mem_primesAboveSet_iff.trans Iff.rfl,
    Set.ext fun _ ↦ mem_primesAboveSet_iff.trans Iff.rfl⟩

/-- **Unconditional Hermite–Minkowski Milnor ${\varprojlim}^1 = 0$ Isomorphism on
`PadicTateTwist`**: for every prime $\ell$, number field $F$, finite place set $S \supseteq S_\ell$,
and integer weight $r \in \mathbb{Z}$, $H^2(G_{F, S}, \mathbb{Z}_\ell(r))$ is canonically isomorphic
to the inverse limit of finite-level cohomology $H^2(G_{F, S}, (\mathbb{Z}/\ell^n\mathbb{Z})(r))$
(`\label{def:skce-tcs-twist-bridges}`). -/
def sRamifiedPadicTwistH2EquivInverseLimit (ℓ : ℕ) [Fact ℓ.Prime] {F : Type u} [Field F]
    [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite)
    (hSℓ : TateChernBijection.sPrimesAboveSet F ℓ ⊆ S) (r : ℤ) :
    H2 (TateChernBijection.sRamifiedGaloisGroup F S)
        (PadicTateTwist (TateChernBijection.sRamifiedCyclotomicChar ℓ F S hSℓ) r) ≃+
      EtaleCohomology.SouleChernSurjectivity.InverseLimitTower
        (fun n ↦ H2 (TateChernBijection.sRamifiedGaloisGroup F S)
          (CyclotomicTwist.ModPowTateTwist
            (TateChernBijection.sRamifiedCyclotomicChar ℓ F S hSℓ) r n))
        (TateChernBijection.tateModPowH2Reduce
          (TateChernBijection.sRamifiedCyclotomicChar ℓ F S hSℓ) r) :=
  (padicTateTwistH2AddEquivLine (TateChernBijection.sRamifiedCyclotomicChar ℓ F S hSℓ) r).trans
    (TateChernBijection.h2SRamifiedGroupPadicTateLineEquivInverseLimit ℓ hSfin hSℓ r)

/-- **Unconditional Place-Enlargement & Global Inflation Injectivity and Cardinality Divisibility**:
for every prime $\ell$, number field $F$, $S_\ell \subseteq S_1 \subseteq S_2$, and weight
$r \ne 1$, both `sRamifiedPlaceInflation` and `sRamifiedPadicInflation` are injective on
`PadicTateTwist`, and finiteness at $S_2$ transfers to $S_1$ with Lagrange divisibility of
`Nat.card` (`\label{thm:skce-tcs-inflation-divisibility}`). -/
theorem injective_and_dvd_card_sRamifiedPlaceInflation (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u)
    [Field F] [NumberField F] {S₁ S₂ : Set (HeightOneSpectrum (𝓞 F))}
    (hSℓ₁ : primesAboveSet F ℓ ⊆ S₁) (hS : S₁ ⊆ S₂) {r : ℤ} (hr : r ≠ 1) :
    Function.Injective (InverseLimitChern.sRamifiedPlaceInflation ℓ F hSℓ₁ hS r) ∧
      Function.Injective (InverseLimitChern.sRamifiedPadicInflation ℓ F S₁ hSℓ₁ r) ∧
      (Finite (H2 (InverseLimitChern.sRamifiedGaloisGroup F S₂)
          (PadicTateTwist
            (InverseLimitChern.sRamifiedCyclotomicChar ℓ F S₂ (hSℓ₁.trans hS)) r)) →
        Finite (H2 (InverseLimitChern.sRamifiedGaloisGroup F S₁)
            (PadicTateTwist (InverseLimitChern.sRamifiedCyclotomicChar ℓ F S₁ hSℓ₁) r)) ∧
          Nat.card (H2 (InverseLimitChern.sRamifiedGaloisGroup F S₁)
              (PadicTateTwist (InverseLimitChern.sRamifiedCyclotomicChar ℓ F S₁ hSℓ₁) r)) ∣
            Nat.card (H2 (InverseLimitChern.sRamifiedGaloisGroup F S₂)
              (PadicTateTwist
                (InverseLimitChern.sRamifiedCyclotomicChar ℓ F S₂ (hSℓ₁.trans hS)) r))) := by
  let inf₁₂ := InverseLimitChern.sRamifiedPlaceInflation ℓ F hSℓ₁ hS r
  have hinj₁ : Function.Injective (InverseLimitChern.sRamifiedPadicInflation ℓ F S₁ hSℓ₁ r) :=
    InverseLimitChern.injective_sRamifiedPadicInflation_of_ne_one ℓ F S₁ hSℓ₁ hr
  have hinj₁₂ : Function.Injective inf₁₂ := fun x y hxy ↦ hinj₁ <| by
    have hcomp := InverseLimitChern.sRamifiedPadicInflation_comp_placeInflation ℓ F hSℓ₁ hS r
    exact (DFunLike.congr_fun hcomp x).symm.trans
      ((congrArg (InverseLimitChern.sRamifiedPadicInflation ℓ F S₂ (hSℓ₁.trans hS) r) hxy).trans
        (DFunLike.congr_fun hcomp y))
  refine ⟨hinj₁₂, hinj₁, fun hFin₂ ↦ ?_⟩
  have hFin₁ := @Finite.of_injective _ _ hFin₂ inf₁₂ hinj₁₂
  have hcard_rng : Nat.card inf₁₂.range = Nat.card
      (H2 (InverseLimitChern.sRamifiedGaloisGroup F S₁)
        (PadicTateTwist (InverseLimitChern.sRamifiedCyclotomicChar ℓ F S₁ hSℓ₁) r)) :=
    Nat.card_congr (Equiv.ofInjective inf₁₂ hinj₁₂).symm
  refine ⟨hFin₁, ?_⟩
  rw [← hcard_rng]
  exact ⟨inf₁₂.range.index, (AddSubgroup.card_mul_index inf₁₂.range).symm⟩

private theorem finite_z1_of_finite_h1 {G : Type u} [Group G] [TopologicalSpace G]
    (A : Type u) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [DistribMulAction G A] [ContinuousSMul G A] [Finite A] (hH1 : Finite (H1 G A)) :
    Finite (Z1 G A) := by
  have _ : Finite (H1 G A) := hH1
  let rep : H1 G A → Z1 G A := Function.surjInv (QuotientAddGroup.mk'_surjective _)
  have hcob : ∀ z : Z1 G A, ∃ a : A, ∀ g : G, (z - rep (H1pi G A z)).1 g = g • a - a := fun z ↦ by
    have h0 : H1pi G A (z - rep (H1pi G A z)) = 0 := by
      rw [map_sub, Function.surjInv_eq (QuotientAddGroup.mk'_surjective _) (H1pi G A z), sub_self]
    obtain ⟨a, ha⟩ := mem_B1_iff.mp (H1pi_eq_zero_iff.mp h0)
    exact ⟨a, fun g ↦ (ha g).symm⟩
  choose aOf haOf using hcob
  refine Finite.of_injective (fun z : Z1 G A ↦ (H1pi G A z, aOf z)) fun z₁ z₂ heq ↦ ?_
  have h1 : H1pi G A z₁ = H1pi G A z₂ := congrArg Prod.fst heq
  have h2 : aOf z₁ = aOf z₂ := congrArg Prod.snd heq
  have hdiff : z₁ - rep (H1pi G A z₁) = z₂ - rep (H1pi G A z₂) := Subtype.ext <| funext fun g ↦ by
    rw [haOf z₁ g, haOf z₂ g, h2]
  rw [h1] at hdiff
  exact sub_left_inj.mp hdiff

/-- **Coates–Lichtenbaum–Soulé Weight-$j \ge 2$ Finiteness & Cardinality Bound on `PadicTateTwist`**
(Soulé 1979, Theorem 5, and Coates–Lichtenbaum 1973, §2): under Iwasawa twisted coinvariant control
at an odd prime $\ell \ne 2$ and weight $j \ge 2$, `H2 G (PadicTateTwist χ (j : ℤ))` is finite of
cardinality at most $\#(X_\infty / \theta_{u^j} X_\infty) \cdot C_2$
(`\label{thm:skce-tcs-h2-finiteness}`). -/
theorem finite_padicTwistH2_of_iwasawa {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) {j : ℕ} (hj : 2 ≤ j)
    (e C₂ : ℕ) {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ)
    (hFinH1 : ∀ n : ℕ, Finite (H1 G (OddPrimeEtaleTwist.cyclotomicZModTwist χ (j : ℤ) n)))
    (Hinf : Subgroup (OddPrimeEtaleTwist.modPrimeCyclotomicSubgroup χ)) [Hinf.Normal]
    [IsClosed (Hinf : Set (OddPrimeEtaleTwist.modPrimeCyclotomicSubgroup χ))]
    (ψ : (OddPrimeEtaleTwist.modPrimeCyclotomicSubgroup χ ⧸ Hinf) ≃ₜ* unitsPrincipal ℓ (e + 1))
    (γ₀ : OddPrimeEtaleTwist.modPrimeCyclotomicSubgroup χ)
    (hγ₀ : (γ₀ : OddPrimeEtaleTwist.modPrimeCyclotomicSubgroup χ ⧸ Hinf) =
      (ψ.trans (OddPrimeEtaleTwist.principalUnitsLevelLogEquiv ℓ hℓ2 e)).symm
        (Multiplicative.ofAdd 1))
    (u : principalUnits ℤ_[ℓ])
    {Xinf : Type*} [AddCommGroup Xinf] [Module ℤ_[ℓ] Xinf] [Module ℤ_[ℓ]⟦X⟧ Xinf]
    [IsScalarTower ℤ_[ℓ] ℤ_[ℓ]⟦X⟧ Xinf] [Module.Finite ℤ_[ℓ]⟦X⟧ Xinf]
    (hTors : Module.IsTorsion ℤ_[ℓ]⟦X⟧ Xinf) {P : ℤ_[ℓ]⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[ℓ]⟦X⟧ Xinf = Ideal.span {P})
    (hneQ : ((evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-(j : ℤ)))) P : ℤ_[ℓ]) :
        ℚ_[ℓ]) ≠ 0)
    (ctrl : ∀ n : ℕ, CohomologySynthesis.ModPowTwistedCoinvariants u (j : ℤ) Xinf n →+
      coinvariants (OddPrimeEtaleTwist.conjEndH1 Hinf
        (OddPrimeEtaleTwist.cyclotomicZModTwist χ (j : ℤ) n) γ₀))
    (hctrl : ∀ n : ℕ, Function.Surjective (ctrl n))
    (hFinI : ∀ n : ℕ, Finite (invariants (OddPrimeEtaleTwist.conjEndH2 Hinf
      (OddPrimeEtaleTwist.cyclotomicZModTwist χ (j : ℤ) n) γ₀)))
    (hbddI : ∀ n : ℕ, Nat.card (invariants (OddPrimeEtaleTwist.conjEndH2 Hinf
      (OddPrimeEtaleTwist.cyclotomicZModTwist χ (j : ℤ) n) γ₀)) ≤ C₂) :
    let θ := CoatesLichtenbaumTorsion.twistSeries
      (((u ^ (j : ℤ) : principalUnits ℤ_[ℓ]) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])
    Finite (H2 G (PadicTateTwist χ (j : ℤ))) ∧
      Nat.card (H2 G (PadicTateTwist χ (j : ℤ))) ≤ Nat.card (QuotSMulTop θ Xinf) * C₂ := by
  intro θ
  obtain ⟨_, hFinQuot, _, hModBdd⟩ :=
    OddPrimeEtaleTwist.finite_and_modPow_bdd_of_padic_eval_ne_zero u hj hTors hchar hneQ
  let _ : Fintype (QuotSMulTop θ Xinf) := @Fintype.ofFinite _ hFinQuot
  have hFinMod : ∀ n : ℕ, Finite (CohomologySynthesis.ModPowTwistedCoinvariants u (j : ℤ) Xinf n) :=
    fun n ↦ Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have hFinC : ∀ n : ℕ, Finite (coinvariants (OddPrimeEtaleTwist.conjEndH1 Hinf
      (OddPrimeEtaleTwist.cyclotomicZModTwist χ (j : ℤ) n) γ₀)) :=
    fun n ↦ @Finite.of_surjective _ _ (hFinMod n) (ctrl n) (hctrl n)
  have hBddC : ∀ n : ℕ, Nat.card (coinvariants (OddPrimeEtaleTwist.conjEndH1 Hinf
      (OddPrimeEtaleTwist.cyclotomicZModTwist χ (j : ℤ) n) γ₀)) ≤
        Nat.card (QuotSMulTop θ Xinf) := fun n ↦ by
    let _ : Fintype (CohomologySynthesis.ModPowTwistedCoinvariants u (j : ℤ) Xinf n) :=
      @Fintype.ofFinite _ (hFinMod n)
    exact (Nat.card_le_card_of_surjective (ctrl n) (hctrl n)).trans (hModBdd n)
  have hZ1 : ∀ n : ℕ, Finite (Z1 G (CyclotomicTwist.ModPowTateTwist χ (j : ℤ) n)) := fun n ↦ by
    let e1 : H1 G (CyclotomicTwist.ModPowTateTwist χ (j : ℤ) n) ≃+
        H1 G (OddPrimeEtaleTwist.cyclotomicZModTwist χ (j : ℤ) n) :=
      explicitCoeff1Equiv G (CyclotomicTwist.ModPowTateTwist χ (j : ℤ) n)
        (CyclotomicTwist.ModPowTateTwist.equivZModTwist χ (j : ℤ) n)
        continuous_of_discreteTopology continuous_of_discreteTopology
        (CyclotomicTwist.ModPowTateTwist.equivZModTwist_smul χ (j : ℤ) n)
    exact finite_z1_of_finite_h1 _ (@Finite.of_equiv _ _ (hFinH1 n) e1.symm.toEquiv)
  have hLevel2 : ∀ n : ℕ, Finite (H2 G (CyclotomicTwist.ModPowTateTwist χ (j : ℤ) n)) ∧
      Nat.card (H2 G (CyclotomicTwist.ModPowTateTwist χ (j : ℤ) n)) ≤
        Nat.card (QuotSMulTop θ Xinf) * C₂ := fun n ↦ by
    obtain ⟨_, hFin2, hLe2⟩ :=
      OddPrimeEtaleTwist.oddPrime_cyclotomicTower_h2_bound hℓ2 hj e n χ Hinf ψ γ₀ hγ₀
        (hFinC n) (hFinI n)
    let e2 : H2 G (CyclotomicTwist.ModPowTateTwist χ (j : ℤ) n) ≃+
        H2 G (OddPrimeEtaleTwist.cyclotomicZModTwist χ (j : ℤ) n) :=
      explicitCoeff2Equiv G (CyclotomicTwist.ModPowTateTwist χ (j : ℤ) n)
        (CyclotomicTwist.ModPowTateTwist.equivZModTwist χ (j : ℤ) n)
        continuous_of_discreteTopology continuous_of_discreteTopology
        (CyclotomicTwist.ModPowTateTwist.equivZModTwist_smul χ (j : ℤ) n)
    exact ⟨@Finite.of_equiv _ _ hFin2 e2.symm.toEquiv,
      ((Nat.card_congr e2.toEquiv).le.trans hLe2).trans (Nat.mul_le_mul (hBddC n) (hbddI n))⟩
  obtain ⟨hFinLine, hCardLine⟩ := TateChernBijection.finite_h2_padicTateLine_of_natCard_modPow_le
    χ (j : ℤ) hZ1 (fun n ↦ (hLevel2 n).1) (fun n ↦ (hLevel2 n).2)
  let eH2 := padicTateTwistH2AddEquivLine χ (j : ℤ)
  exact ⟨@Finite.of_equiv _ _ hFinLine eH2.symm.toEquiv,
    (Nat.card_congr eH2.toEquiv).le.trans hCardLine⟩

/-- **Number-Field $S$-Ramified Specialization Eliminating Degree-$1$ Finiteness Hypotheses**: over
any number field $F$ and finite place set $S \supseteq S_\ell$, Hermite–Minkowski supplies
levelwise $Z^1$ and $H^1$ finiteness unconditionally in `finite_padicTwistH2_of_iwasawa`
(`\label{thm:skce-tcs-h2-finiteness}`). -/
theorem finite_sRamifiedPadicTwistH2_of_iwasawa (F : Type u) [Field F] [NumberField F]
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) {j : ℕ} (hj : 2 ≤ j) (e C₂ : ℕ)
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite)
    (hSℓ : TateChernBijection.sPrimesAboveSet F ℓ ⊆ S)
    (Hinf : Subgroup (OddPrimeEtaleTwist.modPrimeCyclotomicSubgroup
      (TateChernBijection.sRamifiedCyclotomicChar ℓ F S hSℓ))) [Hinf.Normal]
    [IsClosed (Hinf : Set (OddPrimeEtaleTwist.modPrimeCyclotomicSubgroup
      (TateChernBijection.sRamifiedCyclotomicChar ℓ F S hSℓ)))]
    (ψ : (OddPrimeEtaleTwist.modPrimeCyclotomicSubgroup
      (TateChernBijection.sRamifiedCyclotomicChar ℓ F S hSℓ) ⧸ Hinf) ≃ₜ*
        unitsPrincipal ℓ (e + 1))
    (γ₀ : OddPrimeEtaleTwist.modPrimeCyclotomicSubgroup
      (TateChernBijection.sRamifiedCyclotomicChar ℓ F S hSℓ))
    (hγ₀ : (γ₀ : OddPrimeEtaleTwist.modPrimeCyclotomicSubgroup
        (TateChernBijection.sRamifiedCyclotomicChar ℓ F S hSℓ) ⧸ Hinf) =
      (ψ.trans (OddPrimeEtaleTwist.principalUnitsLevelLogEquiv ℓ hℓ2 e)).symm
        (Multiplicative.ofAdd 1))
    (u : principalUnits ℤ_[ℓ])
    {Xinf : Type*} [AddCommGroup Xinf] [Module ℤ_[ℓ] Xinf] [Module ℤ_[ℓ]⟦X⟧ Xinf]
    [IsScalarTower ℤ_[ℓ] ℤ_[ℓ]⟦X⟧ Xinf] [Module.Finite ℤ_[ℓ]⟦X⟧ Xinf]
    (hTors : Module.IsTorsion ℤ_[ℓ]⟦X⟧ Xinf) {P : ℤ_[ℓ]⟦X⟧}
    (hchar : TauCeti.Iwasawa.charIdeal ℤ_[ℓ]⟦X⟧ Xinf = Ideal.span {P})
    (hneQ : ((evalAtMaximalIdeal (coe_sub_one_mem_maximalIdeal (u ^ (-(j : ℤ)))) P : ℤ_[ℓ]) :
        ℚ_[ℓ]) ≠ 0)
    (ctrl : ∀ n : ℕ, CohomologySynthesis.ModPowTwistedCoinvariants u (j : ℤ) Xinf n →+
      coinvariants (OddPrimeEtaleTwist.conjEndH1 Hinf
        (OddPrimeEtaleTwist.cyclotomicZModTwist
          (TateChernBijection.sRamifiedCyclotomicChar ℓ F S hSℓ) (j : ℤ) n) γ₀))
    (hctrl : ∀ n : ℕ, Function.Surjective (ctrl n))
    (hFinI : ∀ n : ℕ, Finite (invariants (OddPrimeEtaleTwist.conjEndH2 Hinf
      (OddPrimeEtaleTwist.cyclotomicZModTwist
        (TateChernBijection.sRamifiedCyclotomicChar ℓ F S hSℓ) (j : ℤ) n) γ₀)))
    (hbddI : ∀ n : ℕ, Nat.card (invariants (OddPrimeEtaleTwist.conjEndH2 Hinf
      (OddPrimeEtaleTwist.cyclotomicZModTwist
        (TateChernBijection.sRamifiedCyclotomicChar ℓ F S hSℓ) (j : ℤ) n) γ₀)) ≤ C₂) :
    let θ := CoatesLichtenbaumTorsion.twistSeries
      (((u ^ (j : ℤ) : principalUnits ℤ_[ℓ]) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])
    Finite (H2 (TateChernBijection.sRamifiedGaloisGroup F S)
        (PadicTateTwist (TateChernBijection.sRamifiedCyclotomicChar ℓ F S hSℓ) (j : ℤ))) ∧
      Nat.card (H2 (TateChernBijection.sRamifiedGaloisGroup F S)
        (PadicTateTwist (TateChernBijection.sRamifiedCyclotomicChar ℓ F S hSℓ) (j : ℤ))) ≤
          Nat.card (QuotSMulTop θ Xinf) * C₂ := by
  let χ := TateChernBijection.sRamifiedCyclotomicChar ℓ F S hSℓ
  let M := TateChernBijection.sRamifiedMaximalField F S
  have _ : TotallyDisconnectedSpace (TateChernBijection.sRamifiedGaloisGroup F S) :=
    inferInstanceAs (TotallyDisconnectedSpace Gal(↥M/F))
  have _ : CompactSpace (TateChernBijection.sRamifiedGaloisGroup F S) :=
    inferInstanceAs (CompactSpace Gal(↥M/F))
  have hFinH1 : ∀ n : ℕ, Finite (H1 (TateChernBijection.sRamifiedGaloisGroup F S)
      (OddPrimeEtaleTwist.cyclotomicZModTwist χ (j : ℤ) n)) := fun n ↦ by
    have h1 := TateChernBijection.finite_h1_modPowTateTwist_sRamifiedGalois hSfin le_rfl χ (j : ℤ) n
    let e1 : H1 (TateChernBijection.sRamifiedGaloisGroup F S)
        (CyclotomicTwist.ModPowTateTwist χ (j : ℤ) n) ≃+
          H1 (TateChernBijection.sRamifiedGaloisGroup F S)
            (OddPrimeEtaleTwist.cyclotomicZModTwist χ (j : ℤ) n) :=
      explicitCoeff1Equiv _ (CyclotomicTwist.ModPowTateTwist χ (j : ℤ) n)
        (CyclotomicTwist.ModPowTateTwist.equivZModTwist χ (j : ℤ) n)
        continuous_of_discreteTopology continuous_of_discreteTopology
        (CyclotomicTwist.ModPowTateTwist.equivZModTwist_smul χ (j : ℤ) n)
    exact @Finite.of_equiv _ _ h1 e1.toEquiv
  exact finite_padicTwistH2_of_iwasawa hℓ2 hj e C₂ χ hFinH1 Hinf ψ γ₀ hγ₀ u hTors hchar hneQ
    ctrl hctrl hFinI hbddI

/-- **Unconditional Weight-$2$ `PadicTateTwist` Finiteness on $\mathbb{Z}_\ell \times
\mathbb{Z}_\ell$**: for every odd prime $\ell \ne 2$,
`H2 (PadicAbelianTower ℓ) (PadicTateTwist (padicAbelianChar ℓ) 2)` is finite of cardinality at most
$\ell$ (`\label{thm:skce-tcs-h2-finiteness}`). -/
theorem finite_padicAbelian_padicTwistH2_weight_two {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) :
    Finite (H2 (CohomologySynthesis.PadicAbelianTower ℓ)
        (PadicTateTwist (CohomologySynthesis.padicAbelianChar ℓ) 2)) ∧
      Nat.card (H2 (CohomologySynthesis.PadicAbelianTower ℓ)
        (PadicTateTwist (CohomologySynthesis.padicAbelianChar ℓ) 2)) ≤ ℓ := by
  let G := CohomologySynthesis.PadicAbelianTower ℓ
  let N := CohomologySynthesis.padicAbelianBaseSubgroup ℓ
  let χ := CohomologySynthesis.padicAbelianChar ℓ
  have hℓ3 : 3 ≤ ℓ := by
    have h2 := hℓ.out.two_le
    omega
  have _ : IsClosed (N : Set G) := CohomologySynthesis.isClosed_padicAbelianBaseSubgroup ℓ
  have hZ1 : ∀ n : ℕ, Finite (Z1 G (CyclotomicTwist.ModPowTateTwist χ 2 n)) := fun n ↦
    finite_z1_of_finite_h1 _ (CohomologySynthesis.padicAbelian_subsingleton_H2_and_finite_H1 ℓ n).2
  have hLevel2 : ∀ n : ℕ, Finite (H2 G (CyclotomicTwist.ModPowTateTwist χ 2 n)) ∧
      Nat.card (H2 G (CyclotomicTwist.ModPowTateTwist χ 2 n)) ≤ ℓ := fun n ↦ by
    let _ := ProcyclicDescent.instDistribMulActionQuotH1 N
      (M := CyclotomicTwist.ModPowTateTwist χ 2 n)
    let _ := ProcyclicDescent.instDistribMulActionQuotH2 N
      (M := CyclotomicTwist.ModPowTateTwist χ 2 n)
    rcases eq_or_ne n 0 with rfl | hn0
    · have _ : Subsingleton (H2 G (CyclotomicTwist.ModPowTateTwist χ 2 0)) :=
        subsingleton_H2_of_subsingleton_coefficients G _
      exact ⟨Finite.of_subsingleton, Nat.card_unique.le.trans hℓ.out.pos⟩
    · have hMp : IsAddPGroup ℓ (CyclotomicTwist.ModPowTateTwist χ 2 n) :=
        fun x ↦ ⟨n, CyclotomicTwist.ModPowTateTwist.pow_nsmul_eq_zero χ 2 n x⟩
      obtain ⟨f, g, hf_inj, hfg_ex, _⟩ := hochschildSerre_zpQuotient_shortExact N
        (CohomologySynthesis.padicAbelianQuotEquiv ℓ) hMp
      have hSubInv := (CohomologySynthesis.padicAbelian_subsingleton_H2_and_finite_H1 ℓ n).1
      have hf_surj : Function.Surjective f := fun y ↦ (hfg_ex y).mp (hSubInv.elim (g y) 0)
      let eCoinv := CohomologySynthesis.padicAbelianCoinvariantsEquivZMod hℓ3
        (Nat.pos_of_ne_zero hn0)
      let eTot := eCoinv.symm.trans (AddEquiv.ofBijective f ⟨hf_inj, hf_surj⟩)
      have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
      exact ⟨Finite.of_equiv (ZMod ℓ) eTot.toEquiv,
        (Nat.card_congr eTot.symm.toEquiv).le.trans_eq (Nat.card_zmod ℓ)⟩
  obtain ⟨hFinLine, hCardLine⟩ := TateChernBijection.finite_h2_padicTateLine_of_natCard_modPow_le
    χ 2 hZ1 (fun n ↦ (hLevel2 n).1) (fun n ↦ (hLevel2 n).2)
  let eH2 := padicTateTwistH2AddEquivLine χ 2
  exact ⟨@Finite.of_equiv _ _ hFinLine eH2.symm.toEquiv,
    (Nat.card_congr eH2.toEquiv).le.trans hCardLine⟩

end EtaleTateTwistFiniteness

/-! ### 2. Tate's Single-Prime $\ell$-Adic Criterion & Surjective $\mathbb{Z}_\ell$-Chern Maps -/

section PadicTameChernSurjectivity

open scoped PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol
  PaperLib.NumberTheory.Iwasawa.QuillenChernSurjection

private theorem moduleFinite_ratTensor {M : Type u} [AddCommGroup M] [Module.Finite ℤ M] :
    Module.Finite ℚ (ℚ ⊗[ℤ] M) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := M)
  let sQ : Finset (ℚ ⊗[ℤ] M) := s.image fun m ↦ (1 : ℚ) ⊗ₜ[ℤ] m
  let topQ : Submodule ℚ (ℚ ⊗[ℤ] M) := Submodule.span ℚ (sQ : Set (ℚ ⊗[ℤ] M))
  refine ⟨⟨sQ, ?_⟩⟩
  rw [eq_top_iff]
  intro t _
  refine TensorProduct.inductionOn t (fun q m ↦ ?_)
    fun _ _ h₁ h₂ ↦ topQ.add_mem h₁ h₂
  have hm_mem : m ∈ Submodule.span ℤ (s : Set M) := hs.symm ▸ Submodule.mem_top
  have h1m : (1 : ℚ) ⊗ₜ[ℤ] m ∈ topQ :=
    Submodule.span_induction
      (fun x hx ↦ Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx))))
      (by simp)
      (fun x y _ _ hx hy ↦ by
        rw [TensorProduct.tmul_add]
        exact topQ.add_mem hx hy)
      (fun (n : ℤ) x _ hx ↦ by
        have heq : (1 : ℚ) ⊗ₜ[ℤ] (n • x) = (n : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] x) := by
          rw [← TensorProduct.smul_tmul, zsmul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [heq]
        exact topQ.smul_mem (n : ℚ) hx) hm_mem
  have hqm : q ⊗ₜ[ℤ] m = q • ((1 : ℚ) ⊗ₜ[ℤ] m) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hqm]
  exact topQ.smul_mem q h1m

/-- **Unconditional Finite-Dimensionality of $\mathbb{Q} \otimes_{\mathbb{Z}} K_2(F)$ &
Rational-Rank Finiteness Equivalence**: over every number field $F$, `BassTateFg` implies that
$\mathbb{Q} \otimes_{\mathbb{Z}} K_2(F)$ is finite-dimensional over $\mathbb{Q}$ and that
`integralTameKernel (𝓞 F) F` is finite if and only if $K_2(F)$ is $\mathbb{Z}$-torsion (equivalently
`rationalRank = 0`) (`\label{thm:skce-tcs-single-prime-criterion}`). -/
theorem moduleFinite_ratTensor_and_finite_tameKernel_iff (F : Type u) [Field F] [NumberField F] :
    Module.Finite ℚ (ℚ ⊗[ℤ] Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) ∧
      (Finite (DedekindBoundary.integralTameKernel (𝓞 F) F) ↔
        Module.IsTorsion ℤ (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F))) ∧
      (Finite (DedekindBoundary.integralTameKernel (𝓞 F) F) ↔
        DedekindRank.rationalRank (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) = 0) := by
  have _ : Module.Finite ℤ (QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F) :=
    Module.Finite.iff_addGroup_fg.mpr (fg_algebraicK2TameKernel_numberField F).1
  have _ : Module.Finite ℚ (ℚ ⊗[ℤ] QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F) :=
    moduleFinite_ratTensor
  have hfinQ : Module.Finite ℚ (ℚ ⊗[ℤ] Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) :=
    Module.Finite.equiv (QuillenChernSurjection.ratTensorAlgebraicK2TameKernelEquiv F)
  have hfin_eqv : Finite (DedekindBoundary.integralTameKernel (𝓞 F) F) ↔
      Finite (QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F) :=
    (QuillenChernSurjection.algebraicK2TameKernelEquivMilnor (𝓞 F) F).toEquiv.finite_iff.symm
  have hrk_eq : DedekindRank.rationalRank (QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F) =
      DedekindRank.rationalRank (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) :=
    (QuillenChernSurjection.rationalRank_algebraicK2TameKernel_eq_field F ∅).1
  have hiff_rk : Finite (DedekindBoundary.integralTameKernel (𝓞 F) F) ↔
      DedekindRank.rationalRank (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) = 0 := by
    rw [hfin_eqv, DedekindRank.finite_iff_rationalRank_eq_zero, hrk_eq]
  have hiff_tors : Finite (DedekindBoundary.integralTameKernel (𝓞 F) F) ↔
      Module.IsTorsion ℤ (Additive (PaperLib.Algebra.KTheory.AlgebraicK2 F)) := by
    rw [hfin_eqv, DedekindRank.finite_iff_rationalRank_eq_zero,
      ← DedekindRank.isTorsion_iff_rationalRank_eq_zero,
      ← QuillenChernSurjection.isTorsion_algebraicK2_iff_tameKernel]
  exact ⟨hfinQ, hiff_tors, hiff_rk⟩

/-- **Single-Prime $\mathbb{Z}_\ell$-Tensor Finiteness Criterion on Finitely Generated Abelian
Groups**: if `A` is finitely generated over $\mathbb{Z}$ and `ℤ_[ℓ] ⊗[ℤ] A` is finite for a single
prime $\ell$, then `A` is finite (`\label{thm:skce-tcs-single-prime-criterion}`). -/
theorem finite_of_finite_padicIntTensor (ℓ : ℕ) [Fact ℓ.Prime] (A : Type u) [AddCommGroup A]
    [Module.Finite ℤ A] (hfin : Finite (ℤ_[ℓ] ⊗[ℤ] A)) : Finite A := by
  rw [DedekindRank.finite_iff_rationalRank_eq_zero]
  by_contra hrk
  have hpos : 0 < DedekindRank.rationalRank A := Nat.pos_of_ne_zero hrk
  obtain ⟨T, _, _, ⟨eA⟩⟩ := DedekindRank.exists_free_prod_finite_and_rationalRank A
  let proj : (Fin (DedekindRank.rationalRank A) → ℤ) × T →+ ℤ :=
    { toFun := fun q ↦ q.1 ⟨0, hpos⟩
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let π₀ : A →ₗ[ℤ] ℤ := (proj.comp eA.toAddMonoidHom).toIntLinearMap
  let evalMap : (ℤ_[ℓ] ⊗[ℤ] A) →+ ℤ_[ℓ] := (TensorProduct.rid ℤ ℤ_[ℓ]).toAddMonoidHom.comp
    (TensorProduct.map (LinearMap.id : ℤ_[ℓ] →ₗ[ℤ] ℤ_[ℓ]) π₀).toAddMonoidHom
  let a₀ : A := eA.symm (fun _ ↦ 1, 0)
  have hπ₀ : π₀ a₀ = 1 := by
    change proj (eA (eA.symm (fun _ ↦ 1, 0))) = 1
    rw [eA.apply_symm_apply]
    rfl
  have hev : ∀ c : ℤ_[ℓ], evalMap (c ⊗ₜ[ℤ] a₀) = c := fun c ↦ by
    change TensorProduct.rid ℤ ℤ_[ℓ] (c ⊗ₜ[ℤ] π₀ a₀) = c
    rw [hπ₀, TensorProduct.rid_tmul, one_smul]
  have hinj : Function.Injective (fun c : ℤ_[ℓ] ↦ c ⊗ₜ[ℤ] a₀) :=
    fun c₁ c₂ h ↦ (hev c₁).symm.trans ((congrArg evalMap h).trans (hev c₂))
  have _ : Finite ℤ_[ℓ] := @Finite.of_injective _ _ hfin _ hinj
  have hInfZ : Infinite ℤ_[ℓ] := Infinite.of_injective (fun n : ℕ ↦ (n : ℤ_[ℓ])) Nat.cast_injective
  exact hInfZ.false

/-- **Tate's Single-Prime $\ell$-Adic Tame-Kernel Finiteness Equivalence**: over every number field
$F$ and prime $\ell$, `integralTameKernel (𝓞 F) F` is finite if and only if
`ℤ_[ℓ] ⊗[ℤ] algebraicK2TameKernel (𝓞 F) F` (or its $S_\ell$-localized counterpart) is finite
(`\label{thm:skce-tcs-single-prime-criterion}`). -/
theorem finite_integralTameKernel_iff_finite_padicTensor (F : Type u) [Field F] [NumberField F]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    (Finite (DedekindBoundary.integralTameKernel (𝓞 F) F) ↔
        Finite (ℤ_[ℓ] ⊗[ℤ] QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F)) ∧
      (Finite (DedekindBoundary.integralTameKernel (𝓞 F) F) ↔
        Finite (ℤ_[ℓ] ⊗[ℤ] QuillenChernSurjection.algebraicK2STameKernel (𝓞 F) F
          (QuillenChernSurjection.primesAbovePrimeSet F ℓ))) := by
  have _ : Module.Finite ℤ (QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F) :=
    Module.Finite.iff_addGroup_fg.mpr (fg_algebraicK2TameKernel_numberField F).1
  let eM := QuillenChernSurjection.algebraicK2TameKernelEquivMilnor (𝓞 F) F
  let eS := QuillenChernSurjection.algebraicK2TameKernelPadicTensorEquivSPrime F ℓ
  have hiff₀ : Finite (DedekindBoundary.integralTameKernel (𝓞 F) F) ↔
      Finite (ℤ_[ℓ] ⊗[ℤ] QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F) :=
    ⟨fun hfin ↦ by
      have hfinK := eM.toEquiv.finite_iff.mpr hfin
      exact (@QuillenChernSurjection.surjective_one_tmul_padicIntTensor_of_finite ℓ _
        (QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F) _ hfinK).2,
     fun hfinT ↦ eM.toEquiv.finite_iff.mp (finite_of_finite_padicIntTensor ℓ _ hfinT)⟩
  exact ⟨hiff₀, hiff₀.trans eS.toEquiv.finite_iff⟩

/-- **Unconditional Universe-Polymorphic Mod-$\ell$ Galois Symbol Surjectivity on $K_2(F)$**: for
every number field `F : Type u` and odd prime $\ell \ne 2$, both `algebraicK2ModGaloisSymbol` and
`dwyerFriedlanderWeightTwoChernMod` are surjective at level $\ell$
(`\label{thm:skce-tcs-odd-prime-pow-symbol}`). -/
theorem surjective_algebraicK2ModGaloisSymbol_oddPrime_univ (F : Type u) [Field F] [NumberField F]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (hm : IsUnit (ℓ : F)) :
    Function.Surjective (QuillenChernSurjection.algebraicK2ModGaloisSymbol F ℓ hm) ∧
      Function.Surjective (QuillenChernSurjection.dwyerFriedlanderWeightTwoChernMod F ℓ hm) := by
  have hsurj : Function.Surjective (QuillenChernSurjection.algebraicK2ModGaloisSymbol F ℓ hm) :=
    fun y ↦ by
      obtain ⟨qM, hqM⟩ := TateChernBijection.surjective_galoisSymbol_of_oddPrime F hℓ.out hℓ2 hm
        ((QuillenChernSurjection.muTensorTwoH2EquivKummerTensorSquare F ℓ).symm y)
      refine ⟨(QuillenChernSurjection.algebraicK2ModEquivMilnorK2Mod F ℓ).symm qM, ?_⟩
      rw [← QuillenChernSurjection.muTensorTwoH2Equiv_galoisSymbol, AddEquiv.apply_symm_apply, hqM,
        AddEquiv.apply_symm_apply]
  exact ⟨hsurj,
    (QuillenChernSurjection.ker_range_bijective_dwyerFriedlanderWeightTwoChernMod F ℓ hm).2.2.1.mpr
      hsurj⟩

/-- **Unconditional All-Prime-Power Galois Symbol Surjectivity on $K_2(F)$**: for every number field
`F : Type`, odd prime $\ell \ne 2$, and $m \in \mathbb{N}$, both
`algebraicK2ModGaloisSymbol F (ℓ ^ m) hm` and `dwyerFriedlanderWeightTwoChernMod F (ℓ ^ m) hm` are
surjective (`\label{thm:skce-tcs-odd-prime-pow-symbol}`). -/
theorem surjective_algebraicK2ModGaloisSymbol_oddPrimePow (F : Type) [Field F] [NumberField F]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) (m : ℕ) (hm : IsUnit ((ℓ ^ m : ℕ) : F)) :
    Function.Surjective (QuillenChernSurjection.algebraicK2ModGaloisSymbol F (ℓ ^ m) hm) ∧
      Function.Surjective
        (QuillenChernSurjection.dwyerFriedlanderWeightTwoChernMod F (ℓ ^ m) hm) := by
  have hsurj : Function.Surjective
      (QuillenChernSurjection.algebraicK2ModGaloisSymbol F (ℓ ^ m) hm) := by
    rcases eq_or_ne m 0 with rfl | hm0
    · intro y
      have hz := ProjectiveGaloisSymbol.zsmul_cohom_kummerTensorSquare_eq_zero F (ℓ ^ 0) y
      have h1y : (1 : ℤ) • y = ((ℓ ^ 0 : ℕ) : ℤ) • y := congrArg (· • y) (by simp)
      have hy0 : y = 0 := (one_zsmul y).symm.trans (h1y.trans hz)
      exact ⟨0, (map_zero _).trans hy0.symm⟩
    · have _ : NeZero (ℓ ^ m) := ⟨pow_ne_zero m hℓ.out.ne_zero⟩
      let eCgs := TateChernBijection.tateMuTensorTwoH2EquivCgs F (ℓ ^ m)
      let eKum := QuillenChernSurjection.muTensorTwoH2EquivKummerTensorSquare F (ℓ ^ m)
      let φ₁ := TateChernBijection.algebraicK2GaloisSymbol F (ℓ ^ m) hm
      let φ₂ := eCgs.toAddMonoidHom.comp (eKum.symm.toAddMonoidHom.comp
        (QuillenChernSurjection.algebraicK2GaloisSymbolUnmod F (ℓ ^ m) hm))
      have hφ_eq : φ₁ = φ₂ := QuillenChernSurjection.additiveAlgebraicK2_hom_ext fun a b ↦ by
        change TateChernBijection.algebraicK2GaloisSymbol F (ℓ ^ m) hm
            (Additive.ofMul (Algebra.KTheory.milnorSym a b)) =
          eCgs (eKum.symm (QuillenChernSurjection.algebraicK2GaloisSymbolUnmod F (ℓ ^ m) hm
            (Additive.ofMul (Algebra.KTheory.milnorSym a b))))
        rw [TateChernBijection.algebraicK2GaloisSymbol_milnorSym,
          ← QuillenChernSurjection.algebraicK2ModGaloisSymbol_mk,
          ← QuillenChernSurjection.muTensorTwoH2Equiv_galoisSymbol,
          eKum.symm_apply_apply, QuillenChernSurjection.algebraicK2ModEquivMilnorK2Mod_mk_milnorSym,
          TateChernBijection.tateMuTensorTwoH2EquivCgs_galoisSymbol_symbol]
      intro y
      obtain ⟨zM, hzM⟩ := InverseLimitChern.surjective_tateGaloisSymbol_prime_pow hℓ2 m hm
        (eCgs (eKum.symm y))
      let x := (TateChernBijection.cgsMilnorK2AddEquivAlgebraicK2 F) zM
      have hφ₁x : φ₁ x = eCgs (eKum.symm y) := by
        change ContinuousGaloisSymbol.tateGaloisSymbol F (ℓ ^ m) hm
          ((TateChernBijection.cgsMilnorK2AddEquivAlgebraicK2 F).symm x) = eCgs (eKum.symm y)
        rw [AddEquiv.symm_apply_apply]
        exact hzM
      have hφ₂x : φ₂ x = eCgs (eKum.symm y) := hφ_eq ▸ hφ₁x
      have hunmod : QuillenChernSurjection.algebraicK2GaloisSymbolUnmod F (ℓ ^ m) hm x = y :=
        eKum.symm.injective (eCgs.injective hφ₂x)
      exact ⟨Submodule.Quotient.mk x,
        (QuillenChernSurjection.algebraicK2ModGaloisSymbol_mk F (ℓ ^ m) hm x).trans hunmod⟩
  exact ⟨hsurj,
    (QuillenChernSurjection.ker_range_bijective_dwyerFriedlanderWeightTwoChernMod F (ℓ ^ m)
      hm).2.2.1.mpr hsurj⟩

/-- **Unconditional Garland–Bass–Tate Projective-Limit Chern Surjectivity**: eliminating `hfg` via
`BassTateFg.fg_algebraicK2TameKernel_numberField`, any compatible family of levelwise surjective
mod-$\ell^m$ Chern maps out of `algebraicK2STameKernel (𝓞 F) F (primesAbovePrimeSet F ℓ)` induces
surjective $\mathbb{Z}_\ell$-linear Chern maps out of both the $S_\ell$-integral and integral
$\mathbb{Z}_\ell$-tensored tame kernels (`\label{thm:skce-tcs-padic-chern}`). -/
theorem surjective_padicChern_numberField (F : Type u) [Field F] [NumberField F] (ℓ : ℕ)
    [Fact ℓ.Prime] {H : ℕ → Type u} [∀ m, AddCommGroup (H m)] [∀ m, Module (ZMod (ℓ ^ m)) (H m)]
    {r : ∀ m, H (m + 1) →+ H m}
    (c : ∀ m, QuillenChernSurjection.algebraicK2STameKernel (𝓞 F) F
      (QuillenChernSurjection.primesAbovePrimeSet F ℓ) →+ H m)
    (hc : ∀ m, (r m).comp (c (m + 1)) = c m)
    (hsurj : ∀ m, Function.Surjective (ChernTwistDescent.modPowChernMap ℓ c m)) :
    Function.Surjective (EtaleChernIsomorphism.padicChernMap ℓ c hc) ∧
      Function.Surjective ((EtaleChernIsomorphism.padicChernMap ℓ c hc).comp
        (QuillenChernSurjection.algebraicK2TameKernelPadicTensorEquivSPrime F ℓ).toLinearMap) :=
  QuillenChernSurjection.surjective_padicChern_of_fg_tameKernel F ℓ
    (fg_algebraicK2TameKernel_numberField F).1 c hc hsurj

/-- **Unconditional Odd-Prime Snake-Chase & $\mathbb{Z}_\ell$-Tensored Étale Chern Surjectivity**:
for every number field `F : Type` and odd prime $\ell \ne 2$, any unramified cohomology tower
$(H_{\mathrm{et}, m} = \ker(\partial_{\mathrm{coh}, m}))_{m \in \mathbb{N}}$ with injective local
Kummer boundary comparison $\kappa_m$ receives levelwise surjective mod-$\ell^m$ Chern maps and a
**surjective** $\mathbb{Z}_\ell$-linear étale Chern map from
`ℤ_[ℓ] ⊗[ℤ] algebraicK2TameKernel (𝓞 F) F` without any finite-generation or Galois-symbol
hypothesis (`\label{thm:skce-tcs-padic-chern}`). -/
theorem surjective_unramifiedPadicChern_of_oddPrime (F : Type) [Field F] [NumberField F]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) {C : ℕ → Type*} [∀ m, AddCommGroup (C m)]
    (H_et : ∀ m, AddSubgroup (SouleEtaleSynthesis.CohomLevel F ℓ m))
    (dCoh : ∀ m, SouleEtaleSynthesis.CohomLevel F ℓ m →+ C m)
    (hram : ∀ m, H_et m = (dCoh m).ker)
    (κ : ∀ m, QuotSMulTop ((ℓ ^ m : ℕ) : ℤ) (LinearMap.range
      (QuillenChernSurjection.algebraicK2STameBoundary (𝓞 F) F
        (QuillenChernSurjection.primesAbovePrimeSet F ℓ)).toIntLinearMap) →+ C m)
    (hinj_κ : ∀ m, Function.Injective (κ m))
    (hcomm : ∀ m (q : QuotSMulTop ((ℓ ^ m : ℕ) : ℤ) (Additive (AlgebraicK2 F))),
      dCoh m (QuillenChernSurjection.algebraicK2ModGaloisSymbol F (ℓ ^ m)
        (QuillenChernSurjection.isUnit_primePow_cast
          (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)) m) q) =
        κ m (QuotSMulTop.map ((ℓ ^ m : ℕ) : ℤ)
          (QuillenChernSurjection.algebraicK2STameBoundary (𝓞 F) F
            (QuillenChernSurjection.primesAbovePrimeSet F ℓ)).toIntLinearMap.rangeRestrict q))
    (htr : ∀ m, ∀ y ∈ H_et (m + 1), SouleEtaleSynthesis.cohomStepTransition F ℓ m y ∈ H_et m) :
    let hℓF : IsUnit (ℓ : F) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)
    (∀ m (y : SouleEtaleSynthesis.CohomLevel F ℓ m), y ∈ H_et m →
        ∃ q₀ : QuotSMulTop ((ℓ ^ m : ℕ) : ℤ) (QuillenChernSurjection.algebraicK2STameKernel (𝓞 F) F
            (QuillenChernSurjection.primesAbovePrimeSet F ℓ)),
          QuillenChernSurjection.algebraicK2SIntegralChernLevel (𝓞 F) F
            (QuillenChernSurjection.primesAbovePrimeSet F ℓ) ℓ hℓF m q₀ = y) ∧
      ∃ (rSub : ∀ m, {y : SouleEtaleSynthesis.CohomLevel F ℓ (m + 1) // y ∈ H_et (m + 1)} →+
          {y : SouleEtaleSynthesis.CohomLevel F ℓ m // y ∈ H_et m}),
        ∃ (Φ : (ℤ_[ℓ] ⊗[ℤ] QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F) →+
            ChernTwistDescent.ProjLim
              (fun m ↦ {y : SouleEtaleSynthesis.CohomLevel F ℓ m // y ∈ H_et m}) rSub),
          Function.Surjective Φ := by
  intro hℓF
  let Sℓ := QuillenChernSurjection.primesAbovePrimeSet F ℓ
  let HetSub := fun m ↦ {y : SouleEtaleSynthesis.CohomLevel F ℓ m // y ∈ H_et m}
  have hsnake : ∀ m, (∀ q₀, QuillenChernSurjection.algebraicK2SIntegralChernLevel (𝓞 F) F Sℓ ℓ
          hℓF m q₀ ∈ H_et m) ∧
        ∀ y ∈ H_et m, ∃ q₀,
          QuillenChernSurjection.algebraicK2SIntegralChernLevel (𝓞 F) F Sℓ ℓ hℓF m q₀ = y :=
    fun m ↦ by
      have hgal := (surjective_algebraicK2ModGaloisSymbol_oddPrimePow F hℓ2 m
        (QuillenChernSurjection.isUnit_primePow_cast hℓF m)).1
      have hs := QuillenChernSurjection.tate_snake_chase_surjective_and_exact (𝓞 F) F Sℓ ℓ hℓF m
        (H_et m) (dCoh m) (hram m) (κ m) (hcomm m)
      exact ⟨fun q₀ ↦ (hs.1 q₀).1, (hs.2.1 hgal (hinj_κ m)).1⟩
  refine ⟨fun m y hy ↦ (hsnake m).2 y hy, ?_⟩
  have hann_all : ∀ m (z : SouleEtaleSynthesis.CohomLevel F ℓ m), (ℓ ^ m) • z = 0 := fun m z ↦ by
    rw [← natCast_zsmul]
    exact ProjectiveGaloisSymbol.zsmul_cohom_kummerTensorSquare_eq_zero F (ℓ ^ m) z
  let _ : ∀ m, Module (ZMod (ℓ ^ m)) (HetSub m) := fun m ↦
    { smul := fun a y ↦ ⟨a.val • y.1, (H_et m).nsmul_mem y.2 a.val⟩
      one_smul := fun y ↦ Subtype.ext <| by
        rcases eq_or_ne m 0 with rfl | hm0
        · have hz := hann_all 0 y.1
          have h1y : 1 • y.1 = (ℓ ^ 0) • y.1 := congrArg (· • y.1) (by simp)
          have hy0 : y.1 = 0 := (one_nsmul y.1).symm.trans (h1y.trans hz)
          change (1 : ZMod (ℓ ^ 0)).val • y.1 = y.1
          rw [hy0, smul_zero]
        · have hgt : 1 < ℓ ^ m := one_lt_pow₀ hℓ.out.one_lt hm0
          have _ : Fact (1 < ℓ ^ m) := ⟨hgt⟩
          change (1 : ZMod (ℓ ^ m)).val • y.1 = y.1
          rw [ZMod.val_one, one_nsmul]
      mul_smul := fun a b y ↦ Subtype.ext <| by
        have hmod : (a * b).val = (a.val * b.val) % ℓ ^ m := ZMod.val_mul a b
        have hdiv := Nat.mod_add_div (a.val * b.val) (ℓ ^ m)
        change (a * b).val • y.1 = a.val • (b.val • y.1)
        rw [hmod]
        calc ((a.val * b.val) % ℓ ^ m) • y.1
            = ((a.val * b.val) % ℓ ^ m) • y.1 + (ℓ ^ m * ((a.val * b.val) / ℓ ^ m)) • y.1 := by
                rw [mul_nsmul', hann_all m, add_zero]
          _ = (a.val * b.val) • y.1 := by rw [← add_nsmul, hdiv]
          _ = a.val • (b.val • y.1) := mul_nsmul' y.1 a.val b.val
      smul_zero := fun a ↦ Subtype.ext (smul_zero a.val)
      smul_add := fun a x y ↦ Subtype.ext (smul_add a.val x.1 y.1)
      add_smul := fun a b y ↦ Subtype.ext <| by
        have hdiv := Nat.mod_add_div (a.val + b.val) (ℓ ^ m)
        change (a + b).val • y.1 = a.val • y.1 + b.val • y.1
        rw [ZMod.val_add]
        calc ((a.val + b.val) % ℓ ^ m) • y.1
            = ((a.val + b.val) % ℓ ^ m) • y.1 + (ℓ ^ m * ((a.val + b.val) / ℓ ^ m)) • y.1 := by
                rw [mul_nsmul', hann_all m, add_zero]
          _ = (a.val + b.val) • y.1 := by rw [← add_nsmul, hdiv]
          _ = a.val • y.1 + b.val • y.1 := add_nsmul y.1 a.val b.val
      zero_smul := fun y ↦ Subtype.ext <| by
        change (0 : ZMod (ℓ ^ m)).val • y.1 = 0
        rw [ZMod.val_zero, zero_nsmul] }
  let rSub : ∀ m, HetSub (m + 1) →+ HetSub m := fun m ↦
    { toFun := fun y ↦ ⟨SouleEtaleSynthesis.cohomStepTransition F ℓ m y.1, htr m y.1 y.2⟩
      map_zero' := Subtype.ext (SouleEtaleSynthesis.cohomStepTransition F ℓ m).map_zero
      map_add' := fun x y ↦
        Subtype.ext ((SouleEtaleSynthesis.cohomStepTransition F ℓ m).map_add x.1 y.1) }
  let cSub : ∀ m, QuillenChernSurjection.algebraicK2STameKernel (𝓞 F) F Sℓ →+ HetSub m := fun m ↦
    (QuillenChernSurjection.algebraicK2SIntegralChernUnmod (𝓞 F) F Sℓ ℓ hℓF m).codRestrict (H_et m)
      fun z ↦ by
        rw [QuillenChernSurjection.algebraicK2SIntegralChernUnmod_apply,
          ← QuillenChernSurjection.algebraicK2SIntegralChernLevel_mk]
        exact (hsnake m).1 (Submodule.Quotient.mk z)
  have hcSub : ∀ m, (rSub m).comp (cSub (m + 1)) = cSub m := fun m ↦ AddMonoidHom.ext fun z ↦
    Subtype.ext <| DFunLike.congr_fun
      (QuillenChernSurjection.cohomStepTransition_comp_algebraicK2SIntegralChernUnmod
        (𝓞 F) F Sℓ ℓ hℓF m) z
  have hsurjSub : ∀ m, Function.Surjective (ChernTwistDescent.modPowChernMap ℓ cSub m) :=
    fun m y ↦ by
      obtain ⟨q₀, hq₀⟩ := (hsnake m).2 y.1 y.2
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q₀
      refine ⟨QuotientAddGroup.mk z, Subtype.ext ?_⟩
      change QuillenChernSurjection.algebraicK2SIntegralChernUnmod (𝓞 F) F Sℓ ℓ hℓF m z = y.1
      rw [QuillenChernSurjection.algebraicK2SIntegralChernUnmod_apply,
        ← QuillenChernSurjection.algebraicK2SIntegralChernLevel_mk (𝓞 F) F Sℓ ℓ hℓF m z, hq₀]
  obtain ⟨_, hsurjInt⟩ := surjective_padicChern_numberField F ℓ cSub hcSub hsurjSub
  exact ⟨rSub, ((EtaleChernIsomorphism.padicChernMap ℓ cSub hcSub).comp
    (QuillenChernSurjection.algebraicK2TameKernelPadicTensorEquivSPrime F ℓ).toLinearMap
      ).toAddMonoidHom, hsurjInt⟩

/-- **Nakayama Pullback & Untensored Descent onto `SouleEtaleChern`'s Weight-$2$ Étale $H^2$**:
bridges `SouleEtaleChern`'s `H2 (unramifiedOutsideGaloisGroup F (primesAboveSet F ℓ))
(PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl) 2)` with
both `InverseLimitChern`'s inflation-pullback surjectivity and `QuillenChernSurjection`'s untensored
descent from `ℤ_[ℓ] ⊗[ℤ] algebraicK2TameKernel (𝓞 F) F`
(`\label{thm:skce-tcs-untensored-descent}`). -/
theorem surjective_etaleChern_and_untensored_descent (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u)
    [Field F] [NumberField F] :
    ((∀ (hM : unramifiedOutsideMaximalField F (primesAboveSet F ℓ) =
            sSup (InverseLimitChern.sRamifiedFieldSet F (primesAboveSet F ℓ)))
          [Finite (H2 (unramifiedOutsideGaloisGroup F (primesAboveSet F ℓ))
            (PadicTateTwist
              (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl) 2))]
          (Φ : Additive (AlgebraicK2 (𝓞 F)) →+ H2 (Field.absoluteGaloisGroup F)
            (PadicTateTwist (continuousLocalCyclotomicCharacter ℓ F) 2))
          (hrange : ∀ x, ∃ y, InverseLimitChern.padicTateTwistInflationOfEqSSup ℓ F
            (primesAboveSet F ℓ) Set.Subset.rfl 2 y = Φ x),
        (∀ y, ∃ x y', InverseLimitChern.padicTateTwistInflationOfEqSSup ℓ F (primesAboveSet F ℓ)
            Set.Subset.rfl 2 y = Φ x + ℓ • InverseLimitChern.padicTateTwistInflationOfEqSSup ℓ F
              (primesAboveSet F ℓ) Set.Subset.rfl 2 y') →
        Function.Surjective (InverseLimitChern.unramifiedOutsideChernPullback ℓ
          (primesAboveSet F ℓ) Set.Subset.rfl hM Φ hrange))) ∧
      (Finite (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F)) →
        (QuillenChernSurjection.algebraicK2IntegralMap (𝓞 F) F).range =
          QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F →
        ∀ Φ₀ : (ℤ_[ℓ] ⊗[ℤ] QuillenChernSurjection.algebraicK2TameKernel (𝓞 F) F) →+
            H2 (unramifiedOutsideGaloisGroup F (primesAboveSet F ℓ))
              (PadicTateTwist
                (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl) 2),
          Function.Surjective Φ₀ →
          Finite (H2 (unramifiedOutsideGaloisGroup F (primesAboveSet F ℓ))
              (PadicTateTwist
                (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl) 2)) ∧
            ∃ ch : Additive (PaperLib.Algebra.KTheory.AlgebraicK2 (𝓞 F)) →+
                H2 (unramifiedOutsideGaloisGroup F (primesAboveSet F ℓ))
                  (PadicTateTwist
                    (unramifiedOutsideCyclotomicChar ℓ F (primesAboveSet F ℓ) Set.Subset.rfl) 2),
              Function.Surjective ch) := by
  refine ⟨fun hM _ Φ hrange hmod ↦
    InverseLimitChern.surjective_etaleChern_primesAbove_of_padicInflation ℓ hM Φ hrange hmod,
    fun hfinK2 hloc Φ₀ hΦ₀ ↦ ?_⟩
  let eS := (QuillenChernSurjection.algebraicK2TameKernelPadicTensorEquivSPrime F ℓ).symm
  exact QuillenChernSurjection.exists_surjective_untensored_chern_of_finite_algebraicK2 F ℓ
    hfinK2 hloc (Φ₀.comp eS.toAddEquiv.toAddMonoidHom) (hΦ₀.comp eS.surjective)

end PadicTameChernSurjectivity

/-! ### 3. Closed Ground Realizations ($\mathbb{Q}$, $\mathbb{Z}[i]$) & Sharpness Counterexamples -/

section GroundWitnessesAndSharpness

open scoped PaperLib.EtaleCohomology.SouleChernSurjectivity PaperLib.Iwasawa.TateChernBijection

/-- **Closed Ground Realizations ($\mathbb{Z}_3^2$, $\mathbb{Q}$, $\mathbb{Z}[i]$, and
$S = \{(3), (7)\}$)**: exercises `padicTateTwistH2AddEquivLine` and
`sRamifiedPadicTwistH2EquivInverseLimit` at $\ell = 3$, proves odd-prime $\mathbb{Z}_\ell$-tensor
vanishing over $\mathbb{Q}$ and $\mathbb{Z}[i]$, and exhibits a nonzero $3$-adic producer when
$(7)$ is inverted (`\label{thm:skce-tcs-witnesses-sharpness}`). -/
private theorem padicAbelian_and_rat_gaussian_ground_witness :
    (Function.Bijective
          (padicTateTwistH2AddEquivLine (CohomologySynthesis.padicAbelianChar 3) 2) ∧
        (∃ hfin3 : (TateChernBijection.sPrimesAboveSet ℚ 3).Finite,
          Function.Bijective
            (sRamifiedPadicTwistH2EquivInverseLimit 3 hfin3 Set.Subset.rfl 2)) ∧
        Nat.card (H2 (CohomologySynthesis.PadicAbelianTower 3)
          (PadicTateTwist (CohomologySynthesis.padicAbelianChar 3) 2)) ≤ 3) ∧
      (∀ ℓ : ℕ, [Fact ℓ.Prime] → ℓ ≠ 2 →
        Subsingleton (ℤ_[ℓ] ⊗[ℤ] QuillenChernSurjection.algebraicK2TameKernel (𝓞 ℚ) ℚ) ∧
          Subsingleton (DedekindBoundary.integralTameKernel GaussianInt
            (FractionRing GaussianInt))) ∧
      QuillenChernSurjection.ratThreeSevenPadicThreeTensorProducer ≠ 0 := by
  have hfin3 : (TateChernBijection.sPrimesAboveSet ℚ 3).Finite :=
    (primesAboveSet_eq_carriers ℚ 3).2.1 ▸ finite_primesAboveSet ℚ (by norm_num : (3 : ℕ) ≠ 0)
  have _ : Finite (DedekindBoundary.integralTameKernel GaussianInt (FractionRing GaussianInt)) :=
    Nat.finite_of_card_ne_zero (TameKernelFinite.card_integralTameKernel_gaussianInt ▸ one_ne_zero)
  have hGauss : Subsingleton
      (DedekindBoundary.integralTameKernel GaussianInt (FractionRing GaussianInt)) :=
    Finite.card_le_one_iff_subsingleton.mp
      (TameKernelFinite.card_integralTameKernel_gaussianInt.le)
  refine ⟨⟨(padicTateTwistH2AddEquivLine _ 2).bijective,
      ⟨hfin3, (sRamifiedPadicTwistH2EquivInverseLimit 3 hfin3 Set.Subset.rfl 2).bijective⟩,
      (finite_padicAbelian_padicTwistH2_weight_two (ℓ := 3) (by norm_num)).2⟩,
    fun ℓ _ hℓ2 ↦ ⟨(QuillenChernSurjection.oddPrime_subsingleton_rat_tameKernel_completions
      ℓ hℓ2 1).2.2.2.1, hGauss⟩,
    QuillenChernSurjection.ratThreeSevenProducers_ne_zero.2.2⟩

/-- **Dyadic $\ell = 2$ Sharpness Counterexamples**: proves the necessity of $\ell \ne 2$ across
archimedean Brauer $2$-torsion, nontrivial dyadic $\mathbb{Z}_2$-tensored tame kernels over
$\mathbb{Q}$, and $1 - (-1)^2 = 0$ in $\mathbb{Q}_2$
(`\label{thm:skce-tcs-witnesses-sharpness}`). -/
theorem dyadic_sharpness_counterexamples :
    (∃ x₂ : Br ℚ, 2 • x₂ = 0 ∧ x₂ ≠ 0 ∧ ∃ w : InfinitePlace ℚ, infiniteInvAt ℚ w x₂ ≠ 0) ∧
      (Nat.card (ℤ_[2] ⊗[ℤ] QuillenChernSurjection.algebraicK2TameKernel (𝓞 ℚ) ℚ) = 2 ∧
        (1 : ℚ_[2]) - ((((-1 : ℤ_[2]ˣ) ^ (2 : ℕ) : ℤ_[2]ˣ) : ℤ_[2]) : ℚ_[2]) = 0) :=
  ⟨InverseLimitChern.rat_dyadic_archimedean_sharpness_and_nakayama.1,
    ⟨QuillenChernSurjection.dyadic_nontrivial_and_card_padicTensor_rat_tameKernel.2.2.2,
      OddPrimeEtaleTwist.dyadic_even_weight_vanishing_sharpness.2.2⟩⟩

/-- **Divisible-Cokernel Snake Sharpness ($0 \to \mathbb{Z} \hookrightarrow \mathbb{Q}
\twoheadrightarrow \mathbb{Q}/\mathbb{Z} \to 0$) & Rank-$1$ $\mathbb{Z}_\ell$-Tensor Infinitude**:
for every prime $\ell$, the injective inclusion $\mathbb{Z} \hookrightarrow \mathbb{Q}$ has
$\mathbb{Z}$-torsion cokernel $\mathbb{Q}/\mathbb{Z}$ yet collapses to $0$ on `QuotSMulTop (ℓ : ℤ)`
while `Nontrivial (QuotSMulTop (ℓ : ℤ) ℤ)` holds (showing the necessity of prime-to-$\ell$ residue
orders), and `ℤ_[ℓ] ⊗[ℤ] ℤ` is infinite (`\label{thm:skce-tcs-witnesses-sharpness}`). -/
theorem divisible_cokernel_snake_and_rank_one_sharpness (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    (Function.Injective (Algebra.linearMap ℤ ℚ) ∧
      Nontrivial (QuotSMulTop (ℓ : ℤ) ℤ) ∧
      Subsingleton (QuotSMulTop (ℓ : ℤ) ℚ)) ∧
      ¬ Finite (ℤ_[ℓ] ⊗[ℤ] ℤ) := by
  have hinj : Function.Injective (Algebra.linearMap ℤ ℚ) := Int.cast_injective
  have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  let modHom : ℤ →ₗ[ℤ] ZMod ℓ := (Int.castAddHom (ZMod ℓ)).toIntLinearMap
  have hker : ((ℓ : ℤ) • (⊤ : Submodule ℤ ℤ)) ≤ LinearMap.ker modHom := by
    rintro _ ⟨z, -, rfl⟩
    rw [LinearMap.mem_ker]
    change (((ℓ : ℤ) * z : ℤ) : ZMod ℓ) = 0
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  let liftMod : QuotSMulTop (ℓ : ℤ) ℤ →ₗ[ℤ] ZMod ℓ := Submodule.liftQ _ modHom hker
  have hnt : Nontrivial (QuotSMulTop (ℓ : ℤ) ℤ) := by
    refine ⟨⟨Submodule.Quotient.mk 1, 0, fun h0 ↦ ?_⟩⟩
    have hev : liftMod (Submodule.Quotient.mk 1) = liftMod 0 := congrArg liftMod h0
    rw [Submodule.liftQ_apply, map_zero] at hev
    change ((1 : ℤ) : ZMod ℓ) = 0 at hev
    rw [Int.cast_one] at hev
    exact one_ne_zero hev
  have hsubQ : Subsingleton (QuotSMulTop (ℓ : ℤ) ℚ) :=
    subsingleton_of_forall_eq 0 fun q ↦ by
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨x / (ℓ : ℚ), Submodule.mem_top, ?_⟩
      change (ℓ : ℤ) • (x / (ℓ : ℚ)) = x
      rw [zsmul_eq_mul, Int.cast_natCast,
        mul_div_cancel₀ x (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)]
  have hnotFin : ¬ Finite (ℤ_[ℓ] ⊗[ℤ] ℤ) := fun hfin ↦ by
    have hfinZ : Finite ℤ := finite_of_finite_padicIntTensor ℓ ℤ hfin
    exact Infinite.not_finite hfinZ
  exact ⟨⟨hinj, hnt, hsubQ⟩, hnotFin⟩

end GroundWitnessesAndSharpness

end PaperLib.NumberTheory.Iwasawa

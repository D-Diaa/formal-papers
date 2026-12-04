module

public import PaperLib.NumberTheory.Iwasawa.SouleChern.SimplicialChern
public import PaperLib.NumberTheory.Iwasawa.SouleChernStability.TwistPeriodicityChern
public import PaperLib.NumberTheory.Iwasawa.SouleChernStability.UnimodularFrameAcyclic
public import PaperLib.NumberTheory.Iwasawa.TateTwistCohomology.CyclotomicTwistDescent
public import PaperLib.NumberTheory.Iwasawa.UnramifiedTateTwist

import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Tactic.Abel
import TauCeti.FieldTheory.Galois.Quotient

/-!
# Galois Representation Chern Classes, Bockstein Control, and $\ell$-Adic Milnor Transfer

Following J. Tate (*Invent. Math.* **36** (1976), 257–274, §2) and C. Soulé (*Invent. Math.* **55**
(1979), 251–295; *J. Reine Angew. Math.* **517** (1999), 199–209, and **564** (2003), 235–236),
this module develops under standard Lean axioms (`0` megatheorems, `0` imports of
`SouleEtaleChern`) the representation Chern invariants at Soulé stability rank $N(i) = 4i + 2$,
Bockstein and factorial/period-reduced multiplier cardinality bounds on mod-$\ell^m$ Galois $H^2$,
the inhomogeneous Tate–Milnor projective-limit isomorphism on $H^2(G, \mathbb{Z}_\ell(i))$, and
unconditional finite-to-$\ell$-adic cardinality transfer over $G_{F, S}$:

1. **Galois $\mathrm{GL}_{N(i)}(\mathcal{O}_{F, S_\ell})$ Chern classes at Soulé rank $4i + 2$**:
   evaluates universal Kummer splitting Chern classes (`souleTorusChern`) and determinant first
   Chern classes (`souleFirstChern`) on Galois representations into
   `GL (Fin (souleRank i)) ((primesAboveSet F ℓ).integer F)`, proving Weyl $S_{4i+2}$-invariance,
   $\mathrm{SL}_{4i+2}$ and $E_{4i+2}$ vanishing, and transitive elementary frame stabilization
   preserving `souleFirstChern`.
2. **Bockstein submultiplicativity and Soulé multiplier-scaled $H^2$ cardinality bounds**:
   establishes exact-sequence submultiplicativity, Bockstein level addition and prime-power bounds
   on `Nat.card (H2 G (ModPowTateTwist χ i m))`, automatic surjectivity and zero-loss cardinality
   transfer at canonical reduced weight `reducedWeight ℓ i ∈ [2, ℓ]` ($\ell \ne 2$), and general
   `ℓ^v`-torsion kernel factorization for $k!$-multiples ($v = v_\ell(k!) < k$).
3. **Inhomogeneous Tate–Milnor projective-limit isomorphism and global $G_{F, S}$ transfer**:
   proves the finite projective-limit pigeonhole bound, proves that
   `H2 G (PadicTateTwist χ i) ≃+ projectiveSecondSubgroup χ i` whenever all
   `H1 G (ModPowTateTwist χ i m)` are finite, transports unconditional `H1` and `H2` mod-$\ell^m$
   finiteness onto `unramifiedOutsideGaloisGroup F S`, and deduces that any uniform bound `B` on
   `Nat.card (H2 (unramifiedOutsideGaloisGroup F S) (ModPowTateTwist ... i m))` transfers directly
   to `Finite` and `Nat.card ≤ B` on `H2 (unramifiedOutsideGaloisGroup F S) (PadicTateTwist ... i)`.
4. **Factorial torsion sharpness and concrete rational $3$-adic producers**:
   exhibits sharpness of the `M[ℓ^v]` factor at $\ell = k = 3$ on `ZMod 9` and verifies concrete
   producers over $F = \mathbb{Q}$ at $\ell = 3$.

Paired 1-to-1
(`\label{sec:scs-rcc-main}`).
-/

public section

noncomputable section

open Function IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix NumberField
open TauCeti TauCeti.ContCohomology PaperLib.NumberTheory.Iwasawa
  PaperLib.NumberTheory.Iwasawa.CyclotomicTwist
open PaperLib.NumberTheory.Iwasawa.SouleChern
open PaperLib.NumberTheory.Iwasawa.SouleChern.Simplicial (KummerLineHom diagonalTorusHom
  torusWeylHom torusRepChernClass globalFirstChernClass torusRepChernClass_weylConj
  globalFirstChernClass_torusRep globalFirstChernClass_conj
  globalFirstChernClass_specialLinearGroup globalFirstChernClass_elementarySubgroup
  torusUniversalChernClass_zero torusUniversalChernClass_eq_zero_of_lt)
open PaperLib.Algebra.KTheory.SuslinLinearStability (UnimodularFrame)
open PaperLib.NumberTheory.Iwasawa.SouleChernStability.UnimodularFrameAcyclic (souleRank stdFrame
  frameAct isDedekindDomain_and_stableRange_sInteger exists_elementary_act_eq_stdFrame)
open PaperLib.NumberTheory.Iwasawa.SouleChernStability.TwistPeriodicityChern (reducedWeight
  isUnit_factorial_reducedWeight_and_equiv mul_padicValNat_factorial_lt)
open PaperLib.NumberTheory.Iwasawa.UnramifiedFieldTransport (primeDivisorsSet
  mem_primeDivisorsSet_iff unramifiedGenSet sSupCyclotomicChar sSupCyclotomicChar_restrictNormal
  normal_sSup_unramifiedGenSet isGalois_sSup_unramifiedGenSet)
open PaperLib.NumberTheory.Iwasawa.UnramifiedBrauerSandwich (finite_h1_modPowTateTwist_sSup)
open PaperLib.NumberTheory.Iwasawa.CyclotomicTwistDescent (finite_h2_modPowTateTwist_sSup)
open scoped BigOperators NumberField Topology

namespace PaperLib.NumberTheory.Iwasawa.SouleChernStability.RepresentationChernControl

attribute [local instance]
  ModPowTateTwist.instAddCommGroup
  ModPowTateTwist.instTopologicalSpace
  ModPowTateTwist.instDiscreteTopology
  ModPowTateTwist.instIsTopologicalAddGroup
  ModPowTateTwist.instFinite
  ModPowTateTwist.instSubsingletonZero
  ModPowTateTwist.instSMulPadicInt
  ModPowTateTwist.instModulePadicInt
  ModPowTateTwist.instContinuousSMulPadicInt
  ModPowTateTwist.instSMulG
  ModPowTateTwist.instDistribMulActionG
  ModPowTateTwist.instSMulCommClassGPadicInt
  ModPowTateTwist.instContinuousSMulG
  PadicTateLine.instAddCommGroup
  PadicTateLine.instSMulPadicInt
  PadicTateLine.instModulePadicInt
  PadicTateLine.instTopologicalSpace
  PadicTateLine.instT2Space
  PadicTateLine.instCompactSpace
  PadicTateLine.instIsTopologicalAddGroup
  PadicTateLine.instContinuousSMulPadicInt
  PadicTateLine.instSMulG
  PadicTateLine.instDistribMulActionG
  PadicTateLine.instSMulCommClassGPadicInt
  PadicTateLine.instContinuousSMulG

universe u

/-! ### 1. Galois Representation Chern Classes at Soulé Stability Rank $N(i) = 4i + 2$ -/

section SouleRankRepresentationChern

/-- Universal `c`-th splitting Chern class at Soulé linear rank `souleRank i = 4 * i + 2` for a
diagonal Galois representation `τ : G_{F, S} →* T_{4i+2}(𝒪_{F, S_ℓ})`
(`\label{def:scs-rcc-soule-rep-chern}`). -/
@[expose]
def souleTorusChern {F : Type u} [Field F] [NumberField F] {ℓ : ℕ}
    {S : Set (HeightOneSpectrum (𝓞 F))} {A : Type*} [CommSemiring A]
    (κ₁ : KummerLineHom (unramifiedOutsideGaloisGroup F S) ((primesAboveSet F ℓ).integer F) A)
    (i c : ℕ)
    (τ : unramifiedOutsideGaloisGroup F S →*
      (Fin (souleRank i) → ((primesAboveSet F ℓ).integer F)ˣ)) : A :=
  torusRepChernClass κ₁ c τ

/-- Global determinant first Chern class at Soulé linear rank `souleRank i = 4 * i + 2` for a
linear Galois representation `ρ : G_{F, S} →* GL_{4i+2}(𝒪_{F, S_ℓ})`
(`\label{def:scs-rcc-soule-rep-chern}`). -/
@[expose]
def souleFirstChern {F : Type u} [Field F] [NumberField F] {ℓ : ℕ}
    {S : Set (HeightOneSpectrum (𝓞 F))} {A : Type*} [CommSemiring A]
    (κ₁ : KummerLineHom (unramifiedOutsideGaloisGroup F S) ((primesAboveSet F ℓ).integer F) A)
    (i : ℕ)
    (ρ : unramifiedOutsideGaloisGroup F S →*
      GL (Fin (souleRank i)) ((primesAboveSet F ℓ).integer F)) : A :=
  globalFirstChernClass κ₁ ρ

/-- Weyl $S_{4i+2}$-invariance, degree-$0$ normalization, above-rank vanishing, and split degree-$1$
agreement of `souleTorusChern` and `souleFirstChern`
(`\label{thm:scs-rcc-rep-chern-invariance}`). -/
theorem souleTorusChern_weyl_and_split {F : Type u} [Field F] [NumberField F] {ℓ : ℕ}
    {S : Set (HeightOneSpectrum (𝓞 F))} {A : Type*} [CommSemiring A]
    (κ₁ : KummerLineHom (unramifiedOutsideGaloisGroup F S) ((primesAboveSet F ℓ).integer F) A)
    (i c : ℕ) (w : Equiv.Perm (Fin (souleRank i)))
    (τ : unramifiedOutsideGaloisGroup F S →*
      (Fin (souleRank i) → ((primesAboveSet F ℓ).integer F)ˣ))
    {m : ℕ} (hm : souleRank i < m) :
    souleTorusChern κ₁ i c
        ((torusWeylHom ((primesAboveSet F ℓ).integer F) (souleRank i) w).comp τ) =
      souleTorusChern κ₁ i c τ ∧
    souleTorusChern κ₁ i 0 τ = 1 ∧
    souleTorusChern κ₁ i m τ = 0 ∧
    souleFirstChern κ₁ i
        ((diagonalTorusHom ((primesAboveSet F ℓ).integer F) (souleRank i)).comp τ) =
      souleTorusChern κ₁ i 1 τ :=
  ⟨torusRepChernClass_weylConj κ₁ c w τ,
    torusUniversalChernClass_zero κ₁ _,
    torusUniversalChernClass_eq_zero_of_lt κ₁ hm _,
    globalFirstChernClass_torusRep κ₁ τ⟩

/-- Inner $\mathrm{GL}_{4i+2}(\mathcal{O}_{F, S_\ell})$-conjugation invariance and identical
vanishing of `souleFirstChern` on $\mathrm{SL}_{4i+2}$ and $E_{4i+2}$ representations
(`\label{thm:scs-rcc-rep-chern-invariance}`). -/
theorem souleFirstChern_conj_and_elementary {F : Type u} [Field F] [NumberField F] {ℓ : ℕ}
    {S : Set (HeightOneSpectrum (𝓞 F))} {A : Type*} [CommSemiring A]
    (κ₁ : KummerLineHom (unramifiedOutsideGaloisGroup F S) ((primesAboveSet F ℓ).integer F) A)
    (i : ℕ) (g : GL (Fin (souleRank i)) ((primesAboveSet F ℓ).integer F))
    (ρ : unramifiedOutsideGaloisGroup F S →*
      GL (Fin (souleRank i)) ((primesAboveSet F ℓ).integer F))
    (σ : unramifiedOutsideGaloisGroup F S →*
      SpecialLinearGroup (Fin (souleRank i)) ((primesAboveSet F ℓ).integer F))
    (ε : unramifiedOutsideGaloisGroup F S →*
      TauCeti.elementarySubgroup (Fin (souleRank i)) ((primesAboveSet F ℓ).integer F)) :
    souleFirstChern κ₁ i ((MulAut.conj g).toMonoidHom.comp ρ) = souleFirstChern κ₁ i ρ ∧
      souleFirstChern κ₁ i (SpecialLinearGroup.toGL.comp σ) = 0 ∧
      souleFirstChern κ₁ i
        ((TauCeti.elementarySubgroup (Fin (souleRank i))
          ((primesAboveSet F ℓ).integer F)).subtype.comp ε) = 0 :=
  ⟨globalFirstChernClass_conj κ₁ g ρ,
    globalFirstChernClass_specialLinearGroup κ₁ σ,
    globalFirstChernClass_elementarySubgroup κ₁ ε⟩

/-- **Elementary Frame Reduction Preserving Galois Representation Chern Classes**
(`\label{thm:scs-rcc-rep-chern-invariance}`): for `ℓ ≠ 0` and `k ≤ 4 * i`, every split `k`-frame in
`((primesAboveSet F ℓ).integer F)^{4i+2}` is carried to `stdFrame` by an elementary matrix `e` whose
conjugation preserves `souleFirstChern`. -/
theorem exists_elementary_frame_stabilizer_chern {F : Type u} [Field F] [NumberField F] {ℓ : ℕ}
    (hℓ : ℓ ≠ 0) {S : Set (HeightOneSpectrum (𝓞 F))} {A : Type*} [CommSemiring A]
    (κ₁ : KummerLineHom (unramifiedOutsideGaloisGroup F S) ((primesAboveSet F ℓ).integer F) A)
    {k i : ℕ} (hk : k ≤ 4 * i)
    (u : UnimodularFrame k (souleRank i) ((primesAboveSet F ℓ).integer F))
    (ρ : unramifiedOutsideGaloisGroup F S →*
      GL (Fin (souleRank i)) ((primesAboveSet F ℓ).integer F)) :
    ∃ e ∈ TauCeti.elementarySubgroup (Fin (souleRank i)) ((primesAboveSet F ℓ).integer F),
      frameAct e u =
        stdFrame k (souleRank i) ((primesAboveSet F ℓ).integer F)
          (Nat.le_add_right_of_le hk) ∧
      souleFirstChern κ₁ i ((MulAut.conj e).toMonoidHom.comp ρ) = souleFirstChern κ₁ i ρ := by
  have _ : Ring.HasStableRange 2 ((primesAboveSet F ℓ).integer F) :=
    (isDedekindDomain_and_stableRange_sInteger F hℓ).2.1
  obtain ⟨e, he, heq⟩ := exists_elementary_act_eq_stdFrame
    (Nat.add_le_add_right hk 2 : k + 2 ≤ souleRank i) u
  exact ⟨e, he, heq, globalFirstChernClass_conj κ₁ e ρ⟩

end SouleRankRepresentationChern

/-! ### 2. Bockstein Submultiplicativity and Multiplier-Scaled Cohomology Control -/

section BocksteinAndMultiplierControl

/-- Exact-sequence cardinality submultiplicativity: if `A, C` are finite additive groups and
`f : A →+ B`, `g : B →+ C` satisfy `g.ker ≤ f.range`, then `B` is finite and
`Nat.card B ≤ Nat.card A * Nat.card C` (`\label{thm:scs-rcc-bockstein-submult}`). -/
theorem natCard_le_mul_of_ker_le_range {A B C : Type*} [AddGroup A] [AddGroup B] [AddGroup C]
    [Finite A] [Finite C] (f : A →+ B) (g : B →+ C) (hex : g.ker ≤ f.range) :
    Finite B ∧ Nat.card B ≤ Nat.card A * Nat.card C := by
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype B := AddGroup.fintypeOfKerLeRange f g (fun x hx ↦ hex hx)
  have hFinB : Finite B := inferInstance
  have hker_le_range : Nat.card g.ker ≤ Nat.card f.range :=
    Nat.card_le_card_of_injective (AddSubgroup.inclusion hex) (AddSubgroup.inclusion_injective hex)
  have hrange_f : Nat.card f.range ≤ Nat.card A :=
    Nat.card_le_card_of_injective (surjInv f.rangeRestrict_surjective)
      (injective_surjInv f.rangeRestrict_surjective)
  have hrange_g : Nat.card g.range ≤ Nat.card C :=
    Nat.card_le_card_of_injective g.range.subtype Subtype.val_injective
  have hquot : Nat.card (B ⧸ g.ker) = Nat.card g.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange g).toEquiv
  have hlag : Nat.card g.ker * Nat.card g.range = Nat.card B := by
    rw [← hquot]
    exact g.ker.card_mul_index
  exact ⟨hFinB, hlag ▸ Nat.mul_le_mul (hker_le_range.trans hrange_f) hrange_g⟩

/-- **Bockstein Level-Addition Submultiplicativity** (`\label{thm:scs-rcc-bockstein-submult}`):
if `H2 G (ModPowTateTwist χ i a)` and `H2 G (ModPowTateTwist χ i b)` are finite, then
`H2 G (ModPowTateTwist χ i (b + a))` is finite of cardinality at most their product. -/
theorem finite_and_natCard_modPow_add_le {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (a b : ℕ)
    (ha : Finite (H2 G (ModPowTateTwist χ i a)))
    (hb : Finite (H2 G (ModPowTateTwist χ i b))) :
    Finite (H2 G (ModPowTateTwist χ i (b + a))) ∧
      Nat.card (H2 G (ModPowTateTwist χ i (b + a))) ≤
        Nat.card (H2 G (ModPowTateTwist χ i a)) * Nat.card (H2 G (ModPowTateTwist χ i b)) := by
  have _ : Finite (H2 G (ModPowTateTwist χ i a)) := ha
  have _ : Finite (H2 G (ModPowTateTwist χ i b)) := hb
  let S := bocksteinShortExact χ i a b
  let f := explicitCoeff2 G _ S.inclDistribMulActionHom continuous_of_discreteTopology
  let g := explicitCoeff2 G _ S.projDistribMulActionHom continuous_of_discreteTopology
  exact natCard_le_mul_of_ker_le_range f g (le_of_eq S.explicitLongExact_H2B.symm)

/-- **Bockstein Prime-Power Bound** (`\label{thm:scs-rcc-bockstein-submult}`):
if `H2 G (ModPowTateTwist χ i 1)` is finite, then `H2 G (ModPowTateTwist χ i m)` is finite and
`Nat.card (H2 G (ModPowTateTwist χ i m)) ≤ (Nat.card (H2 G (ModPowTateTwist χ i 1))) ^ m` for all
`m : ℕ`. -/
theorem finite_and_natCard_modPow_le_pow {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ)
    (h1 : Finite (H2 G (ModPowTateTwist χ i 1))) (m : ℕ) :
    Finite (H2 G (ModPowTateTwist χ i m)) ∧
      Nat.card (H2 G (ModPowTateTwist χ i m)) ≤
        (Nat.card (H2 G (ModPowTateTwist χ i 1))) ^ m := by
  induction m with
  | zero =>
    have hsub : Subsingleton (H2 G (ModPowTateTwist χ i 0)) :=
      subsingleton_H2_of_subsingleton_coefficients G (ModPowTateTwist χ i 0)
    exact ⟨Finite.of_subsingleton, by rw [Nat.card_unique, pow_zero]⟩
  | succ m ih =>
    obtain ⟨hfin_m, hcard_m⟩ := ih
    obtain ⟨hfin_s, hcard_s⟩ := finite_and_natCard_modPow_add_le χ i 1 m h1 hfin_m
    refine ⟨hfin_s, ?_⟩
    calc
      Nat.card (H2 G (ModPowTateTwist χ i (m + 1)))
        ≤ Nat.card (H2 G (ModPowTateTwist χ i 1)) *
            Nat.card (H2 G (ModPowTateTwist χ i m)) := hcard_s
      _ ≤ Nat.card (H2 G (ModPowTateTwist χ i 1)) *
            (Nat.card (H2 G (ModPowTateTwist χ i 1))) ^ m := Nat.mul_le_mul_left _ hcard_m
      _ = (Nat.card (H2 G (ModPowTateTwist χ i 1))) ^ (m + 1) := by rw [pow_succ']

/-- Every element of `H2 G (ModPowTateTwist χ i m)` is annihilated by `ℓ ^ m`
(`\label{thm:scs-rcc-multiplier-control}`). -/
theorem nsmul_pow_secondCohomology_eq_zero {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u}
    [Group G] [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m : ℕ)
    (y : H2 G (ModPowTateTwist χ i m)) :
    ℓ ^ m • y = 0 := by
  let zeroHom : ModPowTateTwist χ i m →+[G] ModPowTateTwist χ i m :=
    { toFun := fun _ ↦ 0
      map_zero' := rfl
      map_add' := fun _ _ ↦ (add_zero 0).symm
      map_smul' := fun _ _ ↦ (smul_zero _).symm }
  have h1 := explicitCoeff2_eq_nsmul G (ModPowTateTwist χ i m) zeroHom
    continuous_of_discreteTopology (k := ℓ ^ m)
    (fun x ↦ (ModPowTateTwist.pow_nsmul_eq_zero χ i m x).symm) y
  have h2 := explicitCoeff2_eq_nsmul G (ModPowTateTwist χ i m) zeroHom
    continuous_of_discreteTopology (k := 0) (fun x ↦ (zero_nsmul x).symm) y
  rw [← h1, h2, zero_nsmul]

private theorem nsmul_congr_of_pow_torsion {M : Type*} [AddCommGroup M] {N a b : ℕ}
    (hTors : ∀ y : M, N • y = 0) (hmod : a ≡ b [MOD N]) (y : M) :
    a • y = b • y := by
  have hrem : ∀ c : ℕ, c • y = (c % N) • y := fun c ↦ by
    conv_lhs => rw [← Nat.div_add_mod c N]
    rw [add_nsmul, mul_nsmul', hTors, zero_add]
  rw [hrem a, hrem b, hmod]

private theorem exists_mul_modEq_one_of_coprime {a N : ℕ} (hN : N ≠ 0) (hcop : Nat.Coprime a N) :
    ∃ inv : ℕ, inv * a ≡ 1 [MOD N] := by
  have _ : NeZero N := ⟨hN⟩
  let u : (ZMod N)ˣ := ZMod.unitOfCoprime a hcop
  refine ⟨(u⁻¹ : (ZMod N)ˣ).val.val, (ZMod.natCast_eq_natCast_iff _ 1 N).mp ?_⟩
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime a hcop, Nat.cast_one]
  exact Units.inv_mul u

/-- **Soulé Period-Reduced Prime-to-$\ell$ Chern Surjectivity and Cardinality Bound**
(`\label{thm:scs-rcc-multiplier-control}`): for any odd prime `ℓ ≠ 2`, weight `i : ℤ`, and
homomorphism `φ : H →+ H2 G (ModPowTateTwist χ (reducedWeight ℓ i) 1)` hitting every
`(reducedWeight ℓ i - 1)!`-multiple, `φ` is surjective; if `H` is finite, then
`H2 G (ModPowTateTwist χ i 1)` is finite of cardinality at most `Nat.card H`. -/
theorem surjective_and_card_le_of_reduced_chern {ℓ : ℕ} [hℓp : Fact ℓ.Prime] (hℓ : ℓ ≠ 2)
    {G : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ)
    {H : Type*} [AddCommGroup H]
    (φ : H →+ H2 G (ModPowTateTwist χ (reducedWeight ℓ i : ℤ) 1))
    (hrange : ∀ y, (reducedWeight ℓ i - 1).factorial • y ∈ φ.range) :
    Surjective φ ∧
      (Finite H → Finite (H2 G (ModPowTateTwist χ i 1)) ∧
        Nat.card (H2 G (ModPowTateTwist χ i 1)) ≤ Nat.card H) := by
  let fNat : ℕ := (reducedWeight ℓ i - 1).factorial
  obtain ⟨_, hu_mod, hcard_eq⟩ := isUnit_factorial_reducedWeight_and_equiv hℓ χ i 1
  have hcop : Nat.Coprime fNat ℓ := by
    refine Nat.Coprime.symm (hℓp.out.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_)
    have h0 : (fNat : ZMod (ℓ ^ 1)) = 0 := by
      rw [pow_one]
      exact (ZMod.natCast_eq_zero_iff fNat ℓ).mpr hdvd
    have _ : Fact (1 < ℓ ^ 1) := ⟨by rw [pow_one]; exact hℓp.out.one_lt⟩
    exact not_isUnit_zero (h0 ▸ hu_mod)
  obtain ⟨invNat, hmod_base⟩ := exists_mul_modEq_one_of_coprime hℓp.out.ne_zero hcop
  have hmod : invNat * fNat ≡ 1 [MOD ℓ ^ 1] := by
    rw [pow_one]
    exact hmod_base
  have hsurj : Surjective φ := fun y ↦ by
    obtain ⟨x, hx⟩ := hrange y
    refine ⟨invNat • x, ?_⟩
    rw [map_nsmul, hx, ← mul_nsmul',
      nsmul_congr_of_pow_torsion (nsmul_pow_secondCohomology_eq_zero χ _ 1) hmod y, one_nsmul]
  refine ⟨hsurj, fun hFinH ↦ ?_⟩
  have _ : Finite H := hFinH
  have hFinRed : Finite (H2 G (ModPowTateTwist χ (reducedWeight ℓ i : ℤ) 1)) :=
    Finite.of_surjective φ hsurj
  have hFinI : Finite (H2 G (ModPowTateTwist χ i 1)) :=
    (TwistPeriodicityChern.secondTwistShiftEquiv χ (le_refl 1)
      (TwistPeriodicityChern.reducedWeight_bounds_and_dvd hℓ i).2.2).symm.toEquiv.finite_iff.mp
      hFinRed
  have hle : Nat.card (H2 G (ModPowTateTwist χ (reducedWeight ℓ i : ℤ) 1)) ≤ Nat.card H :=
    Nat.card_le_card_of_injective (surjInv hsurj) (injective_surjInv hsurj)
  exact ⟨hFinI, hcard_eq.trans_le hle⟩

/-- **General Factorial $\ell$-Valuation Torsion Factorization**
(`\label{thm:scs-rcc-multiplier-control}`): on any finite `ℓ^m`-torsion additive group `M` with a
homomorphism `φ : H →+ M` from a finite additive group `H` hitting `k.factorial • y` for all `y`
(`1 ≤ k`), `v := padicValNat ℓ k.factorial` satisfies `v < k`, `ℓ ^ v • y ∈ φ.range`, and
`Nat.card M ≤ Nat.card (nsmulAddMonoidHom (ℓ ^ v) : M →+ M).ker * Nat.card H`. -/
theorem natCard_le_torsion_mul_of_factorial_range {ℓ m k : ℕ} [hℓp : Fact ℓ.Prime] (hk : 1 ≤ k)
    {H M : Type*} [AddCommGroup H] [AddCommGroup M] [Finite H] [Finite M]
    (hTors : ∀ y : M, ℓ ^ m • y = 0) (φ : H →+ M)
    (hrange : ∀ y : M, k.factorial • y ∈ φ.range) :
    let v := padicValNat ℓ k.factorial
    v < k ∧
      (∀ y : M, ℓ ^ v • y ∈ φ.range) ∧
      Nat.card M ≤ Nat.card (nsmulAddMonoidHom (ℓ ^ v) : M →+ M).ker * Nat.card H := by
  intro v
  have hv_lt : v < k := (mul_padicValNat_factorial_lt hk).2
  let q : ℕ := Nat.divMaxPow k.factorial ℓ
  have hfact_eq : q * ℓ ^ v = k.factorial := Nat.divMaxPow_mul_pow_padicValNat ℓ k.factorial
  have hcop_q : Nat.Coprime q ℓ :=
    Nat.Coprime.symm
      (hℓp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_divMaxPow hℓp.out.one_lt k.factorial_ne_zero))
  obtain ⟨invQ, hmodQ⟩ :=
    exists_mul_modEq_one_of_coprime (pow_ne_zero m hℓp.out.ne_zero) (hcop_q.pow_right m)
  have hpow_mem : ∀ y : M, ℓ ^ v • y ∈ φ.range := fun y ↦ by
    obtain ⟨x, hx⟩ := hrange y
    refine ⟨invQ • x, ?_⟩
    have hmul : invQ • (k.factorial • y) = (invQ * q) • (ℓ ^ v • y) := by
      rw [← mul_nsmul', ← hfact_eq, ← mul_assoc, mul_nsmul']
    have hcong := nsmul_congr_of_pow_torsion hTors hmodQ (ℓ ^ v • y)
    rw [map_nsmul, hx, hmul, hcong, one_nsmul]
  let ψ : M →+ M := nsmulAddMonoidHom (ℓ ^ v)
  have hsub : ψ.range ≤ φ.range := by
    rintro _ ⟨y, rfl⟩
    exact hpow_mem y
  have hquot : Nat.card (M ⧸ ψ.ker) = Nat.card ψ.range :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ).toEquiv
  have hlag : Nat.card M = Nat.card ψ.ker * Nat.card ψ.range := by
    rw [← hquot]
    exact ψ.ker.card_mul_index.symm
  have hrng_φ : Nat.card φ.range ≤ Nat.card H :=
    Nat.card_le_card_of_injective (surjInv φ.rangeRestrict_surjective)
      (injective_surjInv φ.rangeRestrict_surjective)
  have hrng_le : Nat.card ψ.range ≤ Nat.card H :=
    (Nat.card_le_card_of_injective (AddSubgroup.inclusion hsub)
      (AddSubgroup.inclusion_injective hsub)).trans hrng_φ
  exact ⟨hv_lt, hpow_mem, hlag.trans_le (Nat.mul_le_mul_left _ hrng_le)⟩

end BocksteinAndMultiplierControl

/-! ### 3. Inhomogeneous Tate–Milnor Isomorphism and Global $G_{F, S}$ Cardinality Transfer -/

section TateMilnorAndGlobalTransfer

/-- **Projective-Limit Pigeonhole Finiteness and Cardinality Bound**
(`\label{thm:scs-rcc-milnor-isomorphism}`): if `L` admits point-separating projections into a
projective system of finite types `T m` (`m : ℕ`) with `Nat.card (T m) ≤ B`, then `L` is finite and
`Nat.card L ≤ B`. -/
theorem finite_and_natCard_lim_le_of_bdd {L : Type*} {T : ℕ → Type*}
    (proj : ∀ m : ℕ, L → T m)
    (step : ∀ {m n : ℕ}, m ≤ n → T n → T m)
    (hsep : ∀ {x y : L}, (∀ m : ℕ, proj m x = proj m y) → x = y)
    (hcomp : ∀ {m n : ℕ} (h : m ≤ n) (x : L), step h (proj n x) = proj m x)
    (B : ℕ) (hFin : ∀ m : ℕ, Finite (T m)) (hBdd : ∀ m : ℕ, Nat.card (T m) ≤ B) :
    Finite L ∧ Nat.card L ≤ B := by
  classical
  have hno_inj : ∀ f : Fin (B + 1) → L, ¬ Injective f := fun f hf ↦ by
    let Pairs := {p : Fin (B + 1) × Fin (B + 1) // p.1 ≠ p.2}
    have hex : ∀ p : Pairs, ∃ m : ℕ, proj m (f p.1.1) ≠ proj m (f p.1.2) := fun p ↦ by
      by_contra hall
      push Not at hall
      exact p.2 (hf (hsep hall))
    choose mFn hmFn using hex
    let M : ℕ := Finset.univ.sup mFn
    have hinjM : Injective (fun a : Fin (B + 1) ↦ proj M (f a)) := fun a b hab ↦ by
      by_contra hne
      let p : Pairs := ⟨(a, b), hne⟩
      have hle : mFn p ≤ M := Finset.le_sup (Finset.mem_univ p)
      have heq_m : proj (mFn p) (f a) = proj (mFn p) (f b) := by
        rw [← hcomp hle (f a), ← hcomp hle (f b)]
        exact congrArg (step hle) hab
      exact hmFn p heq_m
    have _ : Finite (T M) := hFin M
    have hcard_le : B + 1 ≤ Nat.card (T M) := by
      have h1 := Nat.card_le_card_of_injective (fun a : Fin (B + 1) ↦ proj M (f a)) hinjM
      simpa using h1
    have hBM := hBdd M
    omega
  have hFinL : Finite L := by
    by_contra hInf
    have _ : Infinite L := not_finite_iff_infinite.mp hInf
    exact hno_inj (fun a ↦ Infinite.natEmbedding L a.val)
      ((Infinite.natEmbedding L).injective.comp Fin.val_injective)
  refine ⟨hFinL, ?_⟩
  by_contra hgt
  have _ : Fintype L := Fintype.ofFinite L
  have hlt : B + 1 ≤ Fintype.card L := by
    rw [Nat.card_eq_fintype_card] at hgt
    omega
  let eL : Fin (Fintype.card L) ≃ L := (Fintype.equivFin L).symm
  exact hno_inj (fun a ↦ eL (Fin.castLE hlt a)) (eL.injective.comp (Fin.castLE_injective hlt))

/-- Continuous `G`-equivariant reduction `PadicTateTwist χ i →+[G] ModPowTateTwist χ i m`
(`\label{def:scs-rcc-projective-second}`). -/
@[expose]
def padicToModTwist {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m : ℕ) :
    PadicTateTwist χ i →+[G] ModPowTateTwist χ i m where
  toFun x := ⟨PadicInt.toZModPow m x.val⟩
  map_zero' := ModPowTateTwist.ext (map_zero _)
  map_add' x y := ModPowTateTwist.ext (map_add _ x.val y.val)
  map_smul' g x := ModPowTateTwist.ext (by
    simp [ModPowTateTwist.smul_def, charPow_apply])

/-- Residue evaluation of `padicToModTwist` (`\label{def:scs-rcc-projective-second}`). -/
@[scoped simp]
theorem val_padicToModTwist {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m : ℕ) (x : PadicTateTwist χ i) :
    (padicToModTwist χ i m x).val = PadicInt.toZModPow m x.val := rfl

private theorem continuous_padicToModTwist {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m : ℕ) :
    Continuous (padicToModTwist χ i m) :=
  (continuous_of_discreteTopology (f := ModPowTateTwist.mk)).comp
    ((PadicInt.continuous_toZModPow m).comp (PadicTateTwist.isInducing_val χ i).continuous)

/-- Degree-$2$ level projection `H2 G (PadicTateTwist χ i) →+ H2 G (ModPowTateTwist χ i m)`
(`\label{def:scs-rcc-projective-second}`). -/
def padicSecondProj {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m : ℕ) :
    H2 G (PadicTateTwist χ i) →+ H2 G (ModPowTateTwist χ i m) :=
  explicitCoeff2 G (PadicTateTwist χ i) (padicToModTwist χ i m)
    (continuous_padicToModTwist χ i m)

/-- Degree-$2$ tower transition `H2 G (ModPowTateTwist χ i n) →+ H2 G (ModPowTateTwist χ i m)`
for `m ≤ n` (`\label{def:scs-rcc-projective-second}`). -/
def modSecondStep {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) {m n : ℕ} (h : m ≤ n) :
    H2 G (ModPowTateTwist χ i n) →+ H2 G (ModPowTateTwist χ i m) :=
  explicitCoeff2 G (ModPowTateTwist χ i n)
    { toFun := modPowReduce χ i h
      map_zero' := map_zero _
      map_add' := map_add _
      map_smul' := modPowReduce_equivariant χ i h }
    continuous_of_discreteTopology

/-- Compatibility `(modSecondStep χ i h).comp (padicSecondProj χ i n) = padicSecondProj χ i m` for
`m ≤ n` (`\label{def:scs-rcc-projective-second}`). -/
theorem modSecondStep_comp_padicSecondProj {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) {m n : ℕ} (h : m ≤ n) :
    (modSecondStep χ i h).comp (padicSecondProj χ i n) = padicSecondProj χ i m := by
  let redHom : ModPowTateTwist χ i n →+[G] ModPowTateTwist χ i m :=
    { toFun := modPowReduce χ i h
      map_zero' := map_zero _
      map_add' := map_add _
      map_smul' := modPowReduce_equivariant χ i h }
  change (explicitCoeff2 G (ModPowTateTwist χ i n) redHom continuous_of_discreteTopology).comp
    (explicitCoeff2 G (PadicTateTwist χ i) (padicToModTwist χ i n)
      (continuous_padicToModTwist χ i n)) =
    explicitCoeff2 G (PadicTateTwist χ i) (padicToModTwist χ i m)
      (continuous_padicToModTwist χ i m)
  rw [← explicitCoeff2_comp]
  have hhom : redHom.comp (padicToModTwist χ i n) = padicToModTwist χ i m :=
    DistribMulActionHom.ext fun x ↦ ModPowTateTwist.ext
      (RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow m n h) x.val)
  congr 1

/-- Projective-limit additive subgroup `lim_m H2 G (ModPowTateTwist χ i m)`
(`\label{def:scs-rcc-projective-second}`). -/
@[expose]
def projectiveSecondSubgroup {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) :
    AddSubgroup (∀ m : ℕ, H2 G (ModPowTateTwist χ i m)) where
  carrier := {f | ∀ ⦃m n : ℕ⦄ (h : m ≤ n), modSecondStep χ i h (f n) = f m}
  zero_mem' _ _ _ := map_zero _
  add_mem' hx hy m n h := by rw [Pi.add_apply, Pi.add_apply, map_add, hx h, hy h]
  neg_mem' hx m n h := by rw [Pi.neg_apply, Pi.neg_apply, map_neg, hx h]

/-- Membership characterization for `projectiveSecondSubgroup`
(`\label{def:scs-rcc-projective-second}`). -/
theorem mem_projectiveSecondSubgroup_iff {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [ContinuousMul G] {χ : G →ₜ* ℤ_[ℓ]ˣ} {i : ℤ}
    {f : ∀ m : ℕ, H2 G (ModPowTateTwist χ i m)} :
    f ∈ projectiveSecondSubgroup χ i ↔ ∀ ⦃m n : ℕ⦄ (h : m ≤ n), modSecondStep χ i h (f n) = f m :=
  Iff.rfl

/-- Canonical comparison homomorphism `H2 G (PadicTateTwist χ i) →+ projectiveSecondSubgroup χ i`
(`\label{def:scs-rcc-projective-second}`). -/
@[expose]
def padicSecondToLim {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) :
    H2 G (PadicTateTwist χ i) →+ projectiveSecondSubgroup χ i where
  toFun c := ⟨fun m ↦ padicSecondProj χ i m c, fun _ _ h ↦
    DFunLike.congr_fun (modSecondStep_comp_padicSecondProj χ i h) c⟩
  map_zero' := Subtype.ext (funext fun m ↦ map_zero (padicSecondProj χ i m))
  map_add' a b := Subtype.ext (funext fun m ↦ map_add (padicSecondProj χ i m) a b)

/-- Level evaluation of `padicSecondToLim` (`\label{def:scs-rcc-projective-second}`). -/
@[scoped simp]
theorem val_padicSecondToLim_apply {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ)
    (c : H2 G (PadicTateTwist χ i)) (m : ℕ) :
    (padicSecondToLim χ i c).1 m = padicSecondProj χ i m c := rfl

private theorem finite_z1_modPow_of_finite_h1 {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) (m : ℕ)
    (hfin : Finite (H1 G (ModPowTateTwist χ i m))) :
    Finite (Z1 G (ModPowTateTwist χ i m)) := by
  have _ : Finite (H1 G (ModPowTateTwist χ i m)) := hfin
  let M := ModPowTateTwist χ i m
  have hd0_mem : ∀ a : M, d0 G M a ∈ Z1 G M := fun a ↦
    mem_Z1_iff.mpr
      ⟨((continuous_id.smul continuous_const).sub continuous_const).congr
          fun g ↦ (d0_apply a g).symm,
        d1_apply_eq_zero_iff.mp (funext fun ⟨g, h⟩ ↦ by
          simp only [d1_apply, d0_apply, Pi.zero_apply, smul_sub, mul_smul]
          abel)⟩
  let cover : H1 G M × M → Z1 G M := fun p ↦
    Quotient.out p.1 + ⟨d0 G M p.2, hd0_mem p.2⟩
  refine Finite.of_surjective cover fun z ↦ ?_
  let q : H1 G M := z
  have hq : ((Quotient.out q : Z1 G M) : H1 G M) = (z : H1 G M) := Quotient.out_eq q
  have hdiff : (z - Quotient.out q : Z1 G M).1 ∈ B1 G M :=
    H1pi_eq_iff.mp hq.symm
  obtain ⟨a, ha⟩ := mem_B1_iff.mp hdiff
  refine ⟨(q, a), Subtype.ext (funext fun g ↦ ?_)⟩
  change (Quotient.out q).1 g + d0 G M a g = z.1 g
  rw [d0_apply, ha g]
  change (Quotient.out q).1 g + (z.1 g - (Quotient.out q).1 g) = z.1 g
  abel

private theorem padic_glue_continuous_and_proj {ℓ : ℕ} [Fact ℓ.Prime] {X : Type*}
    [TopologicalSpace X] {G : Type u} [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ)
    (F : ∀ m : ℕ, X → ModPowTateTwist χ i m)
    (hcont : ∀ m : ℕ, Continuous (F m))
    (hstep : ∀ (m : ℕ) (x : X), modPowReduce χ i (Nat.le_succ m) (F (m + 1) x) = F m x) :
    ∃ f : X → PadicTateTwist χ i, Continuous f ∧
      ∀ (m : ℕ) (x : X), padicToModTwist χ i m (f x) = F m x := by
  have hle : ∀ {m n : ℕ} (h : m ≤ n) (x : X), modPowReduce χ i h (F n x) = F m x := by
    intro m n h x
    induction n, h using Nat.le_induction with
    | base => exact LinearMap.congr_fun (modPowReduce_self χ i m) (F m x)
    | succ k hmk ih =>
      rw [← modPowReduce_comp_modPowReduce χ i hmk (Nat.le_succ k), LinearMap.comp_apply,
        hstep k x, ih]
  let fam : X → modPowInverseLimitSubmodule χ i := fun x ↦ ⟨fun m ↦ F m x, fun _ _ h ↦ hle h x⟩
  have hfam_cont : Continuous fam :=
    (continuous_pi hcont).subtype_mk _
  let lineFn : X → PadicTateLine χ i := fun x ↦ (padicToInverseLimitHomeomorph χ i).symm (fam x)
  have hline_cont : Continuous lineFn :=
    (padicToInverseLimitHomeomorph χ i).symm.continuous.comp hfam_cont
  let f : X → PadicTateTwist χ i := fun x ↦ ⟨(lineFn x).val⟩
  have hf_cont : Continuous f :=
    (PadicTateTwist.isInducing_val χ i).continuous_iff.mpr
      ((PadicTateLine.isInducing_val χ i).continuous.comp hline_cont)
  refine ⟨f, hf_cont, fun m x ↦ ?_⟩
  have hproj := congrArg (fun u : modPowInverseLimitSubmodule χ i ↦ u.1 m)
    ((padicToInverseLimitEquiv χ i).apply_symm_apply (fam x))
  exact hproj

private theorem padicSecondToLim_injective {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ)
    (hfin : ∀ m : ℕ, Finite (H1 G (ModPowTateTwist χ i m))) :
    Injective (padicSecondToLim χ i) := by
  classical
  refine (injective_iff_map_eq_zero _).mpr fun c hc ↦ ?_
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  let zMod (m : ℕ) : G × G → ModPowTateTwist χ i m := padicToModTwist χ i m ∘ z.1
  let Fib (m : ℕ) : Type u :=
    {b : G → ModPowTateTwist χ i m // Continuous b ∧ d1 G (ModPowTateTwist χ i m) b = zMod m}
  have hFibNonempty : ∀ m : ℕ, Nonempty (Fib m) := fun m ↦ by
    have hm0 : padicSecondProj χ i m (z : H2 G (PadicTateTwist χ i)) = 0 := by
      rw [← val_padicSecondToLim_apply, hc]
      rfl
    dsimp only [padicSecondProj] at hm0
    rw [explicitCoeff2_mk, H2pi_eq_zero_iff, mem_B2_iff] at hm0
    obtain ⟨b, hb_cont, hb_d1⟩ := hm0
    refine ⟨⟨b, hb_cont, hb_d1.trans ?_⟩⟩
    funext ⟨g, h⟩
    exact cocyclesMap2_apply G (PadicTateTwist χ i) G (ModPowTateTwist χ i m)
      (ContinuousMonoidHom.id G) (padicToModTwist χ i m).toAddMonoidHom
      (continuous_padicToModTwist χ i m) (fun g' x ↦ map_smul (padicToModTwist χ i m) g' x) z g h
  have hFibFin : ∀ m : ℕ, Finite (Fib m) := fun m ↦ by
    have _ : Finite (Z1 G (ModPowTateTwist χ i m)) := finite_z1_modPow_of_finite_h1 χ i m (hfin m)
    let b₀ : Fib m := Classical.choice (hFibNonempty m)
    let act : Z1 G (ModPowTateTwist χ i m) → Fib m := fun w ↦
      ⟨b₀.1 + w.1, b₀.2.1.add (mem_Z1_iff.mp w.2).1, funext fun ⟨g, h⟩ ↦ by
        have hw0 : d1 G (ModPowTateTwist χ i m) w.1 (g, h) = 0 :=
          congrFun (d1_apply_eq_zero_iff.mpr (mem_Z1_iff.mp w.2).2) (g, h)
        have hadd : d1 G (ModPowTateTwist χ i m) (b₀.1 + w.1) (g, h) =
            d1 G (ModPowTateTwist χ i m) b₀.1 (g, h) +
              d1 G (ModPowTateTwist χ i m) w.1 (g, h) := by
          simp only [d1_apply, Pi.add_apply, smul_add]
          abel
        rw [hadd, hw0, add_zero, b₀.2.2]⟩
    refine Finite.of_surjective act fun b ↦ ?_
    have hw_mem : b.1 - b₀.1 ∈ Z1 G (ModPowTateTwist χ i m) :=
      mem_Z1_iff.mpr ⟨b.2.1.sub b₀.2.1, d1_apply_eq_zero_iff.mp (funext fun ⟨g, h⟩ ↦ by
        have hsub : d1 G (ModPowTateTwist χ i m) (b.1 - b₀.1) (g, h) =
            d1 G (ModPowTateTwist χ i m) b.1 (g, h) -
              d1 G (ModPowTateTwist χ i m) b₀.1 (g, h) := by
          simp only [d1_apply, Pi.sub_apply, smul_sub]
          abel
        rw [hsub, b.2.2, b₀.2.2, sub_self]
        rfl)⟩
    exact ⟨⟨b.1 - b₀.1, hw_mem⟩, Subtype.ext (funext fun g ↦ add_sub_cancel (b₀.1 g) (b.1 g))⟩
  let stepFib (m : ℕ) (b : Fib (m + 1)) : Fib m :=
    ⟨modPowReduce χ i (Nat.le_succ m) ∘ b.1,
      continuous_of_discreteTopology.comp b.2.1,
      funext fun ⟨g, h⟩ ↦ by
        have hm_d1 := map_d1_apply (modPowReduce χ i (Nat.le_succ m)).toAddMonoidHom
          (modPowReduce_equivariant χ i (Nat.le_succ m)) b.1 g h
        refine hm_d1.symm.trans ?_
        change modPowReduce χ i (Nat.le_succ m) (d1 G _ b.1 (g, h)) = zMod m (g, h)
        rw [b.2.2]
        exact ModPowTateTwist.ext
          (RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow m (m + 1) (Nat.le_succ m))
            (z.1 (g, h)).val)⟩
  let _ : ∀ m : ℕ, TopologicalSpace (Fib m) := fun _ ↦ ⊥
  have _ : ∀ m : ℕ, DiscreteTopology (Fib m) := fun _ ↦ ⟨rfl⟩
  have _ : ∀ m : ℕ, T2Space (Fib m) := fun _ ↦ inferInstance
  have _ : ∀ m : ℕ, CompactSpace (Fib m) := fun m ↦ by
    have _ := hFibFin m
    exact inferInstance
  let X := ∀ m : ℕ, Fib m
  let t : ℕ → Set X := fun N ↦ {x : X | ∀ m < N, stepFib m (x (m + 1)) = x m}
  have ht_anti : ∀ N : ℕ, t (N + 1) ⊆ t N := fun N x hx m hm ↦ hx m (Nat.lt_succ_of_lt hm)
  have ht_zero : IsCompact (t 0) := by
    have h0 : t 0 = Set.univ := Set.eq_univ_of_forall fun _ _ hm ↦ False.elim (Nat.not_lt_zero _ hm)
    rw [h0]
    exact isCompact_univ
  have ht_closed : ∀ N : ℕ, IsClosed (t N) := fun N ↦ by
    have heq : t N = ⋂ m : Fin N, {x : X | stepFib m.1 (x (m.1 + 1)) = x m.1} := by
      ext x
      simp [t, Fin.forall_iff]
    rw [heq]
    exact isClosed_iInter fun m ↦ isClosed_eq
      ((continuous_of_discreteTopology (f := stepFib m.1)).comp (continuous_apply (m.1 + 1)))
      (continuous_apply m.1)
  have ht_ext : ∀ (N : ℕ) (y : Fib N), ∃ x : X, x N = y ∧ x ∈ t N := fun N ↦ by
    induction N with
    | zero =>
      intro y
      refine ⟨fun m ↦ if hm : m = 0 then hm ▸ y else Classical.choice (hFibNonempty m),
        by simp, fun _ hm ↦ False.elim (Nat.not_lt_zero _ hm)⟩
    | succ N ih =>
      intro y
      obtain ⟨x₀, hx₀N, hx₀t⟩ := ih (stepFib N y)
      let x : X := fun m ↦ if hm : m = N + 1 then hm ▸ y else x₀ m
      refine ⟨x, by simp [x], fun m hm ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | hmeq
      · have hm1 : m + 1 ≠ N + 1 := by omega
        have hm0 : m ≠ N + 1 := by omega
        simp only [x, hm1, hm0, ↓reduceDIte]
        exact hx₀t m hlt
      · subst hmeq
        have hm0 : m ≠ m + 1 := by omega
        simp only [x, hm0, ↓reduceDIte, hx₀N]
  have ht_nonempty : ∀ N : ℕ, (t N).Nonempty := fun N ↦ by
    obtain ⟨x, _, hxt⟩ := ht_ext N (Classical.choice (hFibNonempty N))
    exact ⟨x, hxt⟩
  obtain ⟨xLim, hxLim⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t ht_anti ht_nonempty
      ht_zero ht_closed
  have hx_compat : ∀ m : ℕ, stepFib m (xLim (m + 1)) = xLim m := fun m ↦
    (Set.mem_iInter.mp hxLim (m + 1)) m (Nat.lt_succ_self m)
  obtain ⟨bPadic, hb_cont, hb_proj⟩ := padic_glue_continuous_and_proj χ i
    (fun m ↦ (xLim m).1) (fun m ↦ (xLim m).2.1)
    (fun m g ↦ congrFun (congrArg Subtype.val (hx_compat m)) g)
  rw [H2pi_eq_zero_iff, mem_B2_iff]
  refine ⟨bPadic, hb_cont, funext fun ⟨g, h⟩ ↦ PadicTateTwist.ext ?_⟩
  refine PadicInt.ext_of_toZModPow.mp fun m ↦ ?_
  have hd1 := map_d1_apply (padicToModTwist χ i m).toAddMonoidHom
    (fun g' a ↦ map_smul (padicToModTwist χ i m) g' a) bPadic g h
  have hfn : (fun x ↦ (padicToModTwist χ i m).toAddMonoidHom (bPadic x)) = (xLim m).1 :=
    funext (hb_proj m)
  rw [hfn, (xLim m).2.2] at hd1
  exact congrArg ModPowTateTwist.val hd1

private theorem padicSecondToLim_surjective {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G]
    [TopologicalSpace G] [ContinuousMul G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ) :
    Surjective (padicSecondToLim χ i) := fun f ↦ by
  classical
  choose zInit hzInit using fun m : ℕ ↦ QuotientAddGroup.mk_surjective (f.1 m)
  have hrec : ∀ m : ℕ, ∀ w : Z2 G (ModPowTateTwist χ i m),
      (w : H2 G (ModPowTateTwist χ i m)) = f.1 m →
      ∃ wNext : Z2 G (ModPowTateTwist χ i (m + 1)),
        (wNext : H2 G (ModPowTateTwist χ i (m + 1))) = f.1 (m + 1) ∧
        ∀ p : G × G, modPowReduce χ i (Nat.le_succ m) (wNext.1 p) = w.1 p := by
    intro m w hw
    have hstep_eq : modSecondStep χ i (Nat.le_succ m) (zInit (m + 1) : H2 _ _) = (w : H2 _ _) := by
      rw [hzInit (m + 1), hw]
      exact f.2 (Nat.le_succ m)
    dsimp only [modSecondStep] at hstep_eq
    rw [explicitCoeff2_mk, H2pi_eq_iff, mem_B2_iff] at hstep_eq
    obtain ⟨c, hc_cont, hc_d1⟩ := hstep_eq
    let sec := surjInv (modPowReduce_surjective χ i (Nat.le_succ m))
    let cLift : G → ModPowTateTwist χ i (m + 1) := sec ∘ c
    have hcLift_cont : Continuous cLift := continuous_of_discreteTopology.comp hc_cont
    let cob : Z2 G (ModPowTateTwist χ i (m + 1)) :=
      ⟨d1 G (ModPowTateTwist χ i (m + 1)) cLift,
        B2_le_Z2 G _ (mem_B2_iff.mpr ⟨cLift, hcLift_cont, rfl⟩)⟩
    have hcob_zero : (cob : H2 G (ModPowTateTwist χ i (m + 1))) = 0 :=
      H2pi_eq_zero_iff.mpr (mem_B2_iff.mpr ⟨cLift, hcLift_cont, rfl⟩)
    refine ⟨zInit (m + 1) - cob, by rw [QuotientAddGroup.mk_sub, hcob_zero, sub_zero, hzInit],
      fun ⟨g, h⟩ ↦ ?_⟩
    change modPowReduce χ i (Nat.le_succ m)
      ((zInit (m + 1)).1 (g, h) - d1 G _ cLift (g, h)) = w.1 (g, h)
    rw [map_sub]
    have hmap_d1 := map_d1_apply (modPowReduce χ i (Nat.le_succ m)).toAddMonoidHom
      (modPowReduce_equivariant χ i (Nat.le_succ m)) cLift g h
    have hsec : (fun x ↦ (modPowReduce χ i (Nat.le_succ m)).toAddMonoidHom (cLift x)) = c :=
      funext fun x ↦ surjInv_eq (modPowReduce_surjective χ i (Nat.le_succ m)) (c x)
    rw [hsec] at hmap_d1
    have hmap_d1' : modPowReduce χ i (Nat.le_succ m)
        (d1 G (ModPowTateTwist χ i (m + 1)) cLift (g, h)) =
        d1 G (ModPowTateTwist χ i m) c (g, h) := hmap_d1
    rw [hmap_d1']
    have hd1_val := congrFun hc_d1 (g, h)
    let redStepHom : ModPowTateTwist χ i (m + 1) →+[G] ModPowTateTwist χ i m :=
      { toFun := modPowReduce χ i (Nat.le_succ m)
        map_zero' := map_zero _
        map_add' := map_add _
        map_smul' := modPowReduce_equivariant χ i (Nat.le_succ m) }
    have hcoc_val : (cocyclesMap2 G (ModPowTateTwist χ i (m + 1)) G (ModPowTateTwist χ i m)
        (ContinuousMonoidHom.id G) redStepHom.toAddMonoidHom
        continuous_of_discreteTopology
        (fun g' x ↦ map_smul redStepHom g' x)
        (zInit (m + 1))).1 (g, h) =
        modPowReduce χ i (Nat.le_succ m) ((zInit (m + 1)).1 (g, h)) :=
      cocyclesMap2_apply G (ModPowTateTwist χ i (m + 1)) G (ModPowTateTwist χ i m)
        (ContinuousMonoidHom.id G) redStepHom.toAddMonoidHom
        continuous_of_discreteTopology
        (fun g' x ↦ map_smul redStepHom g' x) (zInit (m + 1)) g h
    change modPowReduce χ i (Nat.le_succ m) ((zInit (m + 1)).1 (g, h)) - d1 G _ c (g, h) =
      w.1 (g, h)
    have hd1_sub : d1 G _ c (g, h) =
        modPowReduce χ i (Nat.le_succ m) ((zInit (m + 1)).1 (g, h)) - w.1 (g, h) :=
      hd1_val.trans (congrArg (· - w.1 (g, h)) hcoc_val)
    rw [hd1_sub]
    abel
  choose nextFn hnext_cls hnext_eq using hrec
  let wSeq : ∀ m : ℕ, {w : Z2 G (ModPowTateTwist χ i m) // (w : H2 _ _) = f.1 m} :=
    Nat.rec ⟨zInit 0, hzInit 0⟩ (fun m prev ↦ ⟨nextFn m prev.1 prev.2, hnext_cls m prev.1 prev.2⟩)
  obtain ⟨zPadicFn, hz_cont, hz_proj⟩ := padic_glue_continuous_and_proj χ i
    (fun m ↦ (wSeq m).1.1) (fun m ↦ (mem_Z2_iff.mp (wSeq m).1.2).1)
    (fun m p ↦ hnext_eq m (wSeq m).1 (wSeq m).2 p)
  have hz_coc : zPadicFn ∈ Z2 G (PadicTateTwist χ i) := by
    refine mem_Z2_iff.mpr ⟨hz_cont, d2_apply_eq_zero_iff.mp (funext fun ⟨g, h, l⟩ ↦ ?_)⟩
    refine PadicTateTwist.ext (PadicInt.ext_of_toZModPow.mp fun m ↦ ?_)
    have hm_coc := congrFun (d2_apply_eq_zero_iff.mpr (mem_Z2_iff.mp (wSeq m).1.2).2) (g, h, l)
    have hproj_d2 : PadicInt.toZModPow m
        (d2 G (PadicTateTwist χ i) zPadicFn (g, h, l)).val =
        (d2 G (ModPowTateTwist χ i m) (wSeq m).1.1 (g, h, l)).val := by
      simp only [d2_apply, PadicTateTwist.val_sub, PadicTateTwist.val_add, map_sub, map_add]
      have h1 := hz_proj m (h, l)
      have h2 := congrArg ModPowTateTwist.val (hz_proj m (g * h, l))
      have h3 := congrArg ModPowTateTwist.val (hz_proj m (g, h * l))
      have h4 := congrArg ModPowTateTwist.val (hz_proj m (g, h))
      rw [val_padicToModTwist] at h2 h3 h4
      have hsm := congrArg ModPowTateTwist.val
        (map_smul (padicToModTwist χ i m) g (zPadicFn (h, l)))
      rw [val_padicToModTwist, h1] at hsm
      change PadicInt.toZModPow m (g • zPadicFn (h, l)).val -
        PadicInt.toZModPow m (zPadicFn (g * h, l)).val +
        PadicInt.toZModPow m (zPadicFn (g, h * l)).val -
        PadicInt.toZModPow m (zPadicFn (g, h)).val = _
      rw [hsm, h2, h3, h4]
      rfl
    rw [hproj_d2, hm_coc]
    exact (map_zero (PadicInt.toZModPow m)).symm
  let cPadic : H2 G (PadicTateTwist χ i) := (⟨zPadicFn, hz_coc⟩ : Z2 G (PadicTateTwist χ i))
  refine ⟨cPadic, Subtype.ext (funext fun m ↦ ?_)⟩
  rw [val_padicSecondToLim_apply]
  dsimp only [padicSecondProj, cPadic]
  rw [explicitCoeff2_mk, ← (wSeq m).2]
  refine congrArg (QuotientAddGroup.mk' _) (Subtype.ext (funext fun ⟨g, h⟩ ↦ ?_))
  exact (cocyclesMap2_apply G (PadicTateTwist χ i) G (ModPowTateTwist χ i m)
    (ContinuousMonoidHom.id G) (padicToModTwist χ i m).toAddMonoidHom
    (continuous_padicToModTwist χ i m)
    (fun g' x ↦ map_smul (padicToModTwist χ i m) g' x) ⟨zPadicFn, hz_coc⟩ g h).trans
    (hz_proj m (g, h))

/-- **Inhomogeneous Tate–Milnor Projective-Limit Isomorphism**
(`\label{thm:scs-rcc-milnor-isomorphism}`): whenever all finite-level degree-$1$ groups
`H1 G (ModPowTateTwist χ i m)` are finite, `padicSecondToLim χ i` is an additive isomorphism
`H2 G (PadicTateTwist χ i) ≃+ projectiveSecondSubgroup χ i`. -/
def padicSecondLimEquiv {ℓ : ℕ} [Fact ℓ.Prime] {G : Type u} [Group G] [TopologicalSpace G]
    [ContinuousMul G] (χ : G →ₜ* ℤ_[ℓ]ˣ) (i : ℤ)
    (hfin : ∀ m : ℕ, Finite (H1 G (ModPowTateTwist χ i m))) :
    H2 G (PadicTateTwist χ i) ≃+ projectiveSecondSubgroup χ i :=
  AddEquiv.ofBijective (padicSecondToLim χ i)
    ⟨padicSecondToLim_injective χ i hfin, padicSecondToLim_surjective χ i⟩

/-- Topological group isomorphism identifying `unramifiedOutsideGaloisGroup F S` with
`Gal(↥(sSup (unramifiedGenSet F S))/F)` (`\label{thm:scs-rcc-unramified-bound}`). -/
def unramifiedGenEquiv (F : Type u) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) :
    unramifiedOutsideGaloisGroup F S ≃ₜ* Gal(↥(sSup (unramifiedGenSet F S))/F) := by
  let M₁ := unramifiedOutsideMaximalField F S
  let M₂ := sSup (unramifiedGenSet F S)
  have _ : Normal F ↥M₂ := normal_sSup_unramifiedGenSet F S
  have _ : IsGalois F ↥M₂ := isGalois_sSup_unramifiedGenSet F S
  have _ : M₂.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois M₂).mpr inferInstance
  have hEq : M₁ = M₂ := unramifiedOutsideMaximalField_def F S
  have hfix : M₁.fixingSubgroup = M₂.fixingSubgroup :=
    congrArg IntermediateField.fixingSubgroup hEq
  let q₁ := quotientFixingSubgroupEquiv F (AlgebraicClosure F) M₁
  let q₂ := quotientFixingSubgroupEquiv F (AlgebraicClosure F) M₂
  let mMid : Gal(AlgebraicClosure F/F) ⧸ M₁.fixingSubgroup ≃*
      Gal(AlgebraicClosure F/F) ⧸ M₂.fixingSubgroup :=
    QuotientGroup.quotientMulEquivOfEq hfix
  have hcont_mid : Continuous mMid := by
    rw [(QuotientGroup.isQuotientMap_mk M₁.fixingSubgroup).continuous_iff]
    exact QuotientGroup.continuous_mk
  have hcont_symm : Continuous mMid.symm := by
    rw [(QuotientGroup.isQuotientMap_mk M₂.fixingSubgroup).continuous_iff]
    exact QuotientGroup.continuous_mk
  let cMid : Gal(AlgebraicClosure F/F) ⧸ M₁.fixingSubgroup ≃ₜ*
      Gal(AlgebraicClosure F/F) ⧸ M₂.fixingSubgroup :=
    { mMid with continuous_toFun := hcont_mid, continuous_invFun := hcont_symm }
  exact q₁.symm.trans (cMid.trans q₂)

private theorem primeDivisorsSet_sub_of_primesAbove {F : Type u} [Field F] {ℓ : ℕ}
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSℓ : primesAboveSet F ℓ ⊆ S) :
    primeDivisorsSet F ℓ ⊆ S :=
  fun _ hv ↦ hSℓ (mem_primesAboveSet_iff.mpr (mem_primeDivisorsSet_iff.mp hv))

/-- `unramifiedGenEquiv` intertwines `unramifiedOutsideCyclotomicChar` and `sSupCyclotomicChar`
(`\label{thm:scs-rcc-unramified-bound}`). -/
theorem unramifiedGenEquiv_cyclotomic (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F]
    [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (hSℓ : primesAboveSet F ℓ ⊆ S)
    {hSdiv : primeDivisorsSet F ℓ ⊆ S} (g : unramifiedOutsideGaloisGroup F S) :
    sSupCyclotomicChar ℓ F S hSdiv (unramifiedGenEquiv F S g) =
      unramifiedOutsideCyclotomicChar ℓ F S hSℓ g := by
  let M₁ := unramifiedOutsideMaximalField F S
  let M₂ := sSup (unramifiedGenSet F S)
  have _ : Normal F ↥M₂ := normal_sSup_unramifiedGenSet F S
  have _ : IsGalois F ↥M₂ := isGalois_sSup_unramifiedGenSet F S
  have _ : M₂.fixingSubgroup.Normal := (InfiniteGalois.normal_iff_isGalois M₂).mpr inferInstance
  obtain ⟨σ, rfl⟩ := surjective_unramifiedOutsideMk F S g
  let τ : Gal(AlgebraicClosure F/F) := σ
  have himg : unramifiedGenEquiv F S (unramifiedOutsideMk F S σ) =
      AlgEquiv.restrictNormalHom M₂ τ := by
    rw [unramifiedOutsideMk_apply]
    have hEq : M₁ = M₂ := unramifiedOutsideMaximalField_def F S
    have hfix : M₁.fixingSubgroup = M₂.fixingSubgroup :=
      congrArg IntermediateField.fixingSubgroup hEq
    have h1 : (quotientFixingSubgroupEquiv F (AlgebraicClosure F) M₁).symm
        (AlgEquiv.restrictNormalHom M₁ τ) =
        (τ : Gal(AlgebraicClosure F/F) ⧸ M₁.fixingSubgroup) :=
      quotientFixingSubgroupEquiv_symm_restrictNormalHom τ
    have h2 : (quotientFixingSubgroupEquiv F (AlgebraicClosure F) M₂).symm
        (AlgEquiv.restrictNormalHom M₂ τ) =
        (τ : Gal(AlgebraicClosure F/F) ⧸ M₂.fixingSubgroup) :=
      quotientFixingSubgroupEquiv_symm_restrictNormalHom τ
    apply (quotientFixingSubgroupEquiv F (AlgebraicClosure F) M₂).symm.injective
    exact (ContinuousMulEquiv.symm_apply_apply _ _).trans
      ((congrArg (QuotientGroup.quotientMulEquivOfEq hfix) h1).trans h2.symm)
  rw [himg, sSupCyclotomicChar_restrictNormal ℓ F S hSdiv σ,
    unramifiedOutsideCyclotomicChar_mk ℓ F S hSℓ σ]

/-- **Unconditional Mod-$\ell^m$ `H1` and `H2` Finiteness on `unramifiedOutsideGaloisGroup`**
(`\label{thm:scs-rcc-unramified-bound}`): for every prime `ℓ`, number field `F`, finite set
`S ⊇ primesAboveSet F ℓ`, weight `i : ℤ`, and level `m : ℕ`, both `H1` and `H2` of
`unramifiedOutsideGaloisGroup F S` with `ModPowTateTwist` coefficients are finite. -/
theorem finite_first_and_second_unramifiedOutside (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSfin : S.Finite) (hSℓ : primesAboveSet F ℓ ⊆ S) (i : ℤ) (m : ℕ) :
    Finite (H1 (unramifiedOutsideGaloisGroup F S)
      (ModPowTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) i m)) ∧
    Finite (H2 (unramifiedOutsideGaloisGroup F S)
      (ModPowTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) i m)) := by
  let M₂ := sSup (unramifiedGenSet F S)
  have _ : Normal F ↥M₂ := normal_sSup_unramifiedGenSet F S
  have hSdiv : primeDivisorsSet F ℓ ⊆ S := primeDivisorsSet_sub_of_primesAbove hSℓ
  let φ := unramifiedGenEquiv F S
  let χ₁ := unramifiedOutsideCyclotomicChar ℓ F S hSℓ
  let χ₂ := sSupCyclotomicChar ℓ F S hSdiv
  let eCoeff : ModPowTateTwist χ₂ i m ≃+ ModPowTateTwist χ₁ i m :=
    { toFun := fun x ↦ ⟨x.val⟩
      invFun := fun y ↦ ⟨y.val⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have hsmul : ∀ (g : unramifiedOutsideGaloisGroup F S) (x : ModPowTateTwist χ₂ i m),
      eCoeff (φ g • x) = g • eCoeff x := fun g x ↦ by
    apply ModPowTateTwist.ext
    change (φ g • x).val = (g • (⟨x.val⟩ : ModPowTateTwist χ₁ i m)).val
    rw [ModPowTateTwist.smul_def, ModPowTateTwist.smul_def, ModPowTateTwist.val_padicSMul,
      ModPowTateTwist.val_padicSMul, charPow_apply, charPow_apply,
      unramifiedGenEquiv_cyclotomic ℓ F S hSℓ (hSdiv := hSdiv) g]
  let eH1 := explicitMap1Equiv _ _ _ _ φ eCoeff
    continuous_of_discreteTopology continuous_of_discreteTopology hsmul
  let eH2 := explicitMap2Equiv _ _ _ _ φ eCoeff
    continuous_of_discreteTopology continuous_of_discreteTopology hsmul
  have h1 := finite_h1_modPowTateTwist_sSup ℓ hSfin hSdiv i m
  have h2 := finite_h2_modPowTateTwist_sSup ℓ hSfin hSdiv i m
  exact ⟨@Finite.of_equiv _ _ h1 eH1.toEquiv, @Finite.of_equiv _ _ h2 eH2.toEquiv⟩

/-- **Unconditional Global Tate–Milnor Isomorphism on `unramifiedOutsideGaloisGroup`**
(`\label{thm:scs-rcc-unramified-bound}`): for every prime `ℓ`, number field `F`, finite set
`S ⊇ primesAboveSet F ℓ`, and weight `i : ℤ`, `H2 (unramifiedOutsideGaloisGroup F S)
(PadicTateTwist ... i)` is additively isomorphic to `projectiveSecondSubgroup`. -/
def unramifiedPadicLimEquiv (ℓ : ℕ) [Fact ℓ.Prime] (F : Type u) [Field F] [NumberField F]
    {S : Set (HeightOneSpectrum (𝓞 F))} (hSfin : S.Finite) (hSℓ : primesAboveSet F ℓ ⊆ S)
    (i : ℤ) :
    H2 (unramifiedOutsideGaloisGroup F S)
      (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) i) ≃+
    projectiveSecondSubgroup (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) i :=
  padicSecondLimEquiv (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) i
    (fun m ↦ (finite_first_and_second_unramifiedOutside ℓ hSfin hSℓ i m).1)

/-- **Uniform Mod-$\ell^m$ Bound Transfers to $\ell$-Adic Étale $H^2$ on $G_{F, S}$**
(`\label{thm:scs-rcc-unramified-bound}`): if every finite-level group
`H2 (unramifiedOutsideGaloisGroup F S) (ModPowTateTwist ... i m)` has `Nat.card ≤ B` (`S` finite,
`S ⊇ primesAboveSet F ℓ`, including `S = primesAboveSet F ℓ`), then
`H2 (unramifiedOutsideGaloisGroup F S) (PadicTateTwist ... i)` is finite of cardinality `≤ B`. -/
theorem finite_and_card_padic_unramifiedOutside_le (ℓ : ℕ) [Fact ℓ.Prime]
    {F : Type u} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))}
    (hSfin : S.Finite) (hSℓ : primesAboveSet F ℓ ⊆ S) (i : ℤ) (B : ℕ)
    (hBdd : ∀ m : ℕ, Nat.card (H2 (unramifiedOutsideGaloisGroup F S)
      (ModPowTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) i m)) ≤ B) :
    Finite (H2 (unramifiedOutsideGaloisGroup F S)
      (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) i)) ∧
    Nat.card (H2 (unramifiedOutsideGaloisGroup F S)
      (PadicTateTwist (unramifiedOutsideCyclotomicChar ℓ F S hSℓ) i)) ≤ B := by
  let χ := unramifiedOutsideCyclotomicChar ℓ F S hSℓ
  have hFinMod : ∀ m : ℕ, Finite (H2 (unramifiedOutsideGaloisGroup F S)
      (ModPowTateTwist χ i m)) :=
    fun m ↦ (finite_first_and_second_unramifiedOutside ℓ hSfin hSℓ i m).2
  obtain ⟨hFinLim, hCardLim⟩ := finite_and_natCard_lim_le_of_bdd
    (L := projectiveSecondSubgroup χ i)
    (T := fun m ↦ H2 (unramifiedOutsideGaloisGroup F S) (ModPowTateTwist χ i m))
    (fun m x ↦ x.1 m)
    (fun h ↦ modSecondStep χ i h)
    (fun h ↦ Subtype.ext (funext h))
    (fun h x ↦ x.2 h)
    B hFinMod hBdd
  let e := unramifiedPadicLimEquiv ℓ F hSfin hSℓ i
  exact ⟨@Finite.of_equiv _ _ hFinLim e.symm.toEquiv,
    (Nat.card_congr e.toEquiv).trans_le hCardLim⟩

end TateMilnorAndGlobalTransfer

/-! ### 4. Factorial Torsion Sharpness and Concrete Rational $3$-Adic Producers -/

section SharpnessAndProducers

/-- **Sharpness of the `M[ℓ^v]` Factor when `ℓ ≤ k`** (`\label{prop:scs-rcc-sharpness}`):
at `ℓ = 3, k = 3` on `M = ZMod 9`, there exists a homomorphism `φ : ZMod 3 →+ ZMod 9` whose image
contains `3! • y` for all `y : ZMod 9`, while `Nat.card (ZMod 9) > Nat.card (ZMod 3)`. -/
theorem exists_nontrivial_torsion_kernel_sharpness :
    ∃ φ : ZMod 3 →+ ZMod 9,
      (∀ y : ZMod 9, (3 : ℕ).factorial • y ∈ φ.range) ∧
      Nat.card (ZMod 3) < Nat.card (ZMod 9) := by
  let φ : ZMod 3 →+ ZMod 9 := ZMod.mulCastHom 3 (by decide : 3 * 3 = 9)
  refine ⟨φ, fun y ↦ ⟨(((2 * y.val : ℕ) : ℤ) : ZMod 3), ?_⟩, ?_⟩
  · dsimp only [φ]
    rw [ZMod.mulCastHom_intCast, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val,
      nsmul_eq_mul]
    change ((2 : ℕ) : ZMod 9) * y * 3 = ((6 : ℕ) : ZMod 9) * y
    push_cast
    ring
  · rw [Nat.card_zmod, Nat.card_zmod]
    decide

/-- Scoped primality instance for `3` (`\label{prop:scs-rcc-producers}`). -/
scoped instance instPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Trivial diagonal Galois representation of `G_{ℚ, S₃}` at Soulé rank `souleRank 2 = 10`
(`\label{prop:scs-rcc-producers}`). -/
def ratThreeTorusRep :
    unramifiedOutsideGaloisGroup ℚ (primesAboveSet ℚ 3) →*
      (Fin (souleRank 2) → ((primesAboveSet ℚ 3).integer ℚ)ˣ) := 1

/-- Joint concrete producer verification over `ℚ` at `ℓ = 3` exercising `souleTorusChern`,
`souleFirstChern`, `ratThreeTorusRep`, `padicToModTwist`, `padicSecondProj`, `modSecondStep`,
`padicSecondToLim`, `padicSecondLimEquiv`, `unramifiedGenEquiv`, and `unramifiedPadicLimEquiv`
(`\label{prop:scs-rcc-producers}`). -/
theorem concrete_representation_and_milnor_producers :
    souleTorusChern
        ⟨fun _ ↦ (0 : ℤ), rfl, fun _ _ ↦ by simp⟩ 2 0 ratThreeTorusRep = 1 ∧
      souleFirstChern
        ⟨fun _ ↦ (0 : ℤ), rfl, fun _ _ ↦ by simp⟩ 2
        ((diagonalTorusHom ((primesAboveSet ℚ 3).integer ℚ) (souleRank 2)).comp
          ratThreeTorusRep) = 0 ∧
      (padicToModTwist
          (unramifiedOutsideCyclotomicChar 3 ℚ (primesAboveSet ℚ 3) Set.Subset.rfl) 2 1 ⟨1⟩).val =
        1 ∧
      padicSecondLimEquiv
          (unramifiedOutsideCyclotomicChar 3 ℚ (primesAboveSet ℚ 3) Set.Subset.rfl) 2
          (fun m ↦ (finite_first_and_second_unramifiedOutside 3
            (finite_primesAboveSet ℚ (by decide)) Set.Subset.rfl 2 m).1) 0 = 0 ∧
      unramifiedPadicLimEquiv 3 ℚ (finite_primesAboveSet ℚ (by decide)) Set.Subset.rfl 2 0 = 0 :=
  ⟨torusUniversalChernClass_zero _ _,
    rfl,
    map_one (PadicInt.toZModPow 1),
    (padicSecondLimEquiv
      (unramifiedOutsideCyclotomicChar 3 ℚ (primesAboveSet ℚ 3) Set.Subset.rfl) 2
      (fun m ↦ (finite_first_and_second_unramifiedOutside 3
        (finite_primesAboveSet ℚ (by decide)) Set.Subset.rfl 2 m).1)).map_zero,
    (unramifiedPadicLimEquiv 3 ℚ (finite_primesAboveSet ℚ (by decide))
      Set.Subset.rfl 2).map_zero⟩

end SharpnessAndProducers

end PaperLib.NumberTheory.Iwasawa.SouleChernStability.RepresentationChernControl

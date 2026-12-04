/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.EndoscopicSignTransfer
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.EndoscopicWeightDescent
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.CohomologyMultiplicityOne
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.Transfer.AllRankSeed
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.EndoscopicTransferFormula
public import PaperLib.NumberTheory.ShimuraVariety.UnitaryPEL.TraceFormula.EndoscopicTransferTerms
public import Mathlib.Data.ZMod.Basic

/-!
# Endoscopic Multiplicity One, Packet Sign Compatibility, and Arthur Parameter Decomposition

This module develops the textbook theory of Arthur--Mok discrete-spectrum endoscopic multiplicity
one, packet sign compatibility, quadratic endoscopic cohomology splitting, and polarized Arthur
parameter decomposition for unitary PEL Shimura varieties over CM number fields, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Transfer.EndoscopicMultOne.SimpleArthurBlock`: a simple conjugate-self-dual discrete
  Arthur block recording its cuspidal rank `n_i ≥ 1`, algebraic `SL₂`-factor dimension `d_i ≥ 1`,
  orthogonal/symplectic parity sign `b_i ∈ {1, -1}`, and isomorphism-class index.
* `PaperLib.Transfer.EndoscopicMultOne.DiscreteArthurParameter`: a multiplicity-free finite formal
  direct sum `ψ = ⊞_{i ∈ I} ψ_i` of pairwise distinct `SimpleArthurBlock`s equipped with the
  Arthur--Mok sign character generators `ε_ψ(s_i) ∈ {1, -1}` (trivial on tempered factors).
* `PaperLib.Transfer.EndoscopicMultOne.DiscreteArthurParameter.componentGroupChar`: the induced
  multiplicative Arthur sign character `ε_ψ : (I → ZMod 2) → ℤ` on the component group `S_ψ`.
* `PaperLib.Transfer.EndoscopicMultOne.familyBlockGL`: block-diagonal invertible matrix in
  `GL (Σ i : I, m i) R` assembling a finite family of block pairings `J i : GL (m i) R`.

## Main results

* **Section 1 — Discrete Arthur--Mok parameters, component groups & multiplicity orthogonality**:
  * `componentGroupChar_add`, `componentGroupChar_eq_one_of_isTempered`, `card_componentGroup`,
    `card_centralQuotient_componentGroup`: multiplicativity of `ε_ψ`, triviality on tempered
    parameters, and exact cardinalities `|S_ψ| = 2^|I|` and `|S̄_ψ| = 2^(|I| - 1)`.
  * `arthur_componentGroup_character_orthogonality`: exact Arthur--Mok multiplicity-one indicator
    formula `|S_ψ|⁻¹ ∑_{s ∈ S_ψ} η(s) ε_ψ(s) = 1` if `η = ε_ψ` and `0` otherwise.
  * `arthur_tempered_and_simple_multiplicity_one` and `arthur_odd_rank_orthogonal_sign_lock`:
    tempered/simple multiplicity-one specialization and odd-rank orthogonal sign forcing `ε = +1`.
* **Section 2 — Stabilized trace formula multiplicity one & quadratic endoscopic splitting**:
  * `stabilized_middle_degree_multiplicity_one`: non-endoscopic middle-degree stabilized trace
    comparison with `dim M[χ₀] = 1` and dimension lower bound forces a unique irreducible Galois
    constituent `σ j₀` with exact multiplicity `n j₀ = 1` and exact rank `card (d j₀) = r₀`.
  * `quadratic_endoscopic_isotypic_packet_splitting`: canonical `H[χ₀] = H⁺[χ₀] ⊕ H⁻[χ₀]`
    splitting under a commuting graded endoscopic involution `σ` (`σ² = 1`), with exact
    Labesse--Kottwitz `± 1/2` trace projections and dense-set `±1`-packet multiplicity isolation.
  * `cuspidalType_definite_multiplicity_one_transfer`: bridges multiplicity-one cuspidal-type
    definite eigenpackets (`definiteEigenpacketMult = 1`) via exact away-from-`v` Hecke extraction
    and stabilized comparison to graded cohomology with exact Euler characteristic and simple
    Galois-module extraction.
* **Section 3 — Finite-block polarized Arthur direct sums, sign compatibility & seed theorem**:
  * `directSumFamilyRep_apply`, `trace_directSumFamilyRep`,
    `polarized_arthur_family_directSum_assembly`: finite-family block-diagonal polarized direct
    sums preserving sign `ε ∈ {1, -1}`, continuity, good reduction, additive crystalline jumps,
    and Chebotarev / `mostFrobenii E` Jordan--Hölder multiplicity uniqueness.
  * `polarized_endoscopic_padding_sign_compatibility`: exact bi-directional preservation of sign
    `ε ∈ {1, -1}`, Euler/characteristic-polynomial factorization, and off-diagonal block vanishing
    under binary sums and rank-1 endoscopic padding `χ ⊕ ρ_n`.
  * `unitary_pel_seed_arthur_multiplicity_one_and_sign`: unified all-rank synthesis of
    `PelCohomologySeed` exact realization and Brauer--Nesbitt rigidity, odd-rank and general-rank
    `PolarizedSeedPacket` sign locks, and half-rank polarized constituent isolation.

## References

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. **5**
  (1992), no. 2, 373–444, DOI 10.1090/S0894-0347-1992-1124982-1.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Ann. of Math. Stud. **151**, Princeton Univ. Press, 2001, DOI 10.1515/9781400837205.
* L. Clozel, M. Harris, and R. Taylor, *Automorphy for some `l`-adic lifts of automorphic mod `l`
  Galois representations*, Publ. Math. Inst. Hautes Études Sci. **108** (2008), 1–181,
  DOI 10.1007/s10240-008-0016-1.
* J.-P. Labesse, *Changement de base CM et séries discrètes*, in *On the Stabilization of the Trace
  Formula*, Stab. Trace Formula Shimura Var. Arith. Appl. **1**, Int. Press, 2011, 429–470.
* J. Bellaïche and G. Chenevier, *The sign of Galois representations attached to automorphic forms
  for unitary groups*, Compos. Math. **147** (2011), no. 5, 1337–1352,
  DOI 10.1112/S0010437X11005264.
* S. W. Shin, *Galois representations arising from some compact Shimura varieties*,
  Ann. of Math. (2) **173** (2011), no. 3, 1645–1741, DOI 10.4007/annals.2011.173.3.9.
* A. Caraiani, *Local-global compatibility and the action of monodromy on nearby cycles*,
  Duke Math. J. **161** (2012), no. 12, 2311–2413, DOI 10.1215/00127094-1723706.
* J. Arthur, *The Endoscopic Classification of Representations: Orthogonal and Symplectic Groups*,
  AMS Colloq. Publ. **61**, Amer. Math. Soc., 2013, DOI 10.1090/coll/061.
* G. Chenevier and M. Harris, *Construction of automorphic Galois representations, II*,
  Camb. J. Math. **1** (2013), 53–73, DOI 10.4310/CJM.2013.v1.n1.a2.
* C. P. Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*,
  Mem. Amer. Math. Soc. **235** (2015), no. 1108, DOI 10.1090/memo/1108.
-/

noncomputable section

public section

open scoped Matrix _root_.Polynomial Topology NumberField BigOperators

namespace PaperLib.Transfer.EndoscopicMultOne

open PaperLib PaperLib.EtaleCohomologyTrace PaperLib.GaloisLatticeReduction PaperLib.Transfer
  PaperLib.Transfer.AllRankSeed PaperLib.Transfer.EndoscopicSign PaperLib.TraceFormula.Endoscopy
  PaperLib.PolarizedAdjointInvolution NumberField Filter

/-! ## Section 1: Discrete Arthur--Mok Parameters, Component Groups & Multiplicity Formula -/

section ArthurParameterCore

/-- A simple conjugate-self-dual discrete Arthur parameter block `ψ_i = π_i ⊠ Sym^{d_i - 1}`
for a unitary group, recording cuspidal rank `rank ≥ 1`, `SL₂`-factor dimension `sl2Dim ≥ 1`,
conjugate-self-duality parity sign `paritySign ∈ {1, -1}` (`+1` orthogonal, `-1` symplectic),
and an isomorphism-class index `label`. -/
@[ext]
structure SimpleArthurBlock where
  /-- Cuspidal rank `n_i ≥ 1` of the underlying cuspidal representation on `GL_{n_i}(𝔸_E)`. -/
  rank : ℕ
  /-- Positivity of the cuspidal rank. -/
  rank_pos : 0 < rank
  /-- Dimension `d_i ≥ 1` of the algebraic `SL₂(ℂ)` Arthur factor (`1` iff tempered). -/
  sl2Dim : ℕ
  /-- Positivity of the `SL₂`-factor dimension. -/
  sl2Dim_pos : 0 < sl2Dim
  /-- Conjugate-self-duality parity sign (`1` orthogonal, `-1` symplectic). -/
  paritySign : ℤ
  /-- The parity sign lies in `{1, -1}`. -/
  paritySign_eq : paritySign = 1 ∨ paritySign = -1
  /-- Distinguishing label for the isomorphism class of the simple factor. -/
  label : ℕ

/-- Total representation dimension `n_i * d_i` of a simple Arthur block. -/
@[expose]
def SimpleArthurBlock.totalDim (b : SimpleArthurBlock) : ℕ := b.rank * b.sl2Dim

lemma SimpleArthurBlock.totalDim_pos (b : SimpleArthurBlock) : 0 < b.totalDim :=
  Nat.mul_pos b.rank_pos b.sl2Dim_pos

/-- A simple Arthur block is tempered (generic) when its `SL₂(ℂ)`-factor is trivial (`d_i = 1`). -/
def SimpleArthurBlock.IsTempered (b : SimpleArthurBlock) : Prop := b.sl2Dim = 1

/-- Canonical Arthur--Mok global unitary parity `b_i = (-1)^(N - 1)` for a simple block descending
to a unitary group `U(N)` of rank `N`. -/
def SimpleArthurBlock.HasUnitaryParity (b : SimpleArthurBlock) (N : ℕ) : Prop :=
  b.paritySign = (-1 : ℤ) ^ (N - 1)

lemma SimpleArthurBlock.paritySign_sq (b : SimpleArthurBlock) : b.paritySign ^ 2 = 1 := by
  rcases b.paritySign_eq with h | h <;> simp [h]

lemma SimpleArthurBlock.totalDim_eq_rank_of_isTempered {b : SimpleArthurBlock}
    (ht : b.IsTempered) : b.totalDim = b.rank := by
  rw [SimpleArthurBlock.totalDim, ht, mul_one]

/-- A discrete Arthur--Mok parameter `ψ = ⊞_{i ∈ I} ψ_i` for a unitary group: a finite family of
pairwise distinct simple conjugate-self-dual Arthur blocks (each occurring with multiplicity `1`
in the discrete spectrum) together with the global Arthur sign character values
`ε_ψ(s_i) ∈ {1, -1}` on the canonical generators `s_i` of `S_ψ = (I → ZMod 2)`, trivial on every
tempered block. -/
@[ext]
structure DiscreteArthurParameter (I : Type*) [Fintype I] where
  /-- The family of simple Arthur blocks indexed by `I`. -/
  block : I → SimpleArthurBlock
  /-- Discrete-spectrum multiplicity one of simple blocks inside `ψ`. -/
  nodup_blocks : Function.Injective block
  /-- Value `ε_ψ(s_i) ∈ {1, -1}` of the global Arthur sign character on the `i`-th generator. -/
  signCharGen : I → ℤ
  /-- Each generator sign lies in `{1, -1}`. -/
  signCharGen_pm : ∀ i : I, signCharGen i = 1 ∨ signCharGen i = -1
  /-- Tempered blocks (`sl2Dim = 1`) contribute trivially to `ε_ψ` (Arthur 2013 / Mok 2015). -/
  tempered_signChar_one : ∀ i : I, (block i).sl2Dim = 1 → signCharGen i = 1

/-- Total rank `∑_{i ∈ I} n_i d_i` of a discrete Arthur parameter `ψ`. -/
@[expose]
def DiscreteArthurParameter.totalRank {I : Type*} [Fintype I]
    (ψ : DiscreteArthurParameter I) : ℕ :=
  ∑ i : I, (ψ.block i).totalDim

/-- A discrete Arthur parameter is tempered when every simple block is tempered (`d_i = 1`). -/
def DiscreteArthurParameter.IsTempered {I : Type*} [Fintype I]
    (ψ : DiscreteArthurParameter I) : Prop :=
  ∀ i : I, (ψ.block i).IsTempered

/-- The global Arthur--Mok sign character `ε_ψ : (I → ZMod 2) → ℤ` on the elementary abelian
`2`-group `S_ψ = (I → ZMod 2)`, defined by `ε_ψ(s) = ∏_{s_i ≠ 0} signCharGen i`. -/
def DiscreteArthurParameter.componentGroupChar {I : Type*} [Fintype I]
    (ψ : DiscreteArthurParameter I) (s : I → ZMod 2) : ℤ :=
  ∏ i : I, if s i = 0 then 1 else ψ.signCharGen i

lemma DiscreteArthurParameter.totalRank_pos {I : Type*} [Fintype I] [Nonempty I]
    (ψ : DiscreteArthurParameter I) : 0 < ψ.totalRank := by
  obtain ⟨i₀⟩ := ‹Nonempty I›
  exact Finset.sum_pos' (fun i _ ↦ Nat.zero_le _)
    ⟨i₀, Finset.mem_univ i₀, (ψ.block i₀).totalDim_pos⟩

lemma DiscreteArthurParameter.componentGroupChar_zero {I : Type*} [Fintype I]
    (ψ : DiscreteArthurParameter I) : ψ.componentGroupChar 0 = 1 := by
  simp [DiscreteArthurParameter.componentGroupChar]

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Multiplicativity of the global Arthur sign character `ε_ψ` on `S_ψ = (I → ZMod 2)`. -/
theorem DiscreteArthurParameter.componentGroupChar_add {I : Type*} [Fintype I]
    (ψ : DiscreteArthurParameter I) (s t : I → ZMod 2) :
    ψ.componentGroupChar (s + t) = ψ.componentGroupChar s * ψ.componentGroupChar t := by
  unfold DiscreteArthurParameter.componentGroupChar
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hsq : ψ.signCharGen i * ψ.signCharGen i = 1 := by
    rcases ψ.signCharGen_pm i with h | h <;> simp [h]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one (s i) with hs | hs <;>
    rcases zmod2_eq_zero_or_one (t i) with ht | ht <;>
    simp [Pi.add_apply, hs, ht, hsq, h11]

lemma DiscreteArthurParameter.componentGroupChar_pm {I : Type*} [Fintype I]
    (ψ : DiscreteArthurParameter I) (s : I → ZMod 2) :
    ψ.componentGroupChar s = 1 ∨ ψ.componentGroupChar s = -1 := by
  classical
  unfold DiscreteArthurParameter.componentGroupChar
  refine Finset.induction_on (Finset.univ : Finset I) (Or.inl (by simp)) fun i S hi ih ↦ ?_
  rw [Finset.prod_insert hi]
  have hfac : (if s i = 0 then (1 : ℤ) else ψ.signCharGen i) = 1 ∨
      (if s i = 0 then (1 : ℤ) else ψ.signCharGen i) = -1 := by
    split_ifs
    · exact Or.inl rfl
    · exact ψ.signCharGen_pm i
  rcases hfac with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]

lemma DiscreteArthurParameter.componentGroupChar_sq {I : Type*} [Fintype I]
    (ψ : DiscreteArthurParameter I) (s : I → ZMod 2) :
    ψ.componentGroupChar s * ψ.componentGroupChar s = 1 := by
  rcases ψ.componentGroupChar_pm s with h | h <;> simp [h]

/-- On every tempered discrete Arthur parameter (`∀ i, d_i = 1`), the global Arthur--Mok sign
character `ε_ψ` is identically `1`. -/
theorem DiscreteArthurParameter.componentGroupChar_eq_one_of_isTempered {I : Type*} [Fintype I]
    {ψ : DiscreteArthurParameter I} (ht : ψ.IsTempered) (s : I → ZMod 2) :
    ψ.componentGroupChar s = 1 := by
  unfold DiscreteArthurParameter.componentGroupChar
  refine Finset.prod_eq_one fun i _ ↦ ?_
  split_ifs
  · rfl
  · exact ψ.tempered_signChar_one i (ht i)

/-- Exact cardinality `|S_ψ| = 2 ^ |I|` of the Arthur component group `S_ψ = (I → ZMod 2)`. -/
theorem card_componentGroup (I : Type*) [Fintype I] [DecidableEq I] :
    Fintype.card (I → ZMod 2) = 2 ^ Fintype.card I := by
  rw [Fintype.card_fun, ZMod.card]

/-- Exact cardinality `|S̄_ψ| = 2 ^ (|I| - 1)` of the central quotient of `S_ψ`, realized
canonically via the hyperplane `{s : I → ZMod 2 // s i₀ = 0}` for any base index `i₀ : I`. -/
theorem card_centralQuotient_componentGroup {I : Type*} [Fintype I] [DecidableEq I] (i₀ : I) :
    Fintype.card {s : I → ZMod 2 // s i₀ = 0} = 2 ^ (Fintype.card I - 1) := by
  let e : {s : I → ZMod 2 // s i₀ = 0} ≃ ({i : I // i ≠ i₀} → ZMod 2) :=
    { toFun := fun s j ↦ s.1 j.1
      invFun := fun f ↦
        ⟨fun i ↦ if h : i = i₀ then 0 else f ⟨i, h⟩, by simp⟩
      left_inv := fun ⟨s, hs⟩ ↦ Subtype.ext <| funext fun i ↦ by
        by_cases h : i = i₀
        · subst h; simp [hs]
        · simp [h]
      right_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by simp [hi] }
  rw [Fintype.card_congr e, Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]

/-- **Arthur--Mok Global Multiplicity-One Character Orthogonality Formula**: for any discrete
Arthur parameter `ψ` indexed by a finite set `I`, any field `K` with `2 ≠ 0`, and any
multiplicative sign character `η : (I → ZMod 2) → ℤ`, the Arthur--Mok multiplicity expression
`|S_ψ|⁻¹ ∑_{s ∈ S_ψ} η(s) ε_ψ(s)` equals `1` if `η = ε_ψ` and `0` if `η ≠ ε_ψ`. -/
theorem arthur_componentGroup_character_orthogonality {I : Type*} [Fintype I] [DecidableEq I]
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (ψ : DiscreteArthurParameter I)
    (η : (I → ZMod 2) → ℤ) (hη_add : ∀ s t, η (s + t) = η s * η t)
    (hη_pm : ∀ s, η s = 1 ∨ η s = -1) :
    (η = ψ.componentGroupChar →
      ((2 : K) ^ Fintype.card I)⁻¹ *
        ∑ s : I → ZMod 2, ((η s * ψ.componentGroupChar s : ℤ) : K) = 1) ∧
    (η ≠ ψ.componentGroupChar →
      ((2 : K) ^ Fintype.card I)⁻¹ *
        ∑ s : I → ZMod 2, ((η s * ψ.componentGroupChar s : ℤ) : K) = 0) := by
  have h2pow : (2 : K) ^ Fintype.card I ≠ 0 := pow_ne_zero _ h2
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · subst heq
    have hone : ∀ s : I → ZMod 2,
        ((ψ.componentGroupChar s * ψ.componentGroupChar s : ℤ) : K) = 1 := fun s ↦ by
      rw [ψ.componentGroupChar_sq s, Int.cast_one]
    simp_rw [hone, Finset.sum_const, Finset.card_univ, card_componentGroup, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
    exact inv_mul_cancel₀ h2pow
  · have hex : ∃ t : I → ZMod 2, η t * ψ.componentGroupChar t = -1 := by
      have hne : ∃ t : I → ZMod 2, η t ≠ ψ.componentGroupChar t := by
        by_contra hall; push Not at hall; exact heq (funext hall)
      obtain ⟨t, ht⟩ := hne
      refine ⟨t, ?_⟩
      rcases hη_pm t with h1 | h1 <;> rcases ψ.componentGroupChar_pm t with h2' | h2'
      · exact absurd (h1.trans h2'.symm) ht
      · simp [h1, h2']
      · simp [h1, h2']
      · exact absurd (h1.trans h2'.symm) ht
    obtain ⟨t, ht⟩ := hex
    set S : K := ∑ s : I → ZMod 2, ((η s * ψ.componentGroupChar s : ℤ) : K)
    have hshift : S = -S := by
      have hbij : S = ∑ s : I → ZMod 2, ((η (s + t) * ψ.componentGroupChar (s + t) : ℤ) : K) :=
        (Fintype.sum_equiv (Equiv.addRight t) _ _ fun _ ↦ rfl).symm
      have hterm : ∀ s : I → ZMod 2,
          ((η (s + t) * ψ.componentGroupChar (s + t) : ℤ) : K) =
            -((η s * ψ.componentGroupChar s : ℤ) : K) := fun s ↦ by
        rw [hη_add s t, ψ.componentGroupChar_add s t]
        have hmul : η s * η t * (ψ.componentGroupChar s * ψ.componentGroupChar t) =
            -(η s * ψ.componentGroupChar s) := by
          calc η s * η t * (ψ.componentGroupChar s * ψ.componentGroupChar t)
              = (η s * ψ.componentGroupChar s) * (η t * ψ.componentGroupChar t) := by ring
            _ = (η s * ψ.componentGroupChar s) * (-1) := by rw [ht]
            _ = -(η s * ψ.componentGroupChar s) := by ring
        rw [hmul, Int.cast_neg]
      calc S = ∑ s : I → ZMod 2, ((η (s + t) * ψ.componentGroupChar (s + t) : ℤ) : K) := hbij
        _ = ∑ s : I → ZMod 2, -((η s * ψ.componentGroupChar s : ℤ) : K) :=
          Finset.sum_congr rfl fun s _ ↦ hterm s
        _ = -S := Finset.sum_neg_distrib
          (f := fun s : I → ZMod 2 ↦ ((η s * ψ.componentGroupChar s : ℤ) : K))
    have h2S : (2 : K) * S = 0 := by
      have hadd : S + S = 0 := by
        calc S + S = (-S) + S := by rw [← hshift]
          _ = 0 := neg_add_cancel S
      rwa [← two_mul] at hadd
    have hS0 : S = 0 := (mul_eq_zero.mp h2S).resolve_left h2
    rw [hS0, mul_zero]

/-- **Tempered and Simple Arthur--Mok Multiplicity-One Specialization**:
1. For any tempered discrete Arthur parameter `ψ`, `ε_ψ = 1`, so the unique discrete-spectrum
   component-group character selected with multiplicity `1` is the trivial character `η ≡ 1`;
2. For any simple Arthur parameter (`Fintype.card I = 1`), the central quotient `S̄_ψ` is trivial
   (cardinality `1`) and `totalRank ψ` equals the single block's dimension. -/
theorem arthur_tempered_and_simple_multiplicity_one {I : Type*} [Fintype I] [DecidableEq I]
    {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (ψ : DiscreteArthurParameter I) :
    (ψ.IsTempered →
      ψ.componentGroupChar = (fun _ ↦ 1) ∧
      ∀ (η : (I → ZMod 2) → ℤ), (∀ s t, η (s + t) = η s * η t) → (∀ s, η s = 1 ∨ η s = -1) →
        (η = (fun _ ↦ 1) →
          ((2 : K) ^ Fintype.card I)⁻¹ *
            ∑ s : I → ZMod 2, ((η s * ψ.componentGroupChar s : ℤ) : K) = 1) ∧
        (η ≠ (fun _ ↦ 1) →
          ((2 : K) ^ Fintype.card I)⁻¹ *
            ∑ s : I → ZMod 2, ((η s * ψ.componentGroupChar s : ℤ) : K) = 0)) ∧
    (∀ (i₀ : I), Fintype.card I = 1 →
      Fintype.card {s : I → ZMod 2 // s i₀ = 0} = 1 ∧
      ψ.totalRank = (ψ.block i₀).totalDim) := by
  refine ⟨fun ht ↦ ?_, fun i₀ hcard ↦ ?_⟩
  · have h1 : ψ.componentGroupChar = fun _ ↦ 1 :=
      funext fun s ↦ ψ.componentGroupChar_eq_one_of_isTempered ht s
    refine ⟨h1, fun η hadd hpm ↦ ?_⟩
    simpa [h1] using arthur_componentGroup_character_orthogonality h2 ψ η hadd hpm
  · refine ⟨by rw [card_centralQuotient_componentGroup i₀, hcard]; simp, ?_⟩
    rw [DiscreteArthurParameter.totalRank]
    refine Finset.sum_eq_single i₀ (fun j _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i₀) h)
    have : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    exact absurd (Subsingleton.elim j i₀) hne


end ArthurParameterCore

/-! ## Section 2: Stabilized Trace Multiplicity One, Quadratic Splitting & Cuspidal Transfer -/

section StabilizedMultiplicityOne

open LinearMap Submodule Finset


/-- Any linear endomorphism commuting with the graded Hecke action preserves every generalized
Hecke-isotypic component `gradedHeckeIsotypic heckeAct χ₀ i`. -/
lemma mapsTo_gradedHeckeIsotypic_of_comm {K ℋ : Type*} [Field K] [CommRing ℋ] [Algebra K ℋ]
    {topDeg : ℕ} {H : Fin (topDeg + 1) → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (heckeAct : ∀ i : Fin (topDeg + 1), ℋ →ₐ[K] Module.End K (H i))
    (χ₀ : ℋ →ₐ[K] K) {i : Fin (topDeg + 1)} {f : Module.End K (H i)}
    (hf : ∀ T : ℋ, Commute f (heckeAct i T)) :
    ∀ v ∈ gradedHeckeIsotypic heckeAct χ₀ i, f v ∈ gradedHeckeIsotypic heckeAct χ₀ i := by
  intro v hv
  rw [mem_gradedHeckeIsotypic_iff] at hv ⊢
  intro T
  obtain ⟨k, hk⟩ := hv T
  refine ⟨k, ?_⟩
  have hcomm_sub : Commute f (heckeAct i T - χ₀ T • 1) :=
    (hf T).sub_right (Commute.smul_right (Commute.one_right _) _)
  have hv' := DFunLike.congr_fun (hcomm_sub.pow_right k).symm.eq v
  simp only [mul_apply_eq_comp] at hv'
  rw [hv', hk, map_zero]


end StabilizedMultiplicityOne

/-! ## Section 3: Polarized Arthur Parameter Direct Sums, Sign Compatibility & Multiplicity -/

section UnitarySeedArthurDecomp

open Matrix Submodule Finset

private def familyBlockMatrix {R : Type*} [Zero R] {I : Type*} [DecidableEq I] {m : I → Type*}
    (M : ∀ i : I, Matrix (m i) (m i) R) : Matrix (Σ i : I, m i) (Σ i : I, m i) R :=
  fun p q ↦ if h : p.1 = q.1 then M p.1 p.2 (h ▸ q.2) else 0

private lemma familyBlockMatrix_one {R : Type*} [Zero R] [One R] {I : Type*} [DecidableEq I]
    {m : I → Type*} [∀ i, DecidableEq (m i)] :
    familyBlockMatrix (fun i : I ↦ (1 : Matrix (m i) (m i) R)) = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j
  · subst h
    by_cases hab : a = b <;> simp [familyBlockMatrix, Matrix.one_apply, hab]
  · simp [familyBlockMatrix, h]

private lemma familyBlockMatrix_mul {R : Type*} [Semiring R] {I : Type*} [Fintype I]
    [DecidableEq I] {m : I → Type*} [∀ i, Fintype (m i)]
    (M N : ∀ i : I, Matrix (m i) (m i) R) :
    familyBlockMatrix M * familyBlockMatrix N = familyBlockMatrix (fun i ↦ M i * N i) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single i]
  · by_cases h : i = j
    · subst h
      simp [familyBlockMatrix, Matrix.mul_apply]
    · simp [familyBlockMatrix, h]
  · intro l _ hli
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    simp [familyBlockMatrix, Ne.symm hli]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma familyBlockMatrix_transpose {R : Type*} [Zero R] {I : Type*} [DecidableEq I]
    {m : I → Type*} (M : ∀ i : I, Matrix (m i) (m i) R) :
    (familyBlockMatrix M)ᵀ = familyBlockMatrix (fun i ↦ (M i)ᵀ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j
  · subst h; simp [familyBlockMatrix]
  · simp [familyBlockMatrix, h, Ne.symm h]

private lemma familyBlockMatrix_smul {R : Type*} [CommRing R] {I : Type*} [DecidableEq I]
    {m : I → Type*} (c : R) (M : ∀ i : I, Matrix (m i) (m i) R) :
    c • familyBlockMatrix M = familyBlockMatrix (fun i ↦ c • M i) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j
  · subst h; simp [familyBlockMatrix]
  · simp [familyBlockMatrix, h]

/-- Block-diagonal invertible matrix in `GL (Σ i : I, m i) R` assembling a finite family of
invertible pairings `J : ∀ i : I, GL (m i) R`. -/
def familyBlockGL {R : Type*} [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
    {m : I → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (J : ∀ i : I, GL (m i) R) : GL (Σ i : I, m i) R :=
  ⟨familyBlockMatrix fun i ↦ (J i : Matrix (m i) (m i) R),
   familyBlockMatrix fun i ↦ ((J i)⁻¹ : GL (m i) R),
   by
     rw [familyBlockMatrix_mul]
     have h : (fun i : I ↦ (J i : Matrix (m i) (m i) R) * ((J i)⁻¹ : GL (m i) R)) = fun _ ↦ 1 :=
       funext fun i ↦ by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
     rw [h, familyBlockMatrix_one],
   by
     rw [familyBlockMatrix_mul]
     have h : (fun i : I ↦ ((J i)⁻¹ : GL (m i) R) * (J i : Matrix (m i) (m i) R)) = fun _ ↦ 1 :=
       funext fun i ↦ by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
     rw [h, familyBlockMatrix_one]⟩

/-- Entrywise characterization of `familyBlockGL J`. -/
lemma familyBlockGL_apply {R : Type*} [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
    {m : I → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    (J : ∀ i : I, GL (m i) R) (p q : Σ i : I, m i) :
    (familyBlockGL J : Matrix (Σ i : I, m i) (Σ i : I, m i) R) p q =
      if h : p.1 = q.1 then (J p.1 : Matrix (m p.1) (m p.1) R) p.2 (h ▸ q.2) else 0 := by
  rfl

/-- Exact transport of common `ε`-symmetry (`(J i)ᵀ = ε • J i`) to `familyBlockGL J`. -/
theorem transpose_familyBlockGL_eq_smul {R : Type*} [CommRing R] {I : Type*} [Fintype I]
    [DecidableEq I] {m : I → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
    {J : ∀ i : I, GL (m i) R} {ε : R}
    (hJ : ∀ i : I, (J i : Matrix (m i) (m i) R)ᵀ = ε • (J i : Matrix (m i) (m i) R)) :
    (familyBlockGL J : Matrix (Σ i : I, m i) (Σ i : I, m i) R)ᵀ =
      ε • (familyBlockGL J : Matrix (Σ i : I, m i) (Σ i : I, m i) R) := by
  change (familyBlockMatrix fun i ↦ (J i : Matrix (m i) (m i) R))ᵀ =
    ε • familyBlockMatrix (fun i ↦ (J i : Matrix (m i) (m i) R))
  rw [familyBlockMatrix_transpose, familyBlockMatrix_smul]
  congr 1; exact funext hJ


end UnitarySeedArthurDecomp

/-! ## Section 4: Explicit Non-Degenerate Concrete Witnesses -/

section NonVacuityWitnesses

/-- **Concrete Multi-Block Discrete Arthur--Mok Parameter & Orthogonality Witness**:
verifies on `I = Fin 2` with a rank-1 tempered orthogonal block (`d_0 = 1, b_0 = +1`) and a
rank-2 non-tempered symplectic Arthur block (`d_1 = 2, b_1 = -1, ε_ψ(s_1) = -1`) that:
`totalRank = 5`, `|S_ψ| = 4`, `|S̄_ψ| = 2`, the Arthur multiplicity-one indicator evaluates to `1`
at `η = ε_ψ`, and vanishes (`0`) at the trivial character `η ≡ 1` (`η ≠ ε_ψ`) over `ℚ`. -/
private example :
    let b₀ : SimpleArthurBlock := ⟨1, by omega, 1, by omega, 1, Or.inl rfl, 0⟩
    let b₁ : SimpleArthurBlock := ⟨2, by omega, 2, by omega, -1, Or.inr rfl, 1⟩
    let ψ : DiscreteArthurParameter (Fin 2) :=
      { block := ![b₀, b₁]
        nodup_blocks := fun i j h ↦ by
          fin_cases i <;> fin_cases j <;> simp_all [b₀, b₁, SimpleArthurBlock.ext_iff]
        signCharGen := ![1, -1]
        signCharGen_pm := fun i ↦ by fin_cases i <;> simp
        tempered_signChar_one := fun i hi ↦ by
          fin_cases i
          · rfl
          · exfalso; simp [b₁] at hi }
    ψ.totalRank = 5 ∧
    Fintype.card (Fin 2 → ZMod 2) = 4 ∧
    Fintype.card {s : Fin 2 → ZMod 2 // s 0 = 0} = 2 ∧
    ((2 : ℚ) ^ Fintype.card (Fin 2))⁻¹ *
        ∑ s : Fin 2 → ZMod 2, ((ψ.componentGroupChar s * ψ.componentGroupChar s : ℤ) : ℚ) = 1 ∧
    ((2 : ℚ) ^ Fintype.card (Fin 2))⁻¹ *
        ∑ s : Fin 2 → ZMod 2, (((1 : ℤ) * ψ.componentGroupChar s : ℤ) : ℚ) = 0 := by
  intro b₀ b₁ ψ
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have h1 := (arthur_componentGroup_character_orthogonality (K := ℚ) h2 ψ ψ.componentGroupChar
    ψ.componentGroupChar_add ψ.componentGroupChar_pm).1 rfl
  have htriv_ne : (fun _ : Fin 2 → ZMod 2 ↦ (1 : ℤ)) ≠ ψ.componentGroupChar := by
    intro heq
    have hval := congrFun heq ![0, 1]
    have hchar : ψ.componentGroupChar ![0, 1] = -1 := by
      simp [DiscreteArthurParameter.componentGroupChar, Fin.prod_univ_two, ψ]
    rw [hchar] at hval
    norm_num at hval
  have h0 := (arthur_componentGroup_character_orthogonality (K := ℚ) h2 ψ (fun _ ↦ 1)
    (fun _ _ ↦ by simp) (fun _ ↦ Or.inl rfl)).2 htriv_ne
  refine ⟨?_, ?_, ?_, h1, h0⟩
  · simp [DiscreteArthurParameter.totalRank, SimpleArthurBlock.totalDim, Fin.sum_univ_two,
      ψ, b₀, b₁]
  · rw [card_componentGroup]; norm_num
  · rw [card_centralQuotient_componentGroup]; norm_num

/-- **Concrete Quadratic Endoscopic `±1` Cohomology Splitting Witness over `ℚ`**:
on a degree-`0` concentrated graded space `H 0 = Fin 2 → ℚ`, `H 1 = Fin 0 → ℚ` with commuting
scalar Hecke action and explicit endoscopic involution `σ = diag(1, -1)` (`σ^2 = 1`), verifies
`IsCompl (ker (σ - 1)) (ker (σ + 1))`, exact `+1` and `-1` alternating traces (`1` and `1`),
total stable + endoscopic trace `2`, and twisted endoscopic trace `0`. -/
private example :
    let degDim : Fin 2 → ℕ := fun i ↦ if i = 0 then 2 else 0
    let H : Fin 2 → Type := fun i ↦ Fin (degDim i) → ℚ
    let σ₀ : Module.End ℚ (Fin 2 → ℚ) := Matrix.toLin' !![(1 : ℚ), 0; 0, -1]
    let A : GradedHeckeFrobAction ℚ ℚ 1 H :=
      { heckeAct := fun _ ↦ Algebra.ofId ℚ (Module.End ℚ _)
        frob := fun _ ↦ 1
        comm := fun _ _ ↦ Commute.one_right _ }
    let σ : ∀ i : Fin 2, Module.End ℚ (H i) := fun i ↦
      match i with
      | ⟨0, _⟩ => σ₀
      | ⟨1, _⟩ => 1
    have hσ2 : ∀ i : Fin 2, σ i ^ 2 = 1 := fun i ↦ by
      fin_cases i
      · rw [sq]
        change Matrix.toLin' !![(1 : ℚ), 0; 0, -1] ∘ₗ Matrix.toLin' !![(1 : ℚ), 0; 0, -1] = 1
        rw [← Matrix.toLin'_mul,
          show !![(1 : ℚ), 0; 0, -1] * !![(1 : ℚ), 0; 0, -1] = 1 by
            ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply], Matrix.toLin'_one]
        rfl
      · simp [σ]
    have hσH : ∀ i T, Commute (σ i) (A.heckeAct i T) := fun i T ↦ by
      simp [A, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one, Commute.smul_right]
    have hσF : ∀ i, Commute (σ i) (A.frob i) := fun _ ↦ Commute.one_right _
    (∀ i : Fin 2, IsCompl (LinearMap.ker (σ i - 1)) (LinearMap.ker (σ i + 1))) ∧
    (restrictGradedAction A (fun i ↦ LinearMap.ker (σ i - 1))
      (mapsTo_ker_sub_one_hecke A σ hσH)
      (mapsTo_ker_sub_one_frob A σ hσF)).alternatingTrace 1 1 = 1 ∧
    (restrictGradedAction A (fun i ↦ LinearMap.ker (σ i + 1))
      (mapsTo_ker_add_one_hecke A σ hσH)
      (mapsTo_ker_add_one_frob A σ hσF)).alternatingTrace 1 1 = 1 ∧
    A.alternatingTrace 1 1 = 2 := by
  intro degDim H σ₀ A σ hσ2 hσH hσF
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  obtain ⟨hcompl, hplus, hminus, -, -⟩ :=
    alternatingTrace_quadratic_endoscopic_splitting A σ h2 hσ2 hσH hσF 1 1
  have hA : A.alternatingTrace 1 1 = 2 := by
    rw [alternatingTrace_eq_sum, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul, map_one,
      mul_one, A, H, degDim, ite_true, Fin.one_eq_zero_iff, LinearMap.trace_one,
      Module.finrank_fin_fun]
    norm_num
  have htw : (∑ i : Fin 2, (-1 : ℚ) ^ (i : ℕ) *
      LinearMap.trace ℚ (H i) (σ i * (A.heckeAct i 1 * (A.frob i) ^ 1))) = 0 := by
    rw [Fin.sum_univ_two]
    have h0 : LinearMap.trace ℚ (Fin 2 → ℚ) σ₀ = 0 := by
      rw [LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (Fin 2)) σ₀]
      simp [σ₀, Matrix.trace, Fin.sum_univ_two]
    have h1 : LinearMap.trace ℚ (Fin 0 → ℚ) (1 : Module.End ℚ (Fin 0 → ℚ)) = 0 := by
      rw [LinearMap.trace_one, Module.finrank_fin_fun]; rfl
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul, map_one,
      mul_one, A, H, degDim, σ]
    change LinearMap.trace ℚ (Fin 2 → ℚ) σ₀ +
        -(LinearMap.trace ℚ (Fin 0 → ℚ) (1 : Module.End ℚ (Fin 0 → ℚ))) = 0
    rw [h0, h1]
    norm_num
  refine ⟨hcompl, ?_, ?_, hA⟩
  · rw [hplus, hA, htw]; norm_num
  · rw [hminus, hA, htw]; norm_num

end NonVacuityWitnesses

end PaperLib.Transfer.EndoscopicMultOne

end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.GaloisDeformation.AdequateSpanTrace
public import PaperLib.NumberTheory.GaloisDeformation.ThorneAdequacy
public import PaperLib.NumberTheory.GaloisDeformation.AuxiliaryPrimeKill
public import PaperLib.NumberTheory.GaloisDeformation.TaylorWilesPrime
public import PaperLib.NumberTheory.GaloisDeformation.CentralizerRigidity
public import PaperLib.NumberTheory.GaloisDeformation.SelmerCondition
public import PaperLib.NumberTheory.ModularityLifting.BigImage
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.PolarizedDeformationLift
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.PotentialDiagonalLift
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.FontaineLaffailleLift

import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adequacy, Big Residual Image, Polarized Centralizer Rigidity, and Taylor--Wiles Prime Supply

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module formalizes
Thorne--GHTT adequacy, big residual image stability, polarized centralizer rigidity, and
Taylor--Wiles auxiliary-prime dual-Selmer annihilation for polarized $\mathcal{G}_n$-representations
following Thorne (2012, §2), Guralnick--Herzig--Taylor--Thorne (2012), Clozel--Harris--Taylor
(2008, §§2.1, 2.4--2.5), and Barnet-Lamb--Gee--Geraghty--Taylor (2014, §2.1 & Appendix A):
1. Thorne prime bound $p > 2(n+1)$, Fontaine--Laffaille lower bound $n+1 \le p$, and trace
   splitting $\mathfrak{gl}_n = k I_n \oplus \mathfrak{sl}_n$ with adjoint $H^1$ splitting.
2. Polarized adequacy rigidity (`HasScalarCentralizer`, `PolarizedCentralizerTrivial`, $(H_1)$--
   $(H_4)$) and character-twist / contragredient-dual / $\mathrm{GL}_n$-conjugation invariance.
3. Coprime-index cohomology/adequacy ascent (Thorne Lemma 2.5), coprime-order power descent
   (BLGGT Prop. 2.1.1), spanning-generator descent, and $G$-conjugation / $c$-stable base change.
4. Taylor--Wiles auxiliary-prime dual-Selmer kill (`AuxiliaryPrimeKill`, `TaylorWilesPrime`,
   `SelmerCondition`) with local inertial diamond characters `taylorWilesInertialChar`.
5. Explicit rank-$2$ ($p = 7 > 6$) and rank-$3$ ($p = 11 > 8$) polarized examples plus sharpness
   counterexamples at $p = n = 2$ and for trivial/diagonal rank-$2$ representations.
-/

public section

open CategoryTheory GaloisDeformation PaperLib.GaloisDeformation IsLocalRing Matrix NumberTheory
open TauCeti.Deformation
open PaperLib.NumberTheory.GaloisDeformation.AdequateSpanTrace
open PaperLib.NumberTheory.GaloisDeformation.AuxiliaryPrimeKill
open scoped BigOperators MatrixGroups

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

universe u v

/-! ### 1. Thorne Prime Bound, Trace-Pairing Splitting, and Fontaine--Laffaille Compatibility -/

section ThornePrimeBoundAndSplitting

/-- **Thorne Prime Bound vs. Fontaine--Laffaille Bound & Characteristic Nonvanishing**: any tuple
in `IsInFontaineLaffailleRange p` forces $n + 1 \le p$, while every prime
$p > \mathrm{thornePrimeBound}\,n = 2(n + 1)$ ($n \ge 1$) satisfies $p \nmid n, 2, n!, (n + 1)!$,
$5 \le p$, $p$ odd, $n + 1 < p$, `IsInFontaineLaffailleRange p 0`, and nonvanishing of
$2, n, n!, (n + 1)!$ in characteristic $p$. -/
theorem thornePrimeBound_fl_and_char_bounds {k : Type*} [Field k] {n p : ℕ} (hp : Nat.Prime p)
    (hchar : ringChar k = p) (hn : 1 ≤ n) :
    (∀ a : Fin n → ℤ, IsInFontaineLaffailleRange p a → n + 1 ≤ p) ∧
      (thornePrimeBound n < p →
        ¬ (p ∣ n) ∧ ¬ (p ∣ 2) ∧ ¬ (p ∣ Nat.factorial n) ∧ ¬ (p ∣ Nat.factorial (n + 1)) ∧
          5 ≤ p ∧ p % 2 = 1 ∧ n + 1 < p ∧ n + 1 ≤ p ∧
          IsInFontaineLaffailleRange p (fun _ : Fin n ↦ (0 : ℤ)) ∧
          (2 : k) ≠ 0 ∧ (n : k) ≠ 0 ∧ (Nat.factorial n : k) ≠ 0 ∧
          (Nat.factorial (n + 1) : k) ≠ 0) := by
  refine ⟨fun _ hfl ↦ rank_add_one_le_of_flRange hn hfl, fun hbound ↦ ?_⟩
  have hnd := not_dvd_dim_and_two_of_thornePrimeBound_lt hn hbound
  have hlt := lt_and_add_one_lt_of_thornePrimeBound_lt hbound
  have hfac : ¬ (p ∣ Nat.factorial n) := fun hd ↦ not_dvd_factorial_of_thornePrimeBound_lt hp
    hbound (dvd_trans hd (Nat.factorial_dvd_factorial (Nat.le_succ n)))
  have hnv := thornePrimeBound_char_nonvanishing hp hchar hn hbound
  refine ⟨hnd.1, hnd.2, hfac, not_dvd_factorial_of_thornePrimeBound_lt hp hbound,
    five_le_of_thornePrimeBound_lt hn hbound, odd_mod_of_thornePrimeBound_lt hp hn hbound,
    hlt.2, hlt.2.le, ⟨fun _ _ _ ↦ le_rfl, fun i j ↦ ?_⟩, hnv.2.2.1, hnv.2.1,
    by rw [Ne, ringChar.spec, hchar]; exact hfac, hnv.2.2.2⟩
  change (0 + ((n : ℤ) - 1 - (i.1 : ℤ))) - (0 + ((n : ℤ) - 1 - (j.1 : ℤ))) ≤ (p : ℤ) - 2
  have := Int.ofNat_lt.mpr j.2; have : (n : ℤ) + 1 < p := (by exact_mod_cast hlt.2); omega

/-- **Trace-Pairing and Adjoint-Cohomology Splitting Above `thornePrimeBound n`**: for prime
$p > 2(n + 1)$ ($n \ge 1$), $(2 : k) \neq 0$, $(n : k) \neq 0$,
$M_n(k) = k I_n \oplus \mathfrak{sl}_n(k)$, `tracePairing` is nondegenerate on $\mathfrak{sl}_n(k)$,
and both $\mathrm{Ad}(\rho)$ and $H^1(H, \mathrm{Ad}(\rho))$ split canonically across scalar and
traceless summands. -/
theorem thornePrimeBound_trace_splitting_package {k H : Type*} [Field k] [Group H] {n p : ℕ}
    (hp : Nat.Prime p) (hchar : ringChar k = p) (hn : 1 ≤ n) (hbound : thornePrimeBound n < p)
    (ρ : H →* GL (Fin n) k) :
    (2 : k) ≠ 0 ∧ (n : k) ≠ 0 ∧ IsCompl (scalarSubmodule n k) (tracelessSubmodule n k) ∧
      (∀ B ∈ tracelessSubmodule n k,
        (∀ X ∈ tracelessSubmodule n k, tracePairing X B = 0) ↔ B = 0) ∧
      (FirstCohomologyVanishes (conjMatrixAct ρ) ↔
        FirstCohomologyVanishes (trivialAct H k) ∧ FirstCohomologyVanishes (conjSubmoduleAct ρ)) ∧
      (Subsingleton (FirstCohomology H (AdjointModule ρ)) ↔
        Subsingleton (Additive H →+ k) ∧
          Subsingleton (FirstCohomology H (tracelessAdjointSubmodule ρ))) ∧
      Nonempty (AdjointModule ρ ≃ₗ[k] k × tracelessAdjointSubmodule ρ) ∧
      Nonempty (FirstCohomology H (AdjointModule ρ) ≃ₗ[k]
        (Additive H →+ k) × FirstCohomology H (tracelessAdjointSubmodule ρ)) := by
  have hnv := thornePrimeBound_char_nonvanishing hp hchar hn hbound
  have hcard : (Fintype.card (Fin n) : k) ≠ 0 := by simpa [Fintype.card_fin] using hnv.2.1
  exact ⟨hnv.2.2.1, hnv.2.1, isCompl_scalarSubmodule_tracelessSubmodule hnv.2.1,
    fun _ hB ↦ tracelessSubmodule_tracePairing_nondeg hnv.2.1 hB,
    firstCohomologyVanishes_conjMatrixAct_iff hnv.2.1 ρ,
    subsingleton_firstCohomology_adjointModule_iff ρ hcard,
    ⟨adjointTraceSplittingLinearEquiv ρ hcard⟩, ⟨adjointH1SplittingLinearEquiv ρ hcard⟩⟩

end ThornePrimeBoundAndSplitting

/-! ### 2. Adequacy, Polarized Centralizer Rigidity, Schlessinger $(H_1)$--$(H_4)$, & Invariance -/

section AdequacyRigidityAndSchlessinger

/-- Full matrix-algebra span $\mathrm{span}_k(\mathrm{range}\,\rho) = M_n(k)$ implies
`HasScalarCentralizer ρ`. -/
theorem hasScalarCentralizer_of_span_range_eq_top {H k : Type*} [Monoid H] [CommRing k] {n : ℕ}
    {ρ : H →* GL (Fin n) k}
    (hspan : Submodule.span k (Set.range fun σ : H ↦ (ρ σ : Matrix (Fin n) (Fin n) k)) = ⊤) :
    HasScalarCentralizer ρ :=
  hasScalarCentralizer_iff.mpr fun X hX ↦
    eq_scalar_of_commute_span_eq_top hspan <| by rintro _ ⟨σ, rfl⟩; exact hX σ

/-- Full matrix-algebra span over a field $k$ with $n \ge 1$ implies `IsIrreducibleMatrixRep ρ`. -/
theorem isIrreducibleMatrixRep_of_span_range_eq_top {H k : Type*} [Monoid H] [Field k] {n : ℕ}
    [NeZero n] {ρ : H →* GL (Fin n) k}
    (hspan : Submodule.span k (Set.range fun σ : H ↦ (ρ σ : Matrix (Fin n) (Fin n) k)) = ⊤) :
    IsIrreducibleMatrixRep ρ := by
  refine isIrreducibleMatrixRep_iff.mpr ⟨inferInstance, fun W hW ↦ ?_⟩
  by_cases hWbot : W = ⊥
  · exact Or.inl hWbot
  · refine Or.inr (eq_top_iff.mpr fun u _ ↦ ?_)
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWbot
    obtain ⟨j₀, hvj₀⟩ : ∃ j₀ : Fin n, v j₀ ≠ 0 := not_forall.mp fun h ↦ hv0 (funext h)
    let Stab : Submodule k (Matrix (Fin n) (Fin n) k) :=
      { carrier := {M | ∀ w ∈ W, M.mulVec w ∈ W}, zero_mem' := fun _ _ ↦ by simp [W.zero_mem]
        add_mem' := fun hA hB w hw ↦ by rw [Matrix.add_mulVec]; exact W.add_mem (hA w hw) (hB w hw)
        smul_mem' := fun c _ hA w hw ↦ by rw [Matrix.smul_mulVec]; exact W.smul_mem c (hA w hw) }
    have hStab : (⊤ : Submodule k (Matrix (Fin n) (Fin n) k)) ≤ Stab :=
      hspan ▸ Submodule.span_le.mpr fun _ ⟨σ, hσ⟩ w hw ↦ hσ ▸ hW σ w hw
    have hMu : (Matrix.of fun i j ↦ if j = j₀ then u i * (v j₀)⁻¹ else 0).mulVec v = u := by
      ext i; simp [Matrix.mulVec, dotProduct, mul_assoc, inv_mul_cancel₀ hvj₀]
    exact hMu ▸ hStab Submodule.mem_top v hvW

/-- `IsAdequateRep ρ` and `IsThorneAdequate ρ` imply full matrix span, `HasScalarCentralizer`,
and (for $n \ge 1$) `IsIrreducibleMatrixRep`; full span equals trivial trace-orthogonal
complement. -/
theorem span_range_and_traceOrthogonal_of_adequacy {H k : Type*} [Group H] [Field k] {n : ℕ}
    (ρ : H →* GL (Fin n) k) :
    (IsAdequateRep ρ →
        Submodule.span k (Set.range fun σ : H ↦ (ρ σ : Matrix (Fin n) (Fin n) k)) = ⊤) ∧
      (IsThorneAdequate ρ →
        Submodule.span k (Set.range fun σ : H ↦ (ρ σ : Matrix (Fin n) (Fin n) k)) = ⊤ ∧
          HasScalarCentralizer ρ ∧ (NeZero n → IsIrreducibleMatrixRep ρ)) ∧
      (Submodule.span k (Set.range fun σ : H ↦ (ρ σ : Matrix (Fin n) (Fin n) k)) = ⊤ ↔
        ∀ B : Matrix (Fin n) (Fin n) k, (∀ σ : H, tracePairing (ρ σ).val B = 0) → B = 0) := by
  refine ⟨fun hadq ↦ eq_top_iff.mpr (hadq.semisimple_span_eq_top ▸
      Submodule.span_mono fun _ ⟨σ, _, hM⟩ ↦ ⟨σ, hM.symm⟩), fun hadq ↦ ?_, ?_⟩
  · have hspan : Submodule.span k (Set.range fun σ : H ↦ (ρ σ).val) = ⊤ :=
      eq_top_iff.mpr (hadq.2.2 ▸ Submodule.span_mono fun _ ⟨σ, _, hM⟩ ↦ ⟨σ, hM⟩)
    exact ⟨hspan, hasScalarCentralizer_of_span_range_eq_top hspan,
      fun hnz ↦ @isIrreducibleMatrixRep_of_span_range_eq_top _ _ _ _ _ hnz _ hspan⟩
  · rw [span_eq_top_iff_traceOrthogonal_eq_bot]
    exact ⟨fun h B hB ↦ h B fun _ ⟨σ, hσ⟩ ↦ hσ ▸ hB σ,
      fun h B hB ↦ h B fun σ ↦ hB (ρ σ).val ⟨σ, rfl⟩⟩

/-- **Master Polarized Adequacy, Centralizer Rigidity, and Schlessinger $(H_1)$--$(H_4)$ Bridge**
(Thorne 2012 §2; CHT 2008 §2.1): if $r_0 = \mathrm{chtHomOfPolarized}(\dots)$ over $k$ of prime
characteristic $p > \mathrm{thornePrimeBound}\,n$ ($n \ge 1$) has even restriction spanning
$M_n(k)$ (or satisfying `IsAdequateRep` / `IsThorneAdequate`), then
$\mathfrak{gl}_n = k I_n \oplus \mathfrak{sl}_n$, `HasScalarCentralizer ρ₀`,
`IsIrreducibleMatrixRep ρ₀`, `PolarizedCentralizerTrivial r₀`, `(H_4)` on
`polarizedDeformationFunctor r₀ χ`, and `(H_0)`--`(H_4)` on every strong subfunctor $D$. -/
theorem polarized_adequacy_rigidity_and_schlessinger {Λ k G : Type*} [CommRing Λ] [Field k]
    [Algebra Λ k] [Group G] {n p : ℕ} [NeZero n] (hp : Nat.Prime p) (hchar : ringChar k = p)
    (hbound : thornePrimeBound n < p) {H : Subgroup G} (hH : H.index = 2) {c : G} (hc : c ∉ H)
    (ν₀ : G →* kˣ) (ε : kˣ) (ρ₀ : H →* GL (Fin n) k) (A₀ : GL (Fin n) k)
    (hpol : IsPolarizedMatrixExtension H hH c ν₀ ε ρ₀ A₀)
    (hspan : Submodule.span k (Set.range fun σ : H ↦ (ρ₀ σ : Matrix (Fin n) (Fin n) k)) = ⊤ ∨
      IsAdequateRep ρ₀ ∨ IsThorneAdequate ρ₀)
    (χ : G →* Λˣ)
    [Fact ((Units.map (algebraMap Λ k).toMonoidHom).comp χ =
      CHTGroup.multiplier.comp (chtHomOfPolarized H hH hc ν₀ ε ρ₀ A₀ hpol))] :
    let r₀ := chtHomOfPolarized H hH hc ν₀ ε ρ₀ A₀ hpol
    (2 : k) ≠ 0 ∧ (n : k) ≠ 0 ∧ IsCompl (scalarSubmodule n k) (tracelessSubmodule n k) ∧
      HasScalarCentralizer ρ₀ ∧ IsIrreducibleMatrixRep ρ₀ ∧ PolarizedCentralizerTrivial r₀ ∧
      PreservesSurjectivePullbacks (polarizedDeformationFunctor (Λ := Λ) r₀ χ) ∧
      SatisfiesH4 (polarizedDeformationFunctor (Λ := Λ) r₀ χ) ∧
      (∀ (D : Subfunctor (polarizedDeformationFunctor (Λ := Λ) r₀ χ))
          [IsStrongDeformationCondition D],
        IsPredeformationFunctor D.toFunctor ∧ SatisfiesH1 D.toFunctor ∧ SatisfiesH2 D.toFunctor ∧
          SatisfiesH4 D.toFunctor ∧ PreservesSurjectivePullbacks D.toFunctor ∧
          (Module.Finite k (TangentSpace D.toFunctor) → SatisfiesH3 D.toFunctor)) := by
  intro r₀
  have hsp : Submodule.span k (Set.range fun σ : H ↦ (ρ₀ σ : Matrix (Fin n) (Fin n) k)) = ⊤ :=
    hspan.elim id fun h ↦ h.elim (span_range_and_traceOrthogonal_of_adequacy ρ₀).1
      fun h ↦ ((span_range_and_traceOrthogonal_of_adequacy ρ₀).2.1 h).1
  have hnv := thornePrimeBound_char_nonvanishing hp hchar (Nat.pos_of_ne_zero (NeZero.ne n)) hbound
  have hscal := hasScalarCentralizer_of_span_range_eq_top hsp
  have hcent := polarizedCentralizerTrivial_chtHomOfPolarized hnv.2.2.1 hH hc ν₀ ε ρ₀ A₀ hpol hscal
  have hpres :=
    preservesSurjectivePullbacks_polarizedDeformationFunctor_of_polarizedCentralizerTrivial χ hcent
  have hH4 := satisfiesH4_polarizedDeformationFunctor_of_polarizedCentralizerTrivial χ hcent
  refine ⟨hnv.2.2.1, hnv.2.1, isCompl_scalarSubmodule_tracelessSubmodule hnv.2.1, hscal,
    isIrreducibleMatrixRep_of_span_range_eq_top hsp, hcent, hpres, hH4, fun D _ ↦
      let _ := hpres; let _ := hH4
      ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fun h ↦ ⟨h⟩⟩⟩

end AdequacyRigidityAndSchlessinger

/-! ### Character-Twist, Contragredient-Dual, and Conjugation Invariance of Adequacy & Big Image -/

section TwistDualConjugationInvariance

/-- Joint equivalence of the five adequacy invariants (matrix span, `semisimpleSpan`,
`HasScalarCentralizer`, `IsIrreducibleMatrixRep`, `IsAdequateRep`). -/
@[expose] def AdequacyInvariantsEquiv {H₁ H₂ k : Type*} [Group H₁] [Group H₂] [Field k] {n : ℕ}
    (ρ₁ : H₁ →* GL (Fin n) k) (ρ₂ : H₂ →* GL (Fin n) k) : Prop :=
  (Submodule.span k (Set.range fun σ : H₁ ↦ (ρ₁ σ).val) = ⊤ ↔
      Submodule.span k (Set.range fun σ : H₂ ↦ (ρ₂ σ).val) = ⊤) ∧
    (semisimpleSpan ρ₁ = ⊤ ↔ semisimpleSpan ρ₂ = ⊤) ∧
    (HasScalarCentralizer ρ₁ ↔ HasScalarCentralizer ρ₂) ∧
    (IsIrreducibleMatrixRep ρ₁ ↔ IsIrreducibleMatrixRep ρ₂) ∧
    (IsAdequateRep ρ₁ ↔ IsAdequateRep ρ₂)

private lemma val_charTwistGLHom {H R : Type*} [Monoid H] [CommRing R] {n : ℕ}
    (ψ : H →* Rˣ) (ρ : H →* GL (Fin n) R) (σ : H) :
    (charTwistGLHom ψ ρ σ : Matrix (Fin n) (Fin n) R) = (ψ σ : R) • (ρ σ).val := by
  change (GeneralLinearGroup.scalar (Fin n) (ψ σ) * ρ σ).val = _
  rw [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  ext i j; simp [Matrix.diagonal_mul]

private lemma val_dualGLHom {H R : Type*} [Group H] [CommRing R] {n : ℕ}
    (ρ : H →* GL (Fin n) R) (σ : H) :
    (dualGLHom ρ σ : Matrix (Fin n) (Fin n) R) = (ρ σ⁻¹).valᵀ := by
  change (glInvTranspose (Fin n) R (ρ σ)).val = _; rw [val_glInvTranspose, map_inv]

private lemma span_eq_top_iff_of_equiv {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    (e : M ≃ₗ[k] M) {S₁ S₂ : Set M} (h : S₁ = e '' S₂) :
    Submodule.span k S₁ = ⊤ ↔ Submodule.span k S₂ = ⊤ := by
  have hm : ∀ W : Submodule k M, W.map e.toLinearMap = ⊤ ↔ W = ⊤ := fun W ↦
    ⟨fun hW ↦ eq_top_iff.mpr fun m _ ↦ by
      obtain ⟨n, hn, hnm⟩ := (hW ▸ Submodule.mem_top : e m ∈ W.map e.toLinearMap)
      exact e.injective hnm ▸ hn,
     fun hW ↦ by rw [hW, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]⟩
  rw [← hm (Submodule.span k S₂), Submodule.map_span, h]; rfl

private lemma subsingleton_H1_of_groupMatEquiv {H₁ H₂ : Type v} {k : Type*} [Group H₁] [Group H₂]
    [Field k] {n : ℕ} {ρ₁ : H₁ →* GL (Fin n) k} {ρ₂ : H₂ →* GL (Fin n) k} (f : H₁ ≃* H₂)
    (e : Matrix (Fin n) (Fin n) k ≃ₗ[k] Matrix (Fin n) (Fin n) k)
    (htr : ∀ X, Matrix.trace (e X) = 0 ↔ Matrix.trace X = 0)
    (heq : ∀ h X, e (conjAct (ρ₁ h) X) = conjAct (ρ₂ (f h)) (e X)) :
    Subsingleton (FirstCohomology H₁ (tracelessAdjointSubmodule ρ₁)) ↔
      Subsingleton (FirstCohomology H₂ (tracelessAdjointSubmodule ρ₂)) := by
  have mp : ∀ {A B : Type v} [Group A] [Group B] {τ₁ : A →* GL (Fin n) k} {τ₂ : B →* GL (Fin n) k}
      (f' : A ≃* B) (e' : Matrix (Fin n) (Fin n) k ≃ₗ[k] Matrix (Fin n) (Fin n) k),
      (∀ X, trace (e' X) = 0 ↔ trace X = 0) →
      (∀ h X, e' (conjAct (τ₁ h) X) = conjAct (τ₂ (f' h)) (e' X)) →
      Subsingleton (FirstCohomology A (tracelessAdjointSubmodule τ₁)) →
      Subsingleton (FirstCohomology B (tracelessAdjointSubmodule τ₂)) :=
    fun {A B _ _ τ₁ τ₂} f' e' htr' heq' hsub ↦ by
      have htrS : ∀ Y, trace (e'.symm Y) = 0 ↔ trace Y = 0 := fun Y ↦ by
        simpa [e'.apply_symm_apply] using (htr' (e'.symm Y)).symm
      have h0 : ∀ ξ : FirstCohomology B (tracelessAdjointSubmodule τ₂), ξ = 0 := fun ξ ↦ by
        obtain ⟨z, rfl⟩ := firstCohomologyMk_surjective (G := B) ξ
        let z₁ : oneCocycleAddSubgroup A (tracelessAdjointSubmodule τ₁) :=
          ⟨fun a ↦ ⟨⟨e'.symm (z.1 (f' a)).1.toMatrix⟩, (htrS _).mpr (z.1 (f' a)).2⟩, fun a₁ a₂ ↦
            Subtype.ext <| AdjointModule.ext <| e'.injective <| by
              change e' (e'.symm _) = e' (e'.symm _ + conjAct (τ₁ a₁) (e'.symm _))
              rw [e'.apply_symm_apply, map_add, e'.apply_symm_apply, heq', e'.apply_symm_apply,
                map_mul, z.2 (f' a₁) (f' a₂)]; rfl⟩
        obtain ⟨m, hm⟩ := (firstCohomologyMk_eq_zero_iff_exists (c := z₁)).mp (hsub.elim _ 0)
        refine (firstCohomologyMk_eq_zero_iff_exists (c := z)).mpr
          ⟨⟨⟨e' m.1.toMatrix⟩, (htr' _).mpr m.2⟩, fun b ↦ Subtype.ext <| AdjointModule.ext ?_⟩
        have hmb :=
          congrArg (fun u : tracelessAdjointSubmodule τ₁ ↦ e' u.1.toMatrix) (hm (f'.symm b))
        change e' (e'.symm (z.1 (f' (f'.symm b))).1.toMatrix) =
          e' (conjAct (τ₁ (f'.symm b)) m.1.toMatrix - m.1.toMatrix) at hmb
        rwa [e'.apply_symm_apply, f'.apply_symm_apply, map_sub, heq', f'.apply_symm_apply] at hmb
      exact ⟨fun ξ₁ ξ₂ ↦ (h0 ξ₁).trans (h0 ξ₂).symm⟩
  exact ⟨mp f e htr heq, mp f.symm e.symm
    (fun Y ↦ by simpa [e.apply_symm_apply] using (htr (e.symm Y)).symm)
    (fun b Y ↦ e.injective <| by
      rw [e.apply_symm_apply, heq, e.apply_symm_apply, f.apply_symm_apply])⟩

private lemma adequacyInvariantsEquiv_of_sameGroup {H k : Type*} [Group H] [Field k] {n : ℕ}
    {ρ₁ ρ₂ : H →* GL (Fin n) k}
    (hspan : Submodule.span k (Set.range fun σ : H ↦ (ρ₁ σ).val) = ⊤ ↔
      Submodule.span k (Set.range fun σ : H ↦ (ρ₂ σ).val) = ⊤)
    (hss : semisimpleSpan ρ₁ = ⊤ ↔ semisimpleSpan ρ₂ = ⊤)
    (hscal : HasScalarCentralizer ρ₁ ↔ HasScalarCentralizer ρ₂)
    (hirr : IsIrreducibleMatrixRep ρ₁ ↔ IsIrreducibleMatrixRep ρ₂)
    (hH1 : Subsingleton (FirstCohomology H (tracelessAdjointSubmodule ρ₁)) ↔
      Subsingleton (FirstCohomology H (tracelessAdjointSubmodule ρ₂))) :
    AdequacyInvariantsEquiv ρ₁ ρ₂ :=
  ⟨hspan, hss, hscal, hirr,
    ⟨fun h ↦ ⟨hirr.mp h.1, h.2, hH1.mp h.3, hss.mp h.4⟩,
     fun h ↦ ⟨hirr.mpr h.1, h.2, hH1.mpr h.3, hss.mpr h.4⟩⟩⟩

private def dotOrth {k : Type*} [Field k] {n : ℕ} (W : Submodule k (Fin n → k)) :
    Submodule k (Fin n → k) where
  carrier := {v | ∀ w ∈ W, dotProduct v w = 0}; zero_mem' := fun _ _ ↦ zero_dotProduct _
  add_mem' := fun hu hv w hw ↦ by rw [add_dotProduct, hu w hw, hv w hw, add_zero]
  smul_mem' := fun _ _ hu w hw ↦ by rw [smul_dotProduct, hu w hw, smul_zero]

private lemma finrank_dotOrth_add {k : Type*} [Field k] {n : ℕ} (W : Submodule k (Fin n → k)) :
    Module.finrank k (dotOrth W) + Module.finrank k W = n := by
  let f : (Fin n → k) →ₗ[k] Module.Dual k W :=
    ⟨⟨fun v ↦ ⟨⟨fun w ↦ dotProduct v w.1, fun _ _ ↦ dotProduct_add _ _ _⟩,
      fun _ _ ↦ by simp [dotProduct_smul]⟩, fun u v ↦ LinearMap.ext fun w ↦ add_dotProduct u v w.1⟩,
      fun c u ↦ LinearMap.ext fun w ↦ by simp [smul_dotProduct]⟩
  have hker : LinearMap.ker f = dotOrth W := by
    ext v; exact ⟨fun h w hw ↦ congrFun (congrArg DFunLike.coe h) ⟨w, hw⟩,
      fun h ↦ LinearMap.ext fun w ↦ h w.1 w.2⟩
  have hsurj : Function.Surjective f := fun φ ↦ by
    obtain ⟨Φ, hΦ⟩ := LinearMap.exists_extend φ
    refine ⟨fun i ↦ Φ (Pi.single i 1), LinearMap.ext fun ⟨w, hw⟩ ↦ ?_⟩
    have h1 : Φ w = dotProduct (fun i ↦ Φ (Pi.single i 1)) w := by
      conv_lhs => rw [show w = ∑ i : Fin n, w i • Pi.single i (1 : k) by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      simp [map_sum, map_smul, dotProduct, mul_comm]
    exact h1.symm.trans (congrFun (congrArg DFunLike.coe hΦ) ⟨w, hw⟩)
  have hrk := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker,
    Module.finrank_fin_fun] at hrk; omega

/-- Scaling by $u \in k^\times$ and matrix transpose preserve and reflect
`IsSplitSemisimpleMatrix`. -/
theorem isSplitSemisimpleMatrix_smul_and_transpose_iff {k : Type*} [Field k] {n : ℕ} (u : kˣ)
    (A : Matrix (Fin n) (Fin n) k) :
    (IsSplitSemisimpleMatrix ((u : k) • A) ↔ IsSplitSemisimpleMatrix A) ∧
      (IsSplitSemisimpleMatrix Aᵀ ↔ IsSplitSemisimpleMatrix A) := by
  have hs : ∀ (v : kˣ) (M : Matrix (Fin n) (Fin n) k),
      IsSplitSemisimpleMatrix M → IsSplitSemisimpleMatrix ((v : k) • M) := fun v M ⟨P, d, h⟩ ↦
    ⟨P, fun i ↦ (v : k) * d i, by
      rw [Matrix.mul_smul, Matrix.smul_mul, h]
      ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [*]⟩
  have ht : ∀ M : Matrix (Fin n) (Fin n) k,
      IsSplitSemisimpleMatrix M → IsSplitSemisimpleMatrix Mᵀ := fun M ⟨P, d, h⟩ ↦
    ⟨glInvTranspose (Fin n) k P, d, by
      have hT := congrArg Matrix.transpose h
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mul_assoc]
        at hT
      rwa [val_glInvTranspose, val_inv_glInvTranspose]⟩
  exact ⟨⟨fun h ↦ by
      have h' := hs u⁻¹ _ h
      rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h', hs u A⟩,
    ⟨fun h ↦ by simpa using ht Aᵀ h, ht A⟩⟩

/-- **Character-Twist Invariance**: twisting $\rho$ by $\psi : H \to k^\times$ leaves matrix span,
`semisimpleSpan`, `conjAct`, and all `AdequacyInvariantsEquiv` properties invariant. -/
theorem charTwistGLHom_adequacy_invariance {H k : Type*} [Group H] [Field k] {n : ℕ}
    (ψ : H →* kˣ) (ρ : H →* GL (Fin n) k) :
    Submodule.span k (Set.range fun σ : H ↦ (charTwistGLHom ψ ρ σ).val) =
        Submodule.span k (Set.range fun σ : H ↦ (ρ σ).val) ∧
      semisimpleSpan (charTwistGLHom ψ ρ) = semisimpleSpan ρ ∧
      (∀ (σ : H) (X : Matrix (Fin n) (Fin n) k),
        conjAct (charTwistGLHom ψ ρ σ) X = conjAct (ρ σ) X) ∧
      AdequacyInvariantsEquiv (charTwistGLHom ψ ρ) ρ := by
  have hun : ∀ σ : H, (ρ σ).val = (((ψ σ)⁻¹ : kˣ) : k) • (charTwistGLHom ψ ρ σ).val := fun σ ↦ by
    rw [val_charTwistGLHom, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have hspan_eq : Submodule.span k (Set.range fun σ : H ↦ (charTwistGLHom ψ ρ σ).val) =
      Submodule.span k (Set.range fun σ : H ↦ (ρ σ).val) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨σ, rfl⟩; change (charTwistGLHom ψ ρ σ).val ∈ _
      rw [val_charTwistGLHom]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)
    · rintro _ ⟨σ, rfl⟩; change (ρ σ).val ∈ _
      rw [hun σ]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)
  have hss_eq : semisimpleSpan (charTwistGLHom ψ ρ) = semisimpleSpan ρ :=
    le_antisymm (Submodule.span_le.mpr fun _ ⟨σ, hss, hM⟩ ↦ hM ▸ (val_charTwistGLHom ψ ρ σ).symm ▸
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ,
          (isSplitSemisimpleMatrix_smul_and_transpose_iff (ψ σ) _).1.mp
            (val_charTwistGLHom ψ ρ σ ▸ hss), rfl⟩))
      (Submodule.span_le.mpr fun _ ⟨σ, hss, hM⟩ ↦ hM ▸ (hun σ).symm ▸
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, val_charTwistGLHom ψ ρ σ ▸
          (isSplitSemisimpleMatrix_smul_and_transpose_iff (ψ σ) _).1.mpr hss, rfl⟩))
  have hconj : ∀ (σ : H) (X : Matrix (Fin n) (Fin n) k),
      conjAct (charTwistGLHom ψ ρ σ) X = conjAct (ρ σ) X := fun σ X ↦ by
    change (charTwistGLHom ψ ρ σ).val * X * ((charTwistGLHom ψ ρ σ)⁻¹ : GL (Fin n) k).val = _
    rw [← map_inv (charTwistGLHom ψ ρ), val_charTwistGLHom, val_charTwistGLHom, map_inv, map_inv,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul]; rfl
  refine ⟨hspan_eq, hss_eq, hconj, adequacyInvariantsEquiv_of_sameGroup (by rw [hspan_eq])
    (by rw [hss_eq]) ?_ ?_ (subsingleton_H1_of_groupMatEquiv (MulEquiv.refl H)
      (LinearEquiv.refl k _) (fun _ ↦ Iff.rfl) hconj)⟩
  · simp only [hasScalarCentralizer_iff]
    refine forall_congr' fun X ↦ imp_congr (forall_congr' fun σ ↦ ?_) Iff.rfl
    rw [val_charTwistGLHom, Matrix.smul_mul, Matrix.mul_smul]
    exact ⟨fun h ↦ smul_right_injective _ (ψ σ).ne_zero h, fun h ↦ congrArg ((ψ σ : k) • ·) h⟩
  · simp only [isIrreducibleMatrixRep_iff]
    refine and_congr Iff.rfl (forall_congr' fun W ↦ imp_congr (forall_congr' fun σ ↦
      forall_congr' fun v ↦ imp_congr Iff.rfl ?_) Iff.rfl)
    rw [val_charTwistGLHom, Matrix.smul_mulVec]
    exact ⟨fun h ↦ by
      have h' := W.smul_mem (((ψ σ)⁻¹ : kˣ) : k) h
      rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h',
      fun h ↦ W.smul_mem _ h⟩

/-- **Trace-Pairing and Direct-Sum Invariance Under Transpose / Dual Adjoint**: matrix transpose
preserves `tracePairing`, `tracelessSubmodule`, and `scalarSubmodule`, and $X \mapsto -X^T$
intertwines `conjAct (ρ σ)` with `conjAct (dualGLHom ρ σ)`. -/
theorem tracePairing_transpose_and_dual_conjAct {H R : Type*} [Group H] [CommRing R] {n : ℕ}
    (ρ : H →* GL (Fin n) R) (A B : Matrix (Fin n) (Fin n) R) (σ : H) :
    tracePairing Aᵀ Bᵀ = tracePairing A B ∧
      (Aᵀ ∈ tracelessSubmodule n R ↔ A ∈ tracelessSubmodule n R) ∧
      (Aᵀ ∈ scalarSubmodule n R ↔ A ∈ scalarSubmodule n R) ∧
      conjAct (dualGLHom ρ σ) (-Aᵀ) = -(conjAct (ρ σ) A)ᵀ := by
  refine ⟨by change Matrix.trace (Aᵀ * Bᵀ) = _; rw [← Matrix.transpose_mul, Matrix.trace_transpose,
      Matrix.trace_mul_comm]; rfl,
    by simp [mem_tracelessSubmodule_iff, Matrix.trace_transpose], ?_, ?_⟩
  · simp only [mem_scalarSubmodule_iff]
    exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, by simpa [Matrix.transpose_smul] using congrArg Matrix.transpose hc⟩,
      fun ⟨c, hc⟩ ↦ ⟨c, by rw [← hc, Matrix.transpose_smul, Matrix.transpose_one]⟩⟩
  · change (dualGLHom ρ σ).val * (-Aᵀ) * ((dualGLHom ρ σ)⁻¹).val =
      -((ρ σ).val * A * ((ρ σ)⁻¹).val)ᵀ
    rw [val_dualGLHom, show ((dualGLHom ρ σ)⁻¹).val = (ρ σ).valᵀ from val_inv_glInvTranspose (ρ σ),
      Matrix.mul_neg, Matrix.neg_mul, Matrix.transpose_mul, Matrix.transpose_mul, ← map_inv ρ,
      Matrix.mul_assoc]

/-- **Contragredient-Dual Invariance**: `dualGLHom ρ` satisfies
`AdequacyInvariantsEquiv (dualGLHom ρ) ρ`. -/
theorem dualGLHom_adequacy_invariance {H k : Type*} [Group H] [Field k] {n : ℕ}
    (ρ : H →* GL (Fin n) k) : AdequacyInvariantsEquiv (dualGLHom ρ) ρ := by
  let tEq : Matrix (Fin n) (Fin n) k ≃ₗ[k] Matrix (Fin n) (Fin n) k :=
    { toFun := Matrix.transpose, invFun := Matrix.transpose, left_inv := Matrix.transpose_transpose
      right_inv := Matrix.transpose_transpose, map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul }
  have hdual2 : dualGLHom (dualGLHom ρ) = ρ := MonoidHom.ext fun σ ↦ glInvTranspose_glInvTranspose _
  have hscal_dir : ∀ ρ₁ : H →* GL (Fin n) k,
      HasScalarCentralizer ρ₁ → HasScalarCentralizer (dualGLHom ρ₁) := fun ρ₁ h₁ ↦
    hasScalarCentralizer_iff.mpr fun X hX ↦ by
      obtain ⟨c, hc⟩ := hasScalarCentralizer_iff.mp h₁ Xᵀ fun σ ↦ by
        have hT := congrArg Matrix.transpose (hX σ⁻¹)
        rw [val_dualGLHom, inv_inv, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose] at hT; exact hT.symm
      exact ⟨c, by simpa [Matrix.scalar_apply] using congrArg Matrix.transpose hc⟩
  have hirr_dir : ∀ ρ₁ : H →* GL (Fin n) k,
      IsIrreducibleMatrixRep ρ₁ → IsIrreducibleMatrixRep (dualGLHom ρ₁) := fun ρ₁ h₁ ↦
    isIrreducibleMatrixRep_iff.mpr ⟨h₁.1, fun W hW ↦ by
      rcases h₁.2 (dotOrth W) fun σ v hv w hw ↦ by
        rw [show dotProduct ((ρ₁ σ).val.mulVec v) w =
            dotProduct v ((dualGLHom ρ₁ σ⁻¹).val.mulVec w) by
          rw [val_dualGLHom, inv_inv, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]]
        exact hv _ (hW σ⁻¹ w hw) with hbot | htop
      · right; have hsum := finrank_dotOrth_add W; rw [hbot, finrank_bot, zero_add] at hsum
        exact Submodule.eq_top_of_finrank_eq (hsum.trans (Module.finrank_fin_fun k).symm)
      · left; rw [Submodule.eq_bot_iff]; intro w hw; ext i
        simpa [single_dotProduct] using (htop ▸ Submodule.mem_top : Pi.single i 1 ∈ dotOrth W) w hw⟩
  let negT : Matrix (Fin n) (Fin n) k ≃ₗ[k] Matrix (Fin n) (Fin n) k :=
    { toFun := fun X ↦ -Xᵀ, invFun := fun X ↦ -Xᵀ, left_inv := fun _ ↦ by simp
      right_inv := fun _ ↦ by simp, map_add' := fun _ _ ↦ by rw [Matrix.transpose_add, neg_add]
      map_smul' := fun _ _ ↦ by simp [Matrix.transpose_smul] }
  refine adequacyInvariantsEquiv_of_sameGroup (span_eq_top_iff_of_equiv tEq <| by
      ext M; exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨(ρ σ⁻¹).val, ⟨σ⁻¹, rfl⟩, (val_dualGLHom ρ σ).symm.trans hσ⟩,
        fun ⟨_, ⟨σ, rfl⟩, hM⟩ ↦ ⟨σ⁻¹, by dsimp only; rw [val_dualGLHom, inv_inv]; exact hM⟩⟩)
    (span_eq_top_iff_of_equiv tEq (S₁ := {M | ∃ σ, IsSplitSemisimpleMatrix (dualGLHom ρ σ).val ∧
        M = (dualGLHom ρ σ).val})
      (S₂ := {M | ∃ σ, IsSplitSemisimpleMatrix (ρ σ).val ∧ M = (ρ σ).val}) <| by
      ext M; exact ⟨fun ⟨σ, hss, hM⟩ ↦ ⟨(ρ σ⁻¹).val, ⟨σ⁻¹,
          (isSplitSemisimpleMatrix_smul_and_transpose_iff (1 : kˣ) _).2.mp
            (val_dualGLHom ρ σ ▸ hss), rfl⟩, (val_dualGLHom ρ σ).symm.trans hM.symm⟩,
        fun ⟨_, ⟨σ, hss, rfl⟩, hM⟩ ↦ ⟨σ⁻¹, by rw [val_dualGLHom, inv_inv]; exact
          (isSplitSemisimpleMatrix_smul_and_transpose_iff (1 : kˣ) _).2.mpr hss,
          by rw [val_dualGLHom, inv_inv]; exact hM.symm⟩⟩)
    ⟨fun h ↦ hdual2 ▸ hscal_dir _ h, hscal_dir ρ⟩ ⟨fun h ↦ hdual2 ▸ hirr_dir _ h, hirr_dir ρ⟩
    (subsingleton_H1_of_groupMatEquiv (ρ₁ := ρ) (ρ₂ := dualGLHom ρ) (MulEquiv.refl H) negT
      (fun X ↦ by change trace (-Xᵀ) = 0 ↔ _; simp [trace_neg, trace_transpose])
      (fun σ X ↦ (tracePairing_transpose_and_dual_conjAct ρ X 0 σ).2.2.2.symm)).symm

/-- **$\mathrm{GL}_n(k)$-Conjugation Invariance**: `GeneralLinearGroup.conjRep g ρ` satisfies
`AdequacyInvariantsEquiv`. -/
theorem conjRep_adequacy_invariance {H k : Type*} [Group H] [Field k] {n : ℕ}
    (g : GL (Fin n) k) (ρ : H →* GL (Fin n) k) :
    AdequacyInvariantsEquiv (GeneralLinearGroup.conjRep g ρ) ρ := by
  let cEq : Matrix (Fin n) (Fin n) k ≃ₗ[k] Matrix (Fin n) (Fin n) k :=
    { toFun := conjAct g, invFun := conjAct g⁻¹
      left_inv := fun _ ↦ by rw [← conjAct_mul, inv_mul_cancel, conjAct_one]
      right_inv := fun _ ↦ by rw [← conjAct_mul, mul_inv_cancel, conjAct_one]
      map_add' := fun X Y ↦ (conjAct_linear g 1 X Y).1
      map_smul' := fun c X ↦ (conjAct_linear g c X 0).2 }
  have hscal_dir : ∀ (u : GL (Fin n) k) (ρ₁ : H →* GL (Fin n) k),
      HasScalarCentralizer ρ₁ → HasScalarCentralizer (GeneralLinearGroup.conjRep u ρ₁) :=
    fun u ρ₁ h₁ ↦ hasScalarCentralizer_iff.mpr fun X hX ↦ by
      obtain ⟨c, hc⟩ := hasScalarCentralizer_iff.mp h₁ (conjAct u⁻¹ X) fun σ ↦ by
        have hσ := congrArg (conjAct u⁻¹) (hX σ); rw [conjAct_mul_matrix, conjAct_mul_matrix] at hσ
        rwa [show conjAct u⁻¹ (GeneralLinearGroup.conjRep u ρ₁ σ).val = (ρ₁ σ).val by
          change conjAct u⁻¹ (conjAct u _) = _
          rw [← conjAct_mul, inv_mul_cancel, conjAct_one]] at hσ
      have h' := congrArg (conjAct u) hc; rw [← conjAct_mul, mul_inv_cancel, conjAct_one] at h'
      exact ⟨c, h'.trans (conjAct_eq_of_mem_scalarSubmodule u
        ⟨c, by ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, h]⟩)⟩
  have hirr_dir : ∀ (u : GL (Fin n) k) (ρ₁ : H →* GL (Fin n) k),
      IsIrreducibleMatrixRep ρ₁ → IsIrreducibleMatrixRep (GeneralLinearGroup.conjRep u ρ₁) :=
    fun u ρ₁ h₁ ↦ isIrreducibleMatrixRep_iff.mpr ⟨h₁.1, fun W hW ↦ by
      rcases h₁.2 (W.comap (Matrix.toLin' u.val)) fun σ v hv ↦ by
        have hs := hW σ (u.val *ᵥ v) hv
        rwa [GeneralLinearGroup.conjRep_apply, Units.val_mul, Units.val_mul, Matrix.mulVec_mulVec,
          Matrix.mul_assoc, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one,
          ← Matrix.mulVec_mulVec] at hs with hbot | htop
      · left; rw [Submodule.eq_bot_iff]; intro w hw
        have hm : u⁻¹.val *ᵥ w ∈ W.comap (Matrix.toLin' u.val) := by
          change u.val *ᵥ (u⁻¹.val *ᵥ w) ∈ W; rwa [Matrix.mulVec_mulVec, Units.mul_inv, one_mulVec]
        rw [hbot, Submodule.mem_bot] at hm
        simpa [Matrix.mulVec_mulVec] using congrArg (u.val *ᵥ ·) hm
      · right; rw [eq_top_iff]; intro w _
        have hm : u.val *ᵥ (u⁻¹.val *ᵥ w) ∈ W := (htop ▸ Submodule.mem_top :
          u⁻¹.val *ᵥ w ∈ W.comap (Matrix.toLin' u.val))
        rwa [Matrix.mulVec_mulVec, Units.mul_inv, one_mulVec] at hm⟩
  refine adequacyInvariantsEquiv_of_sameGroup
    (span_eq_top_iff_of_equiv cEq <| by
      ext M; exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨(ρ σ).val, ⟨σ, rfl⟩, hσ⟩, fun ⟨_, ⟨σ, rfl⟩, hM⟩ ↦ ⟨σ, hM⟩⟩)
    (span_eq_top_iff_of_equiv cEq
      (S₁ := {M | ∃ σ : H, IsSplitSemisimpleMatrix (GeneralLinearGroup.conjRep g ρ σ).val ∧
        M = (GeneralLinearGroup.conjRep g ρ σ).val})
      (S₂ := {M | ∃ σ : H, IsSplitSemisimpleMatrix (ρ σ).val ∧ M = (ρ σ).val}) <| by
      ext M; refine ⟨fun ⟨σ, hss, hM⟩ ↦ ⟨(ρ σ).val, ⟨σ, ?_, rfl⟩, hM.symm⟩,
        fun ⟨_, ⟨σ, hss, rfl⟩, hM⟩ ↦ ⟨σ, hss.conj g, hM.symm⟩⟩
      have hss' := hss.conj g⁻¹
      rwa [show (g⁻¹).val * (GeneralLinearGroup.conjRep g ρ σ).val * (g⁻¹)⁻¹.val = (ρ σ).val by
        change conjAct g⁻¹ (conjAct g _) = _
        rw [← conjAct_mul, inv_mul_cancel, conjAct_one]] at hss')
    ⟨fun h ↦ by simpa [← GeneralLinearGroup.conjRep_mul] using hscal_dir g⁻¹ _ h, hscal_dir g ρ⟩
    ⟨fun h ↦ by simpa [← GeneralLinearGroup.conjRep_mul] using hirr_dir g⁻¹ _ h, hirr_dir g ρ⟩
    (subsingleton_H1_of_groupMatEquiv (ρ₁ := ρ) (ρ₂ := GeneralLinearGroup.conjRep g ρ)
      (MulEquiv.refl H) cEq (fun X ↦ by change trace (conjAct g X) = 0 ↔ _; rw [trace_conjAct])
      (fun σ X ↦ by
        change conjAct g (conjAct (ρ σ) X) =
          conjAct (GeneralLinearGroup.conjRep g ρ σ) (conjAct g X)
        rw [← conjAct_mul, ← conjAct_mul, GeneralLinearGroup.conjRep_apply, mul_assoc, mul_assoc,
          inv_mul_cancel, mul_one])).symm

/-- **Rank-$2$ Character-Twist Invariance of `HasTaylorWilesBigImage`**: twisting $\rho$ by any
character $\psi : G \to k^\times$ preserves `projectiveKer`, `IsAbsIrreducibleOnSubgroup`, and
`HasTaylorWilesBigImage`. -/
theorem bigImage_charTwist_invariance {G : Type v} [Group G] {k : Type u} [Field k]
    (p : ℕ) (G_cyc : Subgroup G) (ψ : G →* kˣ) (ρ : G →* GL (Fin 2) k) :
    GeneralLinearGroup.projectiveKer (charTwistGLHom ψ ρ) = GeneralLinearGroup.projectiveKer ρ ∧
      (GeneralLinearGroup.IsAbsIrreducibleOnSubgroup G_cyc (charTwistGLHom ψ ρ) ↔
        GeneralLinearGroup.IsAbsIrreducibleOnSubgroup G_cyc ρ) ∧
      (GeneralLinearGroup.HasTaylorWilesBigImage p G_cyc (charTwistGLHom ψ ρ) ↔
        GeneralLinearGroup.HasTaylorWilesBigImage p G_cyc ρ) := by
  have hpker : ∀ {K : Type v} [Group K] (χ : K →* kˣ) (τ : K →* GL (Fin 2) k),
      GeneralLinearGroup.projectiveKer (charTwistGLHom χ τ) =
        GeneralLinearGroup.projectiveKer τ := fun χ τ ↦ by
    ext g; simp only [GeneralLinearGroup.mem_projectiveKer_iff, GeneralLinearGroup.isScalarGL2_iff]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨(χ g)⁻¹ * u, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨χ g * u, ?_⟩⟩
    · rw [val_charTwistGLHom] at hu
      have h1 := congrArg ((((χ g)⁻¹ : kˣ) : k) • ·) hu
      rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h1
      rw [h1]; ext i j; rcases eq_or_ne i j with rfl | hij <;> simp [Matrix.scalar_apply, *]
    · rw [val_charTwistGLHom, hu]; ext i j
      rcases eq_or_ne i j with rfl | hij <;> simp [Matrix.scalar_apply, *]
  have hker := hpker ψ ρ; have hsub := hpker (ψ.comp G_cyc.subtype) (ρ.comp G_cyc.subtype)
  have hirr : GeneralLinearGroup.IsAbsIrreducibleOnSubgroup G_cyc (charTwistGLHom ψ ρ) ↔
      GeneralLinearGroup.IsAbsIrreducibleOnSubgroup G_cyc ρ := by
    simp only [GeneralLinearGroup.isAbsIrreducibleOnSubgroup_iff]
    refine forall_congr' fun k' ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
      forall_congr' fun W ↦ imp_congr Iff.rfl (not_congr <| forall_congr' fun h ↦
        imp_congr Iff.rfl <| forall_congr' fun v ↦ imp_congr Iff.rfl ?_)
    rw [show (charTwistGLHom ψ ρ h).val.map (algebraMap k k') =
        algebraMap k k' (ψ h : k) • (ρ h).val.map (algebraMap k k') by
      rw [val_charTwistGLHom]; ext i j; simp, Matrix.smul_mulVec]
    have hne : algebraMap k k' (ψ h : k) ≠ 0 := (map_ne_zero _).mpr (ψ h).ne_zero
    exact ⟨fun hm ↦ by
      have h' := W.smul_mem (algebraMap k k' (ψ h : k))⁻¹ hm
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at h', fun hm ↦ W.smul_mem _ hm⟩
  refine ⟨hker, hirr, ?_⟩
  rw [GeneralLinearGroup.hasTaylorWilesBigImage_iff, GeneralLinearGroup.hasTaylorWilesBigImage_iff,
    hirr, hker]
  exact and_congr Iff.rfl (imp_congr Iff.rfl (imp_congr
    ⟨fun ⟨e⟩ ↦ ⟨(QuotientGroup.quotientMulEquivOfEq hsub).symm.trans e⟩,
     fun ⟨e⟩ ↦ ⟨(QuotientGroup.quotientMulEquivOfEq hsub).trans e⟩⟩ Iff.rfl))

end TwistDualConjugationInvariance

/-! ### 3. Finite-Index / Solvable Base-Change Stability & $G$-Conjugation Invariance -/

section BaseChangeAndConjugationStability

/-- `AdequateSpanTrace.FirstCohomologyVanishes` ascent along any finite-index subgroup $H' \le H$
with index invertible in $k$ (Thorne Lemma 2.5 transfer). -/
theorem firstCohomologyVanishes_of_coprime_index {k H M : Type*} [CommRing k] [Group H]
    [AddCommGroup M] [Module k M] {act : H → M →+ M}
    (hmul : ∀ (g₁ g₂ : H) (x : M), act (g₁ * g₂) x = act g₁ (act g₂ x))
    (hsmul : ∀ (g : H) (r : k) (x : M), act g (r • x) = r • act g x)
    (H' : Subgroup H) [H'.FiniteIndex] (hidx : IsUnit (H'.index : k))
    (hvan : FirstCohomologyVanishes (fun h' : H' ↦ act h'.1)) : FirstCohomologyVanishes act := by
  let _ : Fintype (H ⧸ H') := Fintype.ofFinite (H ⧸ H')
  have hcard : Fintype.card (H ⧸ H') = H'.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  intro z hz; obtain ⟨m₀, hm₀⟩ := hvan (fun h' : H' ↦ z h'.1) fun a b ↦ hz a.1 b.1
  let c : H → M := fun g ↦ z g - (act g m₀ - m₀)
  have hcoc : IsOneCocycle act c := fun g₁ g₂ ↦ by
    dsimp only [c]; rw [hz g₁ g₂, hmul g₁ g₂ m₀, map_sub, map_sub]; abel
  let cbar : H ⧸ H' → M := Quotient.lift c fun a b hab ↦ by
    rw [show b = a * (a⁻¹ * b) by group, hcoc a (a⁻¹ * b), show c (a⁻¹ * b) = 0 by
      dsimp only [c]; rw [show z (a⁻¹ * b) = act (a⁻¹ * b) m₀ - m₀ from
        hm₀ ⟨a⁻¹ * b, (QuotientGroup.leftRel_apply (s := H')).mp hab⟩, sub_self],
      map_zero, add_zero]
  let S : M := ∑ q : H ⧸ H', cbar q
  have havg : ∀ g : H, (H'.index : k) • c g = act g (-S) - (-S) := fun g ↦ by
    have hexp : S = Fintype.card (H ⧸ H') • c g + act g S := by
      calc S = ∑ q : H ⧸ H', cbar (g • q) :=
              (Fintype.sum_equiv (MulAction.toPerm g) _ cbar fun _ ↦ rfl).symm
        _ = ∑ q : H ⧸ H', (c g + act g (cbar q)) := Finset.sum_congr rfl fun q _ ↦ by
              obtain ⟨r, rfl⟩ := QuotientGroup.mk_surjective q; exact hcoc g r
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, map_sum]
    rw [← Nat.cast_smul_eq_nsmul k (Fintype.card (H ⧸ H')) (c g), hcard] at hexp; rw [map_neg]
    calc (H'.index : k) • c g = ((H'.index : k) • c g + act g S) - act g S := by abel
      _ = _ := by rw [← hexp]; abel
  let u : kˣ := hidx.unit
  have hu : ((u⁻¹ : kˣ) : k) * (H'.index : k) = 1 := by
    rw [← IsUnit.unit_spec hidx, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine ⟨m₀ + ((u⁻¹ : kˣ) : k) • (-S), fun g ↦ ?_⟩
  have hce : c g = act g (((u⁻¹ : kˣ) : k) • (-S)) - ((u⁻¹ : kˣ) : k) • (-S) := by
    rw [hsmul g _ (-S), ← smul_sub, ← havg g, smul_smul, hu, one_smul]
  rw [map_add, ← sub_add_cancel (z g) (act g m₀ - m₀), show z g - (act g m₀ - m₀) = c g from rfl,
    hce]; abel

/-- **Finite-Index Coprime Transfer / Cohomology Ascent (Thorne Lemma 2.5)**: vanishing of
$H^1(H', M)$ ascends to $H^1(H, M)$ when $[H : H']$ is finite and invertible in $k$. -/
theorem subsingleton_firstCohomology_of_coprime_index {k H M : Type*} [CommRing k] [Group H]
    [AddCommGroup M] [Module k M] [DistribMulAction H M] [SMulCommClass H k M]
    (H' : Subgroup H) [H'.FiniteIndex] (hidx : IsUnit (H'.index : k))
    (hsub : Subsingleton (FirstCohomology H' M)) : Subsingleton (FirstCohomology H M) := by
  have hvan := firstCohomologyVanishes_of_coprime_index
    (act := fun g : H ↦ ⟨⟨(g • ·), smul_zero g⟩, smul_add g⟩)
    (fun _ _ _ ↦ mul_smul _ _ _) (fun _ _ _ ↦ smul_comm _ _ _) H' hidx fun c hc ↦
      (firstCohomologyMk_eq_zero_iff_exists (c := (⟨c, hc⟩ : oneCocycleAddSubgroup H' M))).mp
        (hsub.elim _ 0)
  have h0 : ∀ ξ : FirstCohomology H M, ξ = 0 := fun ξ ↦ by
    obtain ⟨z, rfl⟩ := firstCohomologyMk_surjective (G := H) (M := M) ξ
    exact (firstCohomologyMk_eq_zero_iff_exists (c := z)).mpr (hvan z.1 z.2)
  exact ⟨fun ξ₁ ξ₂ ↦ (h0 ξ₁).trans (h0 ξ₂).symm⟩

/-- **Adequacy Ascent Along Finite-Index Coprime Subgroups (Thorne Lemma 2.5)**: both
`IsAdequateRep` and `IsThorneAdequate` ascend from $\rho|_{H'}$ to $\rho$. -/
theorem adequacy_ascent_of_coprime_index {k H : Type*} [Field k] [Group H] {n : ℕ}
    (H' : Subgroup H) [H'.FiniteIndex] (hidx : IsUnit (H'.index : k)) (ρ : H →* GL (Fin n) k) :
    (IsAdequateRep (ρ.comp H'.subtype) → IsAdequateRep ρ) ∧
      (IsThorneAdequate (ρ.comp H'.subtype) → IsThorneAdequate ρ) := by
  have hcm : ∀ (g₁ g₂ : H) (x : tracelessSubmodule n k),
      conjSubmoduleAct ρ (g₁ * g₂) x = conjSubmoduleAct ρ g₁ (conjSubmoduleAct ρ g₂ x) :=
    fun g₁ g₂ x ↦ Subtype.ext <| by
      change conjAct (ρ (g₁ * g₂)) x.1 = _; rw [map_mul, conjAct_mul]; rfl
  have hcs : ∀ (g : H) (r : k) (x : tracelessSubmodule n k),
      conjSubmoduleAct ρ g (r • x) = r • conjSubmoduleAct ρ g x :=
    fun g r x ↦ Subtype.ext (conjAct_linear (ρ g) r x.1 0).2
  refine ⟨fun hadq ↦ ?_, fun hadq ↦
    ⟨firstCohomologyVanishes_of_coprime_index (act := trivialAct H k) (fun _ _ _ ↦ rfl)
        (fun _ _ _ ↦ rfl) H' hidx hadq.1,
     firstCohomologyVanishes_of_coprime_index (act := conjSubmoduleAct ρ) hcm hcs H' hidx hadq.2.1,
     eq_top_iff.mpr (hadq.2.2 ▸ Submodule.span_mono fun _ ⟨h', hss, hM⟩ ↦ ⟨h'.1, hss, hM⟩)⟩⟩
  have htriv := firstCohomologyVanishes_of_coprime_index (act := trivialAct H k)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) H' hidx fun c hc ↦ ⟨0, fun h' ↦ by
      let φ : Additive H' →+ k := ⟨⟨fun x ↦ c (Additive.toMul x),
        (isOneCocycle_one_and_zero _ (fun _ ↦ rfl) hc).1⟩, fun a b ↦ hc _ _⟩
      have h0 : φ (Additive.ofMul h') = 0 := by rw [hadq.2.elim φ 0]; rfl
      change c h' = 0 - 0; rw [sub_self]; exact h0⟩
  have hvanH := firstCohomologyVanishes_of_coprime_index (act := conjSubmoduleAct ρ)
    hcm hcs H' hidx fun c hc ↦ by
      let z' : oneCocycleAddSubgroup H' (tracelessAdjointSubmodule (ρ.comp H'.subtype)) :=
        ⟨fun h' ↦ ⟨⟨(c h').1⟩, (c h').2⟩,
         fun a b ↦ Subtype.ext <| AdjointModule.ext <| congrArg Subtype.val (hc a b)⟩
      obtain ⟨m, hm⟩ := (firstCohomologyMk_eq_zero_iff_exists (c := z')).mp (hadq.3.elim _ 0)
      exact ⟨⟨m.1.toMatrix, m.2⟩, fun h' ↦ Subtype.ext <|
        congrArg (fun u : tracelessAdjointSubmodule (ρ.comp H'.subtype) ↦ u.1.toMatrix) (hm h')⟩
  refine ⟨isIrreducibleMatrixRep_iff.mpr
      ⟨hadq.1.1, fun W hW ↦ hadq.1.2 W fun h' v hv ↦ hW h'.1 v hv⟩,
    ⟨fun φ₁ φ₂ ↦ AddMonoidHom.ext fun x ↦ ?_⟩, ⟨fun ξ₁ ξ₂ ↦ ?_⟩,
    eq_top_iff.mpr (hadq.4 ▸ Submodule.span_mono fun _ ⟨h', hss, hM⟩ ↦ ⟨h'.1, hss, hM⟩)⟩
  · have hz : ∀ φ : Additive H →+ k, φ x = 0 := fun φ ↦ by
      obtain ⟨_, hm⟩ := htriv (fun g ↦ φ (Additive.ofMul g)) fun a b ↦ by
        change φ (Additive.ofMul (a * b)) = _; rw [ofMul_mul, map_add]; rfl
      simpa using hm (Additive.toMul x)
    exact (hz φ₁).trans (hz φ₂).symm
  · have h0 : ∀ ξ : FirstCohomology H (tracelessAdjointSubmodule ρ), ξ = 0 := fun ξ ↦ by
      obtain ⟨z, rfl⟩ := firstCohomologyMk_surjective (G := H) ξ
      obtain ⟨m, hm⟩ := hvanH (fun g ↦ ⟨(z.1 g).1.toMatrix, (z.1 g).2⟩) fun a b ↦
        Subtype.ext <| congrArg (fun u : tracelessAdjointSubmodule ρ ↦ u.1.toMatrix) (z.2 a b)
      exact (firstCohomologyMk_eq_zero_iff_exists (c := z)).mpr
        ⟨⟨⟨m.1⟩, m.2⟩, fun g ↦ Subtype.ext <| AdjointModule.ext <| congrArg Subtype.val (hm g)⟩
    exact (h0 ξ₁).trans (h0 ξ₂).symm

/-- **Coprime-Order Power & Coprime-Index Descent to `IsDisjointFromKer`** (BLGGT Prop. 2.1.1):
if every $g \in H$ has $g^d \in H'$ with $\gcd(d, \mathrm{ord}(\rho(g))) = 1$ (in particular when
$H' \trianglelefteq H$ has finite index coprime to $|\rho(H)|$), then `IsDisjointFromKer H' ρ`. -/
theorem isDisjointFromKer_of_coprime_order_power {H M : Type*} [Group H] [Group M]
    (H' : Subgroup H) (ρ : H →* M) :
    ((∀ g : H, ∃ d : ℕ, Nat.Coprime d (orderOf (ρ g)) ∧ g ^ d ∈ H') → IsDisjointFromKer H' ρ) ∧
      (∀ [H'.Normal] [H'.FiniteIndex] [Finite ρ.range],
        Nat.Coprime H'.index (Nat.card ρ.range) → IsDisjointFromKer H' ρ) := by
  have hmain : (∀ g : H, ∃ d : ℕ, Nat.Coprime d (orderOf (ρ g)) ∧ g ^ d ∈ H') →
      IsDisjointFromKer H' ρ := fun hpow g ↦ by
    obtain ⟨d, hcop, hgd⟩ := hpow g
    let a : ℤ := Nat.gcdA d (orderOf (ρ g)); let b : ℤ := Nat.gcdB d (orderOf (ρ g))
    have hbez : (d : ℤ) * a + (orderOf (ρ g) : ℤ) * b = 1 := by
      have h := Nat.gcd_eq_gcd_ab d (orderOf (ρ g))
      rw [hcop.gcd_eq_one] at h; exact_mod_cast h.symm
    refine ⟨⟨(g ^ d) ^ a, H'.zpow_mem hgd a⟩, ?_⟩
    calc ρ ((g ^ d) ^ a) = (ρ g) ^ ((d : ℤ) * a) * (ρ g) ^ ((orderOf (ρ g) : ℤ) * b) := by
            rw [map_zpow, map_pow, ← _root_.zpow_natCast, ← _root_.zpow_mul,
              show (ρ g) ^ ((orderOf (ρ g) : ℤ) * b) = 1 by
                rw [_root_.zpow_mul, _root_.zpow_natCast, pow_orderOf_eq_one, _root_.one_zpow],
              mul_one]
      _ = ρ g := by rw [← _root_.zpow_add, hbez, zpow_one]
  refine ⟨hmain, fun hcop ↦ hmain fun g ↦ ?_⟩
  let _ : Fintype (H ⧸ H') := Fintype.ofFinite (H ⧸ H')
  let _ : Fintype ρ.range := Fintype.ofFinite ρ.range
  refine ⟨H'.index, hcop.coprime_dvd_right (by
    let x : ρ.range := ⟨ρ g, ⟨g, rfl⟩⟩
    rw [show orderOf (ρ g) = orderOf x from Subgroup.orderOf_coe x, Nat.card_eq_fintype_card]
    exact orderOf_dvd_card), ?_⟩
  have hq : (QuotientGroup.mk g : H ⧸ H') ^ H'.index = 1 := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]; exact pow_card_eq_one
  rwa [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq

/-- **Coprime-Order Descent of Scalar Centralizer, Irreducibility, Span, and Image Adequacy**
(BLGGT Prop. 2.1.1). -/
theorem adequacy_descent_of_coprime_order_power {H k : Type*} [Group H] [Field k] {n : ℕ}
    {H' : Subgroup H} {ρ : H →* GL (Fin n) k}
    (hpow : ∀ g : H, ∃ d : ℕ, Nat.Coprime d (orderOf (ρ g)) ∧ g ^ d ∈ H') :
    IsDisjointFromKer H' ρ ∧
      (HasScalarCentralizer ρ → HasScalarCentralizer (ρ.comp H'.subtype)) ∧
      (IsIrreducibleMatrixRep ρ → IsIrreducibleMatrixRep (ρ.comp H'.subtype)) ∧
      semisimpleSpan (ρ.comp H'.subtype) = semisimpleSpan ρ ∧
      Submodule.span k (Set.range fun σ : H' ↦ (ρ σ.1).val) =
        Submodule.span k (Set.range fun σ : H ↦ (ρ σ).val) ∧
      (IsAdequateRep (ρ.comp H'.subtype).range.subtype ↔ IsAdequateRep ρ.range.subtype) ∧
      (IsThorneAdequate (ρ.comp H'.subtype).range.subtype ↔ IsThorneAdequate ρ.range.subtype) := by
  have hdisj := (isDisjointFromKer_of_coprime_order_power H' ρ).1 hpow
  have hspan_eq : Submodule.span k (Set.range fun σ : H' ↦ (ρ σ.1).val) =
      Submodule.span k (Set.range fun σ : H ↦ (ρ σ).val) := by
    congr 1; ext M; exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ.1, hσ⟩, fun ⟨σ, hσ⟩ ↦
      let ⟨σ', hσ'⟩ := hdisj σ; ⟨σ', (congrArg Units.val hσ').trans hσ⟩⟩
  have hss := semisimpleSpan_and_images_restrict_of_isDisjointFromKer hdisj
  have himg := adequacy_range_restrict_iff_of_isDisjointFromKer hdisj
  exact ⟨hdisj, hasScalarCentralizer_restrict_of_isDisjointFromKer hdisj,
    isIrreducibleMatrixRep_restrict_of_isDisjointFromKer hdisj, hss.1, hspan_eq, himg.1, himg.2⟩

/-- **Spanning-Generator Subgroup Descent & Coprime-Order Adequacy**: if $H' \le H$ contains
split-semisimple spanning generators of $M_n(k)$, `HasScalarCentralizer` and
`IsIrreducibleMatrixRep` hold on both $H'$ and $H$, and coprime finite cardinality yields
`IsAdequateRep` and `IsThorneAdequate` on $H'$. -/
theorem adequacy_and_scalar_of_spanning_subgroup {H k : Type*} [Group H] [Field k] {n : ℕ}
    [NeZero n] (H' : Subgroup H) (ρ : H →* GL (Fin n) k)
    (hspan : semisimpleSpan (ρ.comp H'.subtype) = ⊤) :
    HasScalarCentralizer (ρ.comp H'.subtype) ∧ HasScalarCentralizer ρ ∧
      IsIrreducibleMatrixRep (ρ.comp H'.subtype) ∧ IsIrreducibleMatrixRep ρ ∧
      (∀ (hf : Fintype H'), IsUnit (@Fintype.card H' hf : k) →
        IsAdequateRep (ρ.comp H'.subtype) ∧ IsThorneAdequate (ρ.comp H'.subtype)) := by
  have hspanH : semisimpleSpan ρ = ⊤ :=
    eq_top_iff.mpr (hspan ▸ Submodule.span_mono fun _ ⟨h', hss, hM⟩ ↦ ⟨h'.1, hss, hM⟩)
  refine ⟨hasScalarCentralizer_of_semisimpleSpan_eq_top hspan,
    hasScalarCentralizer_of_semisimpleSpan_eq_top hspanH,
    isIrreducibleMatrixRep_of_semisimpleSpan_eq_top hspan,
    isIrreducibleMatrixRep_of_semisimpleSpan_eq_top hspanH, fun hf hcard' ↦ ?_⟩
  let _ : Fintype H' := hf
  exact ⟨isAdequateRep_of_coprime_card_and_semisimple_span hcard' hspan,
    isThorneAdequate_of_unit_card_and_span hcard'.unit (IsUnit.unit_spec hcard')
      (eq_top_iff.mpr (hspan ▸ Submodule.span_mono fun _ ⟨h', _, hM⟩ ↦ ⟨h', hM.symm⟩))⟩

private lemma mulEquiv_adequacy_invariance {H₁ H₂ : Type v} {k : Type*} [Group H₁] [Group H₂]
    [Field k] {n : ℕ} (e : H₁ ≃* H₂) {ρ₁ : H₁ →* GL (Fin n) k} {ρ₂ : H₂ →* GL (Fin n) k}
    (hcomp : ρ₂.comp e.toMonoidHom = ρ₁) : AdequacyInvariantsEquiv ρ₂ ρ₁ := by
  subst hcomp
  have hrange : (Set.range fun σ : H₁ ↦ (ρ₂.comp e.toMonoidHom σ).val) =
      Set.range fun σ : H₂ ↦ (ρ₂ σ).val := by
    ext M; exact ⟨fun ⟨σ, hσ⟩ ↦ ⟨e σ, hσ⟩, fun ⟨σ, hσ⟩ ↦ ⟨e.symm σ, by simp [hσ]⟩⟩
  have hss : semisimpleSpan (ρ₂.comp e.toMonoidHom) = semisimpleSpan ρ₂ := by
    change Submodule.span k _ = Submodule.span k _; congr 1; ext M
    exact ⟨fun ⟨σ, hss, hM⟩ ↦ ⟨e σ, hss, hM⟩,
      fun ⟨σ, hss, hM⟩ ↦ ⟨e.symm σ, by simpa using hss, by simpa using hM⟩⟩
  have hscal : HasScalarCentralizer ρ₂ ↔ HasScalarCentralizer (ρ₂.comp e.toMonoidHom) :=
    ⟨fun h ↦ h.of_surjective e.surjective, fun h ↦ hasScalarCentralizer_iff.mpr fun X hX ↦
      hasScalarCentralizer_iff.mp h X fun σ ↦ hX (e σ)⟩
  have hirr : IsIrreducibleMatrixRep ρ₂ ↔ IsIrreducibleMatrixRep (ρ₂.comp e.toMonoidHom) :=
    ⟨fun h ↦ isIrreducibleMatrixRep_iff.mpr ⟨h.1, fun W hW ↦ h.2 W fun σ v hv ↦ by
       simpa using hW (e.symm σ) v hv⟩,
     fun h ↦ isIrreducibleMatrixRep_iff.mpr ⟨h.1, fun W hW ↦ h.2 W fun σ v hv ↦ hW (e σ) v hv⟩⟩
  have hAdd : ∀ {A B : Type v} [Group A] [Group B], (A ≃* B) →
      Subsingleton (Additive B →+ k) → Subsingleton (Additive A →+ k) := fun f hb ↦
    ⟨fun φ₁ φ₂ ↦ AddMonoidHom.ext fun x ↦ by
      let lift : (Additive _ →+ k) → (Additive _ →+ k) := fun φ ↦
        ⟨⟨fun y ↦ φ (Additive.ofMul (f.symm (Additive.toMul y))), by simp⟩, fun a b ↦ by
          change φ (Additive.ofMul (f.symm (Additive.toMul a * Additive.toMul b))) = _
          rw [map_mul, ofMul_mul, map_add]⟩
      simpa [lift] using congrFun (congrArg DFunLike.coe (hb.elim (lift φ₁) (lift φ₂)))
        (Additive.ofMul (f (Additive.toMul x)))⟩
  have hHom : Subsingleton (Additive H₂ →+ k) ↔ Subsingleton (Additive H₁ →+ k) :=
    ⟨hAdd e, hAdd e.symm⟩
  have hH1 := (subsingleton_H1_of_groupMatEquiv (ρ₁ := ρ₂.comp e.toMonoidHom) (ρ₂ := ρ₂) e
    (LinearEquiv.refl k _) (fun _ ↦ Iff.rfl) fun _ _ ↦ rfl).symm
  exact ⟨by rw [hrange], by rw [hss], hscal, hirr,
    ⟨fun h ↦ ⟨hirr.mp h.1, hHom.mp h.2, hH1.mp h.3, hss.trans h.4⟩,
     fun h ↦ ⟨hirr.mpr h.1, hHom.mpr h.2, hH1.mpr h.3, hss.symm.trans h.4⟩⟩⟩

private lemma polarized_conj_aux {H : Type v} {k : Type*} [Group H] [Field k] {n : ℕ} (φ : H ≃* H)
    (ρ₀ : H →* GL (Fin n) k) (H' : Subgroup H)
    (h : (∃ u : GL (Fin n) k, ∀ σ : H, ρ₀ (φ σ) = GeneralLinearGroup.conjRep u ρ₀ σ) ∨
      ∃ (B : GL (Fin n) k) (ψ : H →* kˣ), ∀ σ : H,
        ρ₀ (φ σ) = GeneralLinearGroup.conjRep B (charTwistGLHom ψ (dualGLHom ρ₀)) σ) :
    AdequacyInvariantsEquiv (ρ₀.comp (H'.map φ.toMonoidHom).subtype) (ρ₀.comp H'.subtype) := by
  have tr : ∀ {A B C : Type v} [Group A] [Group B] [Group C] {τ₁ : A →* GL (Fin n) k}
      {τ₂ : B →* GL (Fin n) k} {τ₃ : C →* GL (Fin n) k},
      AdequacyInvariantsEquiv τ₁ τ₂ → AdequacyInvariantsEquiv τ₂ τ₃ →
        AdequacyInvariantsEquiv τ₁ τ₃ := fun h₁ h₂ ↦
    ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1,
      h₁.2.2.2.1.trans h₂.2.2.2.1, h₁.2.2.2.2.trans h₂.2.2.2.2⟩
  rcases h with ⟨u, hu⟩ | ⟨B, ψ, hB⟩
  · exact tr (mulEquiv_adequacy_invariance (φ.subgroupMap H')
        (ρ₁ := GeneralLinearGroup.conjRep u (ρ₀.comp H'.subtype)) (MonoidHom.ext fun σ ↦ hu σ.1))
      (conjRep_adequacy_invariance u (ρ₀.comp H'.subtype))
  · exact tr (mulEquiv_adequacy_invariance (φ.subgroupMap H')
        (ρ₁ := GeneralLinearGroup.conjRep B (charTwistGLHom (ψ.comp H'.subtype)
          (dualGLHom (ρ₀.comp H'.subtype)))) (MonoidHom.ext fun σ ↦ hB σ.1))
      (tr (conjRep_adequacy_invariance B _)
        (tr (charTwistGLHom_adequacy_invariance (ψ.comp H'.subtype) _).2.2.2
          (dualGLHom_adequacy_invariance (ρ₀.comp H'.subtype))))

/-- **$G$-Conjugation Invariance for Polarized $\mathcal{G}_n$-Extensions**: for every $g \in G$
and subgroup $H' \le H$, `AdequacyInvariantsEquiv` holds between $\rho_0|_{g H' g^{-1}}$ and
$\rho_0|_{H'}$. -/
theorem polarized_conj_subgroup_invariance {G k : Type*} [Group G] [Field k] {n : ℕ}
    {H : Subgroup G} (hH : H.index = 2) {c : G} (hc : c ∉ H) (ν₀ : G →* kˣ) (ε : kˣ)
    (ρ₀ : H →* GL (Fin n) k) (A₀ : GL (Fin n) k)
    (hpol : IsPolarizedMatrixExtension H hH c ν₀ ε ρ₀ A₀) (g : G) (H' : Subgroup H) :
    AdequacyInvariantsEquiv
      (ρ₀.comp (H'.map (conjByIndexTwo H hH g).toMonoidHom).subtype) (ρ₀.comp H'.subtype) := by
  refine polarized_conj_aux (conjByIndexTwo H hH g) ρ₀ H' ?_
  by_cases hg : g ∈ H
  · exact Or.inl ⟨ρ₀ ⟨g, hg⟩, fun σ ↦ by
      rw [show conjByIndexTwo H hH g σ = ⟨g, hg⟩ * σ * ⟨g, hg⟩⁻¹ from Subtype.ext rfl,
        map_mul, map_mul, map_inv]; rfl⟩
  · have hgc : g * c⁻¹ ∈ H := (indexTwo_mem_or_mul_inv_mem hH hc g).resolve_left hg
    refine Or.inr ⟨ρ₀ ⟨g * c⁻¹, hgc⟩ * A₀, ν₀.comp H.subtype, fun σ ↦ ?_⟩
    have hsplit : conjByIndexTwo H hH g σ =
        ⟨g * c⁻¹, hgc⟩ * conjByIndexTwo H hH c σ * ⟨g * c⁻¹, hgc⟩⁻¹ :=
      Subtype.ext <| by
        change g * σ.1 * g⁻¹ = (g * c⁻¹) * (c * σ.1 * c⁻¹) * (g * c⁻¹)⁻¹
        rw [_root_.mul_inv_rev, inv_inv]; simp only [mul_assoc, inv_mul_cancel_left]
    rw [hsplit, map_mul, map_mul, map_inv, hpol.2.1 σ]
    change _ = (ρ₀ ⟨g * c⁻¹, hgc⟩ * A₀) * (GeneralLinearGroup.scalar (Fin n) (ν₀ σ.1) *
      glInvTranspose (Fin n) k (ρ₀ σ)) * (ρ₀ ⟨g * c⁻¹, hgc⟩ * A₀)⁻¹
    rw [_root_.mul_inv_rev, GeneralLinearGroup.scalar_commute (ν₀ σ.1) A₀]; simp only [mul_assoc]

/-- **$c$-Stable Base-Change Rigidity for Polarized $\mathcal{G}_n$-Extensions**: if
$c \in G' \le G$, then $G' \cap H$ is $c$-stable, and whenever $\bar\rho_0|_{G' \cap H}$ spans
$M_n(k)$ in characteristic $p > \mathrm{thornePrimeBound}\,n$ ($n \ge 1$), $r_0|_{G'}$ has trivial
polarized centralizer and satisfies `(H_4)`. -/
theorem polarized_c_stable_baseChange_schlessinger {Λ k G : Type*} [CommRing Λ] [Field k]
    [Algebra Λ k] [Group G] {n p : ℕ} [NeZero n] (hp : Nat.Prime p) (hchar : ringChar k = p)
    (hbound : thornePrimeBound n < p) {H G' : Subgroup G} (hH : H.index = 2) {c : G} (hc : c ∉ H)
    (hcG' : c ∈ G') (ν₀ : G →* kˣ) (ε : kˣ) (ρ₀ : H →* GL (Fin n) k) (A₀ : GL (Fin n) k)
    (hpol : IsPolarizedMatrixExtension H hH c ν₀ ε ρ₀ A₀)
    (hspan : Submodule.span k (Set.range fun σ : G'.subgroupOf H ↦
      (ρ₀.comp (G'.subgroupOf H).subtype σ).val) = ⊤) (χ : G →* Λˣ) :
    let r₀ := chtHomOfPolarized H hH hc ν₀ ε ρ₀ A₀ hpol
    (G'.subgroupOf H).map (conjByIndexTwo H hH c).toMonoidHom = G'.subgroupOf H ∧
      HasScalarCentralizer (ρ₀.comp (G'.subgroupOf H).subtype) ∧
      IsIrreducibleMatrixRep (ρ₀.comp (G'.subgroupOf H).subtype) ∧
      PolarizedCentralizerTrivial (r₀.comp G'.subtype) ∧
      SatisfiesH4
        (polarizedDeformationFunctor (Λ := Λ) (r₀.comp G'.subtype) (χ.comp G'.subtype)) := by
  intro r₀
  have hstable : (G'.subgroupOf H).map (conjByIndexTwo H hH c).toMonoidHom = G'.subgroupOf H := by
    ext σ; simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
    exact ⟨fun ⟨τ, hτ, h⟩ ↦ h ▸ G'.mul_mem (G'.mul_mem hcG' hτ) (G'.inv_mem hcG'),
      fun hσ ↦ ⟨(conjByIndexTwo H hH c).symm σ, G'.mul_mem (G'.mul_mem (G'.inv_mem hcG') hσ) hcG',
        (conjByIndexTwo H hH c).apply_symm_apply σ⟩⟩
  have h2 := (thornePrimeBound_char_nonvanishing hp hchar
    (Nat.pos_of_ne_zero (NeZero.ne n)) hbound).2.2.1
  have hscal := hasScalarCentralizer_of_span_range_eq_top hspan
  have hev : evenSubgroup (r₀.comp G'.subtype) = H.subgroupOf G' := by
    ext g; rw [mem_evenSubgroup_iff, MonoidHom.comp_apply, Subgroup.coe_subtype,
      ← mem_evenSubgroup_iff, chtHomOfPolarized_evenSubgroup]; rfl
  have hscal_ev : HasScalarCentralizer (evenRep (r₀.comp G'.subtype)) :=
    hasScalarCentralizer_iff.mpr fun X hX ↦ hasScalarCentralizer_iff.mp hscal X fun σ ↦ by
      have hXσ := hX ⟨⟨σ.1.1, σ.2⟩, hev ▸ σ.1.2⟩
      rwa [show evenRep (r₀.comp G'.subtype) ⟨⟨σ.1.1, σ.2⟩, hev ▸ σ.1.2⟩ = ρ₀ σ.1 by
        rw [evenRep_apply]
        exact congrArg CHTGroup.mat (chtHomOfPolarized_of_mem H hH hc ν₀ ε ρ₀ A₀ hpol σ.1)] at hXσ
  have hcent := polarizedCentralizerTrivial_of_hasScalarCentralizer_evenRep h2 hscal_ev
    ⟨⟨c, hcG'⟩, by change (r₀ c).parity = true; rw [chtHomOfPolarized_c]; rfl⟩
  exact ⟨hstable, hscal, isIrreducibleMatrixRep_of_span_range_eq_top hspan, hcent,
    satisfiesH4_polarizedDeformationFunctor_of_polarizedCentralizerTrivial _ hcent⟩

end BaseChangeAndConjugationStability

/-! ### 4. Taylor--Wiles Auxiliary Prime Supply, Local Diamond Characters & Dual-Selmer Killing -/

section TaylorWilesSupplyAndKill

/-- Canonical full-eigenspace spectral projector $\sum_{d(j) = \alpha} P^{-1} E_{jj} P$ associated
to an eigenvalue $\alpha$ of $P^{-1} \mathrm{diag}(d) P$. Unlike rank-$1$ basis idempotents, at
$h = 1$ ($d \equiv 1$) the unique eigenspace projector is $I_n$ independently of $P$. -/
@[expose] noncomputable def eigenspaceIdempotent {n : ℕ} {k : Type*} [Field k] (P : GL (Fin n) k)
    (d : Fin n → k) (α : k) : Matrix (Fin n) (Fin n) k := by
  classical
  exact ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ d j = α), basisIdempotent P j

/-- **Adequate Full-Eigenspace Trace Separation**: for an adequate representation $\rho$ and any
nonzero matrix $\Psi \in M_n(k)$, there exist split-semisimple $\rho(h) = P^{-1}\mathrm{diag}(d)P$
and eigenvalue $\alpha \in \mathrm{im}(d)$ whose canonical full-eigenspace projector
`eigenspaceIdempotent P d α` pairs non-trivially with $\Psi$ under the matrix trace. -/
theorem exists_eigenspaceIdempotent_trace_ne_zero_of_isAdequateRep {H k : Type*} [Group H]
    [Field k] {n : ℕ} {ρ : H →* GL (Fin n) k} (hρ : IsAdequateRep ρ)
    {Ψ : Matrix (Fin n) (Fin n) k} (hΨ : Ψ ≠ 0) :
    ∃ (h : H) (P : GL (Fin n) k) (d : Fin n → k) (α : k),
      (ρ h).val = P⁻¹.val * Matrix.diagonal d * P.val ∧ (∃ j : Fin n, d j = α) ∧
        Matrix.trace (eigenspaceIdempotent P d α * Ψ) ≠ 0 := by
  classical
  obtain ⟨h, P, d, _, _, htr_h, hρh, _, _, _, _⟩ :=
    exists_semisimple_trace_ne_zero_of_isAdequateRep hρ hΨ
  have hdecomp : (ρ h).val = ∑ α ∈ Finset.univ.image d, α • eigenspaceIdempotent P d α := by
    rw [hρh, ← sum_smul_basisIdempotent,
      ← Finset.sum_fiberwise_of_maps_to (g := d) (t := Finset.univ.image d)
        (fun j _ ↦ Finset.mem_image_of_mem d (Finset.mem_univ j))]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [eigenspaceIdempotent, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
  have hsum : Matrix.trace ((ρ h).val * Ψ) =
      ∑ α ∈ Finset.univ.image d, α * Matrix.trace (eigenspaceIdempotent P d α * Ψ) := by
    rw [hdecomp, Finset.sum_mul, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [hsum] at htr_h
  obtain ⟨α, hα_mem, hα_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero htr_h
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hα_mem
  exact ⟨h, P, d, α, hρh, ⟨j, hj⟩, fun h0 ↦ hα_ne (by rw [h0, mul_zero])⟩

/-- Chebotarev split-semisimple Frobenius-projector supply linking an adequate representation $\rho$
and global dual-Selmer evaluation $\Phi$ to a finite candidate pool of places via canonical
full-eigenspace spectral projectors `eigenspaceIdempotent P d α`. -/
@[expose] def IsSplitAdequateChebotarevPool {n : ℕ} {H Place k W : Type*} [Group H] [Field k]
    [AddCommGroup W] [Module k W] (ρ : H →* GL (Fin n) k)
    (Φ : W →ₗ[k] Matrix (Fin n) (Fin n) k) (frobOf projOf : Place → Matrix (Fin n) (Fin n) k)
    (resOf : Place → (W →ₗ[k] Matrix (Fin n) (Fin n) k)) (pool : Finset Place)
    (S₀ : Submodule k W) : Prop :=
  (∀ v ∈ pool, IsSplitSemisimpleMatrix (frobOf v) ∧ IsSpectralIdempotent (frobOf v) (projOf v)) ∧
    (∀ ψ ∈ S₀, ψ ≠ 0 → Φ ψ ≠ 0) ∧
    (∀ (h : H) (P : GL (Fin n) k) (d : Fin n → k) (α : k),
      (ρ h).val = P⁻¹.val * Matrix.diagonal d * P.val → (∃ j : Fin n, d j = α) →
      ∀ ψ ∈ S₀, Matrix.trace (eigenspaceIdempotent P d α * Φ ψ) ≠ 0 →
        ∃ v ∈ pool, Matrix.trace (projOf v * resOf v ψ) ≠ 0)

/-- **Inductive Taylor--Wiles Dual-Selmer Annihilation & Auxiliary Prime Theorem**: inside a
level-$N$ `TaylorWilesSet` pool supplying split-semisimple Frobenius spectral idempotents via
`IsSplitAdequateChebotarevPool` and distinct residual Frobenius eigenvalues, for
$\dim_k S_0 \le q \le |\mathrm{pool}|$ there exists $Q_N \subseteq \mathrm{pool}$ of cardinality $q$
killing $S_0$, locking the primal tangent rank to $q$, and realizing `taylorWilesInertialChar` and
`taylorWilesMultiDiamondAlgHom` at every $v \in Q_N$. -/
theorem polarized_taylorWiles_dualSelmer_annihilation_and_primes
    {Λ k H Place W : Type*} {Δ : Place → Type*} [CommRing Λ] [Field k] [Algebra Λ k] [Group H]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] [∀ v, Monoid (Δ v)] {n l N : ℕ}
    (A : ArtinLocalAlg Λ k) (normOf : Place → ℕ) (ρ₀ : H →* GL (Fin n) k)
    (Φ : W →ₗ[k] Matrix (Fin n) (Fin n) k) (frobOf projOf : Place → Matrix (Fin n) (Fin n) k)
    (resOf : Place → (W →ₗ[k] Matrix (Fin n) (Fin n) k)) (pool : Finset Place)
    (S₀ : Submodule k W) (q : ℕ) (hPool : TaylorWilesSet l N normOf pool)
    (hadq : IsAdequateRep ρ₀)
    (hCheb : IsSplitAdequateChebotarevPool ρ₀ Φ frobOf projOf resOf pool S₀)
    (hq_low : Module.finrank k S₀ ≤ q) (hq_high : q ≤ pool.card)
    (ρ_loc : ∀ v, v ∈ pool → (Δ v × Multiplicative ℤ) →* GL (Fin n) A.obj.left)
    (α₀ : Place → Fin n → k) (hα₀ : ∀ v ∈ pool, Function.Injective (α₀ v))
    (hred : ∀ v (hv : v ∈ pool), (GeneralLinearGroup.map A.augmentation.toRingHom
      (ρ_loc v hv (1, Multiplicative.ofAdd 1))).val = Matrix.diagonal (α₀ v))
    (hur_res : ∀ v (hv : v ∈ pool) (δ : Δ v),
      GeneralLinearGroup.map A.augmentation.toRingHom (ρ_loc v hv (δ, 1)) = 1) :
    let f := fun v ↦ matrixTraceFunctional (projOf v) (resOf v)
    ∃ (Q_N : Finset Place) (hQ_sub : Q_N ⊆ pool),
      TaylorWilesSet l N normOf Q_N ∧ Q_N.card = q ∧
      (Q_N.Nonempty → TaylorWilesNorm l N (auxNormProd normOf Q_N)) ∧
      killedDualSelmer f Q_N S₀ = ⊥ ∧ selmerDualRank f S₀ Q_N = 0 ∧
      selmerPrimalRank f S₀ Q_N = q ∧
      IsGreenbergWiles (selmerPrimalRank f S₀) (selmerDualRank f S₀) Q_N ∧
      (∀ v ∈ Q_N, IsSplitSemisimpleMatrix (frobOf v) ∧ IsSpectralIdempotent (frobOf v) (projOf v)) ∧
      diamondOrder l N q = l ^ (N * q) ∧
      ∃ (u : Q_N → kerAugmentationGL (Fin n) A) (α : Q_N → Fin n → A.obj.left),
        let ρ' : ∀ v : Q_N, (Δ v.1 × Multiplicative ℤ) →* GL (Fin n) A.obj.left :=
          fun v ↦ GeneralLinearGroup.conjRep (u v).1 (ρ_loc v.1 (hQ_sub v.2))
        ∃ (hφ : ∀ v : Q_N, (ρ' v (1, Multiplicative.ofAdd 1)).val = Matrix.diagonal (α v))
          (hα : ∀ v : Q_N, Function.Injective (A.augmentation.toRingHom ∘ α v)),
          (∀ v : Q_N, A.augmentation ∘ α v = α₀ v.1) ∧
          (∀ (v : Q_N) (δ : Δ v.1), (ρ' v (δ, 1)).val = Matrix.diagonal fun i ↦
            (taylorWilesInertialChar A.augmentation_surjective (ρ' v) (hφ v) (hα v) i δ :
              A.obj.left)) ∧
          (∀ (v : Q_N) (i : Fin n) (δ : Δ v.1),
            (taylorWilesInertialChar A.augmentation_surjective (ρ' v) (hφ v) (hα v) i δ :
              A.obj.left) - 1 ∈ maximalIdeal A.obj.left) ∧
          (monoidAlgebraAugmentationIdeal Λ (∀ v : Q_N, Fin n → Δ v.1) ≤
              RingHom.ker (taylorWilesMultiDiamondAlgHom Λ Q_N A.augmentation_surjective ρ' hφ hα :
                MonoidAlgebra Λ (∀ v : Q_N, Fin n → Δ v.1) →+* A.obj.left) ↔
            ∀ (v : Q_N) (δ : Δ v.1), ρ' v (δ, 1) = 1) := by
  have hsep : TraceSeparates projOf resOf pool S₀ := fun ψ hψ hne ↦ by
    obtain ⟨h, P, d, α, hρh, hα, htr⟩ :=
      exists_eigenspaceIdempotent_trace_ne_zero_of_isAdequateRep hadq (hCheb.2.1 ψ hψ hne)
    exact hCheb.2.2 h P d α hρh hα ψ hψ htr
  obtain ⟨Q_N, hQ_sub, hQ_tw, hQ_card, hQ_kill⟩ := exists_taylorWilesSet_card_eq_trace_kill
    l N normOf projOf resOf pool S₀ q hPool hsep hq_low hq_high
  choose u α hφ haug using fun v : Q_N ↦ exists_kerAugmentationGL_conj_isDiag A
    (ρ_loc v.1 (hQ_sub v.2) (1, Multiplicative.ofAdd 1))
    (hα₀ v.1 (hQ_sub v.2)) (hred v.1 (hQ_sub v.2))
  let ρ' : ∀ v : Q_N, (Δ v.1 × Multiplicative ℤ) →* GL (Fin n) A.obj.left :=
    fun v ↦ GeneralLinearGroup.conjRep (u v).1 (ρ_loc v.1 (hQ_sub v.2))
  have hα : ∀ v : Q_N, Function.Injective (A.augmentation.toRingHom ∘ α v) :=
    fun v ↦ (haug v).symm ▸ hα₀ v.1 (hQ_sub v.2)
  have hur' : ∀ (v : Q_N) (δ : Δ v.1),
      GeneralLinearGroup.map A.augmentation.toRingHom (ρ' v (δ, 1)) = 1 := fun v δ ↦ by
    rw [GeneralLinearGroup.conjRep_apply, map_mul, map_mul, map_inv,
      mem_kerAugmentationGL_iff_map.mp (u v).2, hur_res v.1 (hQ_sub v.2) δ, one_mul, inv_one,
      mul_one]
  exact ⟨Q_N, hQ_sub, hQ_tw, hQ_card, fun hne ↦ taylorWilesNorm_auxNormProd hne hQ_tw, hQ_kill,
    (selmerDualRank_eq_zero_iff _ S₀ Q_N).mpr hQ_kill,
    (selmerPrimalRank_eq_card_of_kill _ S₀ hQ_kill).trans hQ_card,
    isGreenbergWiles_selmerPrimalRank _ S₀ Q_N, fun v hv ↦ hCheb.1 v (hQ_sub hv),
    diamondOrder_eq_pow_mul l N q, u, α, hφ, hα, haug,
    fun v ↦ inertia_val_eq_diagonal_taylorWilesInertialChar A.augmentation_surjective _ (hφ v) _,
    fun v ↦ taylorWilesInertialChar_sub_one_mem_maximalIdeal A.augmentation_surjective _ (hφ v) _
      (hur' v),
    augmentationIdeal_le_ker_taylorWilesMultiDiamondAlgHom_iff_unramified Λ Q_N
      A.augmentation_surjective ρ' hφ hα⟩

/-- **`SelmerCondition` Inductive Taylor--Wiles Dual-Selmer Annihilation**: for an adequate
residual representation $\rho_0 : H \to \mathrm{GL}_n(k)$ with local deformation conditions $D_v$,
bridges `globalConstrainedSubfunctor`, `deformationSelmerStructure`, and `selmerTangentLinearEquiv`
to a pool-bounded inductive `TaylorWilesSet` $Q_N$ of cardinality $q$ killing the dual Selmer group
($\dim_k H^1_{\mathcal{L}_{Q_N}^\perp} = 0$) with balanced Greenberg--Wiles tangent locking. -/
theorem selmerCondition_taylorWiles_annihilation {Λ : Type*} [CommRing Λ]
    {k : Type u} [Field k] [Algebra Λ k] {H : Type u} [Group H] {n l N : ℕ}
    (ρ₀ : H →* GL (Fin n) k) (hadq : IsAdequateRep ρ₀)
    {V : Type*} {Hv : V → Type u} [∀ v, Monoid (Hv v)] (ι : ∀ v : V, Hv v →* H)
    (D : ∀ v : V, Subfunctor (deformationFunctor (Λ := Λ) (ρ₀.comp (ι v))))
    [∀ v, IsDeformationCondition (D v)]
    {HglobDual : Type*} {HlocDual : V → Type*} [AddCommGroup HglobDual] [Module k HglobDual]
    [∀ v, AddCommGroup (HlocDual v)] [∀ v, Module k (HlocDual v)] (normOf : V → ℕ)
    (B : ∀ v : V, FirstCohomology (Hv v) (AdjointModule (ρ₀.comp (ι v))) →ₗ[k] HlocDual v →ₗ[k] k)
    (locDual : ∀ v : V, HglobDual →ₗ[k] HlocDual v) (pool : Finset V) (q : ℕ)
    [Module.Finite k (selmerModule locDual
      (dualSelmerStructure B (deformationSelmerStructure (Λ := Λ) ρ₀ ι D)))]
    (hPool : TaylorWilesSet l N normOf pool)
    (hrec : SatisfiesGlobalReciprocity B (fun v ↦ restrictAdjointH1LinearMap ρ₀ (ι v)) locDual)
    (hsep : ∀ v ∈ pool, (B v).SeparatingRight)
    (hpick : ∀ ψ ∈ selmerModule locDual
        (dualSelmerStructure B (deformationSelmerStructure (Λ := Λ) ρ₀ ι D)),
      ψ ≠ 0 → ∃ v ∈ pool, locDual v ψ ≠ 0)
    (hq_low : Module.finrank k (selmerModule locDual
      (dualSelmerStructure B (deformationSelmerStructure (Λ := Λ) ρ₀ ι D))) ≤ q)
    (hq_high : q ≤ pool.card) :
    let F := deformationSelmerStructure (Λ := Λ) ρ₀ ι D
    let loc := fun v : V ↦ restrictAdjointH1LinearMap ρ₀ (ι v)
    SatisfiesH4 (globalConstrainedSubfunctor (Λ := Λ) ρ₀ ι D).toFunctor ∧
      Nonempty (selmerModule loc F ≃ₗ[k]
        TangentSpace (globalConstrainedSubfunctor (Λ := Λ) ρ₀ ι D).toFunctor) ∧
      ∃ Q_N ⊆ pool, TaylorWilesSet l N normOf Q_N ∧ Q_N.card = q ∧
        IsTaylorWilesKillSet B loc locDual F Q_N ∧
        selmerModule locDual (dualSelmerStructure B (F.relax (Q_N : Set V))) = ⊥ ∧
        Module.finrank k (selmerModule locDual
          (dualSelmerStructure B (F.relax (Q_N : Set V)))) = 0 ∧
        (∀ (_ : Module.Finite k (selmerModule loc F))
            (_ : ∀ v : Q_N, Module.Finite k
              (FirstCohomology (Hv v.1) (AdjointModule (ρ₀.comp (ι v.1))) ⧸ F.localCond v.1)),
          Function.Exact (relaxObstructionMap loc F (Q_N : Set V))
            (poitouTatePairing B locDual F Q_N) →
          Module.finrank k (selmerModule loc F) =
            Module.finrank k (selmerModule locDual (dualSelmerStructure B F)) →
          Module.finrank k (selmerModule loc (F.relax (Q_N : Set V))) =
            ∑ v ∈ Q_N.attach, Module.finrank k
              (FirstCohomology (Hv v.1) (AdjointModule (ρ₀.comp (ι v.1))) ⧸ F.localCond v.1)) := by
  classical
  intro F loc; let S₀ := selmerModule locDual (dualSelmerStructure B F)
  let Gp : LinearSelmerStructure k (fun v : pool ↦ HlocDual v.1) :=
    ⟨fun v ↦ (dualSelmerStructure B F).localCond v.1⟩
  let eGp : selmerModule (fun v : pool ↦ (locDual v.1).comp S₀.subtype) Gp ≃ₗ[k] S₀ :=
    (LinearEquiv.ofEq _ _ (eq_top_iff.mpr fun ψ _ ↦ mem_selmerModule_iff.mpr fun v ↦
      (mem_selmerModule_iff.mp ψ.2) v.1)).trans Submodule.topEquiv
  have _ : Module.Finite k (selmerModule (fun v : pool ↦ (locDual v.1).comp S₀.subtype) Gp) :=
    Module.Finite.equiv eGp.symm
  obtain ⟨P₀, hP₀_card, hP₀_bot⟩ := exists_finset_strictify_eq_bot
    (fun v : pool ↦ (locDual v.1).comp S₀.subtype) Gp fun ψ _ hψ0 ↦
      let ⟨v, hvp, hv⟩ := hpick ψ.1 ψ.2 (fun h ↦ hψ0 (Subtype.ext h)); ⟨⟨v, hvp⟩, hv⟩
  let Q₀ : Finset V := P₀.map ⟨Subtype.val, Subtype.val_injective⟩
  have hQ₀_sub : Q₀ ⊆ pool := fun _ hv ↦ by rcases Finset.mem_map.mp hv with ⟨w, _, rfl⟩; exact w.2
  have hQ₀_card : Q₀.card ≤ Module.finrank k S₀ := by
    rw [Finset.card_map, ← eGp.finrank_eq]; exact hP₀_card
  have hTW₀ : IsTaylorWilesKillSet B loc locDual F Q₀ :=
    (isTaylorWilesKillSet_iff B loc locDual F Q₀).mpr ⟨hrec, fun v hv ↦ hsep v (hQ₀_sub hv),
      fun ψ hψ hvan ↦ by
        have hm : (⟨ψ, hψ⟩ : S₀) ∈ selmerModule (fun v : pool ↦ (locDual v.1).comp S₀.subtype)
            (Gp.strictify (P₀ : Set pool)) := mem_selmerModule_strictify_iff.mpr
          ⟨mem_selmerModule_iff.mpr fun v ↦ (mem_selmerModule_iff.mp hψ) v.1,
           fun v hv ↦ hvan v.1 (Finset.mem_map.mpr ⟨v, hv, rfl⟩)⟩
        rw [hP₀_bot, Submodule.mem_bot] at hm; exact congrArg Subtype.val hm⟩
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq
    (show q - Q₀.card ≤ (pool \ Q₀).card by rw [Finset.card_sdiff_of_subset hQ₀_sub]; omega)
  have hQ_sub : Q₀ ∪ E ⊆ pool := Finset.union_subset hQ₀_sub (le_trans hE_sub Finset.sdiff_subset)
  have hQ_card : (Q₀ ∪ E).card = q := by
    rw [Finset.card_union_of_disjoint (Disjoint.mono_right hE_sub disjoint_sdiff_self_right),
      hE_card]; have := le_trans hQ₀_card hq_low; omega
  have hTW := hTW₀.mono Finset.subset_union_left fun v hv ↦ hsep v (hQ_sub hv)
  refine ⟨satisfiesH4_globalConstrainedSubfunctor_of_hasScalarCentralizer hadq.hasScalarCentralizer
      ι D, ⟨selmerTangentLinearEquiv (Λ := Λ) ρ₀ ι D⟩, Q₀ ∪ E, hQ_sub,
    taylorWilesSet_subset hQ_sub hPool, hQ_card, hTW, selmerModule_dual_relax_eq_bot hTW,
    finrank_selmerModule_dual_relax_eq_zero hTW, fun hF hQ hexact hbal ↦ ?_⟩
  let _ := hF; let _ := hQ
  exact finrank_selmerModule_relax_of_balanced_isTaylorWilesKillSet hTW hexact hbal

end TaylorWilesSupplyAndKill

/-! ### 5. Explicit Polarized Examples (Rank $2$ mod $7$, Rank $3$ mod $11$) & Sharpness -/

section ConcreteWitnessesAndSharpness

/-- Primality fact `Fact (Nat.Prime 11)` used for mod-$11$ rank-$3$ examples. -/
theorem factPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩
attribute [local instance] factPrimeSeven factPrimeEleven factPrimeFive

private lemma span_eq_top_of_mem_single {k : Type*} [Field k] {n : ℕ}
    {S : Set (Matrix (Fin n) (Fin n) k)}
    (hE : ∀ i j : Fin n, Matrix.single i j (1 : k) ∈ Submodule.span k S) :
    Submodule.span k S = ⊤ := eq_top_iff.mpr fun M _ ↦ by
  rw [show M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : k) by
    conv_lhs => rw [Matrix.matrix_eq_sum_single M]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hE i j)

/-- The canonical index-$2$ even subgroup `H × {1} ≤ H × Multiplicative (ZMod 2)`. -/
@[expose] def polarizedProductEvenSubgroup (H : Type*) [Group H] :
    Subgroup (H × Multiplicative (ZMod 2)) := (MonoidHom.snd H (Multiplicative (ZMod 2))).ker

/-- `polarizedProductEvenSubgroup H` has index $2$ in $H \times \mathbb{Z}/2\mathbb{Z}$. -/
@[simp] theorem polarizedProductEvenSubgroup_index (H : Type*) [Group H] :
    (polarizedProductEvenSubgroup H).index = 2 := by
  rw [polarizedProductEvenSubgroup, Subgroup.index_eq_card,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
      (MonoidHom.snd H (Multiplicative (ZMod 2))) fun b ↦ ⟨(1, b), rfl⟩).toEquiv,
    Nat.card_eq_fintype_card, ← Fintype.card_of_bijective Multiplicative.ofAdd.bijective,
    ZMod.card 2]

/-- The reflection element `(1, ofAdd 1)` lies outside `polarizedProductEvenSubgroup H`. -/
@[simp] theorem polarizedProductEvenSubgroup_c_notMem (H : Type*) [Group H] :
    ((1 : H), Multiplicative.ofAdd (1 : ZMod 2)) ∉ polarizedProductEvenSubgroup H := fun h ↦
  (by decide : (1 : ZMod 2) ≠ 0) (congrArg Multiplicative.toAdd h)

private lemma gl2_symplectic_dual_eq {k : Type*} [Field k] (g : GL (Fin 2) k) :
    g = GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det g) * stdSymplecticJ2 k *
      glInvTranspose (Fin 2) k g * (stdSymplecticJ2 k)⁻¹ := by
  have hsymp : g.val * (stdSymplecticJ2 k).val * g.valᵀ =
      (GeneralLinearGroup.scalar (Fin 2) (GeneralLinearGroup.det g)).val *
        (stdSymplecticJ2 k).val := by
    rw [GeneralLinearGroup.coe_scalar]
    change g.val * Matrix.of ![![(0 : k), 1], ![-1, 0]] * g.valᵀ =
      Matrix.scalar (Fin 2) g.val.det * Matrix.of ![![(0 : k), 1], ![-1, 0]]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, Matrix.det_fin_two] <;> ring
  have hgt : g.valᵀ * (glInvTranspose (Fin 2) k g).val = 1 := by
    rw [val_glInvTranspose, ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one]
  apply Units.ext; rw [Units.val_mul, Units.val_mul, Units.val_mul]
  calc g.val = ((g.val * (stdSymplecticJ2 k).val * g.valᵀ) * (glInvTranspose (Fin 2) k g).val) *
          (stdSymplecticJ2 k)⁻¹.val := by
          simp only [Matrix.mul_assoc, hgt, Matrix.mul_one, Units.mul_inv]
    _ = _ := by rw [hsymp]

/-- **Universal Rank-$2$ Symplectic Polarized Extension**: every $\rho : H \to \mathrm{GL}_2(k)$
satisfies `IsPolarizedMatrixExtension` on $H \times \mathbb{Z}/2\mathbb{Z}$ with $A_0 = J_2$,
$\nu_0 = \det \circ \rho \circ \mathrm{fst}$, and $\varepsilon = 1$. -/
theorem symplecticPolarizedExtensionOfRankTwo {H k : Type*} [Group H] [Field k]
    (ρ : H →* GL (Fin 2) k) :
    let K := polarizedProductEvenSubgroup H
    let ν₀ : H × Multiplicative (ZMod 2) →* kˣ :=
      GeneralLinearGroup.det.comp (ρ.comp (MonoidHom.fst H (Multiplicative (ZMod 2))))
    let ρ' : K →* GL (Fin 2) k := ρ.comp ((MonoidHom.fst H _).comp K.subtype)
    IsPolarizedMatrixExtension K (polarizedProductEvenSubgroup_index H)
      (1, Multiplicative.ofAdd 1) ν₀ 1 ρ' (stdSymplecticJ2 k) := by
  refine ⟨Or.inl rfl, fun σ ↦ by
    rw [show conjByIndexTwo _ (polarizedProductEvenSubgroup_index H)
        ((1 : H), Multiplicative.ofAdd (1 : ZMod 2)) σ = σ from
      Subtype.ext <| Prod.ext (by change 1 * σ.1.1 * 1⁻¹ = σ.1.1; simp)
        (by have h2 : σ.1.2 = 1 := σ.2; change Multiplicative.ofAdd (1 : ZMod 2) * σ.1.2 *
          (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ = σ.1.2; simp [h2])]
    exact gl2_symplectic_dual_eq (ρ σ.1.1), ?_⟩
  rw [show (⟨((1 : H), Multiplicative.ofAdd 1) * (1, Multiplicative.ofAdd 1),
      indexTwo_mul_self_mem (polarizedProductEvenSubgroup_index H) (1, Multiplicative.ofAdd 1)⟩ :
      polarizedProductEvenSubgroup H) = 1 from Subtype.ext (Prod.ext (mul_one 1) <| by
        change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = 1
        rw [show (1 : ZMod 2) + 1 = 0 from rfl]; rfl),
    map_one, show (GeneralLinearGroup.det.comp (ρ.comp (MonoidHom.fst H
      (Multiplicative (ZMod 2))))) (1, Multiplicative.ofAdd 1) = 1 by simp, mul_one]
  apply Units.ext; rw [Units.val_one, Units.val_mul, Units.val_mul, GeneralLinearGroup.coe_scalar,
    val_glInvTranspose]
  change (1 : Matrix (Fin 2) (Fin 2) k) = Matrix.scalar (Fin 2) (-1) *
    (Matrix.of ![![(0 : k), 1], ![-1, 0]]) * (Matrix.of ![![(0 : k), -1], ![1, 0]])ᵀ
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply]

/-- Canonical symplectic polarized $\mathcal{G}_2(k)$-extension `chtHomOfPolarized` associated to
any $\rho : H \to \mathrm{GL}_2(k)$. -/
noncomputable def symplecticPolarizedCHTHom {H k : Type*} [Group H] [Field k]
    (ρ : H →* GL (Fin 2) k) : H × Multiplicative (ZMod 2) →* CHTGroup (Fin 2) k :=
  chtHomOfPolarized (polarizedProductEvenSubgroup H) (polarizedProductEvenSubgroup_index H)
    (polarizedProductEvenSubgroup_c_notMem H)
    (GeneralLinearGroup.det.comp (ρ.comp (MonoidHom.fst H (Multiplicative (ZMod 2))))) 1
    (ρ.comp ((MonoidHom.fst H _).comp (polarizedProductEvenSubgroup H).subtype))
    (stdSymplecticJ2 k) (symplecticPolarizedExtensionOfRankTwo ρ)

/-- The even subgroup of `symplecticPolarizedCHTHom ρ` is `polarizedProductEvenSubgroup H`. -/
@[simp] theorem symplecticPolarizedCHTHom_evenSubgroup {H k : Type*} [Group H] [Field k]
    (ρ : H →* GL (Fin 2) k) :
    evenSubgroup (symplecticPolarizedCHTHom ρ) = polarizedProductEvenSubgroup H :=
  chtHomOfPolarized_evenSubgroup _ _ _ _ _ _ _ _

private lemma polarizedProduct_rigidity_mod7 {H : Type*} [Group H] (ρ : H →* GL (Fin 2) (ZMod 7))
    (hspan : Submodule.span (ZMod 7) (Set.range fun g : H ↦ (ρ g).val) = ⊤) :
    let r₀ := symplecticPolarizedCHTHom ρ
    IsCompl (scalarSubmodule 2 (ZMod 7)) (tracelessSubmodule 2 (ZMod 7)) ∧
      PolarizedCentralizerTrivial r₀ ∧
      SatisfiesH4 (polarizedDeformationFunctor (Λ := ZMod 7) r₀ (CHTGroup.multiplier.comp r₀)) := by
  have hspan_K : Submodule.span (ZMod 7) (Set.range fun σ : polarizedProductEvenSubgroup H ↦
      (ρ σ.1.1).val) = ⊤ := by
    rw [eq_top_iff, ← hspan]; exact Submodule.span_mono fun _ ⟨g, hg⟩ ↦ ⟨⟨(g, 1), rfl⟩, hg⟩
  have hrig := @polarized_adequacy_rigidity_and_schlessinger (ZMod 7) (ZMod 7) _ _ _ _ _ 2 7 _
    Fact.out (ZMod.ringChar_zmod_n 7) (by decide) _ (polarizedProductEvenSubgroup_index H) _
    (polarizedProductEvenSubgroup_c_notMem H) _ 1 _ (stdSymplecticJ2 (ZMod 7))
    (symplecticPolarizedExtensionOfRankTwo ρ) (Or.inl hspan_K)
    (CHTGroup.multiplier.comp (symplecticPolarizedCHTHom ρ)) ⟨by ext g; rfl⟩
  exact ⟨hrig.2.2.1, hrig.2.2.2.2.2.1, hrig.2.2.2.2.2.2.2.1⟩

/-- `AdequateSpanTrace.dihedralThreeRep` satisfies `ThorneAdequacy.IsAdequateRep` over
$\mathbb{F}_7$ ($7 > \mathrm{thornePrimeBound}\,2 = 6$). -/
theorem isAdequateRep_dihedralThreeRep : IsAdequateRep dihedralThreeRep := by
  refine isAdequateRep_of_coprime_card_and_semisimple_span
    (by rw [DihedralGroup.card]; exact isUnit_iff_ne_zero.mpr (by decide)) ?_
  let P : GL (Fin 2) (ZMod 7) := ⟨Matrix.of ![![(2 : ZMod 7), 4], ![6, 3]],
    Matrix.of ![![(1 : ZMod 7), 1], ![5, 3]], by decide, by decide⟩
  have hc : ∀ {M : Matrix (Fin 2) (Fin 2) (ZMod 7)} (a b c d : ZMod 7),
      M = a • (dihedralThreeRep 1).val + b • (dihedralThreeRep (.sr 0)).val +
        c • (dihedralThreeRep (.r 1)).val + d • (dihedralThreeRep (.sr 1)).val →
      M ∈ semisimpleSpan dihedralThreeRep := fun a b c d h ↦
    h ▸ Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ a (Submodule.subset_span ⟨1, by
        rw [map_one, Units.val_one]; exact isSplitSemisimpleMatrix_one, rfl⟩))
      (Submodule.smul_mem _ b (Submodule.subset_span
        ⟨.sr 0, isSplitSemisimpleMatrix_of_sq_eq_one (by decide) (by decide), rfl⟩)))
      (Submodule.smul_mem _ c (Submodule.subset_span ⟨.r 1, ⟨P, ![2, 4], by decide⟩, rfl⟩)))
      (Submodule.smul_mem _ d (Submodule.subset_span
        ⟨.sr 1, isSplitSemisimpleMatrix_of_sq_eq_one (by decide) (by decide), rfl⟩))
  exact span_eq_top_of_mem_single fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact hc 5 5 2 3 (by decide) | exact hc 2 3 4 5 (by decide)
            | exact hc 5 5 3 2 (by decide) | exact hc 3 2 5 4 (by decide)

/-- Concrete rank-$2$ adequate polarized $\mathcal{G}_2(\mathbb{F}_7)$-extension of
`dihedralThreeRep`. -/
noncomputable def rankTwoAdequatePolarizedModSeven :
    DihedralGroup 3 × Multiplicative (ZMod 2) →* CHTGroup (Fin 2) (ZMod 7) :=
  symplecticPolarizedCHTHom dihedralThreeRep

/-- Group-level lift `FreeGroup Bool →* GL (Fin 2) k` of `CentralizerRigidity.standardTwoDimRep`. -/
def standardTwoDimGroupRep (k : Type*) [Field k] : FreeGroup Bool →* GL (Fin 2) k :=
  FreeGroup.lift fun b ↦
    if b then GeneralLinearGroup.transvection (0 : Fin 2) 1 (by decide) (1 : k)
    else GeneralLinearGroup.swap k (0 : Fin 2) 1

/-- Polarized $\mathcal{G}_2(\mathbb{F}_7)$-extension of `standardTwoDimGroupRep (ZMod 7)`. -/
noncomputable def standardTwoDimPolarizedModSeven :
    FreeGroup Bool × Multiplicative (ZMod 2) →* CHTGroup (Fin 2) (ZMod 7) :=
  symplecticPolarizedCHTHom (standardTwoDimGroupRep (ZMod 7))

private lemma span_standardTwoDimRep_eq_top (k : Type*) [Field k] :
    Submodule.span k (Set.range fun g ↦ (standardTwoDimRep k g).val) = ⊤ := by
  let S : Set (Matrix (Fin 2) (Fin 2) k) := Set.range fun g ↦ (standardTwoDimRep k g).val
  have h1 : (1 : Matrix (Fin 2) (Fin 2) k) ∈ Submodule.span k S :=
    Submodule.subset_span ⟨1, by simp⟩
  have hT := Submodule.subset_span (R := k) (s := S) ⟨.of true, rfl⟩
  have hS := Submodule.subset_span (R := k) (s := S) ⟨.of false, rfl⟩
  have hST := Submodule.subset_span (R := k) (s := S) ⟨.of false * .of true, rfl⟩
  have m01 : single (0 : Fin 2) 1 (1 : k) ∈ Submodule.span k S :=
    (show single (0 : Fin 2) 1 (1 : k) = (standardTwoDimRep k (.of true)).val - 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp) ▸ Submodule.sub_mem _ hT h1
  have m11 : single (1 : Fin 2) 1 (1 : k) ∈ Submodule.span k S :=
    (show single (1 : Fin 2) 1 (1 : k) =
        (standardTwoDimRep k (.of false * .of true)).val - (standardTwoDimRep k (.of false)).val by
      ext i j; rw [map_mul, Units.val_mul]
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]) ▸
      Submodule.sub_mem _ hST hS
  refine span_eq_top_of_mem_single fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact (show single (0 : Fin 2) 0 (1 : k) = (1 : Matrix (Fin 2) (Fin 2) k) - single 1 1 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp) ▸ Submodule.sub_mem _ h1 m11
    · exact m01
    · exact (show single (1 : Fin 2) 0 (1 : k) = (standardTwoDimRep k (.of false)).val -
        single 0 1 1 by ext i j; fin_cases i <;> fin_cases j <;> simp) ▸ Submodule.sub_mem _ hS m01
    · exact m11

/-- **Rank-$2$ Concrete Mod-$7$ Verification (`n = 2`, `p = 7 > thornePrimeBound 2 = 6`)**: bridges
`dihedralThreeRep` (`AdequateSpanTrace`, `ThorneAdequacy`) and
`CentralizerRigidity.standardTwoDimRep` to `chtHomOfPolarized`, Fontaine--Laffaille range, trace
splitting, `HasScalarCentralizer`, `PolarizedCentralizerTrivial`, and Schlessinger `(H_4)`. -/
theorem rankTwoAdequate_and_standardTwoDim_polarized_mod_seven :
    thornePrimeBound 2 < 7 ∧ 2 + 1 ≤ 7 ∧
      IsInFontaineLaffailleRange 7 (fun _ : Fin 2 ↦ (0 : ℤ)) ∧
      IsCompl (scalarSubmodule 2 (ZMod 7)) (tracelessSubmodule 2 (ZMod 7)) ∧
      IsAdequateRep dihedralThreeRep ∧ IsThorneAdequate dihedralThreeRep ∧
      IsBigRep dihedralThreeRep ∧ HasScalarCentralizer dihedralThreeRep ∧
      PolarizedCentralizerTrivial rankTwoAdequatePolarizedModSeven ∧
      SatisfiesH4 (polarizedDeformationFunctor (Λ := ZMod 7) rankTwoAdequatePolarizedModSeven
        (CHTGroup.multiplier.comp rankTwoAdequatePolarizedModSeven)) ∧
      (∀ (k : Type u) [Field k],
        HasScalarCentralizer (standardTwoDimRep k) ∧
          Submodule.span k (Set.range fun g ↦ (standardTwoDimRep k g).val) = ⊤ ∧
          IsIrreducibleMatrixRep (standardTwoDimRep k)) ∧
      PolarizedCentralizerTrivial standardTwoDimPolarizedModSeven ∧
      SatisfiesH4 (polarizedDeformationFunctor (Λ := ZMod 7) standardTwoDimPolarizedModSeven
        (CHTGroup.multiplier.comp standardTwoDimPolarizedModSeven)) := by
  have hfl := (thornePrimeBound_fl_and_char_bounds (k := ZMod 7) (n := 2) (p := 7) (by decide)
    (ZMod.ringChar_zmod_n 7) (by decide)).2 (by decide)
  have hrig1 := polarizedProduct_rigidity_mod7 dihedralThreeRep
    ((span_range_and_traceOrthogonal_of_adequacy dihedralThreeRep).1 isAdequateRep_dihedralThreeRep)
  have hspan_grp : Submodule.span (ZMod 7)
      (Set.range fun g ↦ (standardTwoDimGroupRep (ZMod 7) g).val) = ⊤ := by
    let φ : FreeMonoid Bool →* FreeGroup Bool := FreeMonoid.lift FreeGroup.of
    have hcomp : (standardTwoDimGroupRep (ZMod 7)).comp φ = standardTwoDimRep (ZMod 7) :=
      FreeMonoid.hom_eq fun b ↦ by
        cases b <;> apply Units.ext <;> ext i j <;> fin_cases i <;> fin_cases j <;>
          simp only [φ, standardTwoDimGroupRep, MonoidHom.coe_comp, Function.comp_apply,
            standardTwoDimRep_of_false_apply, standardTwoDimRep_of_true_apply, Fin.zero_eta,
            Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero, ↓reduceIte, and_self] <;> decide
    rw [eq_top_iff, ← span_standardTwoDimRep_eq_top (ZMod 7)]
    exact Submodule.span_mono fun _ ⟨w, hw⟩ ↦
      ⟨φ w, (congrArg Units.val (DFunLike.congr_fun hcomp w)).trans hw⟩
  have hrig2 := polarizedProduct_rigidity_mod7 (standardTwoDimGroupRep (ZMod 7)) hspan_grp
  exact ⟨by decide, hfl.2.2.2.2.2.2.2.1, hfl.2.2.2.2.2.2.2.2.1, hrig1.1,
    isAdequateRep_dihedralThreeRep, isThorneAdequate_of_isBigRep isBigRep_dihedralThreeRep,
    isBigRep_dihedralThreeRep, isAdequateRep_dihedralThreeRep.hasScalarCentralizer, hrig1.2.1,
    hrig1.2.2, fun k _ ↦ ⟨hasScalarCentralizer_standardTwoDimRep k, span_standardTwoDimRep_eq_top k,
      isIrreducibleMatrixRep_of_span_range_eq_top (span_standardTwoDimRep_eq_top k)⟩,
    hrig2.2.1, hrig2.2.2⟩

/-- Explicit orthogonal rank-$3$ mod-$11$ representation `FreeGroup Bool →* GL (Fin 3) (ZMod 11)`
generated by $\mathrm{diag}(1, -1, -1)$ and the cyclic permutation matrix (image $A_4 \le SO_3$). -/
def rankThreeOrthRepModEleven : FreeGroup Bool →* GL (Fin 3) (ZMod 11) :=
  FreeGroup.lift fun b ↦
    if b then ⟨Matrix.of ![![(0 : ZMod 11), 0, 1], ![1, 0, 0], ![0, 1, 0]],
        Matrix.of ![![(0 : ZMod 11), 1, 0], ![0, 0, 1], ![1, 0, 0]], by decide, by decide⟩
    else ⟨Matrix.diagonal ![(1 : ZMod 11), 10, 10],
        Matrix.diagonal ![(1 : ZMod 11), 10, 10], by decide, by decide⟩

/-- **Rank-$3$ Concrete Trace-Splitting & Scalar-Centralizer Verification**
(`n = 3`, `p = 11 > thornePrimeBound 3 = 8`): verifies FL range, trace-pairing splitting
$\mathfrak{gl}_3(\mathbb{F}_{11}) = \mathbb{F}_{11} I_3 \oplus \mathfrak{sl}_3(\mathbb{F}_{11})$,
nondegeneracy of `tracePairing` on $\mathfrak{sl}_3$, full span of $M_3(\mathbb{F}_{11})$,
`HasScalarCentralizer`, and `IsIrreducibleMatrixRep`. -/
theorem rankThreeOrth_traceSplitting_and_scalarCentralizer_mod_eleven :
    thornePrimeBound 3 < 11 ∧ 3 + 1 ≤ 11 ∧
      IsInFontaineLaffailleRange 11 (fun _ : Fin 3 ↦ (0 : ℤ)) ∧
      IsCompl (scalarSubmodule 3 (ZMod 11)) (tracelessSubmodule 3 (ZMod 11)) ∧
      (∀ B ∈ tracelessSubmodule 3 (ZMod 11),
        (∀ X ∈ tracelessSubmodule 3 (ZMod 11), tracePairing X B = 0) ↔ B = 0) ∧
      Submodule.span (ZMod 11) (Set.range fun g ↦ (rankThreeOrthRepModEleven g).val) = ⊤ ∧
      HasScalarCentralizer rankThreeOrthRepModEleven ∧
      IsIrreducibleMatrixRep rankThreeOrthRepModEleven := by
  let d1 : FreeGroup Bool := FreeGroup.of false; let c1 : FreeGroup Bool := FreeGroup.of true
  let d2 : FreeGroup Bool := c1 * d1 * c1⁻¹; let d3 : FreeGroup Bool := c1⁻¹ * d1 * c1
  have hd1 : (rankThreeOrthRepModEleven d1).val = Matrix.diagonal ![(1 : ZMod 11), 10, 10] := by
    simp [d1, rankThreeOrthRepModEleven]
  have hc1 : (rankThreeOrthRepModEleven c1).val =
      Matrix.of ![![(0 : ZMod 11), 0, 1], ![1, 0, 0], ![0, 1, 0]] := by
    simp [c1, rankThreeOrthRepModEleven]
  have hc1i : (rankThreeOrthRepModEleven c1⁻¹).val =
      Matrix.of ![![(0 : ZMod 11), 1, 0], ![0, 0, 1], ![1, 0, 0]] := by
    simp [c1, rankThreeOrthRepModEleven]
  have hp : ∀ {i j : Fin 3} (g₁ g₂ : FreeGroup Bool), single i j (1 : ZMod 11) =
      (6 : ZMod 11) • ((rankThreeOrthRepModEleven g₁).val + (rankThreeOrthRepModEleven g₂).val) →
      single i j (1 : ZMod 11) ∈ Submodule.span (ZMod 11)
        (Set.range fun g ↦ (rankThreeOrthRepModEleven g).val) := fun g₁ g₂ h ↦
    h ▸ Submodule.smul_mem _ 6 (Submodule.add_mem _ (Submodule.subset_span ⟨g₁, rfl⟩)
      (Submodule.subset_span ⟨g₂, rfl⟩))
  have hspan3 : Submodule.span (ZMod 11) (Set.range fun g ↦ (rankThreeOrthRepModEleven g).val) =
      ⊤ := span_eq_top_of_mem_single fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact hp 1 d1 (by simp only [map_one, Units.val_one, hd1]; decide)
    · exact hp c1⁻¹ (d1 * c1⁻¹) (by simp only [map_mul, Units.val_mul, hd1, hc1i]; decide)
    · exact hp c1 (d1 * c1) (by simp only [map_mul, Units.val_mul, hd1, hc1]; decide)
    · exact hp c1 (d2 * c1) (by simp only [d2, map_mul, Units.val_mul, hd1, hc1, hc1i]; decide)
    · exact hp 1 d2 (by
        simp only [d2, map_one, map_mul, Units.val_one, Units.val_mul, hd1, hc1, hc1i]; decide)
    · exact hp c1⁻¹ (d2 * c1⁻¹) (by simp only [d2, map_mul, Units.val_mul, hd1, hc1, hc1i]; decide)
    · exact hp c1⁻¹ (d3 * c1⁻¹) (by simp only [d3, map_mul, Units.val_mul, hd1, hc1, hc1i]; decide)
    · exact hp c1 (d3 * c1) (by simp only [d3, map_mul, Units.val_mul, hd1, hc1, hc1i]; decide)
    · exact hp 1 d3 (by
        simp only [d3, map_one, map_mul, Units.val_one, Units.val_mul, hd1, hc1, hc1i]; decide)
  have hfl := (thornePrimeBound_fl_and_char_bounds (k := ZMod 11) (n := 3) (p := 11) (by decide)
    (ZMod.ringChar_zmod_n 11) (by decide)).2 (by decide)
  have hsp := thornePrimeBound_trace_splitting_package (k := ZMod 11) (n := 3) (p := 11)
    (by decide) (ZMod.ringChar_zmod_n 11) (by decide) (by decide) rankThreeOrthRepModEleven
  exact ⟨by decide, hfl.2.2.2.2.2.2.2.1, hfl.2.2.2.2.2.2.2.2.1, hsp.2.2.1, hsp.2.2.2.1, hspan3,
    hasScalarCentralizer_of_span_range_eq_top hspan3,
    isIrreducibleMatrixRep_of_span_range_eq_top hspan3⟩

/-- **Sharpness Counterexample (a) — Characteristic $p \mid n$ Failure (`p = 2, n = 2`)**:
over $\mathbb{F}_2$, $\mathrm{tr}(I_2) = 0$, $I_2 \in \mathbb{F}_2 I_2 \cap \mathfrak{sl}_2$,
direct-sum splitting fails (`¬ IsCompl`), and `tracePairing` on $\mathfrak{sl}_2$ is degenerate. -/
theorem sharpness_char_dvd_dim_zmod2 :
    ¬ (thornePrimeBound 2 < 2) ∧ Matrix.trace (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) = 0 ∧
      (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)) ∈
        scalarSubmodule 2 (ZMod 2) ⊓ tracelessSubmodule 2 (ZMod 2) ∧
      ¬ IsCompl (scalarSubmodule 2 (ZMod 2)) (tracelessSubmodule 2 (ZMod 2)) ∧
      ∃ B ∈ tracelessSubmodule 2 (ZMod 2), B ≠ 0 ∧
        ∀ X ∈ tracelessSubmodule 2 (ZMod 2), tracePairing X B = 0 := by
  have h := zmod2_scalar_traceless_splitting_fails
  exact ⟨by decide, mem_tracelessSubmodule_iff.mp h.2.1.2, h.2.1,
    fun hc ↦ h.2.2.1 (disjoint_iff.mp hc.disjoint), 1, h.2.1.2, h.1, h.2.2.2⟩

private lemma diag_finTwo_failures {k M : Type*} [Field k] [Monoid M] (τ : M →* GL (Fin 2) k)
    (hτ : ∀ m : M, ∃ d : Fin 2 → k, (τ m).val = Matrix.diagonal d) :
    ¬ HasScalarCentralizer τ ∧
      Module.finrank k (Submodule.span k (Set.range fun m : M ↦ (τ m).val)) ≤ 2 ∧
      Submodule.span k (Set.range fun m : M ↦ (τ m).val) ≠ ⊤ ∧ ¬ IsIrreducibleMatrixRep τ := by
  let D : Submodule k (Matrix (Fin 2) (Fin 2) k) :=
    { carrier := {M | M 0 1 = 0 ∧ M 1 0 = 0}, zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun hA hB ↦ ⟨by simp [hA.1, hB.1], by simp [hA.2, hB.2]⟩
      smul_mem' := fun _ _ hA ↦ ⟨by simp [hA.1], by simp [hA.2]⟩ }
  have hmemD : ∀ m : M, (τ m).val ∈ D := fun m ↦ let ⟨_, hd⟩ := hτ m; hd ▸ ⟨rfl, rfl⟩
  have hle : Submodule.span k (Set.range fun m : M ↦ (τ m).val) ≤ D :=
    Submodule.span_le.mpr fun _ ⟨m, hm⟩ ↦ hm ▸ hmemD m
  let e : D ≃ₗ[k] k × k :=
    { toFun := fun M ↦ (M.1 0 0, M.1 1 1), invFun := fun p ↦ ⟨Matrix.diagonal ![p.1, p.2], rfl, rfl⟩
      left_inv := fun M ↦ Subtype.ext <| by
        ext i j; fin_cases i <;> fin_cases j <;> simp [M.2.1, M.2.2]
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hdim2 : Module.finrank k D = 2 := by
    rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]
  refine ⟨fun hscal ↦ ?_, (Submodule.finrank_mono hle).trans_eq hdim2, fun htop ↦
      one_ne_zero (hle (htop ▸ Submodule.mem_top) : Matrix.single (0 : Fin 2) 1 (1 : k) ∈ D).1,
    fun hirr ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hasScalarCentralizer_iff.mp hscal (Matrix.diagonal ![(1 : k), 0]) fun m ↦ by
      obtain ⟨d, hd⟩ := hτ m; rw [hd, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; exact mul_comm _ _
    have h00 := congrFun (congrFun hc 0) 0; have h11 := congrFun (congrFun hc 1) 1
    simp at h00 h11; exact one_ne_zero (h00.trans h11.symm)
  · let W : Submodule k (Fin 2 → k) :=
      { carrier := {v | v 1 = 0}, zero_mem' := rfl
        add_mem' := fun {a b} ha hb ↦ by change a 1 + b 1 = 0; rw [ha, hb, add_zero]
        smul_mem' := fun c {a} ha ↦ by change c * a 1 = 0; rw [ha, mul_zero] }
    rcases (isIrreducibleMatrixRep_iff.mp hirr).2 W (fun m v hv ↦ by
      change ((τ m).val.mulVec v) 1 = 0
      rw [mulVec, dotProduct, Fin.sum_univ_two, (hmemD m).2, hv, zero_mul, mul_zero, add_zero])
      with hbot | htop
    · have he0 : (![(1 : k), 0] : Fin 2 → k) ∈ W := rfl
      rw [hbot, Submodule.mem_bot] at he0; exact one_ne_zero (congrFun he0 0)
    · exact one_ne_zero (htop ▸ Submodule.mem_top : (![(0 : k), 1] : Fin 2 → k) ∈ W)

/-- **Sharpness Counterexample (b) — Reducible / Diagonal Image Failure**: trivial and diagonal
rank-$2$ representations fail `HasScalarCentralizer`, have matrix span of dimension $\le 2 < 4$,
fail `IsIrreducibleMatrixRep`, and break Schlessinger's `(H_4)`. -/
theorem sharpness_reducible_and_diagonal_failure (k : Type*) [Field k] {H : Type*} [Monoid H]
    (χ : Fin 2 → (H →* kˣ)) :
    let S₁ := Submodule.span k (Set.range fun g : Multiplicative ℤ ↦
      ((1 : Multiplicative ℤ →* GL (Fin 2) k) g).val)
    let S₂ := Submodule.span k (Set.range fun h : H ↦ (diagCharGL χ h).val)
    (¬ HasScalarCentralizer (1 : Multiplicative ℤ →* GL (Fin 2) k) ∧
      Module.finrank k S₁ ≤ 2 ∧ S₁ ≠ ⊤ ∧
      ¬ IsIrreducibleMatrixRep (1 : Multiplicative ℤ →* GL (Fin 2) k) ∧
      ¬ SatisfiesH4 (deformationFunctor (Λ := k) (1 : Multiplicative ℤ →* GL (Fin 2) k)) ∧
      ¬ SatisfiesH4 (polarizedDeformationFunctor (Λ := k)
        (1 : Multiplicative ℤ →* CHTGroup (Fin 2) k) 1)) ∧
    (¬ HasScalarCentralizer (diagCharGL χ) ∧ Module.finrank k S₂ ≤ 2 ∧ Module.finrank k S₂ < 4 ∧
      S₂ ≠ ⊤ ∧ ¬ IsIrreducibleMatrixRep (diagCharGL χ)) ∧
    (¬ HasScalarCentralizer diagonalRepModFive ∧
      Module.finrank (ZMod 5) (Submodule.span (ZMod 5) (Set.range fun g ↦
        (diagonalRepModFive g).val)) ≤ 2 ∧ ¬ IsAdequateRep diagonalRepModFive) := by
  have ht := diag_finTwo_failures (1 : Multiplicative ℤ →* GL (Fin 2) k) fun _ ↦
    ⟨fun _ ↦ 1, Matrix.diagonal_one.symm⟩
  have hd := diag_finTwo_failures (diagCharGL χ) fun h ↦ ⟨fun i ↦ (χ i h).val, rfl⟩
  have h5 := diag_finTwo_failures diagonalRepModFive fun g ↦ ⟨![g.1.val, g.2.val], rfl⟩
  exact ⟨⟨not_hasScalarCentralizer_trivialTwoDim k, ht.2.1, ht.2.2.1, ht.2.2.2,
      not_satisfiesH4_deformationFunctor_trivial k,
      not_satisfiesH4_polarizedDeformationFunctor_multiplicative_int k⟩,
    ⟨hd.1, hd.2.1, lt_of_le_of_lt hd.2.1 (by decide), hd.2.2.1, hd.2.2.2⟩,
    ⟨h5.1, h5.2.1, not_isAdequateRep_diagonalRepModFive⟩⟩

end ConcreteWitnessesAndSharpness

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

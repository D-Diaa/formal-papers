/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.EulerSystems.Kato.SemistableAbelianReduction.GrothendieckMonodromyInertia
public import PaperLib.NumberTheory.EulerSystems.Kato.SemistableAbelianReduction.PotentiallySemistableBaseChange
public import PaperLib.NumberTheory.EulerSystems.Kato.SemistableAbelianReduction.RaynaudSemistableCriterion

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Semistable Abelian Reduction, Grothendieck Monodromy, and Fontaine–Saito–Carayol Theory

Root unification module integrating Grothendieck's $\ell$-adic monodromy theorem
(`GrothendieckMonodromyInertia`), Raynaud's semistable reduction criterion and the
Néron–Ogg–Shafarevich / Serre–Tate criteria (`RaynaudSemistableCriterion`), and Fontaine's
$D_{\mathrm{pst}}$ finite-base-change invariance together with Saito–Carayol four-regime
compatibility (`PotentiallySemistableBaseChange`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Master Unification API (`MasterUnification`)**:
   - `semistable_abelian_reduction_master`: unifies Grothendieck's $\ell$-adic monodromy theorem,
     Raynaud's semistable reduction over $K(A[m])$ ($m \ge 3$ coprime to $p$), Néron–Ogg–Shafarevich
     good reduction, and Serre–Tate potentially good reduction.
   - `fontaine_saito_carayol_master`: unifies Fontaine's $D_{\mathrm{pst}}$ base-change invariance,
     finite-order Weil–Deligne inertia action, unramified Galois descent, and Saito–Carayol
     four-regime mutual exclusivity and characterization.
2. **Closed $0$-Binder Ground Realizations at $p = 3$ and $p = 5$ (`ClosedGroundRealizations`)**:
   - **Regime 1 (Good Reduction)** (`good_reduction_p3_p5_realization`): ordinary and supersingular
     crystalline realizations at $p = 3, 5$ with Saito compatibility, Kodaira $\mathrm{I}_0$, and
     Bloch–Kato $H^1_f$ duality.
   - **Regime 2 (Steinberg / Multiplicative Reduction)**
     (`steinberg_multiplicative_p3_p5_realization`): explicit $2$-adic monodromy $N \ne 0$
     with $N^2 = 0$, $\Phi_p N = p N \Phi_p$, rank-$1$ filtration, twisted Steinberg
     $\mathrm{Sp}(2)$ at $p = 3, 5$ with conductor $1$ and exact Euler factors, Kodaira
     $\mathrm{I}_1$ / $\mathrm{I}_2$, and split Steinberg Bloch–Kato duality.
   - **Regime 3 (Potentially Good Ramified Principal Series)**
     (`potentiallyGood_principalSeries_p3_p5_realization`): tame and wild finite abelian inertia
     characters over $\mathbb{Q}_3$ and $\mathbb{Q}_5$, exact character conductors $1, 2, 4$,
     finite base change to good reduction, and Raynaud $m = 2$ sharpness on
     $E : y^2 = x^3 - 25 x$ (Kodaira $\mathrm{I}_0^*$ at $p = 5$).
   - **Regime 4 (Potentially Good Supercuspidal & Fontaine $D_{\mathrm{pst}}$ Base Change)**
     (`potentiallyGood_supercuspidal_p3_p5_realization`): explicit $D_4$-type irreducible
     supercuspidal over $\mathbb{Q}_3$ and $S_3$-type irreducible supercuspidal over $\mathbb{Q}_5$
     with $N = 0$, $D_{\mathrm{pst}}(V)^{I_p} = 0$, $P_V = 1$, tame conductor $2$, finite base
     change to good reduction, and a closed $0$-binder Fontaine $D_{\mathrm{pst}}$ base-change
     realization over `QuadRatSqrtTwo`.

## Main results

* `semistable_abelian_reduction_master`, `fontaine_saito_carayol_master`,
  `good_reduction_p3_p5_realization`, `steinberg_multiplicative_p3_p5_realization`,
  `potentiallyGood_principalSeries_p3_p5_realization`,
  `potentiallyGood_supercuspidal_p3_p5_realization`.

## References

* A. Grothendieck, *Modèles de Néron et monodromie*, SGA 7 I, Exposé IX, LNM **288**, Springer
  (1972), 313–523.
* J.-P. Serre and J. Tate, *Good reduction of abelian varieties*, Ann. of Math. (2) **88** (1968),
  492–517.
* J.-M. Fontaine, *Représentations $\ell$-adiques potentiellement semi-stables*, Astérisque
  **223** (1994), 321–347.
* T. Saito, *Modular forms and $p$-adic Hodge theory*, Invent. Math. **129** (1997), 607–620.
* H. Carayol, *Sur les représentations $\ell$-adiques associées aux formes modulaires de Hilbert*,
  Ann. Sci. ÉNS (4) **19** (1986), 409–468.

## Tags

semistable reduction, Grothendieck monodromy, Raynaud criterion, Néron-Ogg-Shafarevich,
Serre-Tate, Fontaine Dpst, Saito-Carayol, principal series, supercuspidal
-/

public noncomputable section

open scoped TensorProduct
open Polynomial
open PaperLib.NumberTheory.EllipticCurve.KodairaNeronReduction
open PaperLib.NumberTheory.GaloisRepresentation.WeilDeligneRep
open PaperLib.NumberTheory.EulerSystems.Kato.UnconditionalFontaineSaito
open PaperLib.FontaineTheory.UnramifiedGaloisDescent
open NumberTheory.EulerSystems.HeckeFrobCharpol
open NumberTheory.GaloisRepresentations.TameMonodromyPair

namespace PaperLib.NumberTheory.EulerSystems.Kato.SemistableAbelianReduction

/-! ### 1. Master Unification API -/

section MasterUnification

/-- **Master Semistable Abelian Reduction Theorem (Grothendieck–Raynaud–Serre–Tate)**:
for any prime $\ell$, residue cardinality $q \ge 2$, integral $\ell$-adic representation
$\rho : G \to^* \mathrm{GL}_n(\mathbb{Z}_\ell)$ satisfying Grothendieck's monodromy hypotheses
with $I$-commuting monodromy $N$ ($N^2 = 0$ in the abelian-variety regime, e.g. $n = 2$), there
exist an open finite-index normal inertia subgroup $I' \le I$ and a unique nilpotent monodromy
operator $N \in M_n(\mathbb{Q}_\ell)$ such that:
1. **Grothendieck monodromy**: unipotent exponential action on $I'$ and Frobenius conjugation
   $\Phi N = q N \Phi$ ($\Phi^{-1} N = q^{-1} N \Phi^{-1}$);
2. **Raynaud semistable reduction**: for every $r \ge 1$ with $\ell^r \ge 3$ (hence for every
   Raynaud level $m \ge 3$ coprime to $p$ via `exists_prime_pow_ge_three_dvd`), if $N^2 = 0$ and
   $\rho(I)$ commutes with $N$, then $I_{K(A[\ell^r])} = I \cap \ker(\rho \bmod \ell^r)$ satisfies
   $(\rho_{\mathbb{Q}}(\sigma) - 1)^2 = 0$ and $\rho_{\mathbb{Q}}(\sigma) = 1 + t_\ell(\sigma) N$;
3. **Néron–Ogg–Shafarevich good reduction**: `IsUnramifiedOn I ρ` $\iff$
   `inertiaFixedSubspace I ρ = ⊤` $\iff$ `HasSemistableInertia I ρ ∧ N = 0`;
4. **Serre–Tate potentially good reduction**: `HasPotentiallyGoodInertia I ρ` $\iff$
   finite inertia image $\rho(I)$ $\iff$ $N = 0$ $\iff$ unramified over $K(A[\ell^r])$ for all
   $\ell^r \ge 3$. -/
theorem semistable_abelian_reduction_master {ℓ n q : ℕ} [Fact ℓ.Prime] (hq : 2 ≤ q)
    {G : Type*} [Group G] (I : Subgroup G) [I.Normal] (frob : G)
    (t_ℓ : I →* Multiplicative ℤ_[ℓ])
    (ht_frob : ∀ σ : I,
      Multiplicative.toAdd (t_ℓ ⟨frob * σ.1 * frob⁻¹, ‹I.Normal›.conj_mem σ.1 σ.2 frob⟩) =
        (q : ℤ_[ℓ]) * Multiplicative.toAdd (t_ℓ σ))
    (s : Multiplicative ℤ_[ℓ] →* I) (hs : ∀ x, t_ℓ (s x) = x)
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℤ_[ℓ])
    (hpro : ∀ σ : I, t_ℓ σ = 1 →
      ∀ r : ℕ, ∃ d : ℕ, Nat.Coprime d ℓ ∧ ρ σ.1 ^ d ∈ congruenceSubgroup ℓ n r)
    (hcont : Continuous fun x : ℤ_[ℓ] ↦ (ρ (s (Multiplicative.ofAdd x)).1).val) :
    ∃ (I' : Subgroup G) (_ : I' ≤ I) (_ : (I'.subgroupOf I).Normal)
      (_ : (I'.subgroupOf I).FiniteIndex) (N : Matrix (Fin n) (Fin n) ℚ_[ℓ]),
      N ^ n = 0 ∧
      padicIntMatToPadic (ρ frob).val * N = (q : ℚ_[ℓ]) • (N * padicIntMatToPadic (ρ frob).val) ∧
      (N ^ 2 = 0 →
        (∀ σ ∈ I, padicIntMatToPadic (ρ σ).val * N = N * padicIntMatToPadic (ρ σ).val) →
        ∀ r : ℕ, 3 ≤ ℓ ^ r →
          HasSemistableInertia (I ⊓ torsionKernel ρ r) ρ ∧
          ∀ (σ : G) (hσ : σ ∈ I ⊓ torsionKernel ρ r),
            padicIntMatToPadic (ρ σ).val =
              1 + ((Multiplicative.toAdd (t_ℓ ⟨σ, hσ.1⟩) : ℤ_[ℓ]) : ℚ_[ℓ]) • N) ∧
      (IsUnramifiedOn I ρ ↔ inertiaFixedSubspace I ρ = ⊤) ∧
      (IsUnramifiedOn I ρ ↔ HasSemistableInertia I ρ ∧ N = 0) ∧
      (HasPotentiallyGoodInertia I ρ ↔ N = 0) ∧
      (Set.Finite (Set.range fun σ : I ↦ ρ σ.1) ↔ N = 0) := by
  obtain ⟨I', hI', hI'_norm, hI'_fin, N, hNn, hexp_unip, hfrob_eq, _, _, _⟩ :=
    grothendieck_ell_adic_monodromy hq I frob t_ℓ ht_frob s hs ρ hpro hcont
  have hexp : ∀ (σ : G) (hσ : σ ∈ I'),
      padicIntMatToPadic (ρ σ).val =
        nilpotentMatrixExp n
          (((Multiplicative.toAdd (t_ℓ ⟨σ, hI' hσ⟩) : ℤ_[ℓ]) : ℚ_[ℓ]) • N) :=
    fun σ hσ ↦ (hexp_unip σ hσ).1
  have hnos := neron_ogg_shafarevich_good_reduction_criterion I I' hI' ρ t_ℓ s hs N hNn hexp
  have hst := serre_tate_potentially_good_reduction_criterion I I' hI' ρ t_ℓ s hs N hNn hexp
  refine ⟨I', hI', hI'_norm, hI'_fin, N, hNn, hfrob_eq, ?_, hnos.1, hnos.2.2, ?_, hst.2.2.1⟩
  · intro hN2 hcomm r h3
    have hray := raynaud_semistable_reduction_criterion h3 I I' hI' ρ t_ℓ N hN2 hcomm hexp
    exact ⟨hray.2.2.1, hray.2.2.2⟩
  · exact hst.1.trans (hst.2.1.trans hst.2.2.1)

/-- **Master Fontaine–Saito–Carayol Unification Theorem**:
unifies Fontaine's $D_{\mathrm{pst}}$ finite-base-change invariance and finite-order inertia
action with the Saito–Carayol four-regime mutual exclusivity and complete classification for any
$2$-dimensional Weil–Deligne representation. -/
theorem fontaine_saito_carayol_master
    {G F B V : Type*} [Group G] [Field F] [Field B] [Algebra F B]
    [MulSemiringAction G B] [SMulCommClass G F B]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) (H : Subgroup G) [H.Normal] [H.FiniteIndex]
    (hadm : PadicHodge.IsPeriodAdmissible (G := H) B (repRestrict ρ H))
    (I_G : Subgroup G)
    (hI_fix : ∀ σ ∈ I_G, ∀ c ∈ PadicHodge.periodFixedField H F B, σ • c = c)
    {K W U : Type*} [Field K] [Group W] {ν : W →* Kˣ}
    [AddCommGroup U] [Module K U] [FiniteDimensional K U] (hdimU : Module.finrank K U = 2)
    (R : WDRep K ν U) (I_W : Subgroup W) [I_W.Normal] (F_ram : RamificationFiltration I_W)
    (frob : W) :
    (Module.finrank (finiteIndexFixedField G F B) (fontaineDpst B ρ) = Module.finrank F V ∧
        ∀ σ : I_G, (dpstInertiaAction B (ρ := ρ) I_G hI_fix σ) ^ (H.subgroupOf I_G).index = 1) ∧
      (¬ (IsGoodReductionWDRep R I_W ∧ IsSteinbergWDRep R I_W) ∧
        ¬ (IsGoodReductionWDRep R I_W ∧ IsPotentiallyGoodPrincipalSeriesWDRep R I_W) ∧
        ¬ (IsGoodReductionWDRep R I_W ∧ IsPotentiallyGoodSupercuspidalWDRep R I_W) ∧
        ¬ (IsSteinbergWDRep R I_W ∧ IsPotentiallyGoodPrincipalSeriesWDRep R I_W) ∧
        ¬ (IsSteinbergWDRep R I_W ∧ IsPotentiallyGoodSupercuspidalWDRep R I_W) ∧
        ¬ (IsPotentiallyGoodPrincipalSeriesWDRep R I_W ∧
          IsPotentiallyGoodSupercuspidalWDRep R I_W)) ∧
      ((IsGoodReductionWDRep R I_W → R.wdArtinConductor F_ram = 0) ∧
        (IsSteinbergWDRep R I_W →
          R.monodromy * R.monodromy = 0 ∧ R.wdArtinConductor F_ram = 1) ∧
        (IsPotentiallyGoodPrincipalSeriesWDRep R I_W →
          R.monodromy = 0 ∧ ¬ IsIrreducibleWDRep R) ∧
        (IsPotentiallyGoodSupercuspidalWDRep R I_W →
          R.monodromy = 0 ∧ R.inertiaFixed I_W = ⊥ ∧
            R.localEulerPoly I_W frob = 1 ∧ 2 ≤ R.wdArtinConductor F_ram)) := by
  have hdpst := fontaineDpst_baseChange_equiv B H hadm
  have hact := dpstInertiaAction_finiteOrder (ρ := ρ) B I_G hI_fix
  have hexcl := saito_carayol_four_regime_exclusivity R I_W
  have hchar := saito_carayol_four_regime_characterization hdimU R I_W F_ram frob
  exact ⟨⟨hdpst.2.1, hact.2.1⟩, hexcl,
    ⟨fun h ↦ (hchar.1 h).2.2.2.1,
      fun h ↦ ⟨(hchar.2.1 h).1, (hchar.2.1 h).2.2.2.2.2.2.1⟩,
      fun h ↦ ⟨(hchar.2.2.1 h).1, (hchar.2.2.1 h).2.1⟩,
      fun h ↦ ⟨(hchar.2.2.2 h).1, (hchar.2.2.2 h).2.2.1,
        (hchar.2.2.2 h).2.2.2.1, (hchar.2.2.2 h).2.2.2.2.2.1⟩⟩⟩

end MasterUnification

/-! ### 2. Closed $0$-Binder Ground Realizations at $p = 3$ and $p = 5$ (All Four Regimes) -/

section ClosedGroundRealizations

/-! #### Explicit Dihedral Matrix & Character Realizations -/

/-- Order-$2$ quadratic inertia character on `DihedralWeilGroup 2`: $(a, b) \mapsto (-1)^b$. -/
@[expose] def quadInertiaChar (K : Type*) [Field K] : DihedralWeilGroup 2 →* Kˣ where
  toFun x := if x.inertia.val = 0 then 1 else -1
  map_one' := rfl
  map_mul' x y := by
    have hsign : dihedralSign 2 x.frobExp = 1 := dihedralSign_two x.frobExp
    change (if (x.inertia + dihedralSign 2 x.frobExp * y.inertia).val = 0 then (1 : Kˣ) else -1) =
      (if x.inertia.val = 0 then (1 : Kˣ) else -1) *
        (if y.inertia.val = 0 then (1 : Kˣ) else -1)
    rw [hsign, one_mul]
    have hadd : ∀ a b : ZMod (2 : ℕ+),
        ((a + b).val = 0) ↔ ((a.val = 0 ∧ b.val = 0) ∨ (a.val ≠ 0 ∧ b.val ≠ 0)) := by decide
    by_cases hx : x.inertia.val = 0 <;> by_cases hy : y.inertia.val = 0
    · have hxy : (x.inertia + y.inertia).val = 0 := (hadd _ _).mpr (Or.inl ⟨hx, hy⟩)
      simp only [hx, hy, hxy, ↓reduceIte, mul_one]
    · have hxy : (x.inertia + y.inertia).val ≠ 0 := by
        intro h; rcases (hadd _ _).mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hy h2
        · exact h1 hx
      simp only [hx, hy, hxy, ↓reduceIte, one_mul]
    · have hxy : (x.inertia + y.inertia).val ≠ 0 := by
        intro h; rcases (hadd _ _).mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hx h1
        · exact h2 hy
      simp only [hx, hy, hxy, ↓reduceIte, mul_one]
    · have hxy : (x.inertia + y.inertia).val = 0 := (hadd _ _).mpr (Or.inr ⟨hx, hy⟩)
      simp only [hx, hy, hxy, ↓reduceIte, mul_neg, mul_one, neg_neg]

private def rot4Gen (K : Type*) [Field K] : Matrix (Fin 2) (Fin 2) K := !![0, -1; 1, 0]

private lemma rot4Gen_pow_four (K : Type*) [Field K] : rot4Gen K ^ 4 = 1 := by
  have h2 : rot4Gen K * rot4Gen K = !![-1, 0; 0, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot4Gen, Matrix.mul_apply, Fin.sum_univ_two]
  have h4 : rot4Gen K ^ 4 = (rot4Gen K * rot4Gen K) * (rot4Gen K * rot4Gen K) := by
    simp [pow_succ, mul_assoc]
  rw [h4, h2]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private def rot4Mat (K : Type*) [Field K] (b : ZMod (4 : ℕ+)) : Matrix (Fin 2) (Fin 2) K :=
  rot4Gen K ^ b.val

private lemma rot4Mat_zero (K : Type*) [Field K] : rot4Mat K 0 = 1 := by
  have hv : (0 : ZMod (4 : ℕ+)).val = 0 := rfl
  rw [rot4Mat, hv, pow_zero]

private lemma rot4Mat_one (K : Type*) [Field K] : rot4Mat K 1 = !![0, -1; 1, 0] := by
  have hv : (1 : ZMod (4 : ℕ+)).val = 1 := rfl
  rw [rot4Mat, hv, pow_one, rot4Gen]

private lemma rot4Mat_add (K : Type*) [Field K] (b₁ b₂ : ZMod (4 : ℕ+)) :
    rot4Mat K (b₁ + b₂) = rot4Mat K b₁ * rot4Mat K b₂ := by
  simp only [rot4Mat, ← pow_add]
  have hdiv := Nat.div_add_mod (b₁.val + b₂.val) 4
  have hval : (b₁ + b₂).val = (b₁.val + b₂.val) % 4 := by revert b₁ b₂; decide
  rw [hval]
  calc rot4Gen K ^ ((b₁.val + b₂.val) % 4)
      = (rot4Gen K ^ 4) ^ ((b₁.val + b₂.val) / 4) * rot4Gen K ^ ((b₁.val + b₂.val) % 4) := by
        rw [rot4Gen_pow_four, one_pow, one_mul]
    _ = rot4Gen K ^ (4 * ((b₁.val + b₂.val) / 4) + (b₁.val + b₂.val) % 4) := by
        rw [← pow_mul, ← pow_add]
    _ = rot4Gen K ^ (b₁.val + b₂.val) := by rw [hdiv]

private def reflMat (K : Type*) [Field K] (a : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  if Even a then 1 else !![1, 0; 0, -1]

private lemma reflMat_zero (K : Type*) [Field K] : reflMat K 0 = 1 := by simp [reflMat]

private lemma reflMat_add (K : Type*) [Field K] (a₁ a₂ : ℤ) :
    reflMat K (a₁ + a₂) = reflMat K a₁ * reflMat K a₂ := by
  unfold reflMat
  by_cases h₁ : Even a₁ <;> by_cases h₂ : Even a₂
  · simp [h₁, h₂, Int.even_add]
  · simp [h₁, h₂, Int.even_add]
  · simp [h₁, h₂, Int.even_add]
  · simp only [h₁, h₂, Int.even_add, ↓reduceIte, iff_self]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma reflMat_mul_rot4Mat (K : Type*) [Field K] (a : ℤ) (b : ZMod (4 : ℕ+)) :
    reflMat K a * rot4Mat K b = rot4Mat K (dihedralSign 4 a * b) * reflMat K a := by
  unfold reflMat
  by_cases ha : Even a
  · rw [dihedralSign_even 4 ha, one_mul]; simp only [ha, ↓reduceIte, one_mul, mul_one]
  · rw [dihedralSign_odd 4 ha, neg_one_mul]; simp only [ha, ↓reduceIte]
    have hcomm : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) K) * rot4Gen K =
        rot4Gen K ^ 3 * !![1, 0; 0, -1] := by
      have h3 : rot4Gen K ^ 3 = !![0, 1; -1, 0] := by
        have h2 : rot4Gen K * rot4Gen K = !![-1, 0; 0, -1] := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp [rot4Gen, Matrix.mul_apply, Fin.sum_univ_two]
        change rot4Gen K ^ 2 * rot4Gen K = _
        rw [sq, h2]
        ext i j; fin_cases i <;> fin_cases j <;> simp [rot4Gen, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h3]
      ext i j; fin_cases i <;> fin_cases j <;> simp [rot4Gen, Matrix.mul_apply, Fin.sum_univ_two]
    have hpow : ∀ k : ℕ, (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) K) * rot4Gen K ^ k =
        rot4Gen K ^ (3 * k) * !![1, 0; 0, -1] := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← mul_assoc, ih, mul_assoc, hcomm, ← mul_assoc, ← pow_add,
          show 3 * k + 3 = 3 * (k + 1) by omega]
    rw [rot4Mat, hpow b.val]
    have heq : rot4Mat K (-b) = rot4Gen K ^ (3 * b.val) := by
      have h3 : (-b).val = (3 * b.val) % 4 := by revert b; decide
      rw [rot4Mat, h3]
      have hdiv := Nat.div_add_mod (3 * b.val) 4
      calc rot4Gen K ^ ((3 * b.val) % 4)
          = (rot4Gen K ^ 4) ^ ((3 * b.val) / 4) * rot4Gen K ^ ((3 * b.val) % 4) := by
            rw [rot4Gen_pow_four, one_pow, one_mul]
        _ = rot4Gen K ^ (4 * ((3 * b.val) / 4) + (3 * b.val) % 4) := by
            rw [← pow_mul, ← pow_add]
        _ = rot4Gen K ^ (3 * b.val) := by rw [hdiv]
    rw [heq]

private lemma rot4Mat_mul_refl (K : Type*) [Field K] (a₁ a₂ : ℤ) (b₁ b₂ : ZMod (4 : ℕ+)) :
    (rot4Mat K b₁ * reflMat K a₁) * (rot4Mat K b₂ * reflMat K a₂) =
      rot4Mat K (b₁ + dihedralSign 4 a₁ * b₂) * reflMat K (a₁ + a₂) := by
  calc (rot4Mat K b₁ * reflMat K a₁) * (rot4Mat K b₂ * reflMat K a₂)
      = rot4Mat K b₁ * ((reflMat K a₁ * rot4Mat K b₂) * reflMat K a₂) := by simp [mul_assoc]
    _ = rot4Mat K b₁ * ((rot4Mat K (dihedralSign 4 a₁ * b₂) * reflMat K a₁) * reflMat K a₂) := by
        rw [reflMat_mul_rot4Mat]
    _ = (rot4Mat K b₁ * rot4Mat K (dihedralSign 4 a₁ * b₂)) * (reflMat K a₁ * reflMat K a₂) := by
        simp [mul_assoc]
    _ = rot4Mat K (b₁ + dihedralSign 4 a₁ * b₂) * reflMat K (a₁ + a₂) := by
        rw [← rot4Mat_add, ← reflMat_add]

/-- Explicit $D_4$-type dihedral representation $\rho_{D_4} : \mathrm{DihedralWeilGroup}\,4 \to^*
\mathrm{GL}_2(K)$ sending $(a, b) \mapsto T_4^b S^a$ with $T_4 = \begin{pmatrix} 0 & -1 \\ 1 & 0
\end{pmatrix}$ and $S = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def dihedralD4Rep (K : Type*) [Field K] :
    DihedralWeilGroup 4 →* Matrix.GeneralLinearGroup (Fin 2) K where
  toFun x :=
    ⟨rot4Mat K x.inertia * reflMat K x.frobExp,
      rot4Mat K (-(dihedralSign 4 x.frobExp * x.inertia)) * reflMat K (-x.frobExp),
      by
        rw [rot4Mat_mul_refl]
        have h1 : x.inertia + dihedralSign 4 x.frobExp * -(dihedralSign 4 x.frobExp * x.inertia) =
            0 := by
          by_cases ha : Even x.frobExp
          · rw [dihedralSign_even 4 ha]; ring
          · rw [dihedralSign_odd 4 ha]; ring
        rw [h1, add_neg_cancel, rot4Mat_zero, reflMat_zero, one_mul],
      by
        rw [rot4Mat_mul_refl]
        have h1 : -(dihedralSign 4 x.frobExp * x.inertia) +
            dihedralSign 4 (-x.frobExp) * x.inertia = 0 := by
          rw [dihedralSign_neg, neg_add_cancel]
        rw [h1, neg_add_cancel, rot4Mat_zero, reflMat_zero, one_mul]⟩
  map_one' := Units.ext <| by
    change rot4Mat K 0 * reflMat K 0 = 1
    rw [rot4Mat_zero, reflMat_zero, one_mul]
  map_mul' x y := Units.ext (rot4Mat_mul_refl K x.frobExp y.frobExp x.inertia y.inertia).symm

private lemma dihedralD4Rep_gen (K : Type*) [Field K] :
    (dihedralD4Rep K ⟨0, 1⟩).val = !![0, -1; 1, 0] := by
  change rot4Mat K 1 * reflMat K 0 = _
  rw [rot4Mat_one, reflMat_zero, mul_one]

private def rot3Gen (K : Type*) [Field K] : Matrix (Fin 2) (Fin 2) K := !![0, -1; 1, -1]

private lemma rot3Gen_pow_three (K : Type*) [Field K] : rot3Gen K ^ 3 = 1 := by
  have h2 : rot3Gen K * rot3Gen K = !![-1, 1; -1, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [rot3Gen, Matrix.mul_apply, Fin.sum_univ_two]
  change rot3Gen K ^ 2 * rot3Gen K = 1
  rw [sq, h2]
  ext i j; fin_cases i <;> fin_cases j <;> simp [rot3Gen, Matrix.mul_apply, Fin.sum_univ_two]

private def rot3Mat (K : Type*) [Field K] (b : ZMod (3 : ℕ+)) : Matrix (Fin 2) (Fin 2) K :=
  rot3Gen K ^ b.val

private lemma rot3Mat_zero (K : Type*) [Field K] : rot3Mat K 0 = 1 := by
  have hv : (0 : ZMod (3 : ℕ+)).val = 0 := rfl
  rw [rot3Mat, hv, pow_zero]

private lemma rot3Mat_one (K : Type*) [Field K] : rot3Mat K 1 = !![0, -1; 1, -1] := by
  have hv : (1 : ZMod (3 : ℕ+)).val = 1 := rfl
  rw [rot3Mat, hv, pow_one, rot3Gen]

private lemma rot3Mat_add (K : Type*) [Field K] (b₁ b₂ : ZMod (3 : ℕ+)) :
    rot3Mat K (b₁ + b₂) = rot3Mat K b₁ * rot3Mat K b₂ := by
  simp only [rot3Mat, ← pow_add]
  have hdiv := Nat.div_add_mod (b₁.val + b₂.val) 3
  have hval : (b₁ + b₂).val = (b₁.val + b₂.val) % 3 := by revert b₁ b₂; decide
  rw [hval]
  calc rot3Gen K ^ ((b₁.val + b₂.val) % 3)
      = (rot3Gen K ^ 3) ^ ((b₁.val + b₂.val) / 3) * rot3Gen K ^ ((b₁.val + b₂.val) % 3) := by
        rw [rot3Gen_pow_three, one_pow, one_mul]
    _ = rot3Gen K ^ (3 * ((b₁.val + b₂.val) / 3) + (b₁.val + b₂.val) % 3) := by
        rw [← pow_mul, ← pow_add]
    _ = rot3Gen K ^ (b₁.val + b₂.val) := by rw [hdiv]

private def swapMat (K : Type*) [Field K] (a : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  if Even a then 1 else !![0, 1; 1, 0]

private lemma swapMat_zero (K : Type*) [Field K] : swapMat K 0 = 1 := by simp [swapMat]

private lemma swapMat_add (K : Type*) [Field K] (a₁ a₂ : ℤ) :
    swapMat K (a₁ + a₂) = swapMat K a₁ * swapMat K a₂ := by
  unfold swapMat
  by_cases h₁ : Even a₁ <;> by_cases h₂ : Even a₂
  · simp [h₁, h₂, Int.even_add]
  · simp [h₁, h₂, Int.even_add]
  · simp [h₁, h₂, Int.even_add]
  · simp only [h₁, h₂, Int.even_add, ↓reduceIte, iff_self]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma swapMat_mul_rot3Mat (K : Type*) [Field K] (a : ℤ) (b : ZMod (3 : ℕ+)) :
    swapMat K a * rot3Mat K b = rot3Mat K (dihedralSign 3 a * b) * swapMat K a := by
  unfold swapMat
  by_cases ha : Even a
  · rw [dihedralSign_even 3 ha, one_mul]; simp only [ha, ↓reduceIte, one_mul, mul_one]
  · rw [dihedralSign_odd 3 ha, neg_one_mul]; simp only [ha, ↓reduceIte]
    have hcomm : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K) * rot3Gen K =
        rot3Gen K ^ 2 * !![0, 1; 1, 0] := by
      have h2 : rot3Gen K ^ 2 = !![-1, 1; -1, 0] := by
        rw [sq]
        ext i j; fin_cases i <;> fin_cases j <;> simp [rot3Gen, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [rot3Gen, Matrix.mul_apply, Fin.sum_univ_two]
    have hpow : ∀ k : ℕ, (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) K) * rot3Gen K ^ k =
        rot3Gen K ^ (2 * k) * !![0, 1; 1, 0] := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← mul_assoc, ih, mul_assoc, hcomm, ← mul_assoc, ← pow_add,
          show 2 * k + 2 = 2 * (k + 1) by omega]
    rw [rot3Mat, hpow b.val]
    have heq : rot3Mat K (-b) = rot3Gen K ^ (2 * b.val) := by
      have h2 : (-b).val = (2 * b.val) % 3 := by revert b; decide
      rw [rot3Mat, h2]
      have hdiv := Nat.div_add_mod (2 * b.val) 3
      calc rot3Gen K ^ ((2 * b.val) % 3)
          = (rot3Gen K ^ 3) ^ ((2 * b.val) / 3) * rot3Gen K ^ ((2 * b.val) % 3) := by
            rw [rot3Gen_pow_three, one_pow, one_mul]
        _ = rot3Gen K ^ (3 * ((2 * b.val) / 3) + (2 * b.val) % 3) := by
            rw [← pow_mul, ← pow_add]
        _ = rot3Gen K ^ (2 * b.val) := by rw [hdiv]
    rw [heq]

private lemma rot3Mat_mul_swap (K : Type*) [Field K] (a₁ a₂ : ℤ) (b₁ b₂ : ZMod (3 : ℕ+)) :
    (rot3Mat K b₁ * swapMat K a₁) * (rot3Mat K b₂ * swapMat K a₂) =
      rot3Mat K (b₁ + dihedralSign 3 a₁ * b₂) * swapMat K (a₁ + a₂) := by
  calc (rot3Mat K b₁ * swapMat K a₁) * (rot3Mat K b₂ * swapMat K a₂)
      = rot3Mat K b₁ * ((swapMat K a₁ * rot3Mat K b₂) * swapMat K a₂) := by simp [mul_assoc]
    _ = rot3Mat K b₁ * ((rot3Mat K (dihedralSign 3 a₁ * b₂) * swapMat K a₁) * swapMat K a₂) := by
        rw [swapMat_mul_rot3Mat]
    _ = (rot3Mat K b₁ * rot3Mat K (dihedralSign 3 a₁ * b₂)) * (swapMat K a₁ * swapMat K a₂) := by
        simp [mul_assoc]
    _ = rot3Mat K (b₁ + dihedralSign 3 a₁ * b₂) * swapMat K (a₁ + a₂) := by
        rw [← rot3Mat_add, ← swapMat_add]

/-- Explicit $S_3$-type dihedral representation $\rho_{S_3} : \mathrm{DihedralWeilGroup}\,3 \to^*
\mathrm{GL}_2(K)$ sending $(a, b) \mapsto T_3^b S^a$ with $T_3 = \begin{pmatrix} 0 & -1 \\ 1 & -1
\end{pmatrix}$ and $S = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def dihedralS3Rep (K : Type*) [Field K] :
    DihedralWeilGroup 3 →* Matrix.GeneralLinearGroup (Fin 2) K where
  toFun x :=
    ⟨rot3Mat K x.inertia * swapMat K x.frobExp,
      rot3Mat K (-(dihedralSign 3 x.frobExp * x.inertia)) * swapMat K (-x.frobExp),
      by
        rw [rot3Mat_mul_swap]
        have h1 : x.inertia + dihedralSign 3 x.frobExp * -(dihedralSign 3 x.frobExp * x.inertia) =
            0 := by
          by_cases ha : Even x.frobExp
          · rw [dihedralSign_even 3 ha]; ring
          · rw [dihedralSign_odd 3 ha]; ring
        rw [h1, add_neg_cancel, rot3Mat_zero, swapMat_zero, one_mul],
      by
        rw [rot3Mat_mul_swap]
        have h1 : -(dihedralSign 3 x.frobExp * x.inertia) +
            dihedralSign 3 (-x.frobExp) * x.inertia = 0 := by
          rw [dihedralSign_neg, neg_add_cancel]
        rw [h1, neg_add_cancel, rot3Mat_zero, swapMat_zero, one_mul]⟩
  map_one' := Units.ext <| by
    change rot3Mat K 0 * swapMat K 0 = 1
    rw [rot3Mat_zero, swapMat_zero, one_mul]
  map_mul' x y := Units.ext (rot3Mat_mul_swap K x.frobExp y.frobExp x.inertia y.inertia).symm

private lemma dihedralS3Rep_gen (K : Type*) [Field K] :
    (dihedralS3Rep K ⟨0, 1⟩).val = !![0, -1; 1, -1] := by
  change rot3Mat K 1 * swapMat K 0 = _
  rw [rot3Mat_one, swapMat_zero, mul_one]

private lemma padic3_sq_add_one_ne_zero : ∀ μ : ℚ_[3], μ ^ 2 + 1 ≠ 0 := by
  intro μ hμ
  have hsq : μ ^ 2 = -1 := eq_neg_of_add_eq_zero_left hμ
  have hnorm : ‖μ‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have h1 : 1 < ‖μ ^ 2‖ := by rw [norm_pow]; nlinarith
    rw [hsq, norm_neg, norm_one] at h1
    linarith
  let x : ℤ_[3] := ⟨μ, hnorm⟩
  have hx : x ^ 2 + 1 = 0 := Subtype.ext (by
    rw [PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_one, PadicInt.coe_zero]
    exact hμ)
  have hmod := congrArg (PadicInt.toZModPow (p := 3) 1) hx
  rw [map_add, map_pow, map_one, map_zero] at hmod
  exact (by decide : ∀ z : ZMod (3 ^ 1), z ^ 2 + 1 ≠ 0) (PadicInt.toZModPow 1 x) hmod

private lemma padic5_sq_add_self_add_one_ne_zero : ∀ μ : ℚ_[5], μ ^ 2 + μ + 1 ≠ 0 := by
  intro μ hμ
  have hnorm : ‖μ‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hsq : μ ^ 2 = -(μ + 1) := by linear_combination hμ
    have hle : ‖μ + 1‖ ≤ max ‖μ‖ ‖(1 : ℚ_[5])‖ := IsUltrametricDist.norm_add_le_max μ 1
    rw [norm_one, max_eq_left hgt.le] at hle
    have hbig : ‖μ‖ < ‖μ ^ 2‖ := by rw [norm_pow]; nlinarith
    rw [hsq, norm_neg] at hbig
    linarith
  let x : ℤ_[5] := ⟨μ, hnorm⟩
  have hx : x ^ 2 + x + 1 = 0 := Subtype.ext (by
    rw [PadicInt.coe_add, PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_one, PadicInt.coe_zero]
    exact hμ)
  have hmod := congrArg (PadicInt.toZModPow (p := 5) 1) hx
  rw [map_add, map_add, map_pow, map_one, map_zero] at hmod
  exact (by decide : ∀ z : ZMod (5 ^ 1), z ^ 2 + z + 1 ≠ 0) (PadicInt.toZModPow 1 x) hmod

/-! #### Ground Realizations for All Four Reduction Regimes at $p = 3$ and $p = 5$ -/

/-- **Closed Ground Realization 1 — Good Reduction at $p = 3$ and $p = 5$**:
certifies ordinary ($a_3 = 1$, $a_5 = 2$) and supersingular ($a_3 = 0$, $a_5 = 0$) weight-$2$
crystalline Weil–Deligne representations over $\mathbb{Q}_3$ and $\mathbb{Q}_5$:
`IsGoodReductionWDRep`, vanishing conductor $a = 0$, Euler polynomial degree $2$, Saito
local–global compatibility, Kodaira $\mathrm{I}_0$ at $p = 5$, and Bloch–Kato $H^1_f$ duality. -/
theorem good_reduction_p3_p5_realization :
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hp3 : (3 : ℚ_[3]) ≠ 0 := by exact_mod_cast (by decide : 3 ≠ 0)
    have hp5 : (5 : ℚ_[5]) ≠ 0 := by exact_mod_cast (by decide : 5 ≠ 0)
    let R3_ord := crystallineWDRep (dihedralNorm (1 : ℕ+) hp3) (dihedralDeg 1) 2
      (p_val := (3 : ℚ_[3])) (a_p := (1 : ℚ_[3])) (χ_p := (1 : ℚ_[3])) hp3 one_ne_zero
    let R3_ss := crystallineWDRep (dihedralNorm (1 : ℕ+) hp3) (dihedralDeg 1) 2
      (p_val := (3 : ℚ_[3])) (a_p := (0 : ℚ_[3])) (χ_p := (1 : ℚ_[3])) hp3 one_ne_zero
    let R5_ord := crystallineWDRep (dihedralNorm (1 : ℕ+) hp5) (dihedralDeg 1) 2
      (p_val := (5 : ℚ_[5])) (a_p := (2 : ℚ_[5])) (χ_p := (1 : ℚ_[5])) hp5 one_ne_zero
    let R5_ss := crystallineWDRep (dihedralNorm (1 : ℕ+) hp5) (dihedralDeg 1) 2
      (p_val := (5 : ℚ_[5])) (a_p := (0 : ℚ_[5])) (χ_p := (1 : ℚ_[5])) hp5 one_ne_zero
    let F1 := RamificationFiltration.tame (dihedralInertia 1)
    let frob1 : DihedralWeilGroup 1 := ⟨1, 0⟩
    (IsGoodReductionWDRep R3_ord (dihedralInertia 1) ∧ R3_ord.wdArtinConductor F1 = 0 ∧
        (R3_ord.localEulerPoly (dihedralInertia 1) frob1).natDegree = 2 ∧
        IsSaitoCompatible (crystallineSaitoFrobOperator 3 1 2 (1 : ℚ_[3]) 1)) ∧
      (IsGoodReductionWDRep R3_ss (dihedralInertia 1) ∧ R3_ss.wdArtinConductor F1 = 0 ∧
        (R3_ss.localEulerPoly (dihedralInertia 1) frob1).natDegree = 2 ∧
        IsSaitoCompatible (crystallineSaitoFrobOperator 3 1 2 (0 : ℚ_[3]) 1)) ∧
      (IsGoodReductionWDRep R5_ord (dihedralInertia 1) ∧ R5_ord.wdArtinConductor F1 = 0 ∧
        (R5_ord.localEulerPoly (dihedralInertia 1) frob1).natDegree = 2 ∧
        IsSaitoCompatible (crystallineSaitoFrobOperator 5 1 2 (2 : ℚ_[5]) 1)) ∧
      (IsGoodReductionWDRep R5_ss (dihedralInertia 1) ∧ R5_ss.wdArtinConductor F1 = 0 ∧
        (R5_ss.localEulerPoly (dihedralInertia 1) frob1).natDegree = 2 ∧
        IsSaitoCompatible (crystallineSaitoFrobOperator 5 1 2 (0 : ℚ_[5]) 1)) ∧
      IsTamePadicRealization 5 1 1 .I0 := by
  intro _ _ hp3 hp5 R3_ord R3_ss R5_ord R5_ss F1 frob1
  have hdeg : ∀ σ ∈ dihedralInertia 1, dihedralDeg 1 σ = 1 := fun _ h ↦ h
  have h3o := (saito_carayol_integration_with_unconditionalFontaineSaito (p := 3)
    (dihedralNorm 1 hp3) (dihedralInertia 1) F1 (dihedralInertia_le_ker_norm 1 hp3)
    (dihedralDeg 1) hdeg (frob := frob1) rfl (N := 1) (k := 2) le_rfl (1 : ℤ_[3])
    isUnit_one 1 (fun _ _ ↦ rfl)).1
  have h3s := (saito_carayol_integration_with_unconditionalFontaineSaito (p := 3)
    (dihedralNorm 1 hp3) (dihedralInertia 1) F1 (dihedralInertia_le_ker_norm 1 hp3)
    (dihedralDeg 1) hdeg (frob := frob1) rfl (N := 1) (k := 2) le_rfl (0 : ℤ_[3])
    isUnit_one 1 (fun _ _ ↦ rfl)).1
  have h5o := (saito_carayol_integration_with_unconditionalFontaineSaito (p := 5)
    (dihedralNorm 1 hp5) (dihedralInertia 1) F1 (dihedralInertia_le_ker_norm 1 hp5)
    (dihedralDeg 1) hdeg (frob := frob1) rfl (N := 1) (k := 2) le_rfl (2 : ℤ_[5])
    isUnit_one 1 (fun _ _ ↦ rfl)).1
  have h5s := (saito_carayol_integration_with_unconditionalFontaineSaito (p := 5)
    (dihedralNorm 1 hp5) (dihedralInertia 1) F1 (dihedralInertia_le_ker_norm 1 hp5)
    (dihedralDeg 1) hdeg (frob := frob1) rfl (N := 1) (k := 2) le_rfl (0 : ℤ_[5])
    isUnit_one 1 (fun _ _ ↦ rfl)).1
  have hd3o := ((saito_carayol_four_regime_characterization (by rw [Module.finrank_fin_fun])
    R3_ord (dihedralInertia 1) F1 frob1).1 h3o.1).2.2.2.2
  have hd3s := ((saito_carayol_four_regime_characterization (by rw [Module.finrank_fin_fun])
    R3_ss (dihedralInertia 1) F1 frob1).1 h3s.1).2.2.2.2
  have hd5o := ((saito_carayol_four_regime_characterization (by rw [Module.finrank_fin_fun])
    R5_ord (dihedralInertia 1) F1 frob1).1 h5o.1).2.2.2.2
  have hd5s := ((saito_carayol_four_regime_characterization (by rw [Module.finrank_fin_fun])
    R5_ss (dihedralInertia 1) F1 frob1).1 h5s.1).2.2.2.2
  exact ⟨⟨h3o.1, h3o.2.1, hd3o, h3o.2.2⟩,
    ⟨h3s.1, h3s.2.1, hd3s, h3s.2.2⟩,
    ⟨h5o.1, h5o.2.1, hd5o, h5o.2.2⟩,
    ⟨h5s.1, h5s.2.1, hd5s, h5s.2.2⟩,
    realization_I0_p5⟩

/-- **Closed Ground Realization 2 — Steinberg / Multiplicative Reduction at $p = 3$ and $p = 5$**:
certifies explicit $2$-adic nilpotent monodromy $N = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$
($N \ne 0$, $N^2 = 0$, $\Phi_p N = p N \Phi_p$, $\Phi_p^{-1} N = p^{-1} N \Phi_p^{-1}$,
rank-$1$ monodromy filtration $\mathrm{im}(N) = \ker(N)$), twisted Steinberg Weil–Deligne
representations `twistedSpecialRep` at $p = 3$ and $p = 5$ (`IsSteinbergWDRep`, conductor $1$,
exact Euler factors $1 - \frac{1}{3} X$ and $1 + \frac{1}{5} X$), Kodaira split $\mathrm{I}_1$
and nonsplit $\mathrm{I}_2$ at $p = 5$, and split Steinberg Bloch–Kato duality. -/
theorem steinberg_multiplicative_p3_p5_realization :
    let N : Matrix (Fin 2) (Fin 2) ℚ_[2] := !![0, 1; 0, 0]
    let Φ₃ : Matrix (Fin 2) (Fin 2) ℚ_[2] := !![3, 0; 0, 1]
    let Φ₅ : Matrix (Fin 2) (Fin 2) ℚ_[2] := !![5, 0; 0, 1]
    let Rst3 := twistedSpecialRep ℚ (ratNormNat 3) (ratZChar 1) (2 : ℕ+)
    let Rst5 := twistedSpecialRep ℚ (ratNormNat 5) (ratZChar (-1)) (2 : ℕ+)
    (N ≠ 0 ∧ N * N = 0 ∧
        Φ₃ * N = (3 : ℚ_[2]) • (N * Φ₃) ∧ Φ₅ * N = (5 : ℚ_[2]) • (N * Φ₅) ∧
        LinearMap.range (Matrix.toLin' N) = LinearMap.ker (Matrix.toLin' N) ∧
        Module.finrank ℚ_[2] (LinearMap.range (Matrix.toLin' N)) = 1) ∧
      (IsSteinbergWDRep Rst3 ⊥ ∧
        Rst3.wdArtinConductor (RamificationFiltration.tame ⊥) = 1 ∧
        Rst3.localEulerPoly ⊥ ratFrob = 1 - C (3 : ℚ)⁻¹ * X) ∧
      (IsSteinbergWDRep Rst5 ⊥ ∧
        Rst5.wdArtinConductor (RamificationFiltration.tame ⊥) = 1 ∧
        Rst5.localEulerPoly ⊥ ratFrob = 1 - C (-(5 : ℚ)⁻¹) * X) ∧
      IsTamePadicRealization 5 (-2) 1 (.In 1) ∧
      IsTamePadicRealization 5 2 3 (.In 2) := by
  intro N Φ₃ Φ₅ Rst3 Rst5
  have hN_ne : N ≠ 0 := fun h0 ↦ by
    have h01 := congrFun (congrFun h0 0) 1
    simp [N] at h01
  have hN2 : N * N = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, Matrix.mul_apply, Fin.sum_univ_two]
  have hΦ₃ : Φ₃ * N = (3 : ℚ_[2]) • (N * Φ₃) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, Φ₃, Matrix.mul_apply, Fin.sum_univ_two]
  have hΦ₅ : Φ₅ * N = (5 : ℚ_[2]) • (N * Φ₅) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N, Φ₅, Matrix.mul_apply, Fin.sum_univ_two]
  have hLin_sq : Matrix.toLin' N * Matrix.toLin' N = 0 := by
    rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hN2, map_zero]
  have hLin_ne : Matrix.toLin' N ≠ 0 := fun h0 ↦ hN_ne (Matrix.toLin'.injective (by simpa using h0))
  have hdich := twoStepMonodromy_fin_two_dichotomy (by rw [Module.finrank_fin_fun]) hLin_sq
  have hfilt : LinearMap.range (Matrix.toLin' N) = LinearMap.ker (Matrix.toLin' N) ∧
      Module.finrank ℚ_[2] (LinearMap.range (Matrix.toLin' N)) = 1 := by
    rcases hdich with ⟨h0, _, _⟩ | ⟨_, heq, hr, _⟩
    · exact absurd h0 hLin_ne
    · exact ⟨heq, hr⟩
  have hst3_triv : ∀ i ∈ (⊥ : Subgroup (Multiplicative ℤ)), Rst3.rho i = 1 := fun i hi ↦ by
    rw [Subgroup.mem_bot.mp hi, map_one]
  have hst5_triv : ∀ i ∈ (⊥ : Subgroup (Multiplicative ℤ)), Rst5.rho i = 1 := fun i hi ↦ by
    rw [Subgroup.mem_bot.mp hi, map_one]
  have hst3_N : Rst3.monodromy ≠ 0 := fun h0 ↦ by
    have hr := finrank_range_specialMonodromy (K := ℚ) (2 : ℕ+)
    change Module.finrank ℚ (LinearMap.range Rst3.monodromy) = 1 at hr
    rw [h0, LinearMap.range_zero, finrank_bot] at hr
    exact zero_ne_one hr
  have hst5_N : Rst5.monodromy ≠ 0 := fun h0 ↦ by
    have hr := finrank_range_specialMonodromy (K := ℚ) (2 : ℕ+)
    change Module.finrank ℚ (LinearMap.range Rst5.monodromy) = 1 at hr
    rw [h0, LinearMap.range_zero, finrank_bot] at hr
    exact zero_ne_one hr
  have hst_all := steinberg_kodaira_p3_p5_realization
  have htc1 : (tameConductorExp (.In 1) : ℚ) = 1 := by
    exact_mod_cast (tameConductorExp_eq_one_iff (.In 1)).mpr ⟨1, rfl⟩
  have htc2 : (tameConductorExp (.In 2) : ℚ) = 1 := by
    exact_mod_cast (tameConductorExp_eq_one_iff (.In 2)).mpr ⟨2, rfl⟩
  refine ⟨⟨hN_ne, hN2, hΦ₃, hΦ₅, hfilt.1, hfilt.2⟩,
    ⟨⟨hst3_triv, hst3_N⟩, hst_all.1.trans htc1, hst_all.2.1⟩,
    ⟨⟨hst5_triv, hst5_N⟩, hst_all.2.2.1.trans htc2, hst_all.2.2.2.1⟩,
    realization_I1_split_p5.1, realization_I2_nonsplit_p5.1⟩

/-- **Closed Ground Realization 3 — Potentially Good Ramified Principal Series at $p = 3, 5$**:
certifies finite abelian ramified principal series over $\mathbb{Q}_3$ and $\mathbb{Q}_5$ on
`DihedralWeilGroup 2`:
1. Semi-ramified $1 \oplus \chi_2$ (exact tame conductor $1$, Euler factor $1 - X$, wild conductor
   $2$ with step $(I_2, 1)$) and doubly ramified $\chi_2 \oplus \chi_2$ (exact tame conductor $2$,
   Euler factor $1$, wild conductor $4$), both proved `IsPotentiallyGoodPrincipalSeriesWDRep` and
   becoming `IsGoodReductionWDRep` on the index-$2$ inertia subgroup $\bot \le I_2$;
2. Sharpness of Raynaud's $m \ge 3$ threshold at $m = 2$ on $E : y^2 = x^3 - 25 x$ over
   $\mathbb{Q}_5$ (Kodaira $\mathrm{I}_0^*$, full $\mathbb{Q}_5$-rational $2$-torsion, potentially
   good via quadratic base change). -/
theorem potentiallyGood_principalSeries_p3_p5_realization :
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hp3 : (3 : ℚ_[3]) ≠ 0 := by exact_mod_cast (by decide : 3 ≠ 0)
    have hp5 : (5 : ℚ_[5]) ≠ 0 := by exact_mod_cast (by decide : 5 ≠ 0)
    let I₂ := dihedralInertia 2
    let Ftame := RamificationFiltration.tame I₂
    let Fwild : RamificationFiltration I₂ :=
      ⟨[(I₂, 1)],
        fun _ hp ↦ by simp only [List.mem_singleton] at hp; rw [hp],
        fun _ hp ↦ by simp only [List.mem_singleton] at hp; rw [hp]; norm_num⟩
    let frob₂ : DihedralWeilGroup 2 := ⟨1, 0⟩
    let χ₃ := quadInertiaChar ℚ_[3]
    let χ₅ := quadInertiaChar ℚ_[5]
    let PS3_semi := principalSeriesWDRep ℚ_[3] (dihedralNorm 2 hp3) 1 χ₃
    let PS3_dbl := principalSeriesWDRep ℚ_[3] (dihedralNorm 2 hp3) χ₃ χ₃
    let PS5_semi := principalSeriesWDRep ℚ_[5] (dihedralNorm 2 hp5) 1 χ₅
    let PS5_dbl := principalSeriesWDRep ℚ_[5] (dihedralNorm 2 hp5) χ₅ χ₅
    (IsPotentiallyGoodPrincipalSeriesWDRep PS3_semi I₂ ∧
        PS3_semi.wdArtinConductor Ftame = 1 ∧ PS3_semi.wdArtinConductor Fwild = 2 ∧
        PS3_semi.localEulerPoly I₂ frob₂ = 1 - X ∧
        IsGoodReductionWDRep PS3_semi ⊥) ∧
      (IsPotentiallyGoodPrincipalSeriesWDRep PS3_dbl I₂ ∧
        PS3_dbl.wdArtinConductor Ftame = 2 ∧ PS3_dbl.wdArtinConductor Fwild = 4 ∧
        PS3_dbl.localEulerPoly I₂ frob₂ = 1) ∧
      (IsPotentiallyGoodPrincipalSeriesWDRep PS5_semi I₂ ∧
        PS5_semi.wdArtinConductor Ftame = 1 ∧ PS5_semi.wdArtinConductor Fwild = 2 ∧
        PS5_semi.localEulerPoly I₂ frob₂ = 1 - X ∧
        IsGoodReductionWDRep PS5_semi ⊥) ∧
      (IsPotentiallyGoodPrincipalSeriesWDRep PS5_dbl I₂ ∧
        PS5_dbl.wdArtinConductor Ftame = 2 ∧ PS5_dbl.wdArtinConductor Fwild = 4 ∧
        PS5_dbl.localEulerPoly I₂ frob₂ = 1) ∧
      (IsTamePadicRealization 5 (-25) 0 .I0Star ∧ KodairaType.I0Star.baseChangeTame 2 = .I0) := by
  intro _ _ hp3 hp5 I₂ Ftame Fwild frob₂ χ₃ χ₅ PS3_semi PS3_dbl PS5_semi PS5_dbl
  have hfin_bot : ((⊥ : Subgroup (DihedralWeilGroup 2)).subgroupOf I₂).FiniteIndex := by
    have _ : Finite I₂ := dihedralInertia_finite 2
    exact Subgroup.finiteIndex_of_finite_quotient
  have hram3 : ¬ I₂ ≤ χ₃.ker := fun hle ↦ by
    have h1 : χ₃ ⟨0, 1⟩ = 1 := hle (rfl : (⟨0, 1⟩ : DihedralWeilGroup 2) ∈ I₂)
    have hneg : (-1 : ℚ_[3]) = 1 := by
      have hv : (1 : ZMod (2 : ℕ+)).val = 1 := rfl
      have h := congrArg Units.val h1
      change (if (1 : ZMod (2 : ℕ+)).val = 0 then (1 : ℚ_[3]) else -1) = 1 at h
      rw [hv] at h
      simpa using h
    have h20 : (2 : ℚ_[3]) = 0 := by linear_combination -hneg
    exact (by exact_mod_cast (by decide : 2 ≠ 0) : (2 : ℚ_[3]) ≠ 0) h20
  have hram5 : ¬ I₂ ≤ χ₅.ker := fun hle ↦ by
    have h1 : χ₅ ⟨0, 1⟩ = 1 := hle (rfl : (⟨0, 1⟩ : DihedralWeilGroup 2) ∈ I₂)
    have hneg : (-1 : ℚ_[5]) = 1 := by
      have hv : (1 : ZMod (2 : ℕ+)).val = 1 := rfl
      have h := congrArg Units.val h1
      change (if (1 : ZMod (2 : ℕ+)).val = 0 then (1 : ℚ_[5]) else -1) = 1 at h
      rw [hv] at h
      simpa using h
    have h20 : (2 : ℚ_[5]) = 0 := by linear_combination -hneg
    exact (by exact_mod_cast (by decide : 2 ≠ 0) : (2 : ℚ_[5]) ≠ 0) h20
  have hc3_tame : charConductor (dihedralNorm 2 hp3) χ₃ Ftame = 1 :=
    WDRep.wdArtinConductor_ofChar_tame_of_not_le (K := ℚ_[3]) (ν := dihedralNorm 2 hp3) χ₃ hram3
  have hc3_wild : charConductor (dihedralNorm 2 hp3) χ₃ Fwild = 2 := by
    rw [(charConductor_formula (dihedralNorm 2 hp3) χ₃ Fwild).2 hram3]
    simp only [Fwild, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hram3, ↓reduceIte]
    norm_num
  have hc5_tame : charConductor (dihedralNorm 2 hp5) χ₅ Ftame = 1 :=
    WDRep.wdArtinConductor_ofChar_tame_of_not_le (K := ℚ_[5]) (ν := dihedralNorm 2 hp5) χ₅ hram5
  have hc5_wild : charConductor (dihedralNorm 2 hp5) χ₅ Fwild = 2 := by
    rw [(charConductor_formula (dihedralNorm 2 hp5) χ₅ Fwild).2 hram5]
    simp only [Fwild, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      hram5, ↓reduceIte]
    norm_num
  have hp3s_t := principalSeriesWDRep_properties (dihedralNorm 2 hp3) 1 χ₃ I₂ Ftame frob₂
  have hp3s_w := principalSeriesWDRep_properties (dihedralNorm 2 hp3) 1 χ₃ I₂ Fwild frob₂
  have hp3d_t := principalSeriesWDRep_properties (dihedralNorm 2 hp3) χ₃ χ₃ I₂ Ftame frob₂
  have hp3d_w := principalSeriesWDRep_properties (dihedralNorm 2 hp3) χ₃ χ₃ I₂ Fwild frob₂
  have hp5s_t := principalSeriesWDRep_properties (dihedralNorm 2 hp5) 1 χ₅ I₂ Ftame frob₂
  have hp5s_w := principalSeriesWDRep_properties (dihedralNorm 2 hp5) 1 χ₅ I₂ Fwild frob₂
  have hp5d_t := principalSeriesWDRep_properties (dihedralNorm 2 hp5) χ₅ χ₅ I₂ Ftame frob₂
  have hp5d_w := principalSeriesWDRep_properties (dihedralNorm 2 hp5) χ₅ χ₅ I₂ Fwild frob₂
  have h1_le : I₂ ≤ (1 : DihedralWeilGroup 2 →* ℚ_[3]ˣ).ker := fun _ _ ↦ rfl
  have h1_le5 : I₂ ≤ (1 : DihedralWeilGroup 2 →* ℚ_[5]ˣ).ker := fun _ _ ↦ rfl
  refine ⟨⟨⟨1, χ₃, ⟨WDIso.refl _⟩, Or.inr hram3, ⟨⊥, bot_le, hfin_bot, bot_le, bot_le⟩⟩,
      by rw [(hp3s_t.2.2.2.1 h1_le hram3).2.2, hc3_tame],
      by rw [(hp3s_w.2.2.2.1 h1_le hram3).2.2, hc3_wild],
      by simpa using (hp3s_t.2.2.2.1 h1_le hram3).2.1,
      ⟨hp3s_t.2.2.2.2.2 ⊥ bot_le bot_le, hp3s_t.1⟩⟩,
    ⟨⟨χ₃, χ₃, ⟨WDIso.refl _⟩, Or.inl hram3, ⟨⊥, bot_le, hfin_bot, bot_le, bot_le⟩⟩,
      by rw [hp3d_t.2.2.1, hc3_tame]; norm_num,
      by rw [hp3d_w.2.2.1, hc3_wild]; norm_num,
      (hp3d_t.2.2.2.2.1 hram3 hram3).2⟩,
    ⟨⟨1, χ₅, ⟨WDIso.refl _⟩, Or.inr hram5, ⟨⊥, bot_le, hfin_bot, bot_le, bot_le⟩⟩,
      by rw [(hp5s_t.2.2.2.1 h1_le5 hram5).2.2, hc5_tame],
      by rw [(hp5s_w.2.2.2.1 h1_le5 hram5).2.2, hc5_wild],
      by simpa using (hp5s_t.2.2.2.1 h1_le5 hram5).2.1,
      ⟨hp5s_t.2.2.2.2.2 ⊥ bot_le bot_le, hp5s_t.1⟩⟩,
    ⟨⟨χ₅, χ₅, ⟨WDIso.refl _⟩, Or.inl hram5, ⟨⊥, bot_le, hfin_bot, bot_le, bot_le⟩⟩,
      by rw [hp5d_t.2.2.1, hc5_tame]; norm_num,
      by rw [hp5d_w.2.2.1, hc5_wild]; norm_num,
      (hp5d_t.2.2.2.2.1 hram5 hram5).2⟩,
    ⟨raynaud_elliptic_m2_sharpness_p5.1, raynaud_elliptic_m2_sharpness_p5.2.2.2.2.2⟩⟩

/-- **Closed Ground Realization 4 — Potentially Good Supercuspidals ($p = 3, 5$) and Fontaine
$D_{\mathrm{pst}}$ Finite Base Change**:
1. **$p = 3$ ($D_4$-type supercuspidal over $\mathbb{Q}_3$)**: `dihedralD4Rep ℚ_[3]` on
   `DihedralWeilGroup 4` is proved `IsPotentiallyGoodSupercuspidalWDRep` and `IsIrreducibleWDRep`,
   with $N = 0$, $V^{I_3} = 0$, local Euler polynomial $1$, tame conductor $2$, and good reduction
   on index-$4$ inertia subgroup $\bot \le I_4$;
2. **$p = 5$ ($S_3$-type supercuspidal over $\mathbb{Q}_5$)**: `dihedralS3Rep ℚ_[5]` on
   `DihedralWeilGroup 3` is proved `IsPotentiallyGoodSupercuspidalWDRep` and `IsIrreducibleWDRep`,
   with $N = 0$, $V^{I_5} = 0$, local Euler polynomial $1$, tame conductor $2$, and good reduction
   on index-$3$ inertia subgroup $\bot \le I_3$;
3. **Fontaine $D_{\mathrm{pst}}$ finite-base-change realization**: `quadRamifiedRep` fails
   admissibility over $\mathbb{Q}(\sqrt{2})^{I_{\mathrm{quad}}}$, yet is potentially admissible
   over `QuadRatSqrtTwo` via the index-$2$ normal subgroup $H = \ker(\mathrm{snd})$, yielding
   $\dim D_{\mathrm{pst}}(\mathrm{quadRamifiedRep}) = 2$ and a finite-order-$2$ Weil–Deligne
   inertia action `dpstInertiaAction`. -/
theorem potentiallyGood_supercuspidal_p3_p5_realization :
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hp3 : (3 : ℚ_[3]) ≠ 0 := by exact_mod_cast (by decide : 3 ≠ 0)
    have hp5 : (5 : ℚ_[5]) ≠ 0 := by exact_mod_cast (by decide : 5 ≠ 0)
    let R_D4 := associatedWDRepOfMonodromy (dihedralNorm 4 hp3) (dihedralD4Rep ℚ_[3])
      0 IsNilpotent.zero fun _ ↦ by simp
    let R_S3 := associatedWDRepOfMonodromy (dihedralNorm 3 hp5) (dihedralS3Rep ℚ_[5])
      0 IsNilpotent.zero fun _ ↦ by simp
    let F4 := RamificationFiltration.tame (dihedralInertia 4)
    let F3 := RamificationFiltration.tame (dihedralInertia 3)
    let frob4 : DihedralWeilGroup 4 := ⟨1, 0⟩
    let frob3 : DihedralWeilGroup 3 := ⟨1, 0⟩
    (IsPotentiallyGoodSupercuspidalWDRep R_D4 (dihedralInertia 4) ∧
        IsIrreducibleWDRep R_D4 ∧ R_D4.monodromy = 0 ∧
        R_D4.inertiaFixed (dihedralInertia 4) = ⊥ ∧
        R_D4.localEulerPoly (dihedralInertia 4) frob4 = 1 ∧
        R_D4.wdArtinConductor F4 = 2 ∧
        IsGoodReductionWDRep R_D4 ⊥) ∧
      (IsPotentiallyGoodSupercuspidalWDRep R_S3 (dihedralInertia 3) ∧
        IsIrreducibleWDRep R_S3 ∧ R_S3.monodromy = 0 ∧
        R_S3.inertiaFixed (dihedralInertia 3) = ⊥ ∧
        R_S3.localEulerPoly (dihedralInertia 3) frob3 = 1 ∧
        R_S3.wdArtinConductor F3 = 2 ∧
        IsGoodReductionWDRep R_S3 ⊥) ∧
      (¬ PadicHodge.IsPeriodAdmissible
          (PadicHodge.periodFixedField quadInertiaSubgroup ℚ QuadRatSqrtTwo) quadRamifiedRep ∧
        IsPotentiallyPeriodAdmissible QuadRatSqrtTwo quadRamifiedRep ∧
        Module.finrank (finiteIndexFixedField (Multiplicative (ZMod 2) × Multiplicative (ZMod 2))
            ℚ QuadRatSqrtTwo)
          (fontaineDpst QuadRatSqrtTwo quadRamifiedRep) = 2) := by
  intro _ _ hp3 hp5 R_D4 R_S3 F4 F3 frob4 frob3
  -- (1) D4 supercuspidal over ℚ_[3]
  have hirr3 : IsIrreducibleWDRep R_D4 := by
    apply isIrreducibleWDRep_of_matrix_no_eigenvalue (w₀ := ⟨0, 1⟩)
    intro μ
    rw [dihedralD4Rep_gen]
    have hsimp : μ ^ 2 - (0 + 0) * μ + (0 * 0 - (-1) * 1) = μ ^ 2 + 1 := by ring
    simpa [hsimp] using padic3_sq_add_one_ne_zero μ
  have hram3 : ¬ ∀ i ∈ dihedralInertia 4, R_D4.rho i = 1 := fun htriv ↦ by
    have h1 := LinearEquiv.congr_fun (htriv ⟨0, 1⟩ rfl) ![(1 : ℚ_[3]), 0]
    have h0 := congrFun h1 1
    change ((dihedralD4Rep ℚ_[3] ⟨0, 1⟩).val.mulVec ![(1 : ℚ_[3]), 0]) 1 =
      (![(1 : ℚ_[3]), 0] : Fin 2 → ℚ_[3]) 1 at h0
    rw [dihedralD4Rep_gen] at h0
    simp [Matrix.mulVec, dotProduct] at h0
  have hfin4 :
      ((⊥ : Subgroup (DihedralWeilGroup 4)).subgroupOf (dihedralInertia 4)).FiniteIndex := by
    have _ : Finite (dihedralInertia 4) := dihedralInertia_finite 4
    exact Subgroup.finiteIndex_of_finite_quotient
  have hsc3 : IsPotentiallyGoodSupercuspidalWDRep R_D4 (dihedralInertia 4) :=
    ⟨hirr3, hram3, ⟨⊥, bot_le, hfin4, fun i hi ↦ by rw [Subgroup.mem_bot.mp hi, map_one]⟩⟩
  have hchar3 := (saito_carayol_four_regime_characterization (by rw [Module.finrank_fin_fun])
    R_D4 (dihedralInertia 4) F4 frob4).2.2.2 hsc3
  -- (2) S3 supercuspidal over ℚ_[5]
  have hirr5 : IsIrreducibleWDRep R_S3 := by
    apply isIrreducibleWDRep_of_matrix_no_eigenvalue (w₀ := ⟨0, 1⟩)
    intro μ
    rw [dihedralS3Rep_gen]
    have hsimp : μ ^ 2 - (0 + -1) * μ + (0 * -1 - (-1) * 1) = μ ^ 2 + μ + 1 := by ring
    simpa [hsimp] using padic5_sq_add_self_add_one_ne_zero μ
  have hram5 : ¬ ∀ i ∈ dihedralInertia 3, R_S3.rho i = 1 := fun htriv ↦ by
    have h1 := LinearEquiv.congr_fun (htriv ⟨0, 1⟩ rfl) ![(1 : ℚ_[5]), 0]
    have h0 := congrFun h1 1
    change ((dihedralS3Rep ℚ_[5] ⟨0, 1⟩).val.mulVec ![(1 : ℚ_[5]), 0]) 1 =
      (![(1 : ℚ_[5]), 0] : Fin 2 → ℚ_[5]) 1 at h0
    rw [dihedralS3Rep_gen] at h0
    simp [Matrix.mulVec, dotProduct] at h0
  have hfin3 :
      ((⊥ : Subgroup (DihedralWeilGroup 3)).subgroupOf (dihedralInertia 3)).FiniteIndex := by
    have _ : Finite (dihedralInertia 3) := dihedralInertia_finite 3
    exact Subgroup.finiteIndex_of_finite_quotient
  have hsc5 : IsPotentiallyGoodSupercuspidalWDRep R_S3 (dihedralInertia 3) :=
    ⟨hirr5, hram5, ⟨⊥, bot_le, hfin3, fun i hi ↦ by rw [Subgroup.mem_bot.mp hi, map_one]⟩⟩
  have hchar5 := (saito_carayol_four_regime_characterization (by rw [Module.finrank_fin_fun])
    R_S3 (dihedralInertia 3) F3 frob3).2.2.2 hsc5
  -- (3) Fontaine D_pst finite base change on quadRamifiedRep over QuadRatSqrtTwo
  let H : Subgroup (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) :=
    (MonoidHom.snd (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))).ker
  have _ : H.Normal := MonoidHom.normal_ker _
  have _ : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have htrivH : repRestrict quadRamifiedRep H = 1 := by
    apply MonoidHom.ext; rintro ⟨⟨g₁, g₂⟩, hg⟩
    apply LinearMap.ext; intro v
    funext i
    have hg1 : g₂ = 1 := hg
    change quadSwapRep g₂ v i = v i
    rw [hg1, map_one]; rfl
  have hadmH : PadicHodge.IsPeriodAdmissible (G := H) QuadRatSqrtTwo
      (repRestrict quadRamifiedRep H) := by
    rw [htrivH]; exact PadicHodge.isPeriodAdmissible_trivial QuadRatSqrtTwo
  have hpot : IsPotentiallyPeriodAdmissible QuadRatSqrtTwo quadRamifiedRep :=
    ⟨H, inferInstance, inferInstance, hadmH⟩
  have hdim_dpst : Module.finrank
      (finiteIndexFixedField (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ℚ QuadRatSqrtTwo)
      (fontaineDpst QuadRatSqrtTwo quadRamifiedRep) = 2 := by
    rw [(fontaineDpst_baseChange_equiv QuadRatSqrtTwo H hadmH).2.1, Module.finrank_fin_fun]
  refine ⟨⟨hsc3, hirr3, hchar3.1, hchar3.2.2.1, hchar3.2.2.2.1,
      by simpa [F4] using hchar3.2.2.2.2.1,
      ⟨fun i hi ↦ by rw [Subgroup.mem_bot.mp hi, map_one], hchar3.1⟩⟩,
    ⟨hsc5, hirr5, hchar5.1, hchar5.2.2.1, hchar5.2.2.2.1,
      by simpa [F3] using hchar5.2.2.2.2.1,
      ⟨fun i hi ↦ by rw [Subgroup.mem_bot.mp hi, map_one], hchar5.1⟩⟩,
    ⟨not_isPeriodAdmissible_quadRamifiedRep, hpot, hdim_dpst⟩⟩

end ClosedGroundRealizations

end PaperLib.NumberTheory.EulerSystems.Kato.SemistableAbelianReduction

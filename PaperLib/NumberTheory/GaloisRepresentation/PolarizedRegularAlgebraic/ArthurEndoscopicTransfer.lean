/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.SatakeCarriers
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.CaraianiLocalGlobal
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.CompatibleSystemAssembly
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.PolarizedPairingDescent
public import
  PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.RamanujanPurityDescent

import PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic.SolvableBaseChange
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unitary Base-Change and Endoscopic Satake Parameter Transfers for Polarized Galois Systems

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module formalizes
split/inert unitary base-change Satake transfers ($\mathrm{U}(n)/E^+ \leftrightarrow
\mathrm{GL}_n(E)$), elliptic endoscopic partition transfers
$\mathrm{U}(n_1) \times \mathrm{U}(n_2) \to \mathrm{U}(n)$, and endoscopic-to-Galois transfer of
polarized weakly compatible systems (Kottwitz–Shelstad 1999; Labesse 2011; Shin 2011; Caraiani
2012; Mok 2015):
- **Split transfer** (`\label{def:pra-aet-split-inert-transfers}`,
  `\label{thm:pra-aet-split-transfer}`): `splitBaseChangeSatake`, `IsSplitOrientationCM`,
  `IsSelfDualSatakeTuple`, `IsUnitCircleSatake`, `conjSelfDualSatake_iff_perm_inv`, and
  `conjSelfDualSatake_of_splitInertAssembly`.
- **Inert transfer** (`\label{thm:pra-aet-inert-transfer}`): `inertBaseChangeSatake`,
  `labesseParitySign`, `standardSignBaseChangeSatake`, Euler squaring identities, self-duality,
  unit-circle/Ramanujan bounds, and Frobenius Weil-purity preservation.
- **Endoscopic partition transfer** (`\label{thm:pra-aet-endoscopic-partition}`):
  `endoscopicSatakeTransfer`, `endoscopicSatakeFamily`, `IsConjSelfDualChar`,
  `endoscopicInertParam`, Euler factorization, all-parity Labesse–Mok inert transfer,
  conjugate-self-duality, and Weil-purity shifts.
- **Endoscopic-to-Galois transfer** (`\label{thm:pra-aet-galois-compatible-transfer}`):
  `cmConjAut`, `twistGLRep`, `directSumGL`, `directSumGLRep`, `endoscopicGaloisRep`,
  `HasUnramifiedEndoscopicTwistChar`, charpoly multiplicativity, continuity, polarization descent,
  cyclotomic realization, and `endoscopic_polarized_compatibleSystem_transfer`.
- **Witnesses and sharpness** (`\label{thm:pra-aet-witnesses-sharpness}`): rank-1/2/3 split,
  inert, and endoscopic witnesses, CM `U(2) × U(2) → U(4)` compatible-system witness,
  wrong-parity counterexamples, and non-unit-circle Ramanujan/Weil-purity failure.
-/

public noncomputable section

open PaperLib.AutomorphicForm hiding PadicPrimeIndex
open PaperLib.Automorphic.SatakeRigidity Complex IsDedekindDomain Matrix
open NumberField PaperLib.CaraianiLocalGlobal PaperLib.RamanujanPurityDescent Polynomial
open PaperLib.GaloisRep (PadicPrimeIndex)
open scoped BigOperators MatrixGroups NumberField

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

/-! ### 1. Split Unitary Base-Change Satake Transfer -/

section SplitUnitaryTransfer

/-- Split unitary base-change pair `γ ↦ (γ, γ⁻¹)` at a split prime $v = w \cdot w^c$. -/
@[expose] def splitBaseChangeSatake {n : ℕ} (γ : Fin n → ℂˣ) : (Fin n → ℂˣ) × (Fin n → ℂˣ) :=
  (γ, fun j ↦ (γ j)⁻¹)

/-- Split orientation assigning opposite booleans to conjugate split places $w \neq w^c$. -/
@[expose] def IsSplitOrientationCM {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (isPosSplit : HeightOneSpectrum (𝓞 E) → Bool) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 E), conjPrime E w ≠ w → isPosSplit (conjPrime E w) = !isPosSplit w

/-- Self-duality (reciprocal symmetry) of a Satake tuple $\beta$. -/
@[expose] def IsSelfDualSatakeTuple {n : ℕ} (β : Fin n → ℂˣ) : Prop :=
  unramifiedSatakeInvPoly (fun j ↦ (((β j)⁻¹ : ℂˣ) : ℂ)) =
    unramifiedSatakeInvPoly (fun j ↦ (β j : ℂ))

/-- Temperedness (unit-circle Ramanujan condition) for a Satake parameter tuple. -/
@[expose] def IsUnitCircleSatake {n : ℕ} (α : Fin n → ℂˣ) : Prop :=
  ∀ j : Fin n, ‖(α j : ℂ)‖ = 1

/-- Bridge identifying `unramifiedSatakeInvPoly` with `satakeEulerPoly (satakeMultiset α)`. -/
theorem unramifiedSatakeInvPoly_eq_satakeEulerPoly {n : ℕ} (α : Fin n → ℂˣ) :
    unramifiedSatakeInvPoly (fun j ↦ (α j : ℂ)) = satakeEulerPoly (satakeMultiset α) := by
  rw [unramifiedSatakeInvPoly_def, satakeEulerPoly_def, satakeMultiset_def, Multiset.map_coe,
    Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]; rfl

/-- **Permutation Rigidity for Complex Inverse Satake Polynomials**. -/
theorem unramifiedSatakeInvPoly_eq_iff_perm {n : ℕ} {α β : Fin n → ℂˣ} :
    unramifiedSatakeInvPoly (fun j ↦ (α j : ℂ)) = unramifiedSatakeInvPoly (fun j ↦ (β j : ℂ)) ↔
      ∃ σ : Equiv.Perm (Fin n), β = α ∘ σ := by
  rw [unramifiedSatakeInvPoly_eq_satakeEulerPoly, unramifiedSatakeInvPoly_eq_satakeEulerPoly,
    satakeEulerPoly_inj, satakeMultiset_eq_iff_perm]

/-- Compatibility between `splitBaseChangeSatake` and `splitSatakePair`. -/
theorem splitBaseChangeSatake_to_splitSatakePair {n : ℕ} (γ : Fin n → ℂˣ) :
    (satakeMultiset (splitBaseChangeSatake γ).1, satakeMultiset (splitBaseChangeSatake γ).2) =
      splitSatakePair γ :=
  (splitSatakePair_def γ).symm

/-- **Split Unitary Base-Change Rigidity**: matching split base-change Euler polynomials at
$(w, w^c)$ hold iff the unitary parameters lie in the same $\mathfrak{S}_n$-orbit. -/
theorem splitBaseChangeSatake_rigidity_iff_perm {n : ℕ} {γ₁ γ₂ : Fin n → ℂˣ} :
    (unramifiedSatakeInvPoly (fun j ↦ ((splitBaseChangeSatake γ₁).1 j : ℂ)) =
        unramifiedSatakeInvPoly (fun j ↦ ((splitBaseChangeSatake γ₂).1 j : ℂ)) ∧
      unramifiedSatakeInvPoly (fun j ↦ ((splitBaseChangeSatake γ₁).2 j : ℂ)) =
        unramifiedSatakeInvPoly (fun j ↦ ((splitBaseChangeSatake γ₂).2 j : ℂ))) ↔
      ∃ σ : Equiv.Perm (Fin n), γ₂ = γ₁ ∘ σ := by
  rw [unramifiedSatakeInvPoly_eq_satakeEulerPoly, unramifiedSatakeInvPoly_eq_satakeEulerPoly,
    unramifiedSatakeInvPoly_eq_satakeEulerPoly, unramifiedSatakeInvPoly_eq_satakeEulerPoly]
  exact satakeEulerPoly_splitSatakePair_eq_iff_perm

/-- **Split-Place Equivalence of `ConjSelfDualSatake` and Unitary Dual Invariance**:
`ConjSelfDualSatake S α` holds iff $\alpha_{w^c} = \alpha_w^{-1}$ up to permutation outside $S$. -/
theorem conjSelfDualSatake_iff_perm_inv {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 E))) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ) :
    ConjSelfDualSatake S α ↔
      ∀ w ∉ S, conjPrime E w ∉ S →
        ∃ σ : Equiv.Perm (Fin n), α (conjPrime E w) = (splitBaseChangeSatake (α w)).2 ∘ σ := by
  rw [conjSelfDualSatake_iff]
  refine forall_congr' fun w ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [eq_comm, unramifiedSatakeInvPoly_eq_iff_perm]; rfl

/-- **Split-Pair Multiset Characterization of `ConjSelfDualSatake`**. -/
theorem conjSelfDualSatake_iff_splitSatakePair {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 E))) (α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ) :
    ConjSelfDualSatake S α ↔
      ∀ w ∉ S, conjPrime E w ∉ S →
        (satakeMultiset (α w), satakeMultiset (α (conjPrime E w))) = splitSatakePair (α w) := by
  rw [conjSelfDualSatake_iff_perm_inv]
  refine forall_congr' fun w ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [splitSatakePair_def, Prod.ext_iff, eq_self_iff_true, true_and, eq_comm,
    satakeMultiset_eq_iff_perm]; rfl

/-- Split base change preserves and reflects the unit-circle Ramanujan condition. -/
theorem isUnitCircleSatake_splitBaseChangeSatake_iff {n : ℕ} (γ : Fin n → ℂˣ) :
    (IsUnitCircleSatake (splitBaseChangeSatake γ).1 ∧
      IsUnitCircleSatake (splitBaseChangeSatake γ).2) ↔ IsUnitCircleSatake γ :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun j ↦ by
    rw [splitBaseChangeSatake, Units.val_inv_eq_inv_val, norm_inv, h j, inv_one]⟩⟩

/-- Generalized Ramanujan–Petersson trace and determinant bounds for unit-circle Satake tuples. -/
theorem norm_sum_le_of_isUnitCircleSatake {n : ℕ} {α : Fin n → ℂˣ} (h : IsUnitCircleSatake α) :
    ‖∑ j : Fin n, (α j : ℂ)‖ ≤ (n : ℝ) ∧ ‖∏ j : Fin n, (α j : ℂ)‖ = 1 :=
  ⟨calc ‖∑ j : Fin n, (α j : ℂ)‖ ≤ ∑ j : Fin n, ‖(α j : ℂ)‖ := norm_sum_le _ _
     _ = ∑ _ : Fin n, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ h j
     _ = (n : ℝ) := by simp,
   by rw [norm_prod, Finset.prod_congr rfl fun j _ ↦ h j, Finset.prod_const_one]⟩

/-- Non-vanishing of `unramifiedSatakeInvPoly` off the unit circle $\|z\| \neq 1$. -/
theorem eval_unramifiedSatakeInvPoly_ne_zero_of_isUnitCircle {n : ℕ} {α : Fin n → ℂˣ}
    (h : IsUnitCircleSatake α) {z : ℂ} (hz : ‖z‖ ≠ 1) :
    (unramifiedSatakeInvPoly (fun j ↦ (α j : ℂ))).eval z ≠ 0 := by
  intro h0; obtain ⟨j, hj⟩ := (eval_unramifiedSatakeInvPoly_eq_zero_iff _ _).mp h0
  have hnorm := congrArg norm hj; rw [norm_mul, h j, one_mul, norm_one] at hnorm; exact hz hnorm

/-- **Global Split/Inert Unitary Base-Change Realization** producing `ConjSelfDualSatake S`. -/
theorem conjSelfDualSatake_of_splitInertAssembly {E : Type*} [Field E] [NumberField E]
    [IsCMField E] {n : ℕ} (S : Finset (HeightOneSpectrum (𝓞 E)))
    (isPosSplit : HeightOneSpectrum (𝓞 E) → Bool) (hOrient : IsSplitOrientationCM isPosSplit)
    (γ_split : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    (hγ_conj : ∀ w, γ_split (conjPrime E w) = γ_split w)
    (β_inert : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ)
    (hβ_sd : ∀ w, conjPrime E w = w → IsSelfDualSatakeTuple (β_inert w)) :
    let α : HeightOneSpectrum (𝓞 E) → Fin n → ℂˣ := fun w ↦
      @ite (Fin n → ℂˣ) (conjPrime E w = w) (Classical.propDecidable _) (β_inert w)
        (if isPosSplit w = true then (splitBaseChangeSatake (γ_split w)).1
         else (splitBaseChangeSatake (γ_split w)).2)
    ConjSelfDualSatake S α := by
  intro α w _ _
  by_cases hw : conjPrime E w = w
  · simp only [α, hw, ↓reduceIte]; exact (hβ_sd w hw).symm
  · have hwc : conjPrime E (conjPrime E w) ≠ conjPrime E w := by
      rw [conjPrime_conjPrime]; exact Ne.symm hw
    have hor : isPosSplit (conjPrime E w) = !isPosSplit w := hOrient w hw
    simp only [α, hw, hwc, ↓reduceIte, hγ_conj, hor]
    cases isPosSplit w
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, splitBaseChangeSatake, inv_inv]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, splitBaseChangeSatake]

end SplitUnitaryTransfer

/-! ### 2. Inert Standard and Twisted Unitary Base-Change Satake Transfers -/

section InertUnitaryTransfer

/-- Standard quadratic inert base change `BC_std`: $\beta_j \mapsto \beta_j^2$ (Labesse 2011). -/
@[expose] def inertBaseChangeSatake {n : ℕ} (β : Fin n → ℂˣ) : Fin n → ℂˣ := fun j ↦ β j ^ 2

/-- Canonical Labesse–Shin–Mok parity sign $(-1)^k \in \{\pm 1\} \subset \mathbb{C}^\times$. -/
@[expose] def labesseParitySign (k : ℕ) : ℂˣ := (-1 : ℂˣ) ^ k

/-- Square of `labesseParitySign k` equals `1`. -/
@[simp, grind =] theorem labesseParitySign_sq (k : ℕ) : labesseParitySign k ^ 2 = 1 := by
  rw [labesseParitySign, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]

/-- Inverse of `labesseParitySign k` equals `labesseParitySign k`. -/
@[simp, grind =] theorem labesseParitySign_inv (k : ℕ) :
    (labesseParitySign k)⁻¹ = labesseParitySign k :=
  inv_eq_of_mul_eq_one_left (by rw [← sq, labesseParitySign_sq])

/-- Complex norm of `labesseParitySign k` equals `1`. -/
@[simp, grind =] theorem norm_labesseParitySign (k : ℕ) : ‖(labesseParitySign k : ℂ)‖ = 1 := by
  rw [labesseParitySign, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, norm_pow,
    norm_neg, norm_one, one_pow]

/-- For even `k`, `labesseParitySign k = 1`. -/
theorem labesseParitySign_even {k : ℕ} (hk : Even k) : labesseParitySign k = 1 := by
  rcases hk with ⟨m, rfl⟩; rw [labesseParitySign, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- For odd `k`, `labesseParitySign k = -1`. -/
theorem labesseParitySign_odd {k : ℕ} (hk : Odd k) : labesseParitySign k = -1 := by
  rcases hk with ⟨m, rfl⟩
  rw [labesseParitySign, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]

/-- Twisted quadratic inert base change `BC_tw`: $\beta_j \mapsto \mu \cdot \beta_j^2$. -/
@[expose] def standardSignBaseChangeSatake {n : ℕ} (μ : ℂˣ) (β : Fin n → ℂˣ) : Fin n → ℂˣ :=
  fun j ↦ μ * β j ^ 2

/-- At trivial sign $\mu = 1$, `standardSignBaseChangeSatake` equals `inertBaseChangeSatake`. -/
@[simp, grind =] theorem standardSignBaseChangeSatake_one {n : ℕ} (β : Fin n → ℂˣ) :
    standardSignBaseChangeSatake 1 β = inertBaseChangeSatake β :=
  funext fun j ↦ by simp [standardSignBaseChangeSatake, inertBaseChangeSatake]

/-- **Reversed Euler Polynomial Squaring (`BC_std`)**: $Q_v(X) Q_v(-X) = Q_{\mathrm{BC}}(X^2)$. -/
theorem eulerPoly_mul_neg_eq_inertBaseChangeSatake_comp_sq {n : ℕ} (β : Fin n → ℂˣ) :
    unramifiedSatakeInvPoly (fun j ↦ (β j : ℂ)) *
        (unramifiedSatakeInvPoly (fun j ↦ (β j : ℂ))).comp (-X) =
      (unramifiedSatakeInvPoly (fun j ↦ (inertBaseChangeSatake β j : ℂ))).comp (X ^ 2) := by
  rw [unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_def, Polynomial.prod_comp,
    Polynomial.prod_comp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [sub_comp, one_comp, mul_comp, C_comp, X_comp, sub_comp, one_comp, mul_comp, C_comp, X_comp]
  simp only [inertBaseChangeSatake, Units.val_pow_eq_pow_val, map_pow]; ring

/-- Scaling relation expressing `standardSignBaseChangeSatake μ β` via $X \mapsto \mu X$. -/
theorem eulerPoly_standardSignBaseChangeSatake {n : ℕ} (μ : ℂˣ) (β : Fin n → ℂˣ) :
    unramifiedSatakeInvPoly (fun j ↦ (standardSignBaseChangeSatake μ β j : ℂ)) =
      (unramifiedSatakeInvPoly (fun j ↦ (inertBaseChangeSatake β j : ℂ))).comp (C (μ : ℂ) * X) := by
  rw [unramifiedSatakeInvPoly_comp_C_mul_X]; rfl

/-- **Twisted Euler Squaring (`BC_tw`)**: $Q_v(X) Q_v(-X) = Q_{\mathrm{tw}}(\mu^{-1} X^2)$. -/
theorem eulerPoly_mul_neg_eq_standardSignBaseChangeSatake_comp_sq {n : ℕ}
    (μ : ℂˣ) (β : Fin n → ℂˣ) :
    unramifiedSatakeInvPoly (fun j ↦ (β j : ℂ)) *
        (unramifiedSatakeInvPoly (fun j ↦ (β j : ℂ))).comp (-X) =
      (unramifiedSatakeInvPoly (fun j ↦ (standardSignBaseChangeSatake μ β j : ℂ))).comp
        (C (((μ⁻¹ : ℂˣ) : ℂ)) * X ^ 2) := by
  rw [eulerPoly_mul_neg_eq_inertBaseChangeSatake_comp_sq, eulerPoly_standardSignBaseChangeSatake,
    Polynomial.comp_assoc]
  congr 1
  simp only [mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

/-- Characterization of `IsSelfDualSatakeTuple` by permutation invariance under inversion. -/
theorem isSelfDualSatakeTuple_iff_perm_inv {n : ℕ} (β : Fin n → ℂˣ) :
    IsSelfDualSatakeTuple β ↔ ∃ σ : Equiv.Perm (Fin n), (fun j ↦ (β j)⁻¹) = β ∘ σ := by
  rw [IsSelfDualSatakeTuple, eq_comm, unramifiedSatakeInvPoly_eq_iff_perm]

/-- Standard quadratic inert base change `BC_std` preserves self-duality. -/
theorem isSelfDualSatakeTuple_inertBaseChangeSatake {n : ℕ} {β : Fin n → ℂˣ}
    (hβ : IsSelfDualSatakeTuple β) : IsSelfDualSatakeTuple (inertBaseChangeSatake β) := by
  obtain ⟨σ, hσ⟩ := (isSelfDualSatakeTuple_iff_perm_inv β).mp hβ
  refine (isSelfDualSatakeTuple_iff_perm_inv _).mpr ⟨σ, funext fun j ↦ ?_⟩
  have hj := congrFun hσ j; dsimp only [Function.comp_apply, inertBaseChangeSatake] at hj ⊢
  rw [← inv_pow, hj]

/-- Twisted quadratic inert base change `BC_tw` preserves self-duality whenever $\mu^2 = 1$. -/
theorem isSelfDualSatakeTuple_standardSignBaseChangeSatake {n : ℕ} {μ : ℂˣ} (hμ : μ ^ 2 = 1)
    {β : Fin n → ℂˣ} (hβ : IsSelfDualSatakeTuple β) :
    IsSelfDualSatakeTuple (standardSignBaseChangeSatake μ β) := by
  have hμ_inv : μ⁻¹ = μ := inv_eq_of_mul_eq_one_left (by rwa [← sq])
  obtain ⟨σ, hσ⟩ := (isSelfDualSatakeTuple_iff_perm_inv β).mp hβ
  refine (isSelfDualSatakeTuple_iff_perm_inv _).mpr ⟨σ, funext fun j ↦ ?_⟩
  have hj := congrFun hσ j; dsimp only [Function.comp_apply, standardSignBaseChangeSatake] at hj ⊢
  rw [mul_inv, hμ_inv, ← inv_pow, hj, mul_comm]

/-- Exact unit-circle equivalence $\|\beta_j^2\| = 1 \iff \|\beta_j\| = 1$ for `BC_std`. -/
theorem norm_inertBaseChangeSatake_eq_one_iff {n : ℕ} (β : Fin n → ℂˣ) (j : Fin n) :
    ‖(inertBaseChangeSatake β j : ℂ)‖ = 1 ↔ ‖(β j : ℂ)‖ = 1 := by
  rw [inertBaseChangeSatake, Units.val_pow_eq_pow_val, norm_pow]
  exact ⟨fun h ↦ (sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg (β j : ℂ)]),
    fun h ↦ by rw [h, one_pow]⟩

/-- Exact unit-circle equivalence $\|\mu \beta_j^2\| = 1 \iff \|\beta_j\| = 1$ when $\|\mu\| = 1$.
-/
theorem norm_standardSignBaseChangeSatake_eq_one_iff {n : ℕ} {μ : ℂˣ} (hμ : ‖(μ : ℂ)‖ = 1)
    (β : Fin n → ℂˣ) (j : Fin n) :
    ‖(standardSignBaseChangeSatake μ β j : ℂ)‖ = 1 ↔ ‖(β j : ℂ)‖ = 1 := by
  rw [standardSignBaseChangeSatake, Units.val_mul, norm_mul, hμ, one_mul]
  exact norm_inertBaseChangeSatake_eq_one_iff β j

/-- Tuple-level unit-circle preservation and reflection for `inertBaseChangeSatake`. -/
theorem isUnitCircleSatake_inertBaseChangeSatake_iff {n : ℕ} (β : Fin n → ℂˣ) :
    IsUnitCircleSatake (inertBaseChangeSatake β) ↔ IsUnitCircleSatake β :=
  forall_congr' fun j ↦ norm_inertBaseChangeSatake_eq_one_iff β j

/-- Tuple-level unit-circle preservation and reflection for `standardSignBaseChangeSatake`. -/
theorem isUnitCircleSatake_standardSignBaseChangeSatake_iff {n : ℕ} {μ : ℂˣ}
    (hμ : ‖(μ : ℂ)‖ = 1) (β : Fin n → ℂˣ) :
    IsUnitCircleSatake (standardSignBaseChangeSatake μ β) ↔ IsUnitCircleSatake β :=
  forall_congr' fun j ↦ norm_standardSignBaseChangeSatake_eq_one_iff hμ β j

/-- Ramanujan–Petersson trace/determinant bounds and open-disk non-vanishing for `BC_tw`. -/
theorem ramanujan_bounds_standardSignBaseChangeSatake {n : ℕ} {μ : ℂˣ} (hμ : ‖(μ : ℂ)‖ = 1)
    {β : Fin n → ℂˣ} (hβ : IsUnitCircleSatake β) :
    ‖∑ j : Fin n, (standardSignBaseChangeSatake μ β j : ℂ)‖ ≤ (n : ℝ) ∧
      ‖∏ j : Fin n, (standardSignBaseChangeSatake μ β j : ℂ)‖ = 1 ∧
      ∀ z : ℂ, ‖z‖ < 1 →
        (unramifiedSatakeInvPoly (fun j ↦ (standardSignBaseChangeSatake μ β j : ℂ))).eval z ≠ 0 :=
  let hbc := (isUnitCircleSatake_standardSignBaseChangeSatake_iff hμ β).mpr hβ
  let hbd := norm_sum_le_of_isUnitCircleSatake hbc
  ⟨hbd.1, hbd.2, fun _ hz ↦ eval_unramifiedSatakeInvPoly_ne_zero_of_isUnitCircle hbc hz.ne⟩

/-- **Inert Quadratic Base-Change Preservation of Frobenius Weil Purity ($q_v \mapsto q_v^2$)**. -/
theorem isWeilPureFrobPoly_inertBaseChange {q wt : ℕ}
    {P P_bc : (AlgebraicClosure ℚ)[X]} {μ : (AlgebraicClosure ℚ)ˣ}
    (hμ : ∀ ι : AlgebraicClosure ℚ →+* ℂ, ‖ι (μ : AlgebraicClosure ℚ)‖ = 1)
    (hsq : P_bc.comp (C (((μ⁻¹ : (AlgebraicClosure ℚ)ˣ) : AlgebraicClosure ℚ)) * X ^ 2) =
      P * P.comp (-X))
    (hpure : IsWeilPureFrobPoly q wt P) :
    IsWeilPureFrobPoly (q ^ 2) wt P_bc := by
  intro ι z hz h0
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (ι (μ : AlgebraicClosure ℚ) * z)
    (by positivity : 0 < 2)
  have hμ_ne : ι (μ : AlgebraicClosure ℚ) ≠ 0 := fun hzero ↦ by
    have h1 := hμ ι; rw [hzero, norm_zero] at h1; exact zero_ne_one h1
  have hu_ne : u ≠ 0 := fun hzero ↦ mul_ne_zero hμ_ne hz (by simpa [hzero] using hu.symm)
  have hmap := congrArg (Polynomial.map ι) hsq
  simp only [Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_neg, Polynomial.map_X] at hmap
  have hev := congrArg (Polynomial.eval u) hmap
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, hu, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul, h0,
    Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_X] at hev
  have hu_inv : ‖u‖⁻¹ = (q : ℝ) ^ ((wt : ℝ) / 2) :=
    (mul_eq_zero.mp hev.symm).elim (hpure ι u hu_ne)
      (fun hneg ↦ by simpa [norm_neg] using hpure ι (-u) (neg_ne_zero.mpr hu_ne) hneg)
  have hz_norm : ‖z‖ = ‖u‖ ^ 2 := by
    have h := congrArg norm hu; rw [norm_pow, norm_mul, hμ ι, one_mul] at h; exact h.symm
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  rw [hz_norm, ← inv_pow, hu_inv, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_nn, mul_comm,
    Real.rpow_mul hq_nn, Real.rpow_natCast, Nat.cast_pow]

/-- Standard (`μ = 1`) specialization of `isWeilPureFrobPoly_inertBaseChange`. -/
theorem isWeilPureFrobPoly_inertBaseChange_std {q wt : ℕ} {P P_bc : (AlgebraicClosure ℚ)[X]}
    (hsq : P_bc.comp (X ^ 2) = P * P.comp (-X)) (hpure : IsWeilPureFrobPoly q wt P) :
    IsWeilPureFrobPoly (q ^ 2) wt P_bc :=
  isWeilPureFrobPoly_inertBaseChange (μ := (1 : (AlgebraicClosure ℚ)ˣ))
    (fun _ ↦ by rw [Units.val_one, map_one, norm_one]) (by simpa using hsq) hpure

end InertUnitaryTransfer

/-! ### 3. Elliptic Endoscopic Partition Transfer `U(n₁) × U(n₂) → U(n₁ + n₂)` -/

section EndoscopicPartitionTransfer

/-- Elliptic endoscopic Satake tuple transfer `(α₁, α₂) ↦ (χ₁ α₁, χ₂ α₂)` for
`U(n₁) × U(n₂) → U(n₁ + n₂)`. -/
@[expose] def endoscopicSatakeTransfer {n₁ n₂ : ℕ} (χ₁ χ₂ : ℂˣ)
    (α₁ : Fin n₁ → ℂˣ) (α₂ : Fin n₂ → ℂˣ) : Fin (n₁ + n₂) → ℂˣ :=
  Fin.addCases (fun j ↦ χ₁ * α₁ j) (fun j ↦ χ₂ * α₂ j)

/-- Place-indexed global elliptic endoscopic Satake family on `ι`. -/
@[expose] def endoscopicSatakeFamily {ι : Type*} {n₁ n₂ : ℕ}
    (χ₁ χ₂ : ι → ℂˣ) (α₁ : ι → Fin n₁ → ℂˣ) (α₂ : ι → Fin n₂ → ℂˣ) : ι → Fin (n₁ + n₂) → ℂˣ :=
  fun w ↦ endoscopicSatakeTransfer (χ₁ w) (χ₂ w) (α₁ w) (α₂ w)

/-- Conjugate-self-duality of a twisting character $\chi$ outside $S$:
$\chi(w^c) = \chi(w)^{-1}$ whenever $w, w^c \notin S$. -/
@[expose] def IsConjSelfDualChar {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (S : Finset (HeightOneSpectrum (𝓞 E))) (χ : HeightOneSpectrum (𝓞 E) → ℂˣ) : Prop :=
  ∀ w ∉ S, conjPrime E w ∉ S → χ (conjPrime E w) = (χ w)⁻¹

/-- Every constant Labesse–Mok parity character satisfies `IsConjSelfDualChar S`. -/
theorem isConjSelfDualChar_labesseParitySign {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (S : Finset (HeightOneSpectrum (𝓞 E))) (k : ℕ) :
    IsConjSelfDualChar S (fun _ ↦ labesseParitySign k) :=
  fun _ _ _ ↦ (labesseParitySign_inv k).symm

/-- **Multiplicative Endoscopic Euler Polynomial Transfer**:
$Q_{n_1}(\chi_1 X) \cdot Q_{n_2}(\chi_2 X) = Q_n(X)$. -/
theorem unramifiedSatakeInvPoly_endoscopicSatakeTransfer {n₁ n₂ : ℕ}
    (χ₁ χ₂ : ℂˣ) (α₁ : Fin n₁ → ℂˣ) (α₂ : Fin n₂ → ℂˣ) :
    unramifiedSatakeInvPoly (fun j ↦ (endoscopicSatakeTransfer χ₁ χ₂ α₁ α₂ j : ℂ)) =
      (unramifiedSatakeInvPoly (fun j ↦ (α₁ j : ℂ))).comp (C (χ₁ : ℂ) * X) *
        (unramifiedSatakeInvPoly (fun j ↦ (α₂ j : ℂ))).comp (C (χ₂ : ℂ) * X) := by
  rw [unramifiedSatakeInvPoly_def, Fin.prod_univ_add, unramifiedSatakeInvPoly_comp_C_mul_X,
    unramifiedSatakeInvPoly_comp_C_mul_X, unramifiedSatakeInvPoly_def,
    unramifiedSatakeInvPoly_def]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun j _ ↦ by simp [endoscopicSatakeTransfer, Fin.addCases_left])
    (Finset.prod_congr rfl fun j _ ↦ by simp [endoscopicSatakeTransfer, Fin.addCases_right])

private lemma absNorm_halfShift_add {E : Type*} [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E)) (a b : ℕ) :
    ((Ideal.absNorm w.asIdeal : ℂ) ^ (((((a + b : ℕ) : ℝ) - 1) / 2 : ℝ) : ℂ)) =
      ((Ideal.absNorm w.asIdeal : ℂ) ^ (((b : ℝ) / 2 : ℝ) : ℂ)) *
        ((Ideal.absNorm w.asIdeal : ℂ) ^ ((((a : ℝ) - 1) / 2 : ℝ) : ℂ)) := by
  have hN_pos : (0 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot))
  have hcast : (Ideal.absNorm w.asIdeal : ℂ) = ((Ideal.absNorm w.asIdeal : ℝ) : ℂ) := by norm_cast
  rw [hcast, ← Complex.ofReal_cpow hN_pos.le, ← Complex.ofReal_cpow hN_pos.le,
    ← Complex.ofReal_cpow hN_pos.le, ← Complex.ofReal_mul, ← Real.rpow_add hN_pos]
  congr 2; push_cast; ring

/-- **Frobenius-Normalized Endoscopic Euler Polynomial Factorization**. -/
theorem frobNormalizedSatakePoly_endoscopicSatakeFamily {E : Type*} [Field E] [NumberField E]
    {n₁ n₂ : ℕ} (w : HeightOneSpectrum (𝓞 E)) (χ₁ χ₂ : HeightOneSpectrum (𝓞 E) → ℂˣ)
    (α₁ : HeightOneSpectrum (𝓞 E) → Fin n₁ → ℂˣ) (α₂ : HeightOneSpectrum (𝓞 E) → Fin n₂ → ℂˣ) :
    frobNormalizedSatakePoly w (endoscopicSatakeFamily χ₁ χ₂ α₁ α₂) =
      (frobNormalizedSatakePoly w α₁).comp
          (C (((Ideal.absNorm w.asIdeal : ℂ) ^ (((n₂ : ℝ) / 2 : ℝ) : ℂ)) * (χ₁ w : ℂ)) * X) *
        (frobNormalizedSatakePoly w α₂).comp
          (C (((Ideal.absNorm w.asIdeal : ℂ) ^ (((n₁ : ℝ) / 2 : ℝ) : ℂ)) * (χ₂ w : ℂ)) * X) := by
  rw [frobNormalizedSatakePoly_def, frobNormalizedSatakePoly_def, frobNormalizedSatakePoly_def,
    unramifiedSatakeInvPoly_comp_C_mul_X, unramifiedSatakeInvPoly_comp_C_mul_X,
    unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_def,
    Fin.prod_univ_add]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ ↦ ?_) (Finset.prod_congr rfl fun j _ ↦ ?_)
  · simp only [endoscopicSatakeFamily, endoscopicSatakeTransfer, Fin.addCases_left, Units.val_mul]
    rw [absNorm_halfShift_add w n₁ n₂]; congr 3; ring
  · simp only [endoscopicSatakeFamily, endoscopicSatakeTransfer, Fin.addCases_right, Units.val_mul]
    have hc := absNorm_halfShift_add w n₂ n₁; rw [add_comm n₂ n₁] at hc; rw [hc]; congr 3; ring

/-- All-parity elliptic endoscopic inert unitary parameter transfer
$\mathrm{U}(n_1) \times \mathrm{U}(n_2) \to \mathrm{U}(n_1 + n_2)$ with Labesse–Mok signs
$s_1 = (-1)^{n_2}$, $s_2 = (-1)^{n_1}$. -/
@[expose] def endoscopicInertParam {n₁ n₂ : ℕ}
    (z₁ : Fin (n₁ / 2) → ℂˣ) (z₂ : Fin (n₂ / 2) → ℂˣ) : Fin ((n₁ + n₂) / 2) → ℂˣ := fun i ↦
  if h1 : i.1 < n₁ / 2 then labesseParitySign n₂ * z₁ ⟨i.1, h1⟩
  else if h2 : i.1 < n₁ / 2 + n₂ / 2 then labesseParitySign n₁ * z₂ ⟨i.1 - n₁ / 2, by omega⟩
  else (-1 : ℂˣ)

private lemma satakeMultiset_endoscopicInertParam_aux {n₁ n₂ : ℕ}
    (z₁ : Fin (n₁ / 2) → ℂˣ) (z₂ : Fin (n₂ / 2) → ℂˣ) :
    satakeMultiset (endoscopicInertParam z₁ z₂) =
      (satakeMultiset z₁).map (labesseParitySign n₂ * ·) +
        (satakeMultiset z₂).map (labesseParitySign n₁ * ·) +
        if n₁ % 2 = 1 ∧ n₂ % 2 = 1 then {(-1 : ℂˣ)} else 0 := by
  rw [satakeMultiset_def, satakeMultiset_def, satakeMultiset_def]
  by_cases hodd : n₁ % 2 = 1 ∧ n₂ % 2 = 1
  · have hlist : List.ofFn (endoscopicInertParam z₁ z₂) =
        (List.ofFn z₁).map (labesseParitySign n₂ * ·) ++
          (List.ofFn z₂).map (labesseParitySign n₁ * ·) ++ [(-1 : ℂˣ)] := by
      refine List.ext_getElem (by simp; omega) fun i hi1 _ ↦ ?_
      simp only [List.getElem_ofFn, endoscopicInertParam]
      by_cases h1 : i < n₁ / 2
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_map, List.getElem_ofFn]; simp [h1]
      · by_cases h2 : i < n₁ / 2 + n₂ / 2
        · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
            List.getElem_map, List.getElem_ofFn]; simp [h1, h2]
        · rw [List.getElem_append_right (by simp; omega)]; simp [h1, h2]
    simp only [hodd, and_self, ↓reduceIte, hlist, Multiset.map_coe, ← Multiset.coe_singleton,
      Multiset.coe_add]
  · have hlist : List.ofFn (endoscopicInertParam z₁ z₂) =
        (List.ofFn z₁).map (labesseParitySign n₂ * ·) ++
          (List.ofFn z₂).map (labesseParitySign n₁ * ·) := by
      refine List.ext_getElem (by simp; omega) fun i hi1 _ ↦ ?_
      simp only [List.getElem_ofFn, endoscopicInertParam]
      by_cases h1 : i < n₁ / 2
      · rw [List.getElem_append_left (by simp; omega), List.getElem_map, List.getElem_ofFn]
        simp [h1]
      · have h2 : i < n₁ / 2 + n₂ / 2 := by simp only [List.length_ofFn] at hi1; omega
        rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_ofFn]
        simp [h1, h2]
    simp only [hodd, ↓reduceIte, add_zero, hlist, Multiset.map_coe, Multiset.coe_add]

/-- **All-Parity Labesse–Mok Inert Endoscopic Transfer (`U(n₁) × U(n₂) → U(n₁ + n₂)`)**. -/
theorem inertSatakeMultiset_endoscopicInertParam {n₁ n₂ : ℕ}
    (z₁ : Fin (n₁ / 2) → ℂˣ) (z₂ : Fin (n₂ / 2) → ℂˣ) :
    inertSatakeMultiset (n₁ + n₂) (endoscopicInertParam z₁ z₂) =
      (inertSatakeMultiset n₁ z₁).map (labesseParitySign n₂ * ·) +
        (inertSatakeMultiset n₂ z₂).map (labesseParitySign n₁ * ·) := by
  have hinv_map : ∀ (k : ℕ) (M : Multiset ℂˣ), (M.map (labesseParitySign k * ·)).map Inv.inv =
      (M.map Inv.inv).map (labesseParitySign k * ·) := fun k M ↦ by
    rw [Multiset.map_map, Multiset.map_map]; exact Multiset.map_congr rfl fun u _ ↦ by
      simp [mul_comm]
  rw [inertSatakeMultiset_def, inertSatakeMultiset_def, inertSatakeMultiset_def,
    ← map_inv_satakeMultiset, ← map_inv_satakeMultiset, ← map_inv_satakeMultiset,
    satakeMultiset_endoscopicInertParam_aux, Multiset.map_add, Multiset.map_add, Multiset.map_add,
    Multiset.map_add, Multiset.map_add, Multiset.map_add, hinv_map, hinv_map]
  rcases Nat.mod_two_eq_zero_or_one n₁ with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one n₂ with h2 | h2
  · simp only [h1, h2, show (n₁ + n₂) % 2 = 0 by omega, zero_ne_one, and_false, ↓reduceIte,
      add_zero, Multiset.map_zero]; ac_rfl
  · simp only [h1, h2, show (n₁ + n₂) % 2 = 1 by omega, zero_ne_one, false_and, ↓reduceIte,
      add_zero, Multiset.map_zero, Multiset.map_singleton,
      labesseParitySign_even (Nat.even_iff.mpr h1), mul_one]; ac_rfl
  · simp only [h1, h2, show (n₁ + n₂) % 2 = 1 by omega, zero_ne_one, and_false, ↓reduceIte,
      add_zero, Multiset.map_zero, Multiset.map_singleton,
      labesseParitySign_even (Nat.even_iff.mpr h2), mul_one]; ac_rfl
  · simp only [h1, h2, show (n₁ + n₂) % 2 = 0 by omega, zero_ne_one, and_self, ↓reduceIte,
      add_zero, Multiset.map_singleton, labesseParitySign_odd (Nat.odd_iff.mpr h2),
      labesseParitySign_odd (Nat.odd_iff.mpr h1), mul_one, inv_neg, inv_one]; ac_rfl

/-- Euler polynomial factorization corollary of `inertSatakeMultiset_endoscopicInertParam`. -/
theorem satakeEulerPoly_endoscopicInertParam {n₁ n₂ : ℕ}
    (z₁ : Fin (n₁ / 2) → ℂˣ) (z₂ : Fin (n₂ / 2) → ℂˣ) :
    satakeEulerPoly (inertSatakeMultiset (n₁ + n₂) (endoscopicInertParam z₁ z₂)) =
      (satakeEulerPoly (inertSatakeMultiset n₁ z₁)).comp (C (labesseParitySign n₂ : ℂ) * X) *
        (satakeEulerPoly (inertSatakeMultiset n₂ z₂)).comp (C (labesseParitySign n₁ : ℂ) * X) := by
  have hscale : ∀ (c : ℂˣ) (M : Multiset ℂˣ),
      satakeEulerPoly (M.map (c * ·)) = (satakeEulerPoly M).comp (C (c : ℂ) * X) := fun c M ↦ by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons u M ih =>
      rw [Multiset.map_cons, satakeEulerPoly_cons, satakeEulerPoly_cons, Polynomial.mul_comp, ih]
      congr 1; simp only [sub_comp, one_comp, mul_comp, C_comp, X_comp, Units.val_mul, map_mul]
      ring
  rw [inertSatakeMultiset_endoscopicInertParam, satakeEulerPoly_add, hscale, hscale]

private lemma endoscopicSatakeTransfer_inv {n₁ n₂ : ℕ} (χ₁ χ₂ : ℂˣ)
    (α₁ : Fin n₁ → ℂˣ) (α₂ : Fin n₂ → ℂˣ) :
    (fun j ↦ (((endoscopicSatakeTransfer χ₁ χ₂ α₁ α₂ j)⁻¹ : ℂˣ) : ℂ)) =
      (fun j ↦ (endoscopicSatakeTransfer χ₁⁻¹ χ₂⁻¹ (fun k ↦ (α₁ k)⁻¹) (fun k ↦ (α₂ k)⁻¹) j : ℂ)) :=
  funext fun j ↦ Fin.addCases
    (fun k ↦ by simp [endoscopicSatakeTransfer, mul_comm])
    (fun k ↦ by simp [endoscopicSatakeTransfer, mul_comm]) j

/-- **Conjugate-Self-Duality Preservation Under Endoscopic Transfer**. -/
theorem conjSelfDualSatake_endoscopicSatakeFamily {E : Type*} [Field E] [NumberField E]
    [IsCMField E] [DecidableEq (HeightOneSpectrum (𝓞 E))] {n₁ n₂ : ℕ}
    {S₁ S₂ : Finset (HeightOneSpectrum (𝓞 E))} {χ₁ χ₂ : HeightOneSpectrum (𝓞 E) → ℂˣ}
    {α₁ : HeightOneSpectrum (𝓞 E) → Fin n₁ → ℂˣ} {α₂ : HeightOneSpectrum (𝓞 E) → Fin n₂ → ℂˣ}
    (h₁ : ConjSelfDualSatake S₁ α₁) (h₂ : ConjSelfDualSatake S₂ α₂)
    (hχ₁ : IsConjSelfDualChar S₁ χ₁) (hχ₂ : IsConjSelfDualChar S₂ χ₂) :
    ConjSelfDualSatake (S₁ ∪ S₂) (endoscopicSatakeFamily χ₁ χ₂ α₁ α₂) := by
  intro w hw hwc
  have hw₁ : w ∉ S₁ := fun h ↦ hw (Finset.mem_union_left S₂ h)
  have hw₂ : w ∉ S₂ := fun h ↦ hw (Finset.mem_union_right S₁ h)
  have hwc₁ : conjPrime E w ∉ S₁ := fun h ↦ hwc (Finset.mem_union_left S₂ h)
  have hwc₂ : conjPrime E w ∉ S₂ := fun h ↦ hwc (Finset.mem_union_right S₁ h)
  change unramifiedSatakeInvPoly (fun j ↦ (endoscopicSatakeTransfer _ _ _ _ j : ℂ)) =
    unramifiedSatakeInvPoly (fun j ↦ (((endoscopicSatakeTransfer _ _ _ _ j)⁻¹ : ℂˣ) : ℂ))
  rw [endoscopicSatakeTransfer_inv, unramifiedSatakeInvPoly_endoscopicSatakeTransfer,
    unramifiedSatakeInvPoly_endoscopicSatakeTransfer,
    h₁ w hw₁ hwc₁, h₂ w hw₂ hwc₂, hχ₁ w hw₁ hwc₁, hχ₂ w hw₂ hwc₂]

/-- Self-duality preservation under `endoscopicSatakeTransfer` for $\chi_1^2 = \chi_2^2 = 1$. -/
theorem isSelfDualSatakeTuple_endoscopicSatakeTransfer {n₁ n₂ : ℕ}
    {χ₁ χ₂ : ℂˣ} (hχ₁ : χ₁ ^ 2 = 1) (hχ₂ : χ₂ ^ 2 = 1)
    {α₁ : Fin n₁ → ℂˣ} {α₂ : Fin n₂ → ℂˣ}
    (h₁ : IsSelfDualSatakeTuple α₁) (h₂ : IsSelfDualSatakeTuple α₂) :
    IsSelfDualSatakeTuple (endoscopicSatakeTransfer χ₁ χ₂ α₁ α₂) := by
  rw [IsSelfDualSatakeTuple, endoscopicSatakeTransfer_inv,
    unramifiedSatakeInvPoly_endoscopicSatakeTransfer,
    unramifiedSatakeInvPoly_endoscopicSatakeTransfer,
    inv_eq_of_mul_eq_one_left (by rwa [← sq]), inv_eq_of_mul_eq_one_left (by rwa [← sq]), h₁, h₂]

/-- **Weil-Purity Scaling Shift** from $\mathrm{wt}_1$ to $\mathrm{wt}_1 + \mathrm{wt}_2$. -/
theorem isWeilPureFrobPoly_comp_scale {q : ℕ} (hq : 1 ≤ q) {wt₁ wt₂ : ℕ}
    {P : (AlgebraicClosure ℚ)[X]} {c : AlgebraicClosure ℚ}
    (hc : ∀ ι : AlgebraicClosure ℚ →+* ℂ, ‖ι c‖ = (q : ℝ) ^ ((wt₂ : ℝ) / 2))
    (hpure : IsWeilPureFrobPoly q wt₁ P) :
    IsWeilPureFrobPoly q (wt₁ + wt₂) (P.comp (C c * X)) := by
  intro ι z hz h0
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hr_pos : 0 < (q : ℝ) ^ ((wt₂ : ℝ) / 2) := Real.rpow_pos_of_pos hq_pos _
  have hc_ne : ι c ≠ 0 := fun hzero ↦ hr_pos.ne (by simpa [hzero] using hc ι)
  rw [Polynomial.map_comp, Polynomial.map_mul, map_C, map_X, Polynomial.eval_comp,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h0
  have hcz := hpure ι (ι c * z) (mul_ne_zero hc_ne hz) h0
  rw [norm_mul, mul_inv, hc ι] at hcz
  have hmul := congrArg (fun x : ℝ ↦ (q : ℝ) ^ ((wt₂ : ℝ) / 2) * x) hcz
  rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul, ← Real.rpow_add hq_pos] at hmul
  rw [hmul]; congr 1; push_cast; ring

/-- **Endoscopic Preservation of Frobenius Weil Purity** at weight $n_1 + n_2 - 1$. -/
theorem isWeilPureFrobPoly_endoscopicTransfer {q n₁ n₂ : ℕ} (hq : 1 ≤ q)
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) {P₁ P₂ : (AlgebraicClosure ℚ)[X]} {c₁ c₂ : AlgebraicClosure ℚ}
    (hc₁ : ∀ ι : AlgebraicClosure ℚ →+* ℂ, ‖ι c₁‖ = (q : ℝ) ^ ((n₂ : ℝ) / 2))
    (hc₂ : ∀ ι : AlgebraicClosure ℚ →+* ℂ, ‖ι c₂‖ = (q : ℝ) ^ ((n₁ : ℝ) / 2))
    (h₁ : IsWeilPureFrobPoly q (n₁ - 1) P₁) (h₂ : IsWeilPureFrobPoly q (n₂ - 1) P₂) :
    IsWeilPureFrobPoly q (n₁ + n₂ - 1) (P₁.comp (C c₁ * X) * P₂.comp (C c₂ * X)) :=
  IsWeilPureFrobPoly.mul
    ((by omega : n₁ - 1 + n₂ = n₁ + n₂ - 1) ▸ isWeilPureFrobPoly_comp_scale hq hc₁ h₁)
    ((by omega : n₂ - 1 + n₁ = n₁ + n₂ - 1) ▸ isWeilPureFrobPoly_comp_scale hq hc₂ h₂)

/-- Unit-circle temperedness preservation under `endoscopicSatakeTransfer`. -/
theorem isUnitCircleSatake_endoscopicSatakeTransfer {n₁ n₂ : ℕ}
    {χ₁ χ₂ : ℂˣ} (hχ₁ : ‖(χ₁ : ℂ)‖ = 1) (hχ₂ : ‖(χ₂ : ℂ)‖ = 1)
    {α₁ : Fin n₁ → ℂˣ} {α₂ : Fin n₂ → ℂˣ}
    (h₁ : IsUnitCircleSatake α₁) (h₂ : IsUnitCircleSatake α₂) :
    IsUnitCircleSatake (endoscopicSatakeTransfer χ₁ χ₂ α₁ α₂) := fun j ↦
  Fin.addCases (fun k ↦ by simp [endoscopicSatakeTransfer, hχ₁, h₁ k])
    (fun k ↦ by simp [endoscopicSatakeTransfer, hχ₂, h₂ k]) j

/-- Ramanujan–Petersson trace/determinant bounds and open-disk non-vanishing for
`endoscopicSatakeTransfer`. -/
theorem ramanujan_and_openDisk_endoscopicSatakeTransfer {n₁ n₂ : ℕ}
    {χ₁ χ₂ : ℂˣ} (hχ₁ : ‖(χ₁ : ℂ)‖ = 1) (hχ₂ : ‖(χ₂ : ℂ)‖ = 1)
    {α₁ : Fin n₁ → ℂˣ} {α₂ : Fin n₂ → ℂˣ}
    (h₁ : IsUnitCircleSatake α₁) (h₂ : IsUnitCircleSatake α₂) :
    ‖∑ j : Fin (n₁ + n₂), (endoscopicSatakeTransfer χ₁ χ₂ α₁ α₂ j : ℂ)‖ ≤ ((n₁ + n₂ : ℕ) : ℝ) ∧
      ‖∏ j : Fin (n₁ + n₂), (endoscopicSatakeTransfer χ₁ χ₂ α₁ α₂ j : ℂ)‖ = 1 ∧
      ∀ z : ℂ, ‖z‖ < 1 →
        (unramifiedSatakeInvPoly (fun j ↦ (endoscopicSatakeTransfer χ₁ χ₂ α₁ α₂ j : ℂ))).eval z ≠
          0 :=
  let huc := isUnitCircleSatake_endoscopicSatakeTransfer hχ₁ hχ₂ h₁ h₂
  let hbd := norm_sum_le_of_isUnitCircleSatake huc
  ⟨hbd.1, hbd.2, fun _ hz ↦ eval_unramifiedSatakeInvPoly_ne_zero_of_isUnitCircle huc hz.ne⟩

end EndoscopicPartitionTransfer

/-! ### 4. Endoscopic-to-Galois Compatible-System Transfer -/

section EndoscopicGaloisTransfer

/-- Complex-conjugation outer automorphism of `Field.absoluteGaloisGroup E` for a CM field $E$. -/
abbrev cmConjAut (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    Field.absoluteGaloisGroup E →* Field.absoluteGaloisGroup E :=
  (TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv).toMonoidHom

/-- Bridge identifying `CaraianiLocalGlobal.glToLinRep ρ` with `GaloisRep.glRepresentation ρ`. -/
theorem glToLinRep_eq_glRepresentation {G k : Type*} [Group G] [CommRing k] {n : ℕ}
    (ρ : G →* GL (Fin n) k) : glToLinRep ρ = PaperLib.GaloisRep.glRepresentation ρ :=
  MonoidHom.ext fun g ↦ LinearMap.ext fun v ↦ funext fun i ↦ by
    rw [glToLinRep_apply, PaperLib.GaloisRep.glRepresentation_apply]

/-- Character twist $\rho \otimes \psi : G \to \mathrm{GL}_n(K)$ sending
$g \mapsto \psi(g) \cdot \rho(g)$. -/
@[expose] def twistGLRep {G K : Type*} [Group G] [CommRing K] {n : ℕ}
    (ψ : G →* Kˣ) (ρ : G →* GL (Fin n) K) : G →* GL (Fin n) K where
  toFun g := Matrix.GeneralLinearGroup.scalar (Fin n) (ψ g) * ρ g
  map_one' := by simp
  map_mul' g h := by
    have hsm : ∀ (c : Kˣ) (M : Matrix (Fin n) (Fin n) K),
        (Matrix.GeneralLinearGroup.scalar (Fin n) c : Matrix (Fin n) (Fin n) K) * M =
          (c : K) • M := fun c M ↦ by ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_mul]
    apply Units.ext; rw [map_mul ρ]; simp only [Units.val_mul]
    rw [hsm, hsm, hsm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, map_mul ψ, Units.val_mul]

/-- Pointwise evaluation of `twistGLRep`. -/
@[simp, grind =] theorem twistGLRep_apply {G K : Type*} [Group G] [CommRing K] {n : ℕ}
    (ψ : G →* Kˣ) (ρ : G →* GL (Fin n) K) (g : G) :
    twistGLRep ψ ρ g = Matrix.GeneralLinearGroup.scalar (Fin n) (ψ g) * ρ g := rfl

private lemma fromBlocks_diag_mul {K : Type*} [CommRing K] {n₁ n₂ : ℕ}
    (A₁ A₂ : Matrix (Fin n₁) (Fin n₁) K) (B₁ B₂ : Matrix (Fin n₂) (Fin n₂) K) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₁ 0 0 B₁) *
        Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A₂ 0 0 B₂) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (A₁ * A₂) 0 0 (B₁ * B₂)) := by
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv _ _ _ finSumFinEquiv.symm _, Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

private lemma fromBlocks_diag_one {K : Type*} [CommRing K] (n₁ n₂ : ℕ) :
    Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (1 : Matrix (Fin n₁) (Fin n₁) K) 0 0 (1 : Matrix (Fin n₂) (Fin n₂) K)) =
      1 := by
  rw [Matrix.fromBlocks_one]; ext i j; simp [Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.one_apply]

/-- Block-diagonal direct sum $A \oplus B \in \mathrm{GL}_{n_1 + n_2}(K)$. -/
@[expose] def directSumGL {K : Type*} [CommRing K] {n₁ n₂ : ℕ}
    (A : GL (Fin n₁) K) (B : GL (Fin n₂) K) : GL (Fin (n₁ + n₂)) K where
  val := Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A.val 0 0 B.val)
  inv := Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks ((A⁻¹ : GL (Fin n₁) K).val) 0 0 ((B⁻¹ : GL (Fin n₂) K).val))
  val_inv := by rw [fromBlocks_diag_mul, Units.mul_inv, Units.mul_inv, fromBlocks_diag_one]
  inv_val := by rw [fromBlocks_diag_mul, Units.inv_mul, Units.inv_mul, fromBlocks_diag_one]

/-- Underlying matrix formula for `directSumGL`. -/
@[simp, grind =] theorem coe_directSumGL {K : Type*} [CommRing K] {n₁ n₂ : ℕ}
    (A : GL (Fin n₁) K) (B : GL (Fin n₂) K) :
    (directSumGL A B : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) K) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A.val 0 0 B.val) := rfl

/-- Block-diagonal direct sum $\rho_1 \oplus \rho_2 : G \to \mathrm{GL}_{n_1 + n_2}(K)$. -/
@[expose] def directSumGLRep {G K : Type*} [Group G] [CommRing K] {n₁ n₂ : ℕ}
    (ρ₁ : G →* GL (Fin n₁) K) (ρ₂ : G →* GL (Fin n₂) K) : G →* GL (Fin (n₁ + n₂)) K where
  toFun g := directSumGL (ρ₁ g) (ρ₂ g)
  map_one' := Units.ext (by
    rw [coe_directSumGL, map_one, map_one, Units.val_one, Units.val_one, fromBlocks_diag_one]; rfl)
  map_mul' g h := Units.ext (by
    rw [Units.val_mul, coe_directSumGL, coe_directSumGL, coe_directSumGL, map_mul, map_mul,
      Units.val_mul, Units.val_mul, fromBlocks_diag_mul])

/-- Pointwise evaluation of `directSumGLRep`. -/
@[simp, grind =] theorem directSumGLRep_apply {G K : Type*} [Group G] [CommRing K] {n₁ n₂ : ℕ}
    (ρ₁ : G →* GL (Fin n₁) K) (ρ₂ : G →* GL (Fin n₂) K) (g : G) :
    directSumGLRep ρ₁ ρ₂ g = directSumGL (ρ₁ g) (ρ₂ g) := rfl

/-- Endoscopic twisted direct-sum Galois representation $(\rho_1 \otimes \psi_1) \oplus
(\rho_2 \otimes \psi_2)$. -/
@[expose] def endoscopicGaloisRep {G K : Type*} [Group G] [CommRing K] {n₁ n₂ : ℕ}
    (ψ₁ ψ₂ : G →* Kˣ) (ρ₁ : G →* GL (Fin n₁) K) (ρ₂ : G →* GL (Fin n₂) K) :
    G →* GL (Fin (n₁ + n₂)) K :=
  directSumGLRep (twistGLRep ψ₁ ρ₁) (twistGLRep ψ₂ ρ₂)

/-- Pointwise evaluation of `endoscopicGaloisRep`. -/
@[simp, grind =] theorem endoscopicGaloisRep_apply {G K : Type*} [Group G] [CommRing K]
    {n₁ n₂ : ℕ} (ψ₁ ψ₂ : G →* Kˣ) (ρ₁ : G →* GL (Fin n₁) K) (ρ₂ : G →* GL (Fin n₂) K) (g : G) :
    endoscopicGaloisRep ψ₁ ψ₂ ρ₁ ρ₂ g =
      directSumGL (twistGLRep ψ₁ ρ₁ g) (twistGLRep ψ₂ ρ₂ g) := rfl

/-- Reversed characteristic polynomial law for character twists `twistGLRep ψ ρ`. -/
theorem charpolyRev_twistGLRep {G K : Type*} [Group G] [CommRing K] {n : ℕ}
    (ψ : G →* Kˣ) (ρ : G →* GL (Fin n) K) (g : G) :
    (twistGLRep ψ ρ g : Matrix (Fin n) (Fin n) K).charpolyRev =
      ((ρ g : Matrix (Fin n) (Fin n) K).charpolyRev).comp (C (ψ g : K) * X) := by
  rw [PaperLib.GaloisRep.charpolyRev_comp, Matrix.charpolyRev]; congr 1; ext i j
  have hmul : (twistGLRep ψ ρ g : Matrix (Fin n) (Fin n) K) i j =
      (ψ g : K) * (ρ g : Matrix (Fin n) (Fin n) K) i j := by
    simp [twistGLRep_apply, Matrix.scalar_apply, Matrix.diagonal_mul]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, hmul, smul_eq_mul, map_mul]
  rw [← mul_assoc, mul_comm X]

/-- Reversed characteristic polynomial multiplicativity for `directSumGL A B`. -/
theorem charpolyRev_directSumGL {K : Type*} [CommRing K] {n₁ n₂ : ℕ}
    (A : GL (Fin n₁) K) (B : GL (Fin n₂) K) :
    (directSumGL A B : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) K).charpolyRev =
      A.val.charpolyRev * B.val.charpolyRev := by
  rw [Matrix.charpolyRev, Matrix.charpolyRev, Matrix.charpolyRev, coe_directSumGL]
  have hmat : (1 : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) K[X]) - (X : K[X]) •
        (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A.val 0 0 B.val)).map
          (C : K → K[X]) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks
        ((1 : Matrix (Fin n₁) (Fin n₁) K[X]) - (X : K[X]) • A.val.map C) 0 0
        ((1 : Matrix (Fin n₂) (Fin n₂) K[X]) - (X : K[X]) • B.val.map C)) := by
    ext i j; rcases finSumFinEquiv.surjective i with ⟨i₀, rfl⟩
    rcases finSumFinEquiv.surjective j with ⟨j₀, rfl⟩
    cases i₀ with
    | inl a => cases j₀ with
      | inl b => simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
      | inr b =>
        rw [Matrix.sub_apply, Matrix.one_apply_ne (finSumFinEquiv.injective.ne Sum.inl_ne_inr)]
        simp [Matrix.reindex_apply, Matrix.submatrix_apply]
    | inr a => cases j₀ with
      | inl b =>
        rw [Matrix.sub_apply, Matrix.one_apply_ne (finSumFinEquiv.injective.ne Sum.inr_ne_inl)]
        simp [Matrix.reindex_apply, Matrix.submatrix_apply]
      | inr b => simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [hmat, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂]

/-- **Reversed Characteristic Polynomial Factorization for `endoscopicGaloisRep`**. -/
theorem charpolyRev_endoscopicGaloisRep {G K : Type*} [Group G] [CommRing K] {n₁ n₂ : ℕ}
    (ψ₁ ψ₂ : G →* Kˣ) (ρ₁ : G →* GL (Fin n₁) K) (ρ₂ : G →* GL (Fin n₂) K) (g : G) :
    (endoscopicGaloisRep ψ₁ ψ₂ ρ₁ ρ₂ g : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) K).charpolyRev =
      ((ρ₁ g : Matrix (Fin n₁) (Fin n₁) K).charpolyRev).comp (C (ψ₁ g : K) * X) *
        ((ρ₂ g : Matrix (Fin n₂) (Fin n₂) K).charpolyRev).comp (C (ψ₂ g : K) * X) := by
  rw [endoscopicGaloisRep_apply, charpolyRev_directSumGL, charpolyRev_twistGLRep,
    charpolyRev_twistGLRep]

/-- `glToLinRep` projective reversed characteristic polynomial factorization. -/
theorem projectiveCharpolyRev_endoscopicGaloisRep {G K : Type*} [Group G] [CommRing K]
    {n₁ n₂ : ℕ} (ψ₁ ψ₂ : G →* Kˣ) (ρ₁ : G →* GL (Fin n₁) K) (ρ₂ : G →* GL (Fin n₂) K) (g : G) :
    (glToLinRep (endoscopicGaloisRep ψ₁ ψ₂ ρ₁ ρ₂) g).projectiveCharpolyRev =
      ((glToLinRep ρ₁ g).projectiveCharpolyRev).comp (C (ψ₁ g : K) * X) *
        ((glToLinRep ρ₂ g).projectiveCharpolyRev).comp (C (ψ₂ g : K) * X) := by
  rw [glToLinRep_eq_glRepresentation, glToLinRep_eq_glRepresentation,
    glToLinRep_eq_glRepresentation, PaperLib.GaloisRep.projectiveCharpolyRev_glRepresentation,
    PaperLib.GaloisRep.projectiveCharpolyRev_glRepresentation,
    PaperLib.GaloisRep.projectiveCharpolyRev_glRepresentation, charpolyRev_endoscopicGaloisRep]

/-- Continuity preservation for `endoscopicGaloisRep` over any topological commutative ring. -/
theorem continuous_endoscopicGaloisRep {G K : Type*} [Group G] [TopologicalSpace G]
    [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] {n₁ n₂ : ℕ}
    {ψ₁ ψ₂ : G →* Kˣ} {ρ₁ : G →* GL (Fin n₁) K} {ρ₂ : G →* GL (Fin n₂) K}
    (hψ₁ : Continuous fun g : G ↦ (ψ₁ g : K)) (hψ₂ : Continuous fun g : G ↦ (ψ₂ g : K))
    (hρ₁ : Continuous fun g : G ↦ (ρ₁ g : Matrix (Fin n₁) (Fin n₁) K))
    (hρ₂ : Continuous fun g : G ↦ (ρ₂ g : Matrix (Fin n₂) (Fin n₂) K)) :
    Continuous fun g : G ↦
      (endoscopicGaloisRep ψ₁ ψ₂ ρ₁ ρ₂ g : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) K) := by
  rw [PaperLib.continuous_matrix_iff_continuous_entrywise]
  have h1 := (PaperLib.continuous_matrix_iff_continuous_entrywise _).mp hρ₁
  have h2 := (PaperLib.continuous_matrix_iff_continuous_entrywise _).mp hρ₂
  intro i j; rcases finSumFinEquiv.surjective i with ⟨i₀, rfl⟩
  rcases finSumFinEquiv.surjective j with ⟨j₀, rfl⟩
  cases i₀ with
  | inl a => cases j₀ with
    | inl b => convert hψ₁.mul (h1 a b) using 1; ext g; simp [Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.scalar_apply, Matrix.diagonal_mul]
    | inr b => convert (continuous_const : Continuous fun _ : G ↦ (0 : K)) using 1; ext g; simp
        [Matrix.reindex_apply, Matrix.submatrix_apply]
  | inr a => cases j₀ with
    | inl b => convert (continuous_const : Continuous fun _ : G ↦ (0 : K)) using 1; ext g; simp
        [Matrix.reindex_apply, Matrix.submatrix_apply]
    | inr b => convert hψ₂.mul (h2 a b) using 1; ext g; simp [Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.scalar_apply, Matrix.diagonal_mul]

/-- Symmetry-sign preservation for block-diagonal polarization matrices. -/
theorem transpose_directSumGL {K : Type*} [CommRing K] {n₁ n₂ : ℕ} (s : K)
    {P₁ : GL (Fin n₁) K} {P₂ : GL (Fin n₂) K}
    (h₁ : P₁.valᵀ = s • P₁.val) (h₂ : P₂.valᵀ = s • P₂.val) :
    (directSumGL P₁ P₂ : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) K)ᵀ =
      s • (directSumGL P₁ P₂ : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) K) := by
  rw [coe_directSumGL, Matrix.reindex_apply, Matrix.transpose_submatrix,
    Matrix.fromBlocks_transpose, h₁, h₂, Matrix.transpose_zero, Matrix.transpose_zero]
  ext i j; rcases finSumFinEquiv.surjective i with ⟨i₀, rfl⟩
  rcases finSumFinEquiv.surjective j with ⟨j₀, rfl⟩
  cases i₀ <;> cases j₀ <;> simp [Matrix.submatrix_apply]

/-- **Matrix Polarization Preservation Under Endoscopic Transfer**. -/
theorem isMatrixPolarized_endoscopicGaloisRep {G K : Type*} [Group G] [Field K] {n₁ n₂ : ℕ}
    {τ : G →* G} {μ₁ μ₂ μ ψ₁ ψ₂ : G →* Kˣ}
    {ρ₁ : G →* GL (Fin n₁) K} {ρ₂ : G →* GL (Fin n₂) K}
    {P₁ : GL (Fin n₁) K} {P₂ : GL (Fin n₂) K}
    (hP₁ : PaperLib.IsMatrixPolarized τ μ₁ ρ₁ P₁) (hP₂ : PaperLib.IsMatrixPolarized τ μ₂ ρ₂ P₂)
    (hψ₁ : ∀ g : G, ψ₁ g * ψ₁ (τ g) * μ₁ g = μ g)
    (hψ₂ : ∀ g : G, ψ₂ g * ψ₂ (τ g) * μ₂ g = μ g) :
    PaperLib.IsMatrixPolarized τ μ (endoscopicGaloisRep ψ₁ ψ₂ ρ₁ ρ₂) (directSumGL P₁ P₂) := by
  have htw : ∀ {m : ℕ} {μ₀ ψ : G →* Kˣ} {ρ : G →* GL (Fin m) K} {P : GL (Fin m) K},
      PaperLib.IsMatrixPolarized τ μ₀ ρ P → (∀ g, ψ g * ψ (τ g) * μ₀ g = μ g) →
      ∀ g, (twistGLRep ψ ρ g : Matrix (Fin m) (Fin m) K)ᵀ * P.val *
          (twistGLRep ψ ρ (τ g) : Matrix (Fin m) (Fin m) K) = (μ g : K) • P.val := by
    intro m μ₀ ψ ρ P hP hψ g
    have hsc : ∀ h : G, (twistGLRep ψ ρ h : Matrix (Fin m) (Fin m) K) = (ψ h : K) • (ρ h).val :=
      fun h ↦ by ext i j; simp [twistGLRep_apply, Matrix.scalar_apply, Matrix.diagonal_mul]
    rw [hsc g, hsc (τ g), Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      hP g, smul_smul, smul_smul]
    congr 1; have hval := congrArg Units.val (hψ g); simp only [Units.val_mul] at hval
    rw [← hval]; ring
  intro g
  rw [endoscopicGaloisRep_apply, endoscopicGaloisRep_apply, coe_directSumGL, coe_directSumGL,
    coe_directSumGL, Matrix.reindex_apply, Matrix.transpose_submatrix, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, Matrix.transpose_zero, ← Matrix.reindex_apply, fromBlocks_diag_mul,
    fromBlocks_diag_mul, htw hP₁ hψ₁ g, htw hP₂ hψ₂ g]
  ext i j; rcases finSumFinEquiv.surjective i with ⟨i₀, rfl⟩
  rcases finSumFinEquiv.surjective j with ⟨j₀, rfl⟩
  cases i₀ <;> cases j₀ <;> simp [Matrix.reindex_apply, Matrix.submatrix_apply]

/-- **Representation-Theoretic Polarization Equivalence for Endoscopic Transfers**. -/
theorem polarized_equiv_endoscopicGaloisRep {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (ℓ : ℕ) [Fact ℓ.Prime] {n₁ n₂ : ℕ}
    {ψ₁ ψ₂ : Field.absoluteGaloisGroup E →* (PadicAlgCl ℓ)ˣ}
    {ρ₁ : Field.absoluteGaloisGroup E →* GL (Fin n₁) (PadicAlgCl ℓ)}
    {ρ₂ : Field.absoluteGaloisGroup E →* GL (Fin n₂) (PadicAlgCl ℓ)}
    {P₁ : GL (Fin n₁) (PadicAlgCl ℓ)} {P₂ : GL (Fin n₂) (PadicAlgCl ℓ)}
    (hP₁ : PaperLib.IsMatrixPolarized (cmConjAut E)
      (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) ((n₁ : ℤ) - 1)) ρ₁ P₁)
    (hP₂ : PaperLib.IsMatrixPolarized (cmConjAut E)
      (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) ((n₂ : ℤ) - 1)) ρ₂ P₂)
    (hψ₁ : ∀ g, ψ₁ g * ψ₁ (cmConjAut E g) =
      TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) (n₂ : ℤ) g)
    (hψ₂ : ∀ g, ψ₂ g * ψ₂ (cmConjAut E g) =
      TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) (n₁ : ℤ) g) :
    let ρ := endoscopicGaloisRep ψ₁ ψ₂ ρ₁ ρ₂
    PaperLib.IsMatrixPolarized (cmConjAut E)
        (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) (((n₁ + n₂ : ℕ) : ℤ) - 1))
        ρ (directSumGL P₁ P₂) ∧
      Nonempty ((glToLinRep (ρ.comp (cmConjAut E))).Equiv
        (Representation.tateTwist ℓ (((n₁ + n₂ : ℕ) : ℤ) - 1) (glToLinRep ρ).dual)) := by
  intro ρ
  have hcyc_add : ∀ (a b : ℤ) (g : Field.absoluteGaloisGroup E),
      TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) a g *
          TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) b g =
        TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) (a + b) g := fun a b g ↦ by
    rw [TauCeti.cyclotomicCharacterPow_apply, TauCeti.cyclotomicCharacterPow_apply,
      TauCeti.cyclotomicCharacterPow_apply, ← map_mul, _root_.zpow_add]
  have hmat : PaperLib.IsMatrixPolarized (cmConjAut E)
      (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) (((n₁ + n₂ : ℕ) : ℤ) - 1))
      ρ (directSumGL P₁ P₂) :=
    isMatrixPolarized_endoscopicGaloisRep hP₁ hP₂
      (fun g ↦ by rw [hψ₁ g, hcyc_add]; congr 2; push_cast; ring)
      (fun g ↦ by rw [hψ₂ g, hcyc_add]; congr 2; push_cast; ring)
  refine ⟨hmat, ?_⟩
  rw [Representation.tateTwist_def]
  exact (PaperLib.polarized_matrix_bilin_equiv_iff (cmConjAut E)
    (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) (((n₁ + n₂ : ℕ) : ℤ) - 1)) ρ).2.2.mp
    ⟨directSumGL P₁ P₂, hmat⟩

/-- Unramifiedness and Frobenius eigenvalue matching predicate for an endoscopic twisting character
of shift `shift` outside $S \cup \{w \mid \ell \in w\}$. -/
@[expose] def HasUnramifiedEndoscopicTwistChar {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (shift : ℕ)
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (χ : HeightOneSpectrum (𝓞 E) → ℂˣ)
    (ψ : Field.absoluteGaloisGroup E →* (PadicAlgCl ℓ)ˣ) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 E), w ∉ S → (ℓ : 𝓞 E) ∉ w.asIdeal →
    ∃ cw : AlgebraicClosure ℚ,
      i_inf cw =
        ((Ideal.absNorm w.asIdeal : ℂ) ^ (((shift : ℝ) / 2 : ℝ) : ℂ)) * (χ w : ℂ) ∧
      ∀ (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.IsPrime] [Q.LiesOver w.asIdeal],
        Q.inertia (AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) ≤ ψ.ker ∧
        ∀ σ : Field.absoluteGaloisGroup E,
          IsArithFrobAt (M := AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E) (𝓞 E) σ Q →
          (ψ σ : PadicAlgCl ℓ) = i_ℓ cw

private lemma eq_of_pow_prime_pow_eq_one_sub_mem {E : Type*} [Field E] {ℓ : ℕ} [Fact ℓ.Prime]
    {w : HeightOneSpectrum (𝓞 E)} (hℓw : (ℓ : 𝓞 E) ∉ w.asIdeal)
    (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.LiesOver w.asIdeal] {k : ℕ}
    {x y : 𝓞 (AlgebraicClosure E)} (hx : x ^ ℓ ^ k = 1) (hy : y ^ ℓ ^ k = 1)
    (hxy : x - y ∈ Q) : x = y := by
  by_cases hk : k = 0
  · subst hk; rw [pow_zero, pow_one] at hx hy; exact hx.trans hy.symm
  have hℓ_pos : 0 < ℓ ^ k := pow_pos (Fact.out : ℓ.Prime).pos k
  let z : 𝓞 (AlgebraicClosure E) := x * y ^ (ℓ ^ k - 1)
  have hzy : z * y = x := by
    dsimp only [z]; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hℓ_pos, hy, mul_one]
  have hz_pow : z ^ ℓ ^ k = 1 := by
    dsimp only [z]; rw [mul_pow, hx, one_mul, ← pow_mul, mul_comm, pow_mul, hy, one_pow]
  have hz_mod : z - 1 ∈ Q := (show z - 1 = (x - y) * y ^ (ℓ ^ k - 1) by
    dsimp only [z]; rw [sub_mul, ← pow_succ', Nat.sub_add_cancel hℓ_pos, hy]) ▸
      Q.mul_mem_right _ hxy
  rcases (by simpa [hz_pow] using geom_sum_mul z (ℓ ^ k) :
      (∑ i ∈ Finset.range (ℓ ^ k), z ^ i) = 0 ∨ z - 1 = 0) with hsum | hz1
  · exfalso
    have hq_z : Ideal.Quotient.mk Q z = 1 := Ideal.Quotient.eq.mpr (by simpa using hz_mod)
    have hq_sum : Ideal.Quotient.mk Q (∑ i ∈ Finset.range (ℓ ^ k), z ^ i) = (ℓ ^ k : _) := by
      simp [map_sum, map_pow, hq_z]
    rw [hsum, map_zero] at hq_sum
    have hmemE : ((ℓ ^ k : ℕ) : 𝓞 E) ∈ Q.under (𝓞 E) := by
      rw [Ideal.mem_under, map_natCast]; exact Ideal.Quotient.eq_zero_iff_mem.mp hq_sum.symm
    rw [← Ideal.LiesOver.over (P := Q) (p := w.asIdeal), Nat.cast_pow] at hmemE
    exact hℓw (w.isPrime.mem_of_pow_mem k hmemE)
  · rw [← hzy, sub_eq_zero.mp hz1, one_mul]

private lemma localCyclotomicCharacter_eq_natCast_of_pow_sub_mem {E : Type*} [Field E]
    [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime] {w : HeightOneSpectrum (𝓞 E)}
    (hℓw : (ℓ : 𝓞 E) ∉ w.asIdeal) (Q : Ideal (𝓞 (AlgebraicClosure E))) [Q.LiesOver w.asIdeal]
    (m : ℕ) (σ : Field.absoluteGaloisGroup E)
    (hσ : ∀ x : 𝓞 (AlgebraicClosure E),
      (show AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E from σ) • x - x ^ m ∈ Q) :
    (TauCeti.localCyclotomicCharacter ℓ E σ : ℤ_[ℓ]) = (m : ℤ_[ℓ]) := by
  rw [TauCeti.localCyclotomicCharacter_apply]
  refine TauCeti.coe_cyclotomicCharacter_eq_natCast ℓ fun k t ht ↦ ?_
  let tO : 𝓞 (AlgebraicClosure E) := ⟨t, ⟨Polynomial.X ^ (ℓ ^ k) - 1,
    Polynomial.monic_X_pow_sub_C 1 (pow_ne_zero k (Fact.out : ℓ.Prime).ne_zero), by simp [ht]⟩⟩
  have htO_one : tO ^ ℓ ^ k = 1 := Subtype.ext ht
  have htO_pow : (tO ^ m) ^ ℓ ^ k = 1 := by rw [← pow_mul, mul_comm, pow_mul, htO_one, one_pow]
  let σ' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := σ
  have hσtO_pow : (σ' • tO) ^ ℓ ^ k = 1 := by
    ext; rw [NumberField.RingOfIntegers.coe_eq_algebraMap,
      NumberField.RingOfIntegers.coe_eq_algebraMap, map_pow, map_one,
      NumberField.algebraMap_smul_eq_apply]
    change (σ' t) ^ ℓ ^ k = 1; rw [← map_pow, ht, map_one]
  have heq := congrArg (algebraMap (𝓞 (AlgebraicClosure E)) (AlgebraicClosure E))
    (eq_of_pow_prime_pow_eq_one_sub_mem hℓw Q hσtO_pow htO_pow (hσ tO))
  rwa [NumberField.algebraMap_smul_eq_apply, map_pow] at heq

/-- **Canonical Cyclotomic Realization for Even Endoscopic Shifts**: $\varepsilon_\ell^k$
satisfies `HasUnramifiedEndoscopicTwistChar ℓ (2 * k) i_inf i_ℓ ∅ (fun _ ↦ 1)`. -/
theorem hasUnramifiedEndoscopicTwistChar_cyclotomic {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ)
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ) :
    HasUnramifiedEndoscopicTwistChar ℓ (2 * k) i_inf i_ℓ ∅ (fun _ ↦ 1)
      (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) (k : ℤ)) := by
  intro w _ hℓw
  refine ⟨((Ideal.absNorm w.asIdeal : AlgebraicClosure ℚ) ^ k), ?_, fun Q _ _ ↦ ⟨?_, ?_⟩⟩
  · have hN_pos : (0 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot))
    have hcast : (Ideal.absNorm w.asIdeal : ℂ) = ((Ideal.absNorm w.asIdeal : ℝ) : ℂ) := by norm_cast
    rw [map_pow, map_natCast, Units.val_one, mul_one,
      show (((2 * k : ℕ) : ℝ) / 2 : ℝ) = (k : ℝ) by push_cast; ring, hcast,
      ← Complex.ofReal_cpow hN_pos.le, Real.rpow_natCast, Complex.ofReal_pow]
  · intro γ hγ; rw [Ideal.mem_inertia] at hγ; let γ' : Field.absoluteGaloisGroup E := γ
    have hloc : (TauCeti.localCyclotomicCharacter ℓ E γ' : ℤ_[ℓ]) = 1 := by
      simpa using localCyclotomicCharacter_eq_natCast_of_pow_sub_mem ℓ hℓw Q 1 γ'
        (fun x ↦ by simpa [pow_one] using hγ x)
    change TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) (k : ℤ) γ' = 1
    apply Units.ext; rw [TauCeti.coe_cyclotomicCharacterPow_apply, zpow_natCast,
      Units.val_pow_eq_pow_val, hloc, one_pow, map_one, Units.val_one]
  · intro σ hσ; let σ' : AlgebraicClosure E ≃ₐ[E] AlgebraicClosure E := σ
    change IsArithFrobAt (𝓞 E) σ' Q at hσ
    have hcard : Nat.card (𝓞 E ⧸ Q.under (𝓞 E)) = Ideal.absNorm w.asIdeal := by
      rw [← Ideal.LiesOver.over (P := Q) (p := w.asIdeal), Ideal.absNorm_eq_natCard]
    have hloc := localCyclotomicCharacter_eq_natCast_of_pow_sub_mem ℓ hℓw Q
      (Ideal.absNorm w.asIdeal) σ (fun x ↦ by
        have hx := hσ x; rwa [MulSemiringAction.toAlgHom_apply, hcard] at hx)
    rw [TauCeti.coe_cyclotomicCharacterPow_apply, zpow_natCast, Units.val_pow_eq_pow_val, hloc,
      map_pow, map_natCast, map_pow, map_natCast]

/-- **Away-from-$\ell$ Unramified Frobenius Transfer for `endoscopicGaloisRep`**. -/
theorem unramifiedFrobeniusClause_endoscopicGaloisRep {E : Type*} [Field E] [NumberField E]
    [DecidableEq (HeightOneSpectrum (𝓞 E))] (ℓ : ℕ) [Fact ℓ.Prime] {n₁ n₂ : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ)
    {S₁ S₂ : Finset (HeightOneSpectrum (𝓞 E))} {χ₁ χ₂ : HeightOneSpectrum (𝓞 E) → ℂˣ}
    {α₁ : HeightOneSpectrum (𝓞 E) → Fin n₁ → ℂˣ} {α₂ : HeightOneSpectrum (𝓞 E) → Fin n₂ → ℂˣ}
    {ψ₁ ψ₂ : Field.absoluteGaloisGroup E →* (PadicAlgCl ℓ)ˣ}
    {ρ₁ : Field.absoluteGaloisGroup E →* GL (Fin n₁) (PadicAlgCl ℓ)}
    {ρ₂ : Field.absoluteGaloisGroup E →* GL (Fin n₂) (PadicAlgCl ℓ)}
    (hρ₁ : UnramifiedFrobeniusClause ℓ i_inf i_ℓ S₁ α₁ ρ₁)
    (hρ₂ : UnramifiedFrobeniusClause ℓ i_inf i_ℓ S₂ α₂ ρ₂)
    (hψ₁ : HasUnramifiedEndoscopicTwistChar ℓ n₂ i_inf i_ℓ S₁ χ₁ ψ₁)
    (hψ₂ : HasUnramifiedEndoscopicTwistChar ℓ n₁ i_inf i_ℓ S₂ χ₂ ψ₂) :
    UnramifiedFrobeniusClause ℓ i_inf i_ℓ (S₁ ∪ S₂)
      (endoscopicSatakeFamily χ₁ χ₂ α₁ α₂) (endoscopicGaloisRep ψ₁ ψ₂ ρ₁ ρ₂) := by
  intro w hw hℓw
  obtain ⟨Qw₁, hQw₁_inf, hQw₁_all⟩ := hρ₁ w (fun h ↦ hw (Finset.mem_union_left S₂ h)) hℓw
  obtain ⟨Qw₂, hQw₂_inf, hQw₂_all⟩ := hρ₂ w (fun h ↦ hw (Finset.mem_union_right S₁ h)) hℓw
  obtain ⟨cw₁, hcw₁_inf, hcw₁_all⟩ := hψ₁ w (fun h ↦ hw (Finset.mem_union_left S₂ h)) hℓw
  obtain ⟨cw₂, hcw₂_inf, hcw₂_all⟩ := hψ₂ w (fun h ↦ hw (Finset.mem_union_right S₁ h)) hℓw
  refine ⟨Qw₁.comp (C cw₁ * X) * Qw₂.comp (C cw₂ * X), ?_, fun Q _ _ ↦ ⟨?_, ?_⟩⟩
  · rw [Polynomial.map_mul, Polynomial.map_comp, Polynomial.map_comp, Polynomial.map_mul,
      Polynomial.map_mul, map_C, map_C, map_X, hQw₁_inf, hQw₂_inf, hcw₁_inf, hcw₂_inf]
    exact (frobNormalizedSatakePoly_endoscopicSatakeFamily w χ₁ χ₂ α₁ α₂).symm
  · intro γ hγ; let γ' : Field.absoluteGaloisGroup E := γ
    change endoscopicGaloisRep ψ₁ ψ₂ ρ₁ ρ₂ γ' = 1
    have h1 : twistGLRep ψ₁ ρ₁ γ' = 1 := by
      rw [twistGLRep_apply, (hcw₁_all Q).1 hγ, (hQw₁_all Q).1 hγ, map_one, one_mul]
    have h2 : twistGLRep ψ₂ ρ₂ γ' = 1 := by
      rw [twistGLRep_apply, (hcw₂_all Q).1 hγ, (hQw₂_all Q).1 hγ, map_one, one_mul]
    rw [endoscopicGaloisRep_apply, h1, h2]
    exact Units.ext (by
      rw [coe_directSumGL, Units.val_one, Units.val_one, fromBlocks_diag_one]; rfl)
  · intro σ hσ
    rw [projectiveCharpolyRev_endoscopicGaloisRep, (hQw₁_all Q).2 σ hσ, (hQw₂_all Q).2 σ hσ,
      (hcw₁_all Q).2 σ hσ, (hcw₂_all Q).2 σ hσ, Polynomial.map_mul, Polynomial.map_comp,
      Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_mul, map_C, map_C, map_X]

/-- **Endoscopic-to-Galois Polarized Compatible-System Transfer** (Labesse 2011; Shin 2011;
Caraiani 2012; Mok 2015). -/
theorem endoscopic_polarized_compatibleSystem_transfer {E : Type*} [Field E] [NumberField E]
    [IsCMField E] [DecidableEq (HeightOneSpectrum (𝓞 E))] {n₁ n₂ : ℕ}
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (S₁ S₂ : Finset (HeightOneSpectrum (𝓞 E)))
    (χ₁ χ₂ : HeightOneSpectrum (𝓞 E) → ℂˣ)
    (α₁ : HeightOneSpectrum (𝓞 E) → Fin n₁ → ℂˣ) (α₂ : HeightOneSpectrum (𝓞 E) → Fin n₂ → ℂˣ)
    (ψ₁_sys ψ₂_sys : ∀ idx : PadicPrimeIndex, Field.absoluteGaloisGroup E →* idx.CoeffFieldˣ)
    (ρ₁_sys : ∀ idx : PadicPrimeIndex, Field.absoluteGaloisGroup E →* GL (Fin n₁) idx.CoeffField)
    (ρ₂_sys : ∀ idx : PadicPrimeIndex, Field.absoluteGaloisGroup E →* GL (Fin n₂) idx.CoeffField)
    (P₁_sys : ∀ idx : PadicPrimeIndex, GL (Fin n₁) idx.CoeffField)
    (P₂_sys : ∀ idx : PadicPrimeIndex, GL (Fin n₂) idx.CoeffField)
    (hρ₁ : ∀ idx : PadicPrimeIndex, let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩
      UnramifiedFrobeniusClause idx.prime i_inf idx.embedding S₁ α₁ (ρ₁_sys idx))
    (hρ₂ : ∀ idx : PadicPrimeIndex, let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩
      UnramifiedFrobeniusClause idx.prime i_inf idx.embedding S₂ α₂ (ρ₂_sys idx))
    (hψ₁ : ∀ idx : PadicPrimeIndex, let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩
      HasUnramifiedEndoscopicTwistChar idx.prime n₂ i_inf idx.embedding S₁ χ₁ (ψ₁_sys idx))
    (hψ₂ : ∀ idx : PadicPrimeIndex, let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩
      HasUnramifiedEndoscopicTwistChar idx.prime n₁ i_inf idx.embedding S₂ χ₂ (ψ₂_sys idx))
    (hP₁ : ∀ idx : PadicPrimeIndex, let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩
      PaperLib.IsMatrixPolarized (cmConjAut E)
        (TauCeti.cyclotomicCharacterPow idx.prime E idx.CoeffField ((n₁ : ℤ) - 1))
        (ρ₁_sys idx) (P₁_sys idx))
    (hP₂ : ∀ idx : PadicPrimeIndex, let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩
      PaperLib.IsMatrixPolarized (cmConjAut E)
        (TauCeti.cyclotomicCharacterPow idx.prime E idx.CoeffField ((n₂ : ℤ) - 1))
        (ρ₂_sys idx) (P₂_sys idx))
    (hpolψ₁ : ∀ (idx : PadicPrimeIndex) g, let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩
      ψ₁_sys idx g * ψ₁_sys idx (cmConjAut E g) =
        TauCeti.cyclotomicCharacterPow idx.prime E idx.CoeffField (n₂ : ℤ) g)
    (hpolψ₂ : ∀ (idx : PadicPrimeIndex) g, let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩
      ψ₂_sys idx g * ψ₂_sys idx (cmConjAut E g) =
        TauCeti.cyclotomicCharacterPow idx.prime E idx.CoeffField (n₁ : ℤ) g) :
    let ρ_sys : ∀ idx : PadicPrimeIndex,
        Field.absoluteGaloisGroup E →* GL (Fin (n₁ + n₂)) idx.CoeffField :=
      fun idx ↦ endoscopicGaloisRep (ψ₁_sys idx) (ψ₂_sys idx) (ρ₁_sys idx) (ρ₂_sys idx)
    (∀ idx : PadicPrimeIndex, let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩
      UnramifiedFrobeniusClause idx.prime i_inf idx.embedding (S₁ ∪ S₂)
        (endoscopicSatakeFamily χ₁ χ₂ α₁ α₂) (ρ_sys idx)) ∧
    PaperLib.GaloisRep.IsWeaklyCompatibleSystem (S₁ ∪ S₂) ρ_sys ∧
    Representation.IsWeaklyCompatibleSystem (AlgebraicClosure ℚ)
      (fun w ↦ ConjClasses.mk (PaperLib.GaloisRep.arithFrobSelector E w).1.2)
      (PaperLib.GaloisRep.badPlaceSet (S₁ ∪ S₂))
      (fun idx ↦ PaperLib.GaloisRep.glRepresentation (ρ_sys idx)) ∧
    (∀ idx : PadicPrimeIndex, let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩
      PaperLib.IsMatrixPolarized (cmConjAut E)
        (TauCeti.cyclotomicCharacterPow idx.prime E idx.CoeffField (((n₁ + n₂ : ℕ) : ℤ) - 1))
        (ρ_sys idx) (directSumGL (P₁_sys idx) (P₂_sys idx)) ∧
      Nonempty ((glToLinRep ((ρ_sys idx).comp (cmConjAut E))).Equiv
        (Representation.tateTwist idx.prime (((n₁ + n₂ : ℕ) : ℤ) - 1)
          (glToLinRep (ρ_sys idx)).dual))) := by
  intro ρ_sys
  have huf : ∀ idx : PadicPrimeIndex, let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩
      UnramifiedFrobeniusClause idx.prime i_inf idx.embedding (S₁ ∪ S₂)
        (endoscopicSatakeFamily χ₁ χ₂ α₁ α₂) (ρ_sys idx) := fun idx ↦ by
    let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩
    exact unramifiedFrobeniusClause_endoscopicGaloisRep idx.prime i_inf idx.embedding
      (hρ₁ idx) (hρ₂ idx) (hψ₁ idx) (hψ₂ idx)
  have hcompat := PaperLib.GaloisRep.isWeaklyCompatibleSystem_of_polarizedSatakeFrobenius i_inf
    (S₁ ∪ S₂) (endoscopicSatakeFamily χ₁ χ₂ α₁ α₂) (ρ_sys := ρ_sys) fun idx w hw hℓw ↦ by
      let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩
      obtain ⟨Qw, hQw_inf, hQw_all⟩ := huf idx w hw hℓw
      exact ⟨Qw, hQw_inf, fun Q _ _ ↦ ⟨(hQw_all Q).1, fun σ hσ ↦ by
        rw [← glToLinRep_eq_glRepresentation]; exact (hQw_all Q).2 σ hσ⟩⟩
  refine ⟨huf, hcompat.1, hcompat.2, fun idx ↦ ?_⟩
  let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩
  exact polarized_equiv_endoscopicGaloisRep idx.prime (hP₁ idx) (hP₂ idx) (hpolψ₁ idx) (hpolψ₂ idx)

end EndoscopicGaloisTransfer

/-! ### 5. Rank-1/2/3 Split/Inert/Endoscopic Witnesses and Sharpness Counterexamples -/

section WitnessesAndSharpness

/-- **Rank-1 Split and Inert Base-Change Realization** at `![i]`. -/
theorem rankOne_split_inert_baseChange_realization :
    let uI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
    let β₁ : Fin 1 → ℂˣ := ![uI]
    IsUnitCircleSatake β₁ ∧ (splitBaseChangeSatake β₁).2 0 = uI⁻¹ ∧
      inertBaseChangeSatake β₁ = ![(-1 : ℂˣ)] ∧
      standardSignBaseChangeSatake (-1) β₁ = ![(1 : ℂˣ)] ∧
      unramifiedSatakeInvPoly (fun j ↦ (β₁ j : ℂ)) *
          (unramifiedSatakeInvPoly (fun j ↦ (β₁ j : ℂ))).comp (-X) = 1 + X ^ 2 := by
  intro uI β₁
  have hsq : uI ^ 2 = (-1 : ℂˣ) := Units.ext (by simp [uI, sq])
  refine ⟨fun j ↦ by fin_cases j; simp [β₁, uI], rfl, funext fun j ↦ by fin_cases j; exact hsq,
    funext fun j ↦ by fin_cases j; change (-1 : ℂˣ) * uI ^ 2 = 1; rw [hsq]; simp, ?_⟩
  rw [eulerPoly_mul_neg_eq_inertBaseChangeSatake_comp_sq]
  have hbc : inertBaseChangeSatake β₁ = ![(-1 : ℂˣ)] := funext fun j ↦ by fin_cases j; exact hsq
  rw [hbc, unramifiedSatakeInvPoly_def, Fin.prod_univ_one]; simp [one_comp, X_comp]

/-- **Rank-2 Inert Base-Change and Endoscopic `U(1) × U(1) → U(2)` Realization**. -/
theorem rankTwo_inert_and_endoscopic_u1_u1_realization :
    let uI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
    let β₂ : Fin 2 → ℂˣ := ![uI, uI⁻¹]
    IsSelfDualSatakeTuple β₂ ∧ IsUnitCircleSatake β₂ ∧
      IsSelfDualSatakeTuple (inertBaseChangeSatake β₂) ∧
      IsSelfDualSatakeTuple (standardSignBaseChangeSatake (-1) β₂) ∧
      unramifiedSatakeInvPoly (fun j ↦ (β₂ j : ℂ)) *
          (unramifiedSatakeInvPoly (fun j ↦ (β₂ j : ℂ))).comp (-X) = (1 + X ^ 2) ^ 2 ∧
      satakeEulerPoly (inertSatakeMultiset (1 + 1)
        (endoscopicInertParam (n₁ := 1) (n₂ := 1) Fin.elim0 Fin.elim0)) = (1 + X) ^ 2 := by
  intro uI β₂
  have hsd : IsSelfDualSatakeTuple β₂ := (isSelfDualSatakeTuple_iff_perm_inv β₂).mpr
    ⟨Equiv.swap 0 1, funext fun j ↦ by fin_cases j <;> simp [β₂]⟩
  have hsqI : uI ^ 2 = (-1 : ℂˣ) := Units.ext (by simp [uI, sq])
  have hsqI' : (uI⁻¹) ^ 2 = (-1 : ℂˣ) := by rw [inv_pow, hsqI, inv_neg, inv_one]
  refine ⟨hsd, fun j ↦ by fin_cases j <;> simp [β₂, uI],
    isSelfDualSatakeTuple_inertBaseChangeSatake hsd,
    isSelfDualSatakeTuple_standardSignBaseChangeSatake (by simp) hsd, ?_, ?_⟩
  · rw [eulerPoly_mul_neg_eq_inertBaseChangeSatake_comp_sq, unramifiedSatakeInvPoly_def,
      Fin.prod_univ_two]
    simp only [inertBaseChangeSatake, β₂, Matrix.cons_val_zero, Matrix.cons_val_one, hsqI, hsqI',
      Units.val_neg, Units.val_one, map_neg, map_one, neg_mul, one_mul, sub_neg_eq_add, mul_comp,
      add_comp, one_comp, X_comp, sq]
  · rw [satakeEulerPoly_endoscopicInertParam,
      show inertSatakeMultiset 1 (Fin.elim0 : Fin (1 / 2) → ℂˣ) = {(1 : ℂˣ)} by
        rw [inertSatakeMultiset_def]; simp, labesseParitySign_odd odd_one]
    simp only [← Multiset.cons_zero, satakeEulerPoly_cons, satakeEulerPoly_zero, Units.val_one,
      map_one, one_mul, mul_one, Units.val_neg, map_neg, neg_mul, sub_comp, one_comp, X_comp,
      sub_neg_eq_add, sq]

/-- **Rank-3 Endoscopic `U(2) × U(1) → U(3)` Realization** with Ramanujan bound $\le 3$ and
open-disk non-vanishing. -/
theorem rankThree_endoscopic_u2_u1_realization :
    let uI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
    let α₁ : Fin 2 → ℂˣ := ![uI, uI⁻¹]
    let α₂ : Fin 1 → ℂˣ := ![1]
    satakeEulerPoly (inertSatakeMultiset (2 + 1)
        (endoscopicInertParam (n₁ := 2) (n₂ := 1) ![uI] Fin.elim0)) = (1 + X ^ 2) * (1 - X) ∧
      unramifiedSatakeInvPoly
          (fun j ↦ (endoscopicSatakeTransfer (labesseParitySign 1) (labesseParitySign 2) α₁ α₂ j :
            ℂ)) = (1 + X ^ 2) * (1 - X) ∧
      ‖∑ j : Fin (2 + 1),
          (endoscopicSatakeTransfer (labesseParitySign 1) (labesseParitySign 2) α₁ α₂ j : ℂ)‖ ≤
        (3 : ℝ) ∧
      ∀ z : ℂ, ‖z‖ < 1 →
        (unramifiedSatakeInvPoly
          (fun j ↦ (endoscopicSatakeTransfer (labesseParitySign 1) (labesseParitySign 2) α₁ α₂ j :
            ℂ))).eval z ≠ 0 := by
  intro uI α₁ α₂
  have hpoly₁ : unramifiedSatakeInvPoly (fun j ↦ (α₁ j : ℂ)) = 1 + X ^ 2 := by
    rw [unramifiedSatakeInvPoly_def, Fin.prod_univ_two]
    simp only [α₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      show ((uI⁻¹ : ℂˣ) : ℂ) = -Complex.I by simp [uI, Complex.inv_I], map_neg]
    change (1 - C Complex.I * X) * (1 - -C Complex.I * X) = 1 + X ^ 2
    have hI2 : (C Complex.I : ℂ[X]) * C Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    calc (1 - C Complex.I * X) * (1 - -C Complex.I * X) =
          1 - (C Complex.I * C Complex.I) * X ^ 2 := by ring
      _ = 1 + X ^ 2 := by rw [hI2]; ring
  have hpoly₂ : unramifiedSatakeInvPoly (fun j ↦ (α₂ j : ℂ)) = 1 - X := by
    rw [unramifiedSatakeInvPoly_def, Fin.prod_univ_one]; simp [α₂]
  have hs₁ : (labesseParitySign 1 : ℂ) = -1 := by rw [labesseParitySign_odd odd_one]; simp
  have hs₂ : (labesseParitySign 2 : ℂ) = 1 := by rw [labesseParitySign_even even_two]; simp
  have hu2_eq : satakeEulerPoly (inertSatakeMultiset 2 ![uI]) = 1 + X ^ 2 := by
    rw [← hpoly₁, unramifiedSatakeInvPoly_eq_satakeEulerPoly]; congr 1
  have hu1_eq : satakeEulerPoly (inertSatakeMultiset 1 (Fin.elim0 : Fin (1 / 2) → ℂˣ)) =
      1 - X := by rw [inertSatakeMultiset_def]; simp [← Multiset.cons_zero]
  have huc₁ : IsUnitCircleSatake α₁ := fun j ↦ by fin_cases j <;> simp [α₁, uI]
  have huc₂ : IsUnitCircleSatake α₂ := fun j ↦ by fin_cases j; simp [α₂]
  have hram := ramanujan_and_openDisk_endoscopicSatakeTransfer
    (norm_labesseParitySign 1) (norm_labesseParitySign 2) huc₁ huc₂
  refine ⟨?_, ?_, by simpa using hram.1, hram.2.2⟩
  · rw [satakeEulerPoly_endoscopicInertParam, hu2_eq, hu1_eq, hs₁, hs₂]
    simp only [add_comp, sub_comp, one_comp, pow_comp, X_comp, map_neg, map_one, neg_mul, one_mul,
      neg_sq]
  · rw [unramifiedSatakeInvPoly_endoscopicSatakeTransfer, hpoly₁, hpoly₂, hs₁, hs₂]
    simp only [add_comp, sub_comp, one_comp, pow_comp, X_comp, map_neg, map_one, neg_mul, one_mul,
      neg_sq]

private def symplectic2GL (K : Type*) [CommRing K] : GL (Fin 2) K where
  val := !![0, 1; -1, 0]
  inv := !![0, -1; 1, 0]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private def rankTwoCycloRep {E : Type*} [Field E] (ℓ : ℕ) [Fact ℓ.Prime] :
    Field.absoluteGaloisGroup E →* GL (Fin 2) (PadicAlgCl ℓ) where
  toFun σ := diagonalGL ![1, TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) 1 σ]
  map_one' := Units.ext <| by
    rw [map_one, coe_diagonalGL, Units.val_one]; ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' σ τ := Units.ext <| by
    rw [map_mul, Units.val_mul, coe_diagonalGL, coe_diagonalGL, coe_diagonalGL,
      Matrix.diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> simp

private lemma cyclotomicCharacterPow_cmConjAut {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (ℓ : ℕ) [Fact ℓ.Prime] (k : ℤ) (σ : Field.absoluteGaloisGroup E) :
    TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) k (cmConjAut E σ) =
      TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) k σ := by
  change TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) k
    (TauCeti.absoluteGaloisGroupMapEquiv (IsCMField.complexConj E).toRingEquiv σ) = _
  rw [TauCeti.absoluteGaloisGroupMapEquiv_apply]
  exact TauCeti.cyclotomicCharacterPow_map ℓ (PadicAlgCl ℓ) (IsCMField.complexConj E).toRingHom k σ

private lemma isMatrixPolarized_rankTwoCyclo {E : Type*} [Field E] [NumberField E] [IsCMField E]
    (ℓ : ℕ) [Fact ℓ.Prime] :
    PaperLib.IsMatrixPolarized (cmConjAut E) (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) 1)
      (rankTwoCycloRep (E := E) ℓ) (symplectic2GL (PadicAlgCl ℓ)) := by
  intro σ
  change (diagonalGL ![1, TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) 1 σ]).valᵀ *
      !![(0 : PadicAlgCl ℓ), 1; -1, 0] *
      (diagonalGL ![1, TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) 1 (cmConjAut E σ)]).val =
    (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) 1 σ : PadicAlgCl ℓ) •
      !![(0 : PadicAlgCl ℓ), 1; -1, 0]
  rw [cyclotomicCharacterPow_cmConjAut, coe_diagonalGL]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma unramifiedFrobeniusClause_rankTwoCyclo {E : Type*} [Field E] [NumberField E]
    (ℓ : ℕ) [Fact ℓ.Prime]
    (i_inf : AlgebraicClosure ℚ →+* ℂ) (i_ℓ : AlgebraicClosure ℚ →+* PadicAlgCl ℓ) :
    UnramifiedFrobeniusClause ℓ i_inf i_ℓ ∅
      (fun w ↦ borelEisensteinSatake (Ideal.absNorm w.asIdeal)) (rankTwoCycloRep (E := E) ℓ) := by
  intro w _ hℓw
  have hN_ge : 1 ≤ Ideal.absNorm w.asIdeal :=
    Nat.succ_le_of_lt (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp w.ne_bot))
  obtain ⟨cw, hcw_inf, hcw_all⟩ := hasUnramifiedEndoscopicTwistChar_cyclotomic (E := E) ℓ 1 i_inf
    i_ℓ w (Finset.notMem_empty w) hℓw
  have hcw_eq : cw = (Ideal.absNorm w.asIdeal : AlgebraicClosure ℚ) := i_inf.injective <| by
    have hN_pos : (0 : ℝ) < (Ideal.absNorm w.asIdeal : ℝ) := Nat.cast_pos.mpr hN_ge
    have hcast : (Ideal.absNorm w.asIdeal : ℂ) = ((Ideal.absNorm w.asIdeal : ℝ) : ℂ) := by norm_cast
    rw [hcw_inf, map_natCast, Units.val_one, mul_one,
      show (((2 * 1 : ℕ) : ℝ) / 2 : ℝ) = 1 by norm_num, hcast, ← Complex.ofReal_cpow hN_pos.le,
      Real.rpow_one]
  refine ⟨borelEisensteinFrobPoly (Ideal.absNorm w.asIdeal),
    map_borelEisensteinFrobPoly hN_ge i_inf, fun Q _ _ ↦ ⟨?_, ?_⟩⟩
  · intro γ hγ; let γ' : Field.absoluteGaloisGroup E := γ
    change rankTwoCycloRep (E := E) ℓ γ' = 1
    have h1 : TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) 1 γ' = 1 := (hcw_all Q).1 hγ
    apply Units.ext; change (diagonalGL ![1, _]).val = 1
    rw [h1, coe_diagonalGL]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro σ hσ
    have hval : (TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) 1 σ : PadicAlgCl ℓ) =
        i_ℓ (Ideal.absNorm w.asIdeal : AlgebraicClosure ℚ) := by
      rw [← hcw_eq]; exact (hcw_all Q).2 σ hσ
    rw [glToLinRep_eq_glRepresentation, PaperLib.GaloisRep.projectiveCharpolyRev_glRepresentation]
    change (diagonalGL ![1, TauCeti.cyclotomicCharacterPow ℓ E (PadicAlgCl ℓ) 1 σ]).val.charpolyRev
      = (rationalInvPoly ![(Ideal.absNorm w.asIdeal : AlgebraicClosure ℚ), 1]).map i_ℓ
    rw [coe_diagonalGL, Matrix.charpolyRev_diagonal, rationalInvPoly_def, Polynomial.map_prod,
      Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, hval, map_one, one_mul,
      Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_C,
      Polynomial.map_X]
    ring

/-- **Concrete CM Galois Compatible-System Endoscopic Transfer (`U(2) × U(2) → U(4)`)**. -/
theorem exists_cm_endoscopic_rankFour_polarized_compatibleSystem {E : Type*} [Field E]
    [NumberField E] [IsCMField E] (i_inf : AlgebraicClosure ℚ →+* ℂ) :
    let α₂ : HeightOneSpectrum (𝓞 E) → Fin 2 → ℂˣ :=
      fun w ↦ borelEisensteinSatake (Ideal.absNorm w.asIdeal)
    ∃ (ρ₄_sys : ∀ idx : PadicPrimeIndex,
          Field.absoluteGaloisGroup E →* GL (Fin (2 + 2)) idx.CoeffField)
        (P₄_sys : ∀ idx : PadicPrimeIndex, GL (Fin (2 + 2)) idx.CoeffField),
      PaperLib.GaloisRep.IsWeaklyCompatibleSystem ∅ ρ₄_sys ∧
      ∀ idx : PadicPrimeIndex, let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩
        UnramifiedFrobeniusClause idx.prime i_inf idx.embedding ∅
          (endoscopicSatakeFamily (fun _ ↦ 1) (fun _ ↦ 1) α₂ α₂) (ρ₄_sys idx) ∧
        PaperLib.IsMatrixPolarized (cmConjAut E)
          (TauCeti.cyclotomicCharacterPow idx.prime E idx.CoeffField 3)
          (ρ₄_sys idx) (P₄_sys idx) := by
  classical
  intro α₂
  let ψ_sys : ∀ idx : PadicPrimeIndex, Field.absoluteGaloisGroup E →* idx.CoeffFieldˣ := fun idx ↦
    let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩
    TauCeti.cyclotomicCharacterPow idx.prime E idx.CoeffField 1
  let ρ₂_sys : ∀ idx : PadicPrimeIndex,
      Field.absoluteGaloisGroup E →* GL (Fin 2) idx.CoeffField := fun idx ↦
    let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩; rankTwoCycloRep (E := E) idx.prime
  let P₂_sys : ∀ idx : PadicPrimeIndex, GL (Fin 2) idx.CoeffField := fun idx ↦
    symplectic2GL idx.CoeffField
  have hP₂ : ∀ idx : PadicPrimeIndex, let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩
      PaperLib.IsMatrixPolarized (cmConjAut E)
        (TauCeti.cyclotomicCharacterPow idx.prime E idx.CoeffField ((2 : ℤ) - 1))
        (ρ₂_sys idx) (P₂_sys idx) := fun idx ↦ by
    let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩
    simpa only [show ((2 : ℤ) - 1) = 1 by norm_num] using
      isMatrixPolarized_rankTwoCyclo (E := E) idx.prime
  have hpolψ : ∀ (idx : PadicPrimeIndex) (g : Field.absoluteGaloisGroup E),
      let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩
      ψ_sys idx g * ψ_sys idx (cmConjAut E g) =
        TauCeti.cyclotomicCharacterPow idx.prime E idx.CoeffField (2 : ℤ) g := fun idx g ↦ by
    let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩
    dsimp only [ψ_sys]
    rw [cyclotomicCharacterPow_cmConjAut (E := E) idx.prime 1 g,
      TauCeti.cyclotomicCharacterPow_apply, TauCeti.cyclotomicCharacterPow_apply, ← map_mul,
      zpow_one, ← zpow_two]
  have htr := endoscopic_polarized_compatibleSystem_transfer (E := E) i_inf ∅ ∅
    (fun _ ↦ 1) (fun _ ↦ 1) α₂ α₂ ψ_sys ψ_sys ρ₂_sys ρ₂_sys P₂_sys P₂_sys
    (fun idx ↦ let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩; unramifiedFrobeniusClause_rankTwoCyclo
      idx.prime i_inf idx.embedding)
    (fun idx ↦ let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩; unramifiedFrobeniusClause_rankTwoCyclo
      idx.prime i_inf idx.embedding)
    (fun idx ↦ let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩
      hasUnramifiedEndoscopicTwistChar_cyclotomic idx.prime 1 i_inf idx.embedding)
    (fun idx ↦ let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩
      hasUnramifiedEndoscopicTwistChar_cyclotomic idx.prime 1 i_inf idx.embedding)
    hP₂ hP₂ hpolψ hpolψ
  rw [Finset.union_empty] at htr
  refine ⟨fun idx ↦ endoscopicGaloisRep (ψ_sys idx) (ψ_sys idx) (ρ₂_sys idx) (ρ₂_sys idx),
    fun idx ↦ directSumGL (P₂_sys idx) (P₂_sys idx), htr.2.1, fun idx ↦ ?_⟩
  let _ : Fact idx.prime.Prime := ⟨idx.isPrime⟩
  exact ⟨htr.1 idx,
    by simpa only [show (((2 + 2 : ℕ) : ℤ) - 1) = (3 : ℤ) by norm_num] using (htr.2.2.2 idx).1⟩

/-- **Sharpness 1 (Wrong Parity Sign Breaks Conjugate-Self-Duality)**: twisting the trivial
rank-$1$ family by $\chi(w) = i$ ($\chi(w) \chi(w^c) = -1$) violates `ConjSelfDualSatake`. -/
theorem wrong_parity_sign_breaks_conjSelfDualSatake {E : Type*} [Field E] [NumberField E]
    [IsCMField E] (S : Finset (HeightOneSpectrum (𝓞 E))) :
    let uI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
    let χ_bad : HeightOneSpectrum (𝓞 E) → ℂˣ := fun _ ↦ uI
    let α_triv : HeightOneSpectrum (𝓞 E) → Fin 1 → ℂˣ := fun _ _ ↦ 1
    let α_bad : HeightOneSpectrum (𝓞 E) → Fin 1 → ℂˣ := fun w j ↦ χ_bad w * α_triv w j
    ConjSelfDualSatake S α_triv ∧ (∀ w, ‖(χ_bad w : ℂ)‖ = 1) ∧
      (∀ w, χ_bad w * χ_bad (conjPrime E w) = -1) ∧ ¬ ConjSelfDualSatake S α_bad := by
  intro uI χ_bad α_triv α_bad
  refine ⟨conjSelfDualSatake_one 1 S, fun _ ↦ by simp [χ_bad, uI],
    fun _ ↦ Units.ext (by simp [χ_bad, uI]), fun hcsd ↦ ?_⟩
  have hSbad : ((S : Set (HeightOneSpectrum (𝓞 E))) ∪
      (conjPrime E) '' (S : Set (HeightOneSpectrum (𝓞 E)))).Finite :=
    S.finite_toSet.union (S.finite_toSet.image (conjPrime E))
  obtain ⟨_, w, hw_not, _⟩ := (PaperLib.GaloisRep.dense_arithFrobSet_compl hSbad).nonempty
  have hc1 := congrArg (fun P : ℂ[X] ↦ P.coeff 1) (hcsd w (fun h ↦ hw_not (Or.inl h))
    (fun h ↦ hw_not (Or.inr ⟨conjPrime E w, h, conjPrime_conjPrime E w⟩)))
  rw [unramifiedSatakeInvPoly_def, unramifiedSatakeInvPoly_def, Fin.prod_univ_one,
    Fin.prod_univ_one] at hc1
  simp only [α_bad, α_triv, χ_bad, mul_one, uI, Units.val_mk0, Units.val_inv_eq_inv_val,
    Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X] at hc1
  have him := congrArg Complex.im hc1; simp at him; norm_num at him

/-- **Sharpness 2 (Wrong Inert Labesse–Mok Parity Sign Breaks $\mathrm{U}(3)$ Image)**. -/
theorem wrong_inert_parity_sign_breaks_u3_image :
    let M_wrong : Multiset ℂˣ :=
      (inertSatakeMultiset 2 ![1]).map (labesseParitySign 2 * ·) +
        (inertSatakeMultiset 1 (Fin.elim0 : Fin (1 / 2) → ℂˣ)).map ((-1 : ℂˣ) * ·)
    M_wrong.card = 3 ∧ M_wrong.prod = -1 ∧
      ∀ z : Fin (3 / 2) → ℂˣ, inertSatakeMultiset 3 z ≠ M_wrong := by
  intro M_wrong
  have h1 : inertSatakeMultiset 2 ![1] = {(1 : ℂˣ), 1} := by
    rw [inertSatakeMultiset_def, satakeMultiset_def, satakeMultiset_def]; simp
  have h2 : inertSatakeMultiset 1 (Fin.elim0 : Fin (1 / 2) → ℂˣ) = {(1 : ℂˣ)} := by
    rw [inertSatakeMultiset_def]; simp
  have hM : M_wrong = {(1 : ℂˣ), 1, -1} := by
    dsimp only [M_wrong]; rw [h1, h2, labesseParitySign_even even_two]; simp
  have hprod_wrong : M_wrong.prod = -1 := by rw [hM]; simp
  have hprod_inert : ∀ z : Fin (3 / 2) → ℂˣ, (inertSatakeMultiset 3 z).prod = 1 := fun z ↦ by
    rw [inertSatakeMultiset_def, satakeMultiset_def, satakeMultiset_def]; simp [List.ofFn_succ]
  refine ⟨by rw [hM]; rfl, hprod_wrong, fun z hz ↦ ?_⟩
  have hp := congrArg Multiset.prod hz; rw [hprod_inert z, hprod_wrong] at hp
  have hv := congrArg Units.val hp; norm_num at hv

/-- **Sharpness 3 (Non-Unit-Circle $\beta$ Violates Base-Change Ramanujan & Weil Purity)**. -/
theorem nonUnitCircle_violates_inertBaseChange_ramanujan {q : ℕ} (hq : 2 ≤ q)
    (i_inf : AlgebraicClosure ℚ →+* ℂ) :
    let β := borelEisensteinSatake q
    let P_bc : (AlgebraicClosure ℚ)[X] :=
      rationalInvPoly ![((q ^ 2 : ℕ) : AlgebraicClosure ℚ), 1]
    IsSelfDualSatakeTuple β ∧ ¬ IsUnitCircleSatake β ∧
      1 < ‖(inertBaseChangeSatake β 0 : ℂ)‖ ∧
      (2 : ℝ) < ‖∑ j : Fin 2, (inertBaseChangeSatake β j : ℂ)‖ ∧
      (2 : ℝ) < ‖∑ j : Fin 2, (standardSignBaseChangeSatake (-1) β j : ℂ)‖ ∧
      P_bc.map i_inf = localFrobSatakePoly (q ^ 2) (inertBaseChangeSatake β) ∧
      ¬ IsWeilPureFrobPoly (q ^ 2) (2 - 1) P_bc := by
  intro β P_bc
  have hmax : max q 1 = q := max_eq_left (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_sq : ((q : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (q : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hq_pos.le]; norm_num
  have hb0 : (β 0 : ℂ) = (((max q 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) : ℝ) := rfl
  have hbc0 : (inertBaseChangeSatake β 0 : ℂ) = (q : ℂ) := by
    change (β 0 : ℂ) ^ 2 = (q : ℂ)
    rw [hb0, hmax, ← Complex.ofReal_pow, hr_sq, Complex.ofReal_natCast]
  have hbc1 : (inertBaseChangeSatake β 1 : ℂ) = (q : ℂ)⁻¹ := by
    change ((β 0 : ℂ)⁻¹) ^ 2 = (q : ℂ)⁻¹; rw [inv_pow]; congr 1
  have hq_sum_gt : (2 : ℝ) < (q : ℝ) + (q : ℝ)⁻¹ := by
    have hdiff : (q : ℝ) + (q : ℝ)⁻¹ - 2 = ((q : ℝ) - 1) ^ 2 / (q : ℝ) := by field_simp; ring
    have hgt : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    linarith [div_pos (sq_pos_of_pos (by linarith : (0 : ℝ) < (q : ℝ) - 1)) hq_pos]
  have hsum_std : (∑ j : Fin 2, (inertBaseChangeSatake β j : ℂ)) =
      (((q : ℝ) + (q : ℝ)⁻¹ : ℝ) : ℂ) := by rw [Fin.sum_univ_two, hbc0, hbc1]; push_cast; rfl
  have hsum_tw : (∑ j : Fin 2, (standardSignBaseChangeSatake (-1) β j : ℂ)) =
      -(((q : ℝ) + (q : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Fin.sum_univ_two]
    have hneg : ∀ j : Fin 2, (standardSignBaseChangeSatake (-1) β j : ℂ) =
        -(inertBaseChangeSatake β j : ℂ) := fun j ↦ by
      rw [standardSignBaseChangeSatake, inertBaseChangeSatake, Units.val_mul, Units.val_neg,
        Units.val_one, neg_one_mul]
    rw [hneg 0, hneg 1, hbc0, hbc1]; push_cast; ring
  have hq2_half : (((q ^ 2 : ℕ) : ℂ) ^ (((((2 : ℕ) : ℝ) - 1) / 2 : ℝ) : ℂ)) = (q : ℂ) := by
    have hcast : ((q ^ 2 : ℕ) : ℂ) = (((q : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [show ((((2 : ℕ) : ℝ) - 1) / 2 : ℝ) = (1 / 2 : ℝ) by norm_num, hcast,
      ← Complex.ofReal_cpow (sq_nonneg _), ← Real.rpow_natCast (q : ℝ) 2,
      ← Real.rpow_mul hq_pos.le]; norm_num
  have hmap_Pbc : P_bc.map i_inf = localFrobSatakePoly (q ^ 2) (inertBaseChangeSatake β) := by
    rw [show P_bc = rationalInvPoly ![((q ^ 2 : ℕ) : AlgebraicClosure ℚ), 1] from rfl,
      map_rationalInvPoly_eq_unramifiedSatakeInvPoly, localFrobSatakePoly_def]
    congr 1; funext j; fin_cases j
    · change i_inf ((q ^ 2 : ℕ) : AlgebraicClosure ℚ) = _ * (inertBaseChangeSatake β 0 : ℂ)
      rw [map_natCast, hq2_half, hbc0, Nat.cast_pow, sq]
    · change i_inf 1 = _ * (inertBaseChangeSatake β 1 : ℂ)
      rw [map_one, hq2_half, hbc1, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
  exact ⟨unramifiedSatakeInvPoly_borelEisensteinSatake_inv q,
    fun huc ↦ ne_of_gt (one_lt_norm_borelEisensteinSatake_zero hq) (huc 0),
    by rw [hbc0, Complex.norm_natCast]; exact_mod_cast (by omega : 1 < q),
    by rw [hsum_std, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact hq_sum_gt,
    by rw [hsum_tw, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
       exact hq_sum_gt,
    hmap_Pbc, not_isWeilPureFrobPoly_borelEisensteinFrobPoly (by nlinarith : 2 ≤ q ^ 2)⟩

end WitnessesAndSharpness

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

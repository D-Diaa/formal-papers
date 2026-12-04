module

public import PaperLib.LinearAlgebra.Matrix.GeneralSymplectic
public import PaperLib.LinearAlgebra.Matrix.SymplecticConjugateBound
public import PaperLib.LinearAlgebra.Matrix.SymplecticUnitaryBound

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Chavdarov's Characteristic Polynomial Fiber Bound in $\mathrm{GSp}(2r, F)^\gamma$

This module proves Chavdarov's characteristic-polynomial fiber bound (Duke Math. J. 87, 1997,
Theorem 3.5) unconditionally under standard Lean axioms by assembling the orthogonal primary
splitting (`SymplecticPrimaryDecomp`) and the four primary fiber bounds
(`SymplecticPrimaryBounds`, `SymplecticConjugateBound`, `SymplecticUnitaryBound`):
1. For any finite field $F$ with $(2 : F) \ne 0$, rank $r \in \mathbb{N}$, multiplier
   $\gamma \in F^\times$, and polynomial $P \in F[X]$,
   $$(|F| - 1)^r \cdot \#\{A \in \mathrm{GSp}(2r, F)^\gamma \mid \chi_A = P\}
     \le \#\mathrm{Sp}(2r, F).$$
2. Specializing to $F = \mathbb{F}_\ell$ for primes $\ell > 4$ and cancelling $(\ell - 1)^r$
   against `#Sp(2r, 𝔽_ℓ) ≤ ℓ^{2r^2 + r} ≤ (ℓ - 1)^r (ℓ + 3)^{2r^2}` yields
   `# {A ∈ GSp(2r, 𝔽_ℓ)^γ | revCharpoly A = f} ≤ (ℓ + 3)^{2r^2}`.
3. Summing over non-coprime $\gamma$-reciprocal polynomials gives the common-eigenvalue bound
   `≤ 4 r ℓ^{r - 1} (ℓ + 3)^{2r^2}`.

## Main results

* `PaperLib.Matrix.card_sub_one_pow_mul_natCard_isGSpMatrix_charpoly_le`: general finite-field
  fiber bound $(|F| - 1)^r \cdot \#\mathcal{F}(2r, P) \le \#\mathrm{Sp}(2r, F)$ for odd
  characteristic.
* `PaperLib.Matrix.gspMultiplierFiber_nonempty`: every multiplier fiber $\mathrm{GSp}(2r, K)^\gamma$
  is nonempty.
* `PaperLib.Matrix.card_gspMultiplierFiber_revCharpoly_le_symplecticGroupOrder`: trivial fiber
  upper bound `# {A ∈ GSp(2r, F)^γ | revCharpoly A = f} ≤ #Sp(2r, F)`.
* `PaperLib.Matrix.chavdarov_card_gspMultiplierFiber_revCharpoly_le`: Chavdarov's theorem
  (1997, Theorem 3.5) `# {A ∈ GSp(2r, 𝔽_ℓ)^γ | revCharpoly A = f} ≤ (ℓ + 3)^{2r^2}` for primes
  $\ell > 4$.
* `PaperLib.Matrix.card_nonCoprime_gspMultiplierFiber_le`: non-coprime reversed characteristic
  polynomial bound `≤ 4 r ℓ^{r - 1} (ℓ + 3)^{2r^2}`.

## References

* N. Chavdarov, *The generic irreducibility of the numerator of the zeta function in a family
  of curves with large monodromy*, Duke Math. J. 87 (1997), no. 1, 151–180, Theorem 3.5.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix Polynomial

section GeneralFiberBound

private theorem gammaDual_pow {F : Type*} [Field F] (γ : F) {p : F[X]} (hp0 : p.coeff 0 ≠ 0)
    (k : ℕ) :
    gammaDual γ (p ^ k) = (gammaDual γ p) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    ext n
    rw [gammaDual_coeff, Polynomial.natDegree_one]
    cases n with
    | zero => simp
    | succ m => simp [Polynomial.coeff_one]
  | succ k ih =>
    have hpk0 : (p ^ k).coeff 0 ≠ 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
        ← Polynomial.coeff_zero_eq_eval_zero]
      exact pow_ne_zero k hp0
    rw [pow_succ, pow_succ, gammaDual_mul γ hpk0 hp0, ih]

private theorem dvd_gammaDual_of_dvd {F : Type*} [Field F] {γ : F} {p P : F[X]}
    (hP0 : P.coeff 0 ≠ 0) (hdvd : p ∣ P) :
    gammaDual γ p ∣ gammaDual γ P := by
  obtain ⟨q, hq⟩ := hdvd
  have hmul0 : p.coeff 0 * q.coeff 0 ≠ 0 := by
    rw [← Polynomial.mul_coeff_zero, ← hq]; exact hP0
  refine ⟨gammaDual γ q, ?_⟩
  rw [hq, gammaDual_mul γ (left_ne_zero_of_mul hmul0) (right_ne_zero_of_mul hmul0)]

/-- If `A ∈ GSp(2r, F)^γ` has `A.charpoly = P₁ * P₂` with `P₁, P₂` coprime monic and
`gammaDual γ P₁ = P₁`, then `P₁.natDegree` is even (since `ker P₁(A)` is a nondegenerate
alternating subspace of `(F^{2r}, ω)`). -/
private theorem even_natDegree_of_isCoprime_dvd_charpoly_isGSpMatrix {F : Type*} [Field F]
    {r : ℕ} {γ : F} (hγ : γ ≠ 0) {A : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F}
    (hAgsp : IsGSpMatrix r γ A) {P₁ P₂ : F[X]} (hmon₁ : P₁.Monic)
    (hcop : IsCoprime P₁ P₂) (hAchar : A.charpoly = P₁ * P₂) (hP1_0 : P₁.coeff 0 ≠ 0)
    (hself₁ : gammaDual γ P₁ = P₁) :
    Even P₁.natDegree := by
  let V := Fin r ⊕ Fin r → F
  let V₁ : Submodule F V := LinearMap.ker (Matrix.toLin' (Polynomial.aeval A P₁))
  let V₂ : Submodule F V := LinearMap.ker (Matrix.toLin' (Polynomial.aeval A P₂))
  obtain ⟨u, v, huv⟩ := hcop
  have hCH : Polynomial.aeval A P₁ * Polynomial.aeval A P₂ = 0 := by
    rw [← map_mul, ← hAchar]; exact Matrix.aeval_self_charpoly A
  have hbezA : Polynomial.aeval A u * Polynomial.aeval A P₁ +
      Polynomial.aeval A v * Polynomial.aeval A P₂ = 1 := by
    simpa [map_add, map_mul] using congrArg (Polynomial.aeval A) huv
  have hV_sup : V₁ ⊔ V₂ = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hv1 : (Polynomial.aeval A v * Polynomial.aeval A P₂) *ᵥ x ∈ V₁ := by
      change Polynomial.aeval A P₁ *ᵥ _ = 0
      rw [Matrix.mulVec_mulVec]
      have hcomm : Polynomial.aeval A P₁ * (Polynomial.aeval A v * Polynomial.aeval A P₂) =
          Polynomial.aeval A v * (Polynomial.aeval A P₁ * Polynomial.aeval A P₂) := by
        rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]; congr 1; ring
      rw [hcomm, hCH, Matrix.mul_zero, Matrix.zero_mulVec]
    have hv2 : (Polynomial.aeval A u * Polynomial.aeval A P₁) *ᵥ x ∈ V₂ := by
      change Polynomial.aeval A P₂ *ᵥ _ = 0
      rw [Matrix.mulVec_mulVec]
      have hcomm : Polynomial.aeval A P₂ * (Polynomial.aeval A u * Polynomial.aeval A P₁) =
          Polynomial.aeval A u * (Polynomial.aeval A P₁ * Polynomial.aeval A P₂) := by
        rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]; congr 1; ring
      rw [hcomm, hCH, Matrix.mul_zero, Matrix.zero_mulVec]
    have hx : x = (Polynomial.aeval A v * Polynomial.aeval A P₂) *ᵥ x +
        (Polynomial.aeval A u * Polynomial.aeval A P₁) *ᵥ x := by
      rw [← Matrix.add_mulVec, add_comm (Polynomial.aeval A v * Polynomial.aeval A P₂),
        hbezA, Matrix.one_mulVec]
    rw [hx]; exact Submodule.add_mem_sup hv1 hv2
  have hV_inf : V₁ ⊓ V₂ = ⊥ := by
    rw [eq_bot_iff]; intro x ⟨hx1, hx2⟩
    have hx1' : Polynomial.aeval A P₁ *ᵥ x = 0 := hx1
    have hx2' : Polynomial.aeval A P₂ *ᵥ x = 0 := hx2
    have : x = (Polynomial.aeval A u * Polynomial.aeval A P₁ +
        Polynomial.aeval A v * Polynomial.aeval A P₂) *ᵥ x := by
      rw [hbezA, Matrix.one_mulVec]
    rw [this, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hx1', hx2', Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    exact Submodule.zero_mem ⊥
  have horth : ∀ x ∈ V₁, ∀ y ∈ V₂, stdSympForm r F x y = 0 := by
    intro x hx1 y hy2
    have hy2' : Polynomial.aeval A P₂ *ᵥ y = 0 := hy2
    have hy_eq : y = (Polynomial.aeval A u * Polynomial.aeval A P₁) *ᵥ y := by
      have h1 : (Polynomial.aeval A u * Polynomial.aeval A P₁ +
          Polynomial.aeval A v * Polynomial.aeval A P₂) *ᵥ y = y := by
        rw [hbezA, Matrix.one_mulVec]
      have h2 : (Polynomial.aeval A v * Polynomial.aeval A P₂) *ᵥ y = 0 := by
        rw [← Matrix.mulVec_mulVec, hy2', Matrix.mulVec_zero]
      rw [Matrix.add_mulVec, h2, add_zero] at h1
      exact h1.symm
    rw [hy_eq, ← sympAdjoint_sympAdjoint (Polynomial.aeval A u * Polynomial.aeval A P₁),
      ← stdSympForm_mulVec_left, sympAdjoint_mul, sympAdjoint_aeval, sympAdjoint_aeval]
    have hP1star : Polynomial.aeval (sympAdjoint A) P₁ *ᵥ x = 0 := by
      apply aeval_sympAdjoint_mulVec_eq_zero_of_gammaDual hγ hAgsp hP1_0
      rwa [hself₁]
    have hcomm : Polynomial.aeval (sympAdjoint A) P₁ * Polynomial.aeval (sympAdjoint A) u =
        Polynomial.aeval (sympAdjoint A) u * Polynomial.aeval (sympAdjoint A) P₁ := by
      rw [← map_mul, ← map_mul, mul_comm]
    rw [hcomm, ← Matrix.mulVec_mulVec, hP1star, Matrix.mulVec_zero]
    simp
  let ω₁ : V₁ →ₗ[F] V₁ →ₗ[F] F :=
    { toFun := fun x ↦ (stdSympForm r F x.1).comp V₁.subtype
      map_add' := fun x y ↦ by ext z; simp
      map_smul' := fun c x ↦ by ext z; simp }
  have hnd₁ : ∀ x : V₁, (∀ y : V₁, ω₁ x y = 0) → x = 0 := by
    intro x hx; apply Subtype.ext; apply stdSympForm_nondegenerate; intro z
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp (hV_sup ▸ Submodule.mem_top (x := z))
    have hxz₁ : stdSympForm r F x.1 z₁ = 0 := hx ⟨z₁, hz₁⟩
    rw [map_add, hxz₁, horth x.1 x.2 z₂ hz₂, add_zero]
  obtain ⟨m₁, b₁, hdim₁, _⟩ :=
    exists_symplectic_basis_of_alternating ω₁ (fun x ↦ stdSympForm_self x.1) hnd₁
  -- Compute `P₁.natDegree = finrank F V₁ = 2 * m₁` via the block matrix of `A` on `V₁ ⊕ V₂`.
  have hA_V1 : ∀ x ∈ V₁, A *ᵥ x ∈ V₁ := fun x hx ↦ by
    have hx' : Polynomial.aeval A P₁ *ᵥ x = 0 := hx
    change Polynomial.aeval A P₁ *ᵥ (A *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, (commute_aeval_left (Commute.refl A) P₁).eq, ← Matrix.mulVec_mulVec,
      hx', Matrix.mulVec_zero]
  have hA_V2 : ∀ x ∈ V₂, A *ᵥ x ∈ V₂ := fun x hx ↦ by
    have hx' : Polynomial.aeval A P₂ *ᵥ x = 0 := hx
    change Polynomial.aeval A P₂ *ᵥ (A *ᵥ x) = 0
    rw [Matrix.mulVec_mulVec, (commute_aeval_left (Commute.refl A) P₂).eq, ← Matrix.mulVec_mulVec,
      hx', Matrix.mulVec_zero]
  let fA₁ : V₁ →ₗ[F] V₁ :=
    { toFun := fun x ↦ ⟨A *ᵥ x.1, hA_V1 x.1 x.2⟩
      map_add' := fun x y ↦ Subtype.ext (Matrix.mulVec_add A x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (Matrix.mulVec_smul A c x.1) }
  let fA₂ : V₂ →ₗ[F] V₂ :=
    { toFun := fun x ↦ ⟨A *ᵥ x.1, hA_V2 x.1 x.2⟩
      map_add' := fun x y ↦ Subtype.ext (Matrix.mulVec_add A x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (Matrix.mulVec_smul A c x.1) }
  let b₂ := Module.finBasis F V₂
  let M₁ := LinearMap.toMatrix b₁ b₁ fA₁
  let M₂ := LinearMap.toMatrix b₂ b₂ fA₂
  have hM1_P1 : Polynomial.aeval M₁ P₁ = 0 := by
    have hf : Polynomial.aeval fA₁ P₁ = 0 := by
      apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
      rw [aeval_restrict_mulVec hA_V1 P₁ ⟨x, hx⟩]; exact hx
    have heq := congrArg (LinearMap.toMatrixAlgEquiv b₁) hf
    rw [← Polynomial.aeval_algHom_apply, map_zero] at heq; exact heq
  have hM2_P2 : Polynomial.aeval M₂ P₂ = 0 := by
    have hf : Polynomial.aeval fA₂ P₂ = 0 := by
      apply LinearMap.ext; rintro ⟨x, hx⟩; apply Subtype.ext
      rw [aeval_restrict_mulVec hA_V2 P₂ ⟨x, hx⟩]; exact hx
    have heq := congrArg (LinearMap.toMatrixAlgEquiv b₂) hf
    rw [← Polynomial.aeval_algHom_apply, map_zero] at heq; exact heq
  let bComb := (b₁.prod b₂).map (Submodule.prodEquivOfIsCompl V₁ V₂ (IsCompl.of_eq hV_inf hV_sup))
  have hbComb_inl : ∀ i, bComb (Sum.inl i) = (b₁ i : V) := fun i ↦ by
    simp [bComb]
  have hbComb_inr : ∀ i, bComb (Sum.inr i) = (b₂ i : V) := fun i ↦ by
    simp [bComb]
  have htoMat_A :
      LinearMap.toMatrix bComb bComb (Matrix.toLin' A) = Matrix.fromBlocks M₁ 0 0 M₂ := by
    have h1 : ∀ j₁, Matrix.toLin' A (bComb (Sum.inl j₁)) = ∑ i, M₁ i j₁ • bComb (Sum.inl i) := by
      intro j₁; simp only [hbComb_inl, Matrix.toLin'_apply]
      have hrep : fA₁ (b₁ j₁) = ∑ i, M₁ i j₁ • b₁ i := by
        conv_lhs => rw [← b₁.sum_repr (fA₁ (b₁ j₁))]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [M₁, LinearMap.toMatrix_apply]
      simpa [fA₁, Submodule.coe_sum] using congrArg Subtype.val hrep
    have h2 : ∀ j₂, Matrix.toLin' A (bComb (Sum.inr j₂)) = ∑ i, M₂ i j₂ • bComb (Sum.inr i) := by
      intro j₂; simp only [hbComb_inr, Matrix.toLin'_apply]
      have hrep : fA₂ (b₂ j₂) = ∑ i, M₂ i j₂ • b₂ i := by
        conv_lhs => rw [← b₂.sum_repr (fA₂ (b₂ j₂))]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [M₂, LinearMap.toMatrix_apply]
      simpa [fA₂, Submodule.coe_sum] using congrArg Subtype.val hrep
    ext (i₁ | i₂) (j₁ | j₂)
    · rw [LinearMap.toMatrix_apply, h1 j₁, map_sum, Finset.sum_apply',
        Finset.sum_eq_single i₁]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [LinearMap.toMatrix_apply, h2 j₂, map_sum, Finset.sum_apply']
      simp
    · rw [LinearMap.toMatrix_apply, h1 j₁, map_sum, Finset.sum_apply']
      simp
    · rw [LinearMap.toMatrix_apply, h2 j₂, map_sum, Finset.sum_apply',
        Finset.sum_eq_single i₂]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hchar_prod : M₁.charpoly * M₂.charpoly = P₁ * P₂ := by
    have hstd : LinearMap.toMatrix (Pi.basisFun F _) (Pi.basisFun F _) (Matrix.toLin' A) = A := by
      ext i j; simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
    have h1 : (Matrix.fromBlocks M₁ 0 0 M₂).charpoly = A.charpoly := by
      rw [← htoMat_A, LinearMap.charpoly_toMatrix,
        ← LinearMap.charpoly_toMatrix (Matrix.toLin' A) (Pi.basisFun F _), hstd]
    rw [← Matrix.charpoly_fromBlocks_zero₁₂, h1, hAchar]
  have hcop_M1_P2 : IsCoprime M₁.charpoly P₂ := by
    refine isCoprime_of_irreducible_dvd (fun ⟨h1, _⟩ ↦ (Matrix.charpoly_monic M₁).ne_zero h1)
      fun p hp hpM1 hpP2 ↦ ?_
    obtain ⟨a, ha⟩ := irreducible_dvd_of_dvd_charpoly_of_aeval_eq_zero hM1_P1 hp hpM1
    obtain ⟨b, hb⟩ := hpP2
    exact hp.not_isUnit (isUnit_of_dvd_one ⟨u * a + v * b, by rw [← huv, ha, hb]; ring⟩)
  have hcop_M2_P1 : IsCoprime M₂.charpoly P₁ := by
    refine isCoprime_of_irreducible_dvd (fun ⟨h1, _⟩ ↦ (Matrix.charpoly_monic M₂).ne_zero h1)
      fun p hp hpM2 hpP1 ↦ ?_
    obtain ⟨a, ha⟩ := hpP1
    obtain ⟨b, hb⟩ := irreducible_dvd_of_dvd_charpoly_of_aeval_eq_zero hM2_P2 hp hpM2
    exact hp.not_isUnit (isUnit_of_dvd_one ⟨u * a + v * b, by rw [← huv, ha, hb]; ring⟩)
  obtain ⟨q₁, hq₁⟩ := hcop_M1_P2.dvd_of_dvd_mul_right ⟨M₂.charpoly, hchar_prod.symm⟩
  obtain ⟨q₂, hq₂⟩ := hcop_M2_P1.dvd_of_dvd_mul_left
    ⟨M₁.charpoly, by rw [mul_comm M₂.charpoly]; exact hchar_prod.symm⟩
  have hq12 : q₁ * q₂ = 1 := by
    have hmul : (M₁.charpoly * M₂.charpoly) * (q₁ * q₂) = (M₁.charpoly * M₂.charpoly) * 1 := by
      calc (M₁.charpoly * M₂.charpoly) * (q₁ * q₂)
          = (M₁.charpoly * q₁) * (M₂.charpoly * q₂) := by ring
        _ = P₁ * P₂ := by rw [← hq₁, ← hq₂]
        _ = (M₁.charpoly * M₂.charpoly) * 1 := by rw [hchar_prod, mul_one]
    exact mul_left_cancel₀ (mul_ne_zero (Matrix.charpoly_monic M₁).ne_zero
      (Matrix.charpoly_monic M₂).ne_zero) hmul
  have hq1_1 : q₁ = 1 := Polynomial.eq_one_of_monic_natDegree_zero
    ((Matrix.charpoly_monic M₁).of_mul_monic_left (by rw [← hq₁]; exact hmon₁))
    (Polynomial.natDegree_eq_zero_of_isUnit (isUnit_iff_exists_inv.mpr ⟨q₂, hq12⟩))
  have hM1_eq : M₁.charpoly = P₁ := by rw [hq₁, hq1_1, mul_one]
  refine ⟨m₁, ?_⟩
  have h1 : M₁.charpoly.natDegree = 2 * m₁ := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_sum, Fintype.card_fin]; omega
  rw [hM1_eq] at h1; omega

/-- **General finite-field Chavdarov fiber bound**: over any finite field $F$ with $(2 : F) \ne 0$,
for every rank $r \in \mathbb{N}$, multiplier $\gamma \in F^\times$, and polynomial $P \in F[X]$,
$$(|F| - 1)^r \cdot \#\{A \in \mathrm{GSp}(2r, F)^\gamma \mid \chi_A = P\}
  \le \#\mathrm{Sp}(2r, F).$$ -/
theorem card_sub_one_pow_mul_natCard_isGSpMatrix_charpoly_le {F : Type*} [Field F] [Fintype F]
    (h2 : (2 : F) ≠ 0) (r : ℕ) {γ : F} (hγ : γ ≠ 0) (P : F[X]) :
    (Fintype.card F - 1) ^ r *
        Nat.card {A : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F //
          IsGSpMatrix r γ A ∧ A.charpoly = P} ≤
      Nat.card (symplecticGroup (Fin r) F) := by
  classical
  induction r using Nat.strong_induction_on generalizing P with
  | ind r ih =>
    let FibX := {A : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F //
      IsGSpMatrix r γ A ∧ A.charpoly = P}
    by_cases hXne : Nonempty FibX
    swap
    · have : IsEmpty FibX := not_nonempty_iff.mp hXne
      have : Fintype FibX := Fintype.ofIsEmpty
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero (α := FibX), mul_zero]
      exact Nat.zero_le _
    obtain ⟨⟨A₀, hA₀gsp, hA₀char⟩⟩ := hXne
    have hP_mon : P.Monic := hA₀char ▸ Matrix.charpoly_monic A₀
    have hP_deg : P.natDegree = 2 * r := by
      rw [← hA₀char, Matrix.charpoly_natDegree_eq_dim, Fintype.card_sum, Fintype.card_fin]; omega
    obtain ⟨hP0, hP_self⟩ := hA₀char ▸ gammaDual_charpoly_of_isGSpMatrix hγ hA₀gsp
    by_cases hr0 : r = 0
    · subst hr0
      simp only [pow_zero, one_mul]
      have : Subsingleton FibX := ⟨fun ⟨a, _, _⟩ ⟨b, _, _⟩ ↦ Subtype.ext (Subsingleton.elim a b)⟩
      have : Fintype FibX := Fintype.ofFinite FibX
      have hcardX : Nat.card FibX ≤ 1 := by
        rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
      have hcardG : 1 ≤ Nat.card (symplecticGroup (Fin 0) F) := Nat.card_pos
      exact hcardX.trans hcardG
    have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    -- Shared helper: any nontrivial coprime self-dual splitting `P = P₁ * P₂` closes by `ih`!
    have hsplit : ∀ {r₁ r₂ : ℕ} {P₁ P₂ : F[X]}, r = r₁ + r₂ → 0 < r₁ → 0 < r₂ →
        P = P₁ * P₂ → P₁.Monic → P₁.natDegree = 2 * r₁ → P₂.natDegree = 2 * r₂ →
        IsCoprime P₁ P₂ → P₁ ∣ gammaDualRaw γ P₁ →
        (Fintype.card F - 1) ^ r * Nat.card FibX ≤ Nat.card (symplecticGroup (Fin r) F) := by
      intro r₁ r₂ P₁ P₂ hr_eq hr₁ hr₂ hP_eq hmon₁ hdeg₁ hdeg₂ hcop hself₁
      subst hr_eq hP_eq
      have hcount := card_isGSpMatrix_charpoly_mul_of_isCoprime hγ hmon₁ hdeg₁ hdeg₂ hcop hself₁
      have h1 := ih r₁ (by omega) P₁
      have h2' := ih r₂ (by omega) P₂
      have hG1_pos : 0 < Nat.card (symplecticGroup (Fin r₁) F) := Nat.card_pos
      have hG2_pos : 0 < Nat.card (symplecticGroup (Fin r₂) F) := Nat.card_pos
      have hmul_le : ((Fintype.card F - 1) ^ (r₁ + r₂) * Nat.card FibX) *
            (Nat.card (symplecticGroup (Fin r₁) F) * Nat.card (symplecticGroup (Fin r₂) F)) ≤
          Nat.card (symplecticGroup (Fin (r₁ + r₂)) F) *
            (Nat.card (symplecticGroup (Fin r₁) F) * Nat.card (symplecticGroup (Fin r₂) F)) :=
        calc ((Fintype.card F - 1) ^ (r₁ + r₂) * Nat.card FibX) *
              (Nat.card (symplecticGroup (Fin r₁) F) * Nat.card (symplecticGroup (Fin r₂) F))
            = (Fintype.card F - 1) ^ (r₁ + r₂) *
                (Nat.card FibX * (Nat.card (symplecticGroup (Fin r₁) F) *
                  Nat.card (symplecticGroup (Fin r₂) F))) := mul_assoc _ _ _
          _ = (Fintype.card F - 1) ^ (r₁ + r₂) *
                (Nat.card (symplecticGroup (Fin (r₁ + r₂)) F) *
                  (Nat.card {A₁ : _root_.Matrix (Fin r₁ ⊕ Fin r₁) (Fin r₁ ⊕ Fin r₁) F //
                      IsGSpMatrix r₁ γ A₁ ∧ A₁.charpoly = P₁} *
                    Nat.card {A₂ : _root_.Matrix (Fin r₂ ⊕ Fin r₂) (Fin r₂ ⊕ Fin r₂) F //
                      IsGSpMatrix r₂ γ A₂ ∧ A₂.charpoly = P₂})) := by rw [hcount]
          _ = Nat.card (symplecticGroup (Fin (r₁ + r₂)) F) *
                (((Fintype.card F - 1) ^ r₁ *
                    Nat.card {A₁ : _root_.Matrix (Fin r₁ ⊕ Fin r₁) (Fin r₁ ⊕ Fin r₁) F //
                      IsGSpMatrix r₁ γ A₁ ∧ A₁.charpoly = P₁}) *
                  ((Fintype.card F - 1) ^ r₂ *
                    Nat.card {A₂ : _root_.Matrix (Fin r₂ ⊕ Fin r₂) (Fin r₂ ⊕ Fin r₂) F //
                      IsGSpMatrix r₂ γ A₂ ∧ A₂.charpoly = P₂})) := by rw [pow_add]; ring
          _ ≤ Nat.card (symplecticGroup (Fin (r₁ + r₂)) F) *
                (Nat.card (symplecticGroup (Fin r₁) F) *
                  Nat.card (symplecticGroup (Fin r₂) F)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2')
      exact Nat.le_of_mul_le_mul_right hmul_le (Nat.mul_pos hG1_pos hG2_pos)
    -- Pick a monic irreducible factor `p` of `P`.
    have hP_nu : ¬ IsUnit P := fun hu ↦ by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    obtain ⟨q₀, hq₀_irr, hq₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hP_nu hP_mon.ne_zero
    let p : F[X] := Polynomial.C q₀.leadingCoeff⁻¹ * q₀
    have hq₀_lc : q₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq₀_irr.ne_zero
    have hp_mon : p.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ hq₀_lc]
    have hp_irr : Irreducible p :=
      Associated.irreducible
        ⟨⟨Polynomial.C q₀.leadingCoeff⁻¹, Polynomial.C q₀.leadingCoeff,
            by rw [← map_mul, inv_mul_cancel₀ hq₀_lc, map_one],
            by rw [← map_mul, mul_inv_cancel₀ hq₀_lc, map_one]⟩,
          by simp [p, mul_comm]⟩ hq₀_irr
    have hp_dvd : p ∣ P := by
      obtain ⟨b, hb⟩ := hq₀_dvd
      refine ⟨Polynomial.C q₀.leadingCoeff * b, ?_⟩
      dsimp only [p]
      calc P = q₀ * b := hb
        _ = (Polynomial.C q₀.leadingCoeff⁻¹ * Polynomial.C q₀.leadingCoeff) * (q₀ * b) := by
            rw [← map_mul, inv_mul_cancel₀ hq₀_lc, map_one, one_mul]
        _ = (Polynomial.C q₀.leadingCoeff⁻¹ * q₀) * (Polynomial.C q₀.leadingCoeff * b) := by ring
    have hp0 : p.coeff 0 ≠ 0 := by
      obtain ⟨b, hb⟩ := hp_dvd
      have hmul : p.coeff 0 * b.coeff 0 ≠ 0 := by rw [← Polynomial.mul_coeff_zero, ← hb]; exact hP0
      exact left_ne_zero_of_mul hmul
    have hp_deg_pos : 1 ≤ p.natDegree := hp_irr.natDegree_pos
    -- Find exact multiplicity `e ≥ 1` of `p` in `P`.
    have hex_not_dvd : ∃ k : ℕ, ¬(p ^ (k + 1) ∣ P) := by
      refine ⟨P.natDegree, fun hdvd ↦ ?_⟩
      have hle := Polynomial.natDegree_le_of_dvd hdvd hP_mon.ne_zero
      rw [Polynomial.natDegree_pow] at hle
      have : (P.natDegree + 1) * 1 ≤ (P.natDegree + 1) * p.natDegree :=
        Nat.mul_le_mul_left _ hp_deg_pos
      omega
    let e : ℕ := Nat.find hex_not_dvd
    have he_not : ¬(p ^ (e + 1) ∣ P) := Nat.find_spec hex_not_dvd
    have he_pos : 1 ≤ e := by
      by_contra h
      have he0 : e = 0 := by omega
      rw [he0, zero_add, pow_one] at he_not
      exact he_not hp_dvd
    have he_dvd : p ^ e ∣ P := by
      have hlt : e - 1 < e := by omega
      have h := Nat.find_min hex_not_dvd hlt
      push Not at h
      rwa [show e - 1 + 1 = e by omega] at h
    -- Helper: `p ^ k` is coprime to `q` whenever `¬ (p ∣ q)`.
    have hcop_pow : ∀ {q₁ q₂ : F[X]} (k : ℕ), Irreducible q₁ → ¬(q₁ ∣ q₂) →
        IsCoprime (q₁ ^ k) q₂ := by
      intro q₁ q₂ k hq₁ hnd
      have h1 : IsCoprime q₁ q₂ := by
        refine isCoprime_of_irreducible_dvd (fun ⟨h, _⟩ ↦ hq₁.ne_zero h) fun s hs hsq₁ hsq₂ ↦ ?_
        obtain ⟨u, hu⟩ := hsq₁
        rcases hq₁.isUnit_or_isUnit hu with h1 | h2
        · exact absurd h1 hs.not_isUnit
        · obtain ⟨u', hu'⟩ := h2
          have hq1s : q₁ ∣ s := ⟨((u'⁻¹ : F[X]ˣ) : F[X]), by
            rw [hu, mul_assoc, ← hu', Units.mul_inv, mul_one]⟩
          exact hnd (hq1s.trans hsq₂)
      exact h1.pow_left
    -- Case split: `p = gammaDual γ p` vs `p ≠ gammaDual γ p`!
    by_cases hself_p : p = gammaDual γ p
    · -- Self-dual factor `p = gammaDual γ p`!
      obtain ⟨P₂, hP_eq⟩ := he_dvd
      have hP1_mon : (p ^ e).Monic := hp_mon.pow e
      have hP2_mon : P₂.Monic := hP1_mon.of_mul_monic_left (hP_eq ▸ hP_mon)
      have hnot_p_P2 : ¬(p ∣ P₂) := fun ⟨c, hc⟩ ↦ he_not ⟨c, by rw [hP_eq, hc, pow_succ]; ring⟩
      have hcop : IsCoprime (p ^ e) P₂ := hcop_pow e hp_irr hnot_p_P2
      have hP1_0 : (p ^ e).coeff 0 ≠ 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
          ← Polynomial.coeff_zero_eq_eval_zero]
        exact pow_ne_zero e hp0
      have hP1_self : gammaDual γ (p ^ e) = p ^ e := by
        rw [gammaDual_pow γ hp0 e, ← hself_p]
      have hP1_raw : p ^ e ∣ gammaDualRaw γ (p ^ e) := by
        refine ⟨Polynomial.C ((p ^ e).coeff 0), ?_⟩
        calc gammaDualRaw γ (p ^ e)
            = Polynomial.C ((p ^ e).coeff 0) *
                (Polynomial.C ((p ^ e).coeff 0)⁻¹ * gammaDualRaw γ (p ^ e)) := by
              rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hP1_0, map_one, one_mul]
          _ = Polynomial.C ((p ^ e).coeff 0) * gammaDual γ (p ^ e) := rfl
          _ = p ^ e * Polynomial.C ((p ^ e).coeff 0) := by rw [hP1_self, mul_comm]
      by_cases hdvd_quad : p ∣ X ^ 2 - Polynomial.C γ
      · -- Subcase: `p ∣ X ^ 2 - C γ` (`Type 3a` or `Type 3b`).
        have hdeg_le : p.natDegree ≤ 2 := by
          have := Polynomial.natDegree_le_of_dvd hdvd_quad
            (Polynomial.monic_X_pow_sub_C (n := 2) γ (by norm_num)).ne_zero
          rwa [Polynomial.natDegree_X_pow_sub_C] at this
        by_cases hdeg1 : p.natDegree = 1
        · -- **Type 3a**: `p = X - C lam` with `lam ^ 2 = γ`!
          let lam : F := -p.coeff 0
          have hlam0 : lam ≠ 0 := neg_ne_zero.mpr hp0
          have hp_eq_lin : p = X - Polynomial.C lam := by
            ext k
            match k with
            | 0 => simp [lam]
            | 1 =>
              have hlc : p.coeff 1 = 1 := by
                have := hp_mon.coeff_natDegree; rwa [hdeg1] at this
              simp [hlc]
            | k + 2 =>
              have h0 : p.coeff (k + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
              simp [h0, Polynomial.coeff_X]
          have hlam_sq : lam ^ 2 = γ := by
            obtain ⟨q, hq⟩ := hdvd_quad
            have hev := congrArg (Polynomial.eval lam) hq
            simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_C, Polynomial.eval_mul, hp_eq_lin, sub_self, zero_mul] at hev
            exact sub_eq_zero.mp hev
          -- Parity of `e`: `even_natDegree_of_isCoprime_dvd_charpoly_isGSpMatrix` forces even `e`.
          have heven_deg : Even (p ^ e).natDegree :=
            even_natDegree_of_isCoprime_dvd_charpoly_isGSpMatrix hγ hA₀gsp hP1_mon hcop
              (hA₀char.trans hP_eq) hP1_0 hP1_self
          rw [Polynomial.natDegree_pow, hdeg1, mul_one] at heven_deg
          obtain ⟨m, hm⟩ := heven_deg
          have he_eq : e = 2 * m := by omega
          have hm_pos : 0 < m := by omega
          have hdeg₁ : (p ^ e).natDegree = 2 * m := by
            rw [Polynomial.natDegree_pow, hdeg1, mul_one, he_eq]
          have hdeg_sum : (p ^ e).natDegree + P₂.natDegree = 2 * r := by
            rw [← Polynomial.natDegree_mul hP1_mon.ne_zero hP2_mon.ne_zero, ← hP_eq, hP_deg]
          by_cases hm_eq : m = r
          · subst hm_eq
            have hP2_deg0 : P₂.natDegree = 0 := by omega
            have hP2_1 : P₂ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP2_mon hP2_deg0
            have hP_fin : P = (X - Polynomial.C lam) ^ (2 * m) := by
              rw [hP_eq, hP2_1, mul_one, hp_eq_lin, he_eq]
            rw [hP_fin]
            exact card_isGSpMatrix_charpoly_linear_pow_le h2 m hlam_sq hlam0
          · have hr₂_pos : 0 < r - m := by omega
            exact hsplit (r₁ := m) (r₂ := r - m) (by omega) hm_pos hr₂_pos hP_eq hP1_mon
              hdeg₁ (by omega) hcop hP1_raw
        · -- **Type 3b**: `p.natDegree = 2`, hence `p = X ^ 2 - C γ`!
          have hdeg2 : p.natDegree = 2 := by omega
          have hp_eq_quad : p = X ^ 2 - Polynomial.C γ := by
            obtain ⟨q, hq⟩ := hdvd_quad
            have hq_mon : q.Monic := hp_mon.of_mul_monic_left
              (hq ▸ Polynomial.monic_X_pow_sub_C (n := 2) γ (by norm_num))
            have hq_deg : q.natDegree = 0 := by
              have h1 := Polynomial.natDegree_mul hp_mon.ne_zero hq_mon.ne_zero
              rw [← hq, Polynomial.natDegree_X_pow_sub_C, hdeg2] at h1; omega
            have hq_1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hq_deg
            rw [hq, hq_1, mul_one]
          have hdeg₁ : (p ^ e).natDegree = 2 * e := by
            rw [Polynomial.natDegree_pow, hdeg2, mul_comm]
          have hdeg_sum : (p ^ e).natDegree + P₂.natDegree = 2 * r := by
            rw [← Polynomial.natDegree_mul hP1_mon.ne_zero hP2_mon.ne_zero, ← hP_eq, hP_deg]
          by_cases he_eq_r : e = r
          · subst he_eq_r
            have hP2_deg0 : P₂.natDegree = 0 := by omega
            have hP2_1 : P₂ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP2_mon hP2_deg0
            have hP_fin : P = (X ^ 2 - Polynomial.C γ) ^ e := by
              rw [hP_eq, hP2_1, mul_one, hp_eq_quad]
            rw [hP_fin]
            exact card_isGSpMatrix_charpoly_quad_pow_le h2 hγ (hp_eq_quad ▸ hp_irr) e
          · have hr₂_pos : 0 < r - e := by omega
            exact hsplit (r₁ := e) (r₂ := r - e) (by omega) (by omega) hr₂_pos hP_eq hP1_mon
              hdeg₁ (by omega) hcop hP1_raw
      · -- **Type 2**: self-dual `p` with `¬ (p ∣ X ^ 2 - C γ)`!
        obtain ⟨c, hc_pos, hp_deg⟩ :=
          exists_half_natDegree_of_gammaDual_eq h2 hγ hp_mon hp_irr hp0 hself_p.symm hdvd_quad
        have hdeg₁ : (p ^ e).natDegree = 2 * (c * e) := by
          rw [Polynomial.natDegree_pow, hp_deg]; ring
        have hdeg_sum : (p ^ e).natDegree + P₂.natDegree = 2 * r := by
          rw [← Polynomial.natDegree_mul hP1_mon.ne_zero hP2_mon.ne_zero, ← hP_eq, hP_deg]
        by_cases hce_eq : c * e = r
        · subst hce_eq
          have hP2_deg0 : P₂.natDegree = 0 := by omega
          have hP2_1 : P₂ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP2_mon hP2_deg0
          have hP_fin : P = p ^ e := by rw [hP_eq, hP2_1, mul_one]
          rw [hP_fin]
          exact card_isGSpMatrix_charpoly_selfDual_unitary_pow_le h2 hγ hp_mon hp_irr hp0
            hself_p.symm hdvd_quad hp_deg e
        · have hr₁_pos : 0 < c * e := Nat.mul_pos (by omega) (by omega)
          have hr₂_pos : 0 < r - c * e := by omega
          exact hsplit (r₁ := c * e) (r₂ := r - c * e) (by omega) hr₁_pos hr₂_pos hP_eq hP1_mon
            hdeg₁ (by omega) hcop hP1_raw
    · -- **Type 1**: non-self-dual conjugate pair `p ≠ gammaDual γ p`!
      let p' : F[X] := gammaDual γ p
      have hp'_mon : p'.Monic := gammaDual_monic γ hp0
      have hp'_irr : Irreducible p' := gammaDual_irreducible hγ hp_mon hp0 hp_irr
      have hp'_0 : p'.coeff 0 ≠ 0 := by
        rw [gammaDual_coeff_zero, hp_mon.leadingCoeff, one_mul]
        exact mul_ne_zero (inv_ne_zero hp0) (pow_ne_zero _ hγ)
      have hcop_pp' : IsCoprime p p' := by
        refine isCoprime_of_irreducible_dvd (fun ⟨h, _⟩ ↦ hp_mon.ne_zero h) fun q hq hqp hqp' ↦ ?_
        have h1 : Associated q p := dvd_dvd_iff_associated.mp ⟨hqp, by
          obtain ⟨u, hu⟩ := hqp
          rcases hp_irr.isUnit_or_isUnit hu with h | h
          · exact absurd h hq.not_isUnit
          · obtain ⟨u', hu'⟩ := h
            exact ⟨((u'⁻¹ : F[X]ˣ) : F[X]), by rw [hu, mul_assoc, ← hu', Units.mul_inv, mul_one]⟩⟩
        have h2 : Associated q p' := dvd_dvd_iff_associated.mp ⟨hqp', by
          obtain ⟨u, hu⟩ := hqp'
          rcases hp'_irr.isUnit_or_isUnit hu with h | h
          · exact absurd h hq.not_isUnit
          · obtain ⟨u', hu'⟩ := h
            exact ⟨((u'⁻¹ : F[X]ˣ) : F[X]), by rw [hu, mul_assoc, ← hu', Units.mul_inv, mul_one]⟩⟩
        exact hself_p (Polynomial.eq_of_monic_of_associated hp_mon hp'_mon (h1.symm.trans h2))
      have he_dvd' : p' ^ e ∣ P := by
        have h := dvd_gammaDual_of_dvd (γ := γ) hP0 he_dvd
        rwa [gammaDual_pow γ hp0 e, hP_self] at h
      have he_not' : ¬(p' ^ (e + 1) ∣ P) := fun hdvd ↦ by
        have h := dvd_gammaDual_of_dvd (γ := γ) hP0 hdvd
        rw [gammaDual_pow γ hp'_0 (e + 1), gammaDual_involutive hγ hp_mon hp0, hP_self] at h
        exact he_not h
      have hP1_dvd : (p * p') ^ e ∣ P := by
        rw [mul_pow]
        exact (hcop_pp'.pow_left.pow_right).mul_dvd he_dvd he_dvd'
      obtain ⟨P₂, hP_eq⟩ := hP1_dvd
      have hP1_mon : ((p * p') ^ e).Monic := (hp_mon.mul hp'_mon).pow e
      have hP2_mon : P₂.Monic := hP1_mon.of_mul_monic_left (hP_eq ▸ hP_mon)
      have hnot_p_P2 : ¬(p ∣ P₂) := fun ⟨c, hc⟩ ↦ he_not ⟨p' ^ e * c, by
        rw [hP_eq, hc, mul_pow, pow_succ]; ring⟩
      have hnot_p'_P2 : ¬(p' ∣ P₂) := fun ⟨c, hc⟩ ↦ he_not' ⟨p ^ e * c, by
        rw [hP_eq, hc, mul_pow, pow_succ]; ring⟩
      have hcop : IsCoprime ((p * p') ^ e) P₂ := by
        rw [mul_pow]
        exact (hcop_pow e hp_irr hnot_p_P2).mul_left (hcop_pow e hp'_irr hnot_p'_P2)
      have hpp'0 : (p * p').coeff 0 ≠ 0 := by
        rw [Polynomial.mul_coeff_zero]; exact mul_ne_zero hp0 hp'_0
      have hP1_0 : ((p * p') ^ e).coeff 0 ≠ 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow,
          ← Polynomial.coeff_zero_eq_eval_zero]
        exact pow_ne_zero e hpp'0
      have hP1_self : gammaDual γ ((p * p') ^ e) = (p * p') ^ e := by
        rw [gammaDual_pow γ hpp'0 e, gammaDual_mul γ hp0 hp'_0,
          gammaDual_involutive hγ hp_mon hp0, mul_comm]
      have hP1_raw : (p * p') ^ e ∣ gammaDualRaw γ ((p * p') ^ e) := by
        refine ⟨Polynomial.C (((p * p') ^ e).coeff 0), ?_⟩
        calc gammaDualRaw γ ((p * p') ^ e)
            = Polynomial.C (((p * p') ^ e).coeff 0) *
                (Polynomial.C (((p * p') ^ e).coeff 0)⁻¹ * gammaDualRaw γ ((p * p') ^ e)) := by
              rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hP1_0, map_one, one_mul]
          _ = Polynomial.C (((p * p') ^ e).coeff 0) * gammaDual γ ((p * p') ^ e) := rfl
          _ = (p * p') ^ e * Polynomial.C (((p * p') ^ e).coeff 0) := by rw [hP1_self, mul_comm]
      have hdeg₁ : ((p * p') ^ e).natDegree = 2 * (p.natDegree * e) := by
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul hp_mon.ne_zero hp'_mon.ne_zero,
          gammaDual_natDegree γ hp0]; ring
      have hdeg_sum : ((p * p') ^ e).natDegree + P₂.natDegree = 2 * r := by
        rw [← Polynomial.natDegree_mul hP1_mon.ne_zero hP2_mon.ne_zero, ← hP_eq, hP_deg]
      by_cases hde_eq : p.natDegree * e = r
      · subst hde_eq
        have hP2_deg0 : P₂.natDegree = 0 := by omega
        have hP2_1 : P₂ = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP2_mon hP2_deg0
        have hP_fin : P = (p * gammaDual γ p) ^ e := by rw [hP_eq, hP2_1, mul_one]
        rw [hP_fin]
        exact card_isGSpMatrix_charpoly_conjPair_pow_le hγ hp_mon hp_irr hp0 hself_p e
      · have hr₁_pos : 0 < p.natDegree * e := Nat.mul_pos (by omega) (by omega)
        have hr₂_pos : 0 < r - p.natDegree * e := by omega
        exact hsplit (r₁ := p.natDegree * e) (r₂ := r - p.natDegree * e) (by omega) hr₁_pos hr₂_pos
          hP_eq hP1_mon hdeg₁ (by omega) hcop hP1_raw

end GeneralFiberBound

section ChavdarovBounds

/-- Every multiplier fiber $\mathrm{GSp}(2r, K)^\gamma$ is nonempty, witnessed by the Siegel
section $\sigma(\gamma)$. -/
theorem gspMultiplierFiber_nonempty (r : ℕ) [NeZero r] {K : Type*} [CommRing K] (γ : Kˣ) :
    (gspMultiplierFiber r K γ).Nonempty :=
  ⟨GLGeneralSymplectic.siegelSection (Fin r) K γ,
    mem_gspMultiplierFiber_iff.mpr (GLGeneralSymplectic.multiplier_siegelSection γ)⟩

/-- Unconditional upper bound: the number of elements in a multiplier fiber
$\mathrm{GSp}(2r, F)^\gamma$ with reversed characteristic polynomial $f$ is at most
`#Sp(2r, F)`. -/
theorem card_gspMultiplierFiber_revCharpoly_le_symplecticGroupOrder {F : Type*} [Field F]
    [Fintype F] (r : ℕ) [NeZero r] (γ : Fˣ) (f : F[X]) :
    Nat.card {A : ↥(gspMultiplierFiber r F γ) //
      revCharpoly ((A.1 : GL (Fin r ⊕ Fin r) F) :
        _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) F) = f} ≤
      SymplecticGroup.symplecticGroupOrder (Fintype.card F) r := by
  classical
  have : Fintype ↥(gspMultiplierFiber r F γ) :=
    Fintype.ofEquiv _ (gspMultiplierFiberEquivSymplecticGroup r F γ).symm
  rw [← natCard_gspMultiplierFiber r γ, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  exact Finset.card_le_univ _

private theorem symplecticGroupOrder_le_pow (q r : ℕ) :
    SymplecticGroup.symplecticGroupOrder q r ≤ q ^ (2 * r ^ 2 + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [SymplecticGroup.symplecticGroupOrder_succ]
    calc (q ^ (2 * r + 2) - 1) * q ^ (2 * r + 1) * SymplecticGroup.symplecticGroupOrder q r
        ≤ q ^ (2 * r + 2) * q ^ (2 * r + 1) * q ^ (2 * r ^ 2 + r) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) ih
      _ = q ^ (2 * (r + 1) ^ 2 + (r + 1)) := by
          rw [← pow_add, ← pow_add]; congr 1; ring

/-- **Chavdarov's characteristic polynomial fiber bound** (N. Chavdarov, *The generic
irreducibility of the numerator of the zeta function in a family of curves with large monodromy*,
Duke Math. J. 87 (1997), no. 1, 151–180, Theorem 3.5): for any rank $r \ge 1$, prime $\ell > 4$,
multiplier $\gamma \in \mathbb{F}_\ell^\times$, and $\gamma$-reciprocal polynomial
$f \in M_r^\gamma$, the number of matrices $A \in \mathrm{GSp}(2r, \mathbb{F}_\ell)^\gamma$
with reversed characteristic polynomial $\det(I - T A) = f(T)$ is at most
$(\ell + 3)^{2 r^2}$. -/
theorem chavdarov_card_gspMultiplierFiber_revCharpoly_le
    {r ℓ : ℕ} [NeZero r] [Fact ℓ.Prime] (hℓ : 4 < ℓ) (γ : (ZMod ℓ)ˣ)
    {f : (ZMod ℓ)[X]} (_hf : f ∈ SymplecticReciprocalPolys r (ZMod ℓ) (γ : ZMod ℓ)) :
    Nat.card {A : ↥(gspMultiplierFiber r (ZMod ℓ) γ) //
      revCharpoly ((A.1 : GL (Fin r ⊕ Fin r) (ZMod ℓ)) :
        _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (ZMod ℓ)) = f} ≤
      (ℓ + 3) ^ (2 * r ^ 2) := by
  classical
  let Fib := {A : ↥(gspMultiplierFiber r (ZMod ℓ) γ) //
    revCharpoly ((A.1 : GL (Fin r ⊕ Fin r) (ZMod ℓ)) :
      _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (ZMod ℓ)) = f}
  by_cases hne : Nonempty Fib
  swap
  · have : IsEmpty Fib := not_nonempty_iff.mp hne
    have : Fintype Fib := Fintype.ofIsEmpty
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero (α := Fib)]
    exact Nat.zero_le _
  obtain ⟨A₀⟩ := hne
  let P : (ZMod ℓ)[X] := ((A₀.1.1 : GL (Fin r ⊕ Fin r) (ZMod ℓ)) :
    _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (ZMod ℓ)).charpoly
  have h2 : (2 : ZMod ℓ) ≠ 0 := by
    intro h0
    have hdvd : ℓ ∣ 2 := (ZMod.natCast_eq_zero_iff 2 ℓ).mp (by simpa using h0)
    have hle : ℓ ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  let toMat : Fib → {M : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (ZMod ℓ) //
      IsGSpMatrix r (γ : ZMod ℓ) M ∧ M.charpoly = P} := fun A ↦
    ⟨((A.1.1 : GL (Fin r ⊕ Fin r) (ZMod ℓ)) : _root_.Matrix _ _ (ZMod ℓ)),
      ⟨by
        change _ᵀ * _root_.Matrix.J (Fin r) (ZMod ℓ) * _ =
          (γ : ZMod ℓ) • _root_.Matrix.J (Fin r) (ZMod ℓ)
        exact GLGeneralSymplectic.multiplier_eq_iff'.mp (mem_gspMultiplierFiber_iff.mp A.1.2),
       charpoly_eq_of_revCharpoly_eq (A.2.trans A₀.2.symm)⟩⟩
  have htoMat_inj : Function.Injective toMat := fun A B hEq ↦ by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Units.ext
    exact congrArg Subtype.val hEq
  have hcard_le : Nat.card Fib ≤
      Nat.card {M : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (ZMod ℓ) //
        IsGSpMatrix r (γ : ZMod ℓ) M ∧ M.charpoly = P} :=
    Nat.card_le_card_of_injective toMat htoMat_inj
  have hbound := card_sub_one_pow_mul_natCard_isGSpMatrix_charpoly_le (F := ZMod ℓ) h2 r
    γ.ne_zero P
  rw [ZMod.card, SymplecticGroup.natCard_eq, ZMod.card] at hbound
  have hmul_le : (ℓ - 1) ^ r * Nat.card Fib ≤ (ℓ - 1) ^ r * (ℓ + 3) ^ (2 * r ^ 2) := by
    have hstep1 : (ℓ - 1) ^ r * Nat.card Fib ≤ ℓ ^ (2 * r ^ 2 + r) :=
      ((Nat.mul_le_mul_left _ hcard_le).trans hbound).trans (symplecticGroupOrder_le_pow ℓ r)
    refine hstep1.trans ?_
    have hr_le : r ≤ 2 * r ^ 2 := by nlinarith
    have hsq : ℓ ^ 2 ≤ (ℓ - 1) * (ℓ + 3) := by
      zify [show 1 ≤ ℓ by omega]
      nlinarith
    calc ℓ ^ (2 * r ^ 2 + r)
        = ℓ ^ (2 * r ^ 2 - r) * (ℓ ^ 2) ^ r := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
      _ ≤ (ℓ + 3) ^ (2 * r ^ 2 - r) * ((ℓ - 1) * (ℓ + 3)) ^ r :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left hsq r)
      _ = (ℓ - 1) ^ r * ((ℓ + 3) ^ (2 * r ^ 2 - r) * (ℓ + 3) ^ r) := by rw [mul_pow]; ring
      _ = (ℓ - 1) ^ r * (ℓ + 3) ^ (2 * r ^ 2) := by
          rw [← pow_add, show 2 * r ^ 2 - r + r = 2 * r ^ 2 by omega]
  exact Nat.le_of_mul_le_mul_left hmul_le (pow_pos (by omega) r)

/-- **Non-coprime reversed characteristic polynomial bound in
$\mathrm{GSp}(2r, \mathbb{F}_\ell)^\gamma$**: for any rank $r \ge 1$, prime $\ell > 4$,
multiplier $\gamma \in \mathbb{F}_\ell^\times$, and $f \in M_r^\gamma$, the number of matrices
$A \in \mathrm{GSp}(2r, \mathbb{F}_\ell)^\gamma$ whose reversed characteristic polynomial
$\det(I - T A)$ is not coprime to $f$ is at most $4 r \ell^{r - 1} (\ell + 3)^{2 r^2}$. -/
theorem card_nonCoprime_gspMultiplierFiber_le
    {r ℓ : ℕ} [NeZero r] [Fact ℓ.Prime] (hℓ : 4 < ℓ) (γ : (ZMod ℓ)ˣ)
    {f : (ZMod ℓ)[X]} (hf : f ∈ SymplecticReciprocalPolys r (ZMod ℓ) (γ : ZMod ℓ)) :
    Nat.card {A : ↥(gspMultiplierFiber r (ZMod ℓ) γ) //
      ¬ IsCoprime
        (revCharpoly ((A.1 : GL (Fin r ⊕ Fin r) (ZMod ℓ)) :
          _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (ZMod ℓ))) f} ≤
      4 * r * ℓ ^ (r - 1) * (ℓ + 3) ^ (2 * r ^ 2) := by
  classical
  have : Fintype ↥(gspMultiplierFiber r (ZMod ℓ) γ) :=
    Fintype.ofEquiv _ (gspMultiplierFiberEquivSymplecticGroup r (ZMod ℓ) γ).symm
  have : Fintype ↥(SymplecticReciprocalPolys r (ZMod ℓ) (γ : ZMod ℓ)) :=
    Fintype.ofEquiv _ (symplecticReciprocalPolysEquiv r (ZMod ℓ) (γ : ZMod ℓ)).symm
  let S_poly : Finset ↥(SymplecticReciprocalPolys r (ZMod ℓ) (γ : ZMod ℓ)) :=
    Finset.univ.filter fun g ↦ ¬ IsCoprime g.1 f
  let S_mat : Finset ↥(gspMultiplierFiber r (ZMod ℓ) γ) :=
    Finset.univ.filter fun A ↦
      ¬ IsCoprime (revCharpoly (A.1.1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (ZMod ℓ))) f
  have hpoly_le : S_poly.card ≤ 2 * r * ℓ ^ (r - 1) := by
    have h := natCard_nonCoprime_symplecticReciprocalPolys_le (F := ZMod ℓ)
      (Nat.pos_of_neZero r) γ hf
    rwa [ZMod.card, Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  have hfib : ∀ g ∈ S_poly,
      (S_mat.filter fun A ↦
        revCharpoly (A.1.1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (ZMod ℓ)) = g.1).card ≤
        (ℓ + 3) ^ (2 * r ^ 2) := by
    intro g _
    have h := chavdarov_card_gspMultiplierFiber_revCharpoly_le hℓ γ g.2
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    refine (Finset.card_le_card ?_).trans h
    intro A hA
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2⟩
  have hpart :
      S_mat ⊆ S_poly.biUnion fun g ↦
        S_mat.filter fun A ↦
          revCharpoly (A.1.1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (ZMod ℓ)) = g.1 := by
    intro A hA
    have hmem :
        revCharpoly (A.1.1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (ZMod ℓ)) ∈
          SymplecticReciprocalPolys r (ZMod ℓ) (γ : ZMod ℓ) :=
      revCharpoly_mem_symplecticReciprocalPolys A.2
    refine Finset.mem_biUnion.mpr
      ⟨⟨_, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2⟩,
        Finset.mem_filter.mpr ⟨hA, rfl⟩⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc S_mat.card
      ≤ (S_poly.biUnion fun g ↦
          S_mat.filter fun A ↦
            revCharpoly (A.1.1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (ZMod ℓ)) =
              g.1).card :=
        Finset.card_le_card hpart
    _ ≤ ∑ g ∈ S_poly,
          (S_mat.filter fun A ↦
            revCharpoly (A.1.1 : _root_.Matrix (Fin r ⊕ Fin r) (Fin r ⊕ Fin r) (ZMod ℓ)) =
              g.1).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _g ∈ S_poly, (ℓ + 3) ^ (2 * r ^ 2) := Finset.sum_le_sum hfib
    _ = S_poly.card * (ℓ + 3) ^ (2 * r ^ 2) := by simp
    _ ≤ (2 * r * ℓ ^ (r - 1)) * (ℓ + 3) ^ (2 * r ^ 2) :=
        Nat.mul_le_mul_right _ hpoly_le
    _ ≤ (4 * r * ℓ ^ (r - 1)) * (ℓ + 3) ^ (2 * r ^ 2) := by
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
        omega

end ChavdarovBounds

end PaperLib.Matrix

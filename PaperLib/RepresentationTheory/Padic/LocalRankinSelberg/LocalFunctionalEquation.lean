module

public import PaperLib.RepresentationTheory.Padic.LocalRankinSelberg.FractionalIdeal
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Contragredient
public import PaperLib.RepresentationTheory.ZelevinskySegmentLanglands.SupercuspidalSegments
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Fin.Rev
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Matrix

/-!
# JPSS Local Functional Equation, Monomial Epsilon Factors, and Analytic Consequences

Establishes the local functional equation and monomial $\varepsilon$-factor theory of
Jacquet–Piatetski-Shapiro–Shalika (1983, §§2–3, §8) for local Rankin–Selberg fractional ideals
over a non-Archimedean local field $F$, under standard Lean axioms.

*Upstream note*: `PaperLib.RepresentationTheory.PadicGL.AntiDiagSymplectic` (which defines the
anti-diagonal Weyl element and inverse-transpose on $\mathrm{GL}_n$) currently fails to compile on
HEAD (`AntiDiagSymplectic.lean:814`), so under pure-add constraints `longWeylMatrix` and
`antiDiagInvTranspose` are defined locally here.
-/

public section

open Filter MeasureTheory Polynomial Topology ValuativeRel
open ValueDistribution (evalRatFunc evalRatFunc_def evalRatFunc_zero evalRatFunc_one
  evalRatFunc_algebraMap)
open ZelevinskyLanglands (valBall fourier1D fourier1D_def fourier1D_translate
  haarMeasure_valBall isOpen_valBall zero_mem_valBall mul_mem_valBall add_mem_valBall
  sub_mem_valBall mem_valBall_iff)
open PaperLib.ZelevinskyLanglands (glIntCompactSubgroup mem_glIntCompactSubgroup_iff
  genericUnipotentChar genericUnipotentChar_apply diagUnit diagUnit_val)
open AutomorphicForm (maxUnipotentSubgroup maxUnipotentSubgroup_def
  mem_blockUnipotentSubgroup_iff superdiagSum superdiagSum_def superdiagSum_mul superdiagSum_one)
open scoped ENNReal Matrix NNReal NNRat Pointwise

namespace PaperLib.LocalRankinSelberg

universe u

private noncomputable abbrev toRF : ℂ[X] →+* RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ)
private noncomputable abbrev rC : ℂ →+* RatFunc ℂ := RatFunc.C
private noncomputable abbrev rX : RatFunc ℂ := RatFunc.X

private lemma ratFuncC_ne_zero {c : ℂ} (hc : c ≠ 0) : rC c ≠ 0 := by
  rw [← RatFunc.algebraMap_C]; exact RatFunc.algebraMap_ne_zero (C_ne_zero.mpr hc)

private lemma mem_valBall_coe_iff {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℤ} (u : Fˣ) :
    (u : F) ∈ valBall F n ↔ n ≤ (TauCeti.normalizedValuation F u).toAdd := by
  rw [mem_valBall_iff, TauCeti.normalizedValuationWithZero_coe]
  simp only [u.ne_zero, false_or, WithZero.exp, WithZero.coe_le_coe]; rfl

private lemma norm_mul_two_cpow_lt_one {a : ℝ} (ha : 0 < a) {s : ℂ}
    (hs : Real.log a / Real.log 2 < s.re) : a * ‖((2 : ℝ) : ℂ) ^ (-s)‖ < 1 := by
  have h2gt : (1 : ℝ) < 2 := by norm_num
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num), Complex.neg_re, ← Real.exp_log ha,
    Real.rpow_def_of_pos (by norm_num), ← Real.exp_add]
  exact Real.exp_lt_one_iff.mpr (by linarith [(div_lt_iff₀ (Real.log_pos h2gt)).mp hs])

/-! ### Section 1: Weyl long element $w_n$, anti-diagonal inverse-transpose, and $\widetilde{W}$ -/
section ContragredientWhittaker
private def longWeylMat (R : Type*) [Semiring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.rev = j then 1 else 0
private lemma longWeylMat_mul_self (R : Type*) [Semiring R] (n : ℕ) :
    longWeylMat R n * longWeylMat R n = 1 := by
  ext i j; rw [Matrix.mul_apply, Finset.sum_eq_single i.rev
    (fun _ _ hk ↦ by simp [longWeylMat, hk.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [longWeylMat, Matrix.one_apply]
private lemma longWeylMat_transpose (R : Type*) [Semiring R] (n : ℕ) :
    (longWeylMat R n)ᵀ = longWeylMat R n := by
  ext i j; simp only [Matrix.transpose_apply, longWeylMat, Matrix.of_apply]
  by_cases h : j.rev = i
  · simp [h, show i.rev = j by rw [← h, Fin.rev_rev]]
  · simp [h, show i.rev ≠ j from fun heq ↦ h (by rw [← heq, Fin.rev_rev])]
section ExplicitRing
variable (R : Type*) [CommRing R] (n : ℕ)
/-- Anti-diagonal Weyl long element $w_n \in \mathrm{GL}_n(R)$, $(w_n)_{i,j} = \delta_{i+j+1,n}$. -/
def longWeylMatrix : GL (Fin n) R where
  val := longWeylMat R n; inv := longWeylMat R n
  val_inv := longWeylMat_mul_self R n; inv_val := longWeylMat_mul_self R n
@[simp, grind =] lemma longWeylMatrix_val_apply (i j : Fin n) :
    (longWeylMatrix R n).val i j = if i.rev = j then 1 else 0 := by rfl
@[simp, grind =] theorem longWeylMatrix_mul_self :
    longWeylMatrix R n * longWeylMatrix R n = 1 := Units.ext (longWeylMat_mul_self R n)
private def antiDiagInvTransposeUnit (g : GL (Fin n) R) : GL (Fin n) R :=
  let w := longWeylMat R n
  have hm : ∀ A B : Matrix (Fin n) (Fin n) R, A * B = 1 → (w * Bᵀ * w) * (w * Aᵀ * w) = 1 :=
    fun A B h ↦ by
      have ht : Bᵀ * Aᵀ = 1 := by rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
      simp only [w, Matrix.mul_assoc, ← Matrix.mul_assoc (longWeylMat R n) (longWeylMat R n),
        longWeylMat_mul_self, Matrix.one_mul, ← Matrix.mul_assoc Bᵀ Aᵀ, ht]
  ⟨w * g.invᵀ * w, w * g.valᵀ * w, hm _ _ g.val_inv, hm _ _ g.inv_val⟩
/-- Involutive anti-diagonal inverse-transpose $\iota(g) = w_n \, {}^t g^{-1} \, w_n$. -/
def antiDiagInvTranspose : GL (Fin n) R ≃* GL (Fin n) R :=
  have hinv : ∀ g : GL (Fin n) R,
      antiDiagInvTransposeUnit R n (antiDiagInvTransposeUnit R n g) = g := fun g ↦ Units.ext <| by
    change longWeylMat R n * (longWeylMat R n * g.valᵀ * longWeylMat R n)ᵀ * longWeylMat R n = _
    simp [Matrix.transpose_mul, longWeylMat_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (longWeylMat R n) (longWeylMat R n), longWeylMat_mul_self]
  ⟨⟨antiDiagInvTransposeUnit R n, antiDiagInvTransposeUnit R n, hinv, hinv⟩,
    fun g₁ g₂ ↦ Units.ext <| by
      change longWeylMat R n * (g₂.inv * g₁.inv)ᵀ * longWeylMat R n =
        (longWeylMat R n * g₁.invᵀ * longWeylMat R n) *
          (longWeylMat R n * g₂.invᵀ * longWeylMat R n)
      simp [Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (longWeylMat R n) (longWeylMat R n), longWeylMat_mul_self]⟩
@[simp, grind =] lemma antiDiagInvTranspose_apply (g : GL (Fin n) R) (i j : Fin n) :
    (antiDiagInvTranspose R n g).val i j = g.inv j.rev i.rev := by
  change (longWeylMat R n * g.invᵀ * longWeylMat R n) i j = _
  rw [Matrix.mul_apply, Finset.sum_eq_single j.rev
    (fun k _ hk ↦ by simp [longWeylMat, show k.rev ≠ j from fun h ↦ hk (by rw [← h, Fin.rev_rev])])
    (fun h ↦ absurd (Finset.mem_univ _) h), Matrix.mul_apply, Finset.sum_eq_single i.rev
    (fun _ _ hk ↦ by simp [longWeylMat, hk.symm]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [longWeylMat, Matrix.transpose_apply]
@[simp, grind =] theorem antiDiagInvTranspose_involutive (g : GL (Fin n) R) :
    antiDiagInvTranspose R n (antiDiagInvTranspose R n g) = g :=
  (antiDiagInvTranspose R n).symm_apply_apply g
@[simp, grind =] theorem antiDiagInvTranspose_longWeylMatrix :
    antiDiagInvTranspose R n (longWeylMatrix R n) = longWeylMatrix R n := Units.ext <| by
  change longWeylMat R n * (longWeylMat R n)ᵀ * longWeylMat R n = longWeylMat R n
  rw [longWeylMat_transpose, longWeylMat_mul_self, Matrix.one_mul]
theorem continuous_antiDiagInvTranspose [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (antiDiagInvTranspose R n) :=
  Units.continuous_iff.mpr
    ⟨(continuous_const.matrix_mul Units.continuous_coe_inv.matrix_transpose).matrix_mul
        continuous_const,
     ((continuous_const.matrix_mul Units.continuous_val.matrix_transpose).matrix_mul
        continuous_const).congr fun g ↦ by
      change longWeylMat R n * g.valᵀ * longWeylMat R n = ((antiDiagInvTranspose R n g)⁻¹).val
      rw [← map_inv]; rfl⟩
end ExplicitRing
theorem longWeylMatrix_mem_glIntCompactSubgroup (F : Type u) [Field F] [ValuativeRel F] (n : ℕ) :
    longWeylMatrix F n ∈ glIntCompactSubgroup F n := by
  have h : ∀ i j : Fin n, (longWeylMatrix F n).val i j ∈ 𝒪[F] := fun i j ↦ by
    rw [longWeylMatrix_val_apply]; split_ifs <;> [exact one_mem _; exact zero_mem _]
  exact mem_glIntCompactSubgroup_iff.mpr ⟨h, h⟩
theorem antiDiagInvTranspose_mem_maxUnipotentSubgroup {R : Type*} [CommRing R] {n : ℕ}
    {u : GL (Fin n) R} (hu : u ∈ maxUnipotentSubgroup R n) :
    antiDiagInvTranspose R n u ∈ maxUnipotentSubgroup R n := by
  rw [maxUnipotentSubgroup_def, mem_blockUnipotentSubgroup_iff] at hu ⊢
  rcases hu with ⟨hd, hl, hdi, hli⟩
  have hlt : ∀ i j : Fin n, j < i → i.rev < j.rev := fun i j hij ↦ by
    rw [Fin.lt_def] at hij ⊢; simp only [Fin.val_rev]; omega
  refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · have h : i = j := hij; subst h
    rw [antiDiagInvTranspose_apply]; exact (hdi _ _ rfl).trans (by simp)
  · rw [antiDiagInvTranspose_apply]; exact hli j.rev i.rev (hlt i j hij)
  · have h : i = j := hij; subst h
    rw [← map_inv, antiDiagInvTranspose_apply]; exact (hd _ _ rfl).trans (by simp)
  · rw [← map_inv, antiDiagInvTranspose_apply]; exact hl j.rev i.rev (hlt i j hij)
theorem superdiagSum_antiDiagInvTranspose {R : Type*} [CommRing R] {n : ℕ}
    {u : GL (Fin n) R} (hu : u ∈ maxUnipotentSubgroup R n) :
    superdiagSum (antiDiagInvTranspose R n u).val = -superdiagSum u.val := by
  have hsum_inv : superdiagSum u.inv = -superdiagSum u.val := by
    have hmul := superdiagSum_mul (⟨u, hu⟩ : maxUnipotentSubgroup R n) ⟨u⁻¹, Subgroup.inv_mem _ hu⟩
    rw [show (⟨u, hu⟩ * ⟨u⁻¹, Subgroup.inv_mem _ hu⟩ : maxUnipotentSubgroup R n).1.val = 1 by
      change (u * u⁻¹ : GL (Fin n) R).val = 1; rw [mul_inv_cancel, Units.val_one],
      superdiagSum_one] at hmul
    exact eq_neg_of_add_eq_zero_right hmul.symm
  rw [← hsum_inv, superdiagSum_def, superdiagSum_def]
  simp_rw [Finset.sum_congr rfl fun j _ ↦ antiDiagInvTranspose_apply R n u _ j]
  let f : Fin n → Fin n → R := fun i j ↦ u.inv i j
  change ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 = i.1 + 1), f j.rev i.rev =
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 = i.1 + 1), f i j
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2.rev, p.1.rev⟩)
    (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and,
      Fin.val_rev] at hp ⊢; omega)
    (fun _ _ _ _ h ↦ Sigma.ext (Fin.rev_injective (congrArg Sigma.snd h))
      (heq_of_eq (Fin.rev_injective (congrArg Sigma.fst h))))
    (fun q hq ↦ ⟨⟨q.2.rev, q.1.rev⟩, by simp only [Finset.mem_sigma, Finset.mem_univ,
      Finset.mem_filter, true_and, Fin.val_rev] at hq ⊢; omega,
      Sigma.ext (Fin.rev_rev _) (heq_of_eq (Fin.rev_rev _))⟩) (fun _ _ ↦ rfl)
theorem genericUnipotentChar_antiDiagInvTranspose (R : Type*) [CommRing R] (n : ℕ)
    (ψ : AddChar R ℂ) (u : maxUnipotentSubgroup R n) :
    genericUnipotentChar R n ψ
        ⟨antiDiagInvTranspose R n u.1, antiDiagInvTranspose_mem_maxUnipotentSubgroup u.2⟩ =
      (genericUnipotentChar R n ψ u)⁻¹ := by
  rw [genericUnipotentChar_apply, genericUnipotentChar_apply,
    superdiagSum_antiDiagInvTranspose u.2, AddChar.map_neg_eq_inv]
theorem antiDiagInvTranspose_mem_glIntCompactSubgroup {F : Type u} [Field F] [ValuativeRel F]
    {n : ℕ} {g : GL (Fin n) F} (hg : g ∈ glIntCompactSubgroup F n) :
    antiDiagInvTranspose F n g ∈ glIntCompactSubgroup F n := by
  rw [mem_glIntCompactSubgroup_iff] at hg ⊢
  refine ⟨fun i j ↦ by rw [antiDiagInvTranspose_apply]; exact hg.2 j.rev i.rev, fun i j ↦ ?_⟩
  change ((antiDiagInvTranspose F n g)⁻¹).val i j ∈ 𝒪[F]
  rw [← map_inv, antiDiagInvTranspose_apply]; exact hg.1 j.rev i.rev
/-- The inverse additive character $\psi^{-1}(x) = \psi(-x) = \psi(x)^{-1}$. -/
abbrev invAddChar {A : Type*} [AddCommGroup A] (ψ : AddChar A ℂ) : AddChar A ℂ := ψ⁻¹
lemma invAddChar_apply {A : Type*} [AddCommGroup A] (ψ : AddChar A ℂ) (x : A) :
    invAddChar ψ x = (ψ x)⁻¹ := by rw [invAddChar, AddChar.inv_apply, AddChar.map_neg_eq_inv]
/-- Contragredient Whittaker transform $\widetilde{W}(g) = W(\iota(g) \, w_n)$. -/
@[expose] def whittakerDual {R : Type*} [CommRing R] {n : ℕ} (W : GL (Fin n) R → ℂ)
    (g : GL (Fin n) R) : ℂ := W (antiDiagInvTranspose R n g * longWeylMatrix R n)
@[simp, grind =] lemma whittakerDual_apply {R : Type*} [CommRing R] {n : ℕ}
    (W : GL (Fin n) R → ℂ) (g : GL (Fin n) R) :
    whittakerDual W g = W (antiDiagInvTranspose R n g * longWeylMatrix R n) := rfl
@[simp, grind =] theorem whittakerDual_involutive {R : Type*} [CommRing R] {n : ℕ}
    (W : GL (Fin n) R → ℂ) : whittakerDual (whittakerDual W) = W := by
  ext g; simp only [whittakerDual_apply, map_mul, antiDiagInvTranspose_involutive,
    antiDiagInvTranspose_longWeylMatrix, mul_assoc, longWeylMatrix_mul_self, mul_one]
/-- Left $(N_n, \psi_n^{-1})$-equivariance of $\widetilde{W}$. -/
theorem whittakerDual_left_equivariant {R : Type*} [CommRing R] {n : ℕ} {ψ : AddChar R ℂ}
    {W : GL (Fin n) R → ℂ} (hL : ∀ (u : maxUnipotentSubgroup R n) (g : GL (Fin n) R),
      W ((u : GL (Fin n) R) * g) = genericUnipotentChar R n ψ u * W g)
    (u : maxUnipotentSubgroup R n) (g : GL (Fin n) R) :
    whittakerDual W ((u : GL (Fin n) R) * g) =
      (genericUnipotentChar R n ψ u)⁻¹ * whittakerDual W g := by
  rw [whittakerDual_apply, map_mul, mul_assoc]
  have h1 := hL ⟨antiDiagInvTranspose R n u.1, antiDiagInvTranspose_mem_maxUnipotentSubgroup u.2⟩
    (antiDiagInvTranspose R n g * longWeylMatrix R n)
  rwa [genericUnipotentChar_antiDiagInvTranspose] at h1
/-- Smoothness and $(N_n, \psi_n^{-1})$-equivariance of $\widetilde{W}$. -/
theorem whittakerDual_isSmoothWhittaker {F : Type u} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] {n : ℕ} {ψ : AddChar F ℂ} {W : GL (Fin n) F → ℂ}
    (hW : IsSmoothWhittaker F n ψ W) : IsSmoothWhittaker F n (invAddChar ψ) (whittakerDual W) := by
  refine ⟨fun u g ↦ by
    rw [genericUnipotentChar_apply, invAddChar_apply, ← genericUnipotentChar_apply]
    exact whittakerDual_left_equivariant hW.1 u g, ?_⟩
  obtain ⟨K, hKc, hR⟩ := (hW.rightTranslate (longWeylMatrix F n)).2
  let ι := antiDiagInvTranspose F n
  refine ⟨K.comap ι.toMonoidHom (continuous_antiDiagInvTranspose F n), ?_, fun k hk g ↦ by
    simpa only [whittakerDual_apply, rightTranslate_apply, map_mul] using hR (ι k) hk (ι g)⟩
  rw [show (K.comap ι.toMonoidHom (continuous_antiDiagInvTranspose F n) : Set (GL (Fin n) F)) =
      ι '' (K : Set (GL (Fin n) F)) by
    ext x; simp only [Set.mem_image, SetLike.mem_coe]
    exact ⟨fun hx ↦ ⟨ι x, hx, antiDiagInvTranspose_involutive F n x⟩,
      fun ⟨y, hy, hyx⟩ ↦ by subst hyx; change ι (ι y) ∈ K; rwa [antiDiagInvTranspose_involutive]⟩]
  exact hKc.image (continuous_antiDiagInvTranspose F n)
/-- Central character inversion under $\widetilde{W}$. -/
theorem whittakerDual_centralChar {F : Type u} [Field F] {n : ℕ} {ω : Fˣ →* ℂˣ}
    {W : GL (Fin n) F → ℂ} (hω : ∀ (z : Fˣ) (g : GL (Fin n) F),
      W (diagUnit (fun _ : Fin n ↦ z) * g) = (ω z : ℂ) * W g) (z : Fˣ) (g : GL (Fin n) F) :
    whittakerDual W (diagUnit (fun _ : Fin n ↦ z) * g) = (ω z : ℂ)⁻¹ * whittakerDual W g := by
  have hinv : (diagUnit (fun _ : Fin n ↦ z)).inv = Matrix.diagonal (fun _ ↦ (z⁻¹ : Fˣ).val) :=
    congrArg Units.val (inv_eq_of_mul_eq_one_right (Units.ext <| by
      change (diagUnit (fun _ : Fin n ↦ z)).val * (diagUnit (fun _ : Fin n ↦ z⁻¹)).val = 1
      rw [diagUnit_val, diagUnit_val, Matrix.diagonal_mul_diagonal]
      ext a b; simp [Matrix.diagonal_apply, Matrix.one_apply]))
  have hdiag : antiDiagInvTranspose F n (diagUnit (fun _ : Fin n ↦ z)) =
      diagUnit (fun _ : Fin n ↦ z⁻¹) := Units.ext <| by
    ext i j; rw [antiDiagInvTranspose_apply, diagUnit_val, hinv, Matrix.diagonal_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show j.rev ≠ i.rev from fun h ↦ hij (Fin.rev_injective h.symm)]
  rw [whittakerDual_apply, map_mul, hdiag, mul_assoc, hω z⁻¹, map_inv,
    Units.val_inv_eq_inv_val]; rfl
end ContragredientWhittaker

/-! ### Section 2: Dual rational-function substitution $s \mapsto 1 - s$ ($X \mapsto (q X)^{-1}$) -/
section DualSubstitution
private noncomputable def revScaledPoly (q : ℂ) (N : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ i ∈ Finset.range (N + 1), C (p.coeff i) * (C q * X) ^ (N - i)
private lemma eval_revScaledPoly (q : ℂ) (hq : q ≠ 0) (N : ℕ) {p : ℂ[X]} (hp : p.natDegree ≤ N)
    {z : ℂ} (hz : z ≠ 0) :
    (revScaledPoly q N p).eval z = (q * z) ^ N * p.eval ((q * z)⁻¹) := by
  rw [revScaledPoly, ← coe_evalRingHom, map_sum, coe_evalRingHom,
    eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hs : (q * z) ^ N = (q * z) ^ (N - i) * (q * z) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  simp only [eval_mul, eval_C, eval_pow, eval_X, inv_pow]; rw [hs]; field_simp [mul_ne_zero hq hz]
private lemma eval₂_dualPoly_mul_pow (q : ℂ) (hq : q ≠ 0) (N : ℕ) {p : ℂ[X]}
    (hp : p.natDegree ≤ N) :
    (rC q * rX) ^ N * eval₂RingHom rC ((rC q * rX)⁻¹) p = toRF (revScaledPoly q N p) := by
  rw [coe_eval₂RingHom, eval₂_eq_sum_range' rC (Nat.lt_succ_of_le hp), Finset.mul_sum,
    revScaledPoly, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hs : (rC q * rX) ^ N = (rC q * rX) ^ (N - i) * (rC q * rX) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  simp only [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, inv_pow]
  rw [← mul_assoc, mul_comm ((rC q * rX) ^ N), mul_assoc, hs, mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (mul_ne_zero (ratFuncC_ne_zero hq) RatFunc.X_ne_zero)), mul_one]
private noncomputable def dualRatFuncSubstHom (q : ℂ) (hq : q ≠ 0) : RatFunc ℂ →+* RatFunc ℂ :=
  RatFunc.liftRingHom (eval₂RingHom rC ((rC q * rX)⁻¹)) fun p hp ↦ by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    rw [mem_nonZeroDivisors_iff_ne_zero] at hp; intro h0
    have hmul := eval₂_dualPoly_mul_pow q hq p.natDegree le_rfl; rw [h0, mul_zero] at hmul
    have hrev0 : revScaledPoly q p.natDegree p = 0 :=
      RatFunc.algebraMap_injective ℂ (hmul.symm.trans (map_zero _).symm)
    have hlc : (revScaledPoly q p.natDegree p).eval 0 = p.leadingCoeff := by
      rw [revScaledPoly, ← coe_evalRingHom, map_sum, coe_evalRingHom,
        Finset.sum_eq_single p.natDegree (fun i hi hne ↦ by simp [zero_pow (Nat.sub_pos_of_lt
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne)).ne'])
          (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h)]
      simp only [Nat.sub_self, pow_zero, mul_one, eval_C, leadingCoeff]
    exact hp (leadingCoeff_eq_zero.mp (by rw [← hlc, hrev0, eval_zero]))
private lemma dualRatFuncSubstHom_algebraMap (q : ℂ) (hq : q ≠ 0) (p : ℂ[X]) :
    dualRatFuncSubstHom q hq (toRF p) = eval₂RingHom rC ((rC q * rX)⁻¹) p := by
  rw [dualRatFuncSubstHom, RatFunc.liftRingHom_apply, RatFunc.num_algebraMap,
    RatFunc.denom_algebraMap, map_one, div_one]
/-- Involutive rational-function substitution $X \mapsto (q X)^{-1}$ on $\mathbb{C}(X)$. -/
noncomputable def dualRatFuncSubst (q : ℂ) (hq : q ≠ 0) : RatFunc ℂ ≃+* RatFunc ℂ :=
  have hinv : ∀ f : RatFunc ℂ, dualRatFuncSubstHom q hq (dualRatFuncSubstHom q hq f) = f := by
    have hpoly : ∀ p : ℂ[X],
        dualRatFuncSubstHom q hq (dualRatFuncSubstHom q hq (toRF p)) = toRF p := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add _ _ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | monomial n a =>
        simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, dualRatFuncSubstHom_algebraMap,
          coe_eval₂RingHom, eval₂_C, eval₂_X]
        congr 1
        · rw [← RatFunc.algebraMap_C, dualRatFuncSubstHom_algebraMap, coe_eval₂RingHom, eval₂_C,
            RatFunc.algebraMap_C]
        · congr 1; dsimp only [rC, rX]
          rw [map_inv₀, map_mul, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X,
            dualRatFuncSubstHom_algebraMap, dualRatFuncSubstHom_algebraMap, coe_eval₂RingHom,
            eval₂_C, eval₂_X, RatFunc.algebraMap_X]
          field_simp [ratFuncC_ne_zero hq, RatFunc.X_ne_zero]
    intro f; conv_lhs => rw [← RatFunc.num_div_denom f]
    rw [map_div₀, map_div₀, hpoly f.num, hpoly f.denom, RatFunc.num_div_denom]
  ⟨⟨dualRatFuncSubstHom q hq, dualRatFuncSubstHom q hq, hinv, hinv⟩,
    (dualRatFuncSubstHom q hq).map_mul, (dualRatFuncSubstHom q hq).map_add⟩
@[simp, grind =] theorem dualRatFuncSubst_C (q : ℂ) (hq : q ≠ 0) (c : ℂ) :
    dualRatFuncSubst q hq (RatFunc.C c) = RatFunc.C c := by
  change dualRatFuncSubstHom q hq (toRF (C c)) = _
  rw [dualRatFuncSubstHom_algebraMap, coe_eval₂RingHom, eval₂_C]
@[simp, grind =] theorem dualRatFuncSubst_X (q : ℂ) (hq : q ≠ 0) :
    dualRatFuncSubst q hq (RatFunc.X : RatFunc ℂ) = (RatFunc.C q * RatFunc.X)⁻¹ := by
  change dualRatFuncSubstHom q hq (toRF X) = _
  rw [dualRatFuncSubstHom_algebraMap, coe_eval₂RingHom, eval₂_X]
@[simp, grind =] theorem dualRatFuncSubst_involutive (q : ℂ) (hq : q ≠ 0) (f : RatFunc ℂ) :
    dualRatFuncSubst q hq (dualRatFuncSubst q hq f) = f :=
      (dualRatFuncSubst q hq).symm_apply_apply f
private lemma dualRatFuncSubst_mul_pow (q : ℂ) (hq : q ≠ 0) (N : ℕ) {p : ℂ[X]}
    (hp : p.natDegree ≤ N) :
    (rC q * rX) ^ N * dualRatFuncSubst q hq (toRF p) = toRF (revScaledPoly q N p) := by
  change _ * dualRatFuncSubstHom q hq _ = _
  rw [dualRatFuncSubstHom_algebraMap]; exact eval₂_dualPoly_mul_pow q hq N hp
private lemma dualRatFuncSubst_mem_laurentSubring (q : ℂ) (hq : q ≠ 0) {f : RatFunc ℂ}
    (hf : f ∈ laurentSubring) : dualRatFuncSubst q hq f ∈ laurentSubring := by
  obtain ⟨k, p, hkp⟩ := mem_laurentSubring_iff.mp hf
  have hσ := congrArg (dualRatFuncSubst q hq) hkp
  simp only [map_mul, map_pow, RatFunc.algebraMap_X, dualRatFuncSubst_X] at hσ
  rw [show dualRatFuncSubst q hq f = (rC q * rX) ^ k *
      (rC (q⁻¹ ^ p.natDegree) * rX ^ (-(p.natDegree : ℤ)) * toRF (revScaledPoly q p.natDegree p)) by
    have hf' : dualRatFuncSubst q hq f = (rC q * rX) ^ k * dualRatFuncSubst q hq (toRF p) := by
      rw [← hσ, inv_pow, ← mul_assoc, mul_inv_cancel₀
        (pow_ne_zero _ (mul_ne_zero (ratFuncC_ne_zero hq) RatFunc.X_ne_zero)), one_mul]
    rw [hf', ← dualRatFuncSubst_mul_pow q hq p.natDegree le_rfl, map_pow, map_inv₀, inv_pow,
      mul_pow, mul_pow, zpow_neg, zpow_natCast]
    field_simp [ratFuncC_ne_zero hq, RatFunc.X_ne_zero]]
  exact laurentSubring.mul_mem (laurentSubring.pow_mem (laurentSubring.mul_mem
    (ratFuncC_mem_laurentSubring q) (by simpa using ratFuncX_zpow_mem_laurentSubring 1)) k)
    (laurentSubring.mul_mem (laurentSubring.mul_mem (ratFuncC_mem_laurentSubring _)
      (ratFuncX_zpow_mem_laurentSubring _)) (algebraMap_mem_laurentSubring _))
/-- The dual substitution $X \mapsto (q X)^{-1}$ preserves $\mathbb{C}[X, X^{-1}]$. -/
theorem dualRatFuncSubst_mem_laurentSubring_iff (q : ℂ) (hq : q ≠ 0) (f : RatFunc ℂ) :
    dualRatFuncSubst q hq f ∈ laurentSubring ↔ f ∈ laurentSubring :=
  ⟨fun h ↦ by simpa [dualRatFuncSubst_involutive] using dualRatFuncSubst_mem_laurentSubring q hq h,
   dualRatFuncSubst_mem_laurentSubring q hq⟩
/-- Evaluation compatibility of `dualRatFuncSubst` at any nonzero $z \in \mathbb{C}$. -/
theorem evalRatFunc_dualRatFuncSubst_apply (q : ℂ) (hq : q ≠ 0) (f : RatFunc ℂ) {z : ℂ}
    (hz : z ≠ 0) (hdenom : f.denom.eval ((q * z)⁻¹) ≠ 0) :
    evalRatFunc (dualRatFuncSubst q hq f) z = evalRatFunc f ((q * z)⁻¹) := by
  let N : ℕ := max f.num.natDegree f.denom.natDegree
  have hdn : (revScaledPoly q N f.denom).eval z ≠ 0 := by
    rw [eval_revScaledPoly q hq N (le_max_right _ _) hz]
    exact mul_ne_zero (pow_ne_zero N (mul_ne_zero hq hz)) hdenom
  rw [show dualRatFuncSubst q hq f =
      toRF (revScaledPoly q N f.num) / toRF (revScaledPoly q N f.denom) by
    conv_lhs => rw [← RatFunc.num_div_denom f, map_div₀]
    rw [← dualRatFuncSubst_mul_pow q hq N (le_max_left _ _),
      ← dualRatFuncSubst_mul_pow q hq N (le_max_right _ _),
      mul_div_mul_left _ _ (pow_ne_zero N (mul_ne_zero (ratFuncC_ne_zero hq) RatFunc.X_ne_zero))],
    evalRatFunc_div_algebraMap hdn, eval_revScaledPoly q hq N (le_max_left _ _) hz,
    eval_revScaledPoly q hq N (le_max_right _ _) hz,
    mul_div_mul_left _ _ (pow_ne_zero N (mul_ne_zero hq hz)), evalRatFunc_def]
/-- Evaluation of `dualRatFuncSubst` at $X = q^{-s}$ yields evaluation at $q^{-(1 - s)}$. -/
theorem evalRatFunc_dualRatFuncSubst {q : ℝ} (hq : 0 < q) (f : RatFunc ℂ) (s : ℂ)
    (hdenom : f.denom.eval ((q : ℂ) ^ (-(1 - s))) ≠ 0) :
    evalRatFunc (dualRatFuncSubst (q : ℂ) (Complex.ofReal_ne_zero.mpr hq.ne') f)
        ((q : ℂ) ^ (-s)) = evalRatFunc f ((q : ℂ) ^ (-(1 - s))) := by
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hinv : ((q : ℂ) * (q : ℂ) ^ (-s))⁻¹ = (q : ℂ) ^ (-(1 - s)) := by
    rw [show (q : ℂ) * (q : ℂ) ^ (-s) = (q : ℂ) ^ (1 : ℂ) * (q : ℂ) ^ (-s) by
      rw [Complex.cpow_one], ← Complex.cpow_add _ _ hqC, Complex.cpow_neg, sub_eq_add_neg]
  rw [← hinv] at hdenom ⊢
  exact evalRatFunc_dualRatFuncSubst_apply (q : ℂ) hqC f
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hqC)) hdenom
end DualSubstitution

/-! ### Section 3: JPSS local functional equation and monomial $\varepsilon$-factor extraction -/
section LocalFunctionalEquation
/-- JPSS local functional equation for $(I, I^\vee, \mathrm{sign}, \gamma)$ under
$\sigma : X \mapsto (q X)^{-1}$. -/
@[expose] def SatisfiesLocalFunctionalEquation (q : ℂ) (hq : q ≠ 0)
    (I I_dual : LaurentFractionalIdeal) (sign : ℂ) (γ : RatFunc ℂ) : Prop :=
  sign ≠ 0 ∧ γ ≠ 0 ∧
    (∀ f ∈ I, dualRatFuncSubst q hq (RatFunc.C sign * γ * f) ∈ I_dual) ∧
    (∀ g ∈ I_dual, (RatFunc.C sign * γ)⁻¹ * dualRatFuncSubst q hq g ∈ I)
theorem satisfiesLocalFunctionalEquation_iff (q : ℂ) (hq : q ≠ 0)
    (I I_dual : LaurentFractionalIdeal) (sign : ℂ) (γ : RatFunc ℂ) :
    SatisfiesLocalFunctionalEquation q hq I I_dual sign γ ↔
      sign ≠ 0 ∧ γ ≠ 0 ∧
        (∀ f ∈ I, dualRatFuncSubst q hq (RatFunc.C sign * γ * f) ∈ I_dual) ∧
        (∀ g ∈ I_dual, (RatFunc.C sign * γ)⁻¹ * dualRatFuncSubst q hq g ∈ I) := Iff.rfl
/-- Uniqueness of the JPSS $\gamma$-factor whenever the integral family contains $1$. -/
theorem gamma_unique_of_functional_equation (q : ℂ) (hq : q ≠ 0) {c : ℂ} (hc : c ≠ 0)
    {γ₁ γ₂ : RatFunc ℂ} {S : Set (RatFunc ℂ)} (h1 : (1 : RatFunc ℂ) ∈ S)
    {dualPair : RatFunc ℂ → RatFunc ℂ}
    (hγ₁ : ∀ Ψ ∈ S, dualRatFuncSubst q hq (dualPair Ψ) = RatFunc.C c * γ₁ * Ψ)
    (hγ₂ : ∀ Ψ ∈ S, dualRatFuncSubst q hq (dualPair Ψ) = RatFunc.C c * γ₂ * Ψ) : γ₁ = γ₂ := by
  have h₁ := hγ₁ 1 h1; have h₂ := hγ₂ 1 h1; rw [mul_one] at h₁ h₂
  exact mul_left_cancel₀ (ratFuncC_ne_zero hc) (h₁.symm.trans h₂)
/-- The JPSS local $\varepsilon$-factor $\gamma(X) L(X, I) / L((q X)^{-1}, I^\vee)$. -/
@[expose] noncomputable def jpssEpsilonRatFunc (q : ℂ) (hq : q ≠ 0)
    (I I_dual : LaurentFractionalIdeal) (γ : RatFunc ℂ) : RatFunc ℂ :=
  γ * localLFactorRatFunc I / dualRatFuncSubst q hq (localLFactorRatFunc I_dual)
theorem jpssEpsilonRatFunc_ne_zero (q : ℂ) (hq : q ≠ 0) (I I_dual : LaurentFractionalIdeal)
    {γ : RatFunc ℂ} (hγ : γ ≠ 0) : jpssEpsilonRatFunc q hq I I_dual γ ≠ 0 :=
  div_ne_zero
    (mul_ne_zero hγ (inv_ne_zero (RatFunc.algebraMap_ne_zero (normalizedEulerPoly_ne_zero I))))
    ((map_ne_zero_iff (dualRatFuncSubst q hq) (dualRatFuncSubst q hq).injective).mpr
      (inv_ne_zero (RatFunc.algebraMap_ne_zero (normalizedEulerPoly_ne_zero I_dual))))
/-- **Involution Relation**: $\gamma(X) \gamma^\vee((q X)^{-1}) = 1$ when $s_1 s_2 = 1$. -/
theorem gamma_mul_dual_gamma_eq_one (q : ℂ) (hq : q ≠ 0) {s₁ s₂ : ℂ} (hs : s₁ * s₂ = 1)
    {γ γ_dual Ψ Ψ_dual : RatFunc ℂ} (hΨ : Ψ ≠ 0)
    (h₁ : dualRatFuncSubst q hq Ψ_dual = RatFunc.C s₁ * γ * Ψ)
    (h₂ : dualRatFuncSubst q hq Ψ = RatFunc.C s₂ * γ_dual * Ψ_dual) :
    γ * dualRatFuncSubst q hq γ_dual = 1 := by
  have hstep := congrArg (dualRatFuncSubst q hq) h₂
  rw [dualRatFuncSubst_involutive, map_mul, map_mul, dualRatFuncSubst_C, h₁] at hstep
  have hprod : Ψ = (γ * dualRatFuncSubst q hq γ_dual) * Ψ := by
    calc Ψ = rC s₂ * dualRatFuncSubst q hq γ_dual * (rC s₁ * γ * Ψ) := hstep
      _ = rC (s₁ * s₂) * (γ * dualRatFuncSubst q hq γ_dual) * Ψ := by rw [map_mul]; ring
      _ = (γ * dualRatFuncSubst q hq γ_dual) * Ψ := by rw [hs, map_one, one_mul]
  exact mul_right_cancel₀ hΨ (hprod.symm.trans (one_mul Ψ).symm)
/-- Characterization of `SatisfiesLocalFunctionalEquation` via
$\varepsilon(X) \in \mathbb{C}[X, X^{-1}]^\times$. -/
theorem satisfiesLocalFunctionalEquation_iff_epsilon_unit {q : ℂ} {hq : q ≠ 0}
    {I I_dual : LaurentFractionalIdeal} {sign : ℂ} {γ : RatFunc ℂ}
    (hsign : sign ≠ 0) (hγ : γ ≠ 0) :
    SatisfiesLocalFunctionalEquation q hq I I_dual sign γ ↔
      jpssEpsilonRatFunc q hq I I_dual γ ∈ laurentSubring ∧
        (jpssEpsilonRatFunc q hq I I_dual γ)⁻¹ ∈ laurentSubring := by
  have hL0 : ∀ J, localLFactorRatFunc J ≠ 0 :=
    fun J ↦ inv_ne_zero (RatFunc.algebraMap_ne_zero (normalizedEulerPoly_ne_zero J))
  have hP : ∀ J, toRF (normalizedEulerPoly J) = (localLFactorRatFunc J)⁻¹ :=
    fun J ↦ by rw [localLFactorRatFunc_def, inv_inv]
  have hσ0 : ∀ {x}, x ≠ 0 → dualRatFuncSubst q hq x ≠ 0 :=
    fun hx ↦ (map_ne_zero_iff _ (dualRatFuncSubst q hq).injective).mpr hx
  constructor
  · rintro ⟨_, _, hfwd, hbwd⟩; refine ⟨?_, ?_⟩
    · have hσ := (dualRatFuncSubst_mem_laurentSubring_iff q hq _).mpr
        ((mem_iff_mul_normalizedEulerPoly I_dual _).mp (hfwd _ (localLFactorRatFunc_mem I)))
      rw [hP, map_mul, map_inv₀, dualRatFuncSubst_involutive] at hσ
      rw [show jpssEpsilonRatFunc q hq I I_dual γ = rC sign⁻¹ *
          ((dualRatFuncSubst q hq (localLFactorRatFunc I_dual))⁻¹ *
            (rC sign * γ * localLFactorRatFunc I)) by
        rw [jpssEpsilonRatFunc, div_eq_mul_inv, map_inv₀]; field_simp [ratFuncC_ne_zero hsign]]
      exact laurentSubring.mul_mem (ratFuncC_mem_laurentSubring _) hσ
    · have hmem := (mem_iff_mul_normalizedEulerPoly I _).mp (hbwd _ (localLFactorRatFunc_mem _))
      rw [show (jpssEpsilonRatFunc q hq I I_dual γ)⁻¹ = rC sign * (toRF (normalizedEulerPoly I) *
          ((rC sign * γ)⁻¹ * dualRatFuncSubst q hq (localLFactorRatFunc I_dual))) by
        rw [jpssEpsilonRatFunc, hP, inv_div]; field_simp [ratFuncC_ne_zero hsign, hγ, hL0 I]]
      exact laurentSubring.mul_mem (ratFuncC_mem_laurentSubring _) hmem
  · rintro ⟨hε, hεi⟩; refine ⟨hsign, hγ, fun f hf ↦ ?_, fun g hg ↦ ?_⟩
    · rw [mem_iff_mul_normalizedEulerPoly] at hf ⊢
      rw [show toRF (normalizedEulerPoly I_dual) * dualRatFuncSubst q hq (rC sign * γ * f) =
          dualRatFuncSubst q hq (rC sign * jpssEpsilonRatFunc q hq I I_dual γ *
            (toRF (normalizedEulerPoly I) * f)) by
        simp only [jpssEpsilonRatFunc, hP, map_mul, map_div₀, map_inv₀, dualRatFuncSubst_involutive]
        field_simp [hσ0 (hL0 I), hL0 I_dual], dualRatFuncSubst_mem_laurentSubring_iff]
      exact laurentSubring.mul_mem (laurentSubring.mul_mem (ratFuncC_mem_laurentSubring _) hε) hf
    · rw [mem_iff_mul_normalizedEulerPoly] at hg ⊢
      rw [show toRF (normalizedEulerPoly I) * ((rC sign * γ)⁻¹ * dualRatFuncSubst q hq g) =
          rC sign⁻¹ * (jpssEpsilonRatFunc q hq I I_dual γ)⁻¹ *
            dualRatFuncSubst q hq (toRF (normalizedEulerPoly I_dual) * g) by
        rw [jpssEpsilonRatFunc, inv_div, hP, hP, map_mul, map_inv₀, map_inv₀]
        field_simp [ratFuncC_ne_zero hsign, hγ, hL0 I, hσ0 (hL0 I_dual)]]
      exact laurentSubring.mul_mem (laurentSubring.mul_mem (ratFuncC_mem_laurentSubring _) hεi)
        ((dualRatFuncSubst_mem_laurentSubring_iff q hq _).mpr hg)
/-- **JPSS Monomial $\varepsilon$-Factor Theorem (JPSS 1983, Theorem 2.7)**. -/
theorem existsUnique_monomial_jpssEpsilonRatFunc {q : ℂ} {hq : q ≠ 0}
    {I I_dual : LaurentFractionalIdeal} {sign : ℂ} {γ : RatFunc ℂ}
    (hFE : SatisfiesLocalFunctionalEquation q hq I I_dual sign γ) :
    ∃! cf : ℂˣ × ℤ, jpssEpsilonRatFunc q hq I I_dual γ =
      RatFunc.C (cf.1 : ℂ) * (RatFunc.X : RatFunc ℂ) ^ cf.2 := by
  have ⟨hε, hεi⟩ := (satisfiesLocalFunctionalEquation_iff_epsilon_unit hFE.1 hFE.2.1).mp hFE
  obtain ⟨c, f, hcf⟩ := isUnit_laurentSubring_iff_monomial.mp
    ⟨hε, hεi, jpssEpsilonRatFunc_ne_zero q hq I I_dual hFE.2.1⟩
  exact ⟨(c, f), hcf, fun ⟨_, _⟩ hcf' ↦
    let h := monomial_ratFunc_eq_iff.mp (hcf'.symm.trans hcf); Prod.ext h.1 h.2⟩
/-- Evaluation of a monomial rational function $c \cdot X^f$ at $z \neq 0$. -/
theorem evalRatFunc_monomial (c : ℂ) (f : ℤ) {z : ℂ} (hz : z ≠ 0) :
    evalRatFunc (RatFunc.C c * (RatFunc.X : RatFunc ℂ) ^ f) z = c * z ^ f := by
  by_cases hf : 0 ≤ f
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hf
    rw [zpow_natCast, zpow_natCast, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X,
      ← map_pow, ← map_mul, evalRatFunc_algebraMap]; simp
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -f by omega)
    rw [show f = -(k : ℤ) by omega, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast,
      ← div_eq_mul_inv, ← div_eq_mul_inv, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X,
      ← map_pow, evalRatFunc_div_algebraMap (by simpa using pow_ne_zero k hz)]; simp
/-- Evaluation of the monomial JPSS $\varepsilon$-factor at $X = q^{-s}$. -/
theorem evalRatFunc_jpssEpsilonRatFunc {q : ℝ} (hq : 0 < q)
    {I I_dual : LaurentFractionalIdeal} {γ : RatFunc ℂ} {c : ℂˣ} {f : ℤ}
    (hε : jpssEpsilonRatFunc (q : ℂ) (Complex.ofReal_ne_zero.mpr hq.ne') I I_dual γ =
      RatFunc.C (c : ℂ) * (RatFunc.X : RatFunc ℂ) ^ f) (s : ℂ) :
    evalRatFunc (jpssEpsilonRatFunc (q : ℂ) (Complex.ofReal_ne_zero.mpr hq.ne') I I_dual γ)
        ((q : ℂ) ^ (-s)) = (c : ℂ) * ((q : ℂ) ^ (-s)) ^ f := by
  rw [hε]; exact evalRatFunc_monomial (c : ℂ) f
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hq.ne')))
end LocalFunctionalEquation

/-! ### Section 4: Unconditional Tate $\mathrm{GL}_1 \times \mathrm{GL}_1$ functional equation -/
section TateFunctionalEquation
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Explicit Fourier transform $\widehat{\mathbf{1}_{\varpi^k \mathcal{O}_F}}(y) =
q^{-k} \mathbf{1}_{\varpi^{c-k}\mathcal{O}_F}(y)$ for $\psi$ of conductor $c \in \mathbb{Z}$. -/
theorem fourier1D_indicator_valBall [MeasurableSpace F] [BorelSpace F] {ψ : AddChar F ℂ} {c : ℤ}
    (htriv : ∀ x ∈ valBall F c, ψ x = 1) (hnt : ∃ z ∈ valBall F (c - 1), ψ z ≠ 1) (k : ℤ) :
    fourier1D ψ ((valBall F k).indicator (fun _ ↦ (1 : ℂ))) =
      (valBall F (c - k)).indicator (fun _ ↦ (Nat.card 𝓀[F] : ℂ) ^ (-k)) := by
  ext y; by_cases hy : y ∈ valBall F (c - k)
  · have hfun : (fun x : F ↦ (valBall F k).indicator (fun _ ↦ (1 : ℂ)) x * ψ (x * y)) =
        (valBall F k).indicator (fun _ ↦ (1 : ℂ)) := by
      ext x; by_cases hx : x ∈ valBall F k
      · rw [Set.indicator_of_mem hx, htriv (x * y)
          (by simpa [show k + (c - k) = c by omega] using mul_mem_valBall hx hy), mul_one]
      · rw [Set.indicator_of_notMem hx, zero_mul]
    have htoReal : (((Nat.card 𝓀[F] : ℝ≥0∞) ^ k)⁻¹).toReal = (Nat.card 𝓀[F] : ℝ) ^ (-k) := by
      by_cases hk : 0 ≤ k
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk; simp [zpow_natCast, zpow_neg]
      · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k by omega)
        rw [show k = -(m : ℤ) by omega, neg_neg, ENNReal.zpow_neg, inv_inv, zpow_natCast,
          ENNReal.toReal_pow, ENNReal.toReal_natCast, zpow_natCast]
    rw [Set.indicator_of_mem hy, fourier1D_def, hfun,
      integral_indicator (isOpen_valBall k).measurableSet, setIntegral_const, Complex.real_smul,
      mul_one, Measure.real, haarMeasure_valBall k, htoReal, Complex.ofReal_zpow,
      Complex.ofReal_natCast]
  · rw [Set.indicator_of_notMem hy]
    have hy0 : y ≠ 0 := fun h ↦ hy (h ▸ zero_mem_valBall _)
    obtain ⟨z, hz, hψz⟩ := hnt
    have hz0 : z ≠ 0 := fun h ↦ hψz (by rw [h, AddChar.map_zero_eq_one])
    let uy := Units.mk0 y hy0; let uz := Units.mk0 z hz0; let b : F := ((uz * uy⁻¹ : Fˣ) : F)
    have hb : b ∈ valBall F k := by
      have := lt_of_not_ge fun hge ↦ hy ((mem_valBall_coe_iff uy).mpr hge)
      have := (mem_valBall_coe_iff uz).mp hz
      rw [mem_valBall_coe_iff, map_mul, map_inv, toAdd_mul, toAdd_inv]; omega
    have htr := fourier1D_translate ψ ((valBall F k).indicator (fun _ ↦ (1 : ℂ))) b y
    have hinv : (fun x : F ↦ (valBall F k).indicator (fun _ ↦ (1 : ℂ)) (x + b)) =
        (valBall F k).indicator (fun _ ↦ (1 : ℂ)) := by
      ext x; have hiff : x + b ∈ valBall F k ↔ x ∈ valBall F k :=
        ⟨fun h ↦ by simpa [add_sub_cancel_right] using sub_mem_valBall h hb,
         fun h ↦ add_mem_valBall h hb⟩
      by_cases hx : x ∈ valBall F k <;> simp [Set.indicator, hx, hiff]
    rw [hinv] at htr
    have hne : 1 - ψ (-(b * y)) ≠ 0 := fun h0 ↦
      (by simpa [b, uz, uy, mul_assoc, inv_mul_cancel₀ hy0] using hψz : ψ (b * y) ≠ 1) <| by
        have h1 : ψ (-(b * y)) = 1 := (sub_eq_zero.mp h0).symm
        rwa [AddChar.map_neg_eq_inv, inv_eq_one] at h1
    exact (mul_eq_zero.mp (show (1 - ψ (-(b * y))) * _ = 0 by linear_combination htr)).resolve_left
      hne
/-- The local Tate fractional ideal $I(\chi) \subset \mathbb{C}(X)$ attached to $\chi$. -/
noncomputable def tateFractionalIdeal (χ : SmoothMulChar F) : LaurentFractionalIdeal := by
  classical
  exact if χ.IsUnramified then principalFractionalIdeal (1 - C (χ.frobParam : ℂ) * X) (by simp)
  else principalFractionalIdeal 1 (by simp)
theorem normalizedEulerPoly_tateFractionalIdeal_of_isUnramified {χ : SmoothMulChar F}
    (hχ : χ.IsUnramified) :
    normalizedEulerPoly (tateFractionalIdeal χ) = 1 - C (χ.frobParam : ℂ) * X := by
  unfold tateFractionalIdeal; simp only [hχ, ↓reduceIte,
    normalizedEulerPoly_principalFractionalIdeal]
variable (F) in
/-- Local Tate $\gamma$-factor
$(\chi(\varpi) q X)^{-c}(1-\chi(\varpi)X)/(1-\chi(\varpi)^{-1}(qX)^{-1})$. -/
noncomputable def tateGammaRatFunc (χ : SmoothMulChar F) (c : ℤ) : RatFunc ℂ :=
  let q : ℂ := (Nat.card 𝓀[F] : ℂ); let α : ℂ := (χ.frobParam : ℂ)
  (rC (α * q) * rX) ^ (-c) * (1 - rC α * rX) / (1 - rC α⁻¹ * (rC q * rX)⁻¹)
private lemma one_sub_frobParam_ne_zero (α : ℂ) : (1 - rC α * rX : RatFunc ℂ) ≠ 0 := by
  rw [show (1 - rC α * rX : RatFunc ℂ) = toRF (1 - C α * X) by
    simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]]
  exact RatFunc.algebraMap_ne_zero fun h0 ↦ by have := congrArg (eval 0) h0; simp at this
private lemma shiftedEulerRatFunc_zero (M : ℤ) {α : ℂ} (hα : α ≠ 0) :
    shiftedEulerRatFunc 0 M α = (rC α * rX) ^ (-M) / (1 - rC α * rX) := by
  refine ratFunc_eq_of_eval_eq_rightHalfPlane (by norm_num : (1 : ℝ) < 2)
    (Real.log ‖α‖ / Real.log 2) fun s hs ↦ ?_
  set z : ℂ := ((2 : ℝ) : ℂ) ^ (-s)
  have hz : z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  have hnorm : ‖α * z‖ < 1 := by
    rw [norm_mul]; exact norm_mul_two_cpow_lt_one (norm_pos_iff.mpr hα) hs
  have h1αz : 1 - α * z ≠ 0 := fun h0 ↦ by
    have : ‖α * z‖ = 1 := by rw [show α * z = 1 from (sub_eq_zero.mp h0).symm, norm_one]
    linarith
  have hsum2 : HasSum (fun j : ℕ ↦ (((j : ℤ) - M : ℤ) : ℂ) ^ 0 * (α * z) ^ ((j : ℤ) - M))
      ((α * z) ^ (-M) / (1 - α * z)) := by
    rw [show (fun j : ℕ ↦ (((j : ℤ) - M : ℤ) : ℂ) ^ 0 * (α * z) ^ ((j : ℤ) - M)) =
        fun j : ℕ ↦ (α * z) ^ (-M) * (α * z) ^ j by
      ext j; rw [pow_zero, one_mul, sub_eq_neg_add, zpow_add₀ (mul_ne_zero hα hz), zpow_natCast],
      div_eq_mul_inv]
    exact (hasSum_geometric_of_norm_lt_one hnorm).mul_left _
  rw [(evalRatFunc_shiftedEulerRatFunc 0 M hα hz hnorm).unique hsum2]
  by_cases hM : 0 ≤ -M
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hM
    rw [show (rC α * rX) ^ (-M) / (1 - rC α * rX) = toRF ((C α * X) ^ m) / toRF (1 - C α * X) by
      simp [hm, RatFunc.algebraMap_C, RatFunc.algebraMap_X],
      evalRatFunc_div_algebraMap (by simpa using h1αz), hm, zpow_natCast]; simp
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ M by omega)
    rw [show (rC α * rX) ^ (-M) / (1 - rC α * rX) =
        toRF (C (α ^ (-M))) / toRF (X ^ m * (1 - C α * X)) by
      simp only [hm, zpow_neg, zpow_natCast, mul_pow, mul_inv, map_mul, map_pow, map_sub, map_one,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_inv₀]
      field_simp [ratFuncC_ne_zero hα, RatFunc.X_ne_zero, one_sub_frobParam_ne_zero α],
      evalRatFunc_div_algebraMap (by simpa using mul_ne_zero (pow_ne_zero m hz) h1αz),
      hm, zpow_neg, zpow_natCast]
    simp only [eval_C, eval_mul, eval_pow, eval_X, eval_sub, eval_one, zpow_neg, zpow_natCast,
      mul_pow, mul_inv]; field_simp [hα, hz, h1αz]
/-- **Unconditional Tate $\mathrm{GL}_1 \times \mathrm{GL}_1$ Local Functional Equation**:
pointwise identity on valuation-ball indicators, ideal-level FE, and monomial $\varepsilon$. -/
theorem tateLocalFunctionalEquation {χ : SmoothMulChar F} (hχ : χ.IsUnramified) (c : ℤ) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    let hq : q ≠ 0 := Nat.cast_ne_zero.mpr (Finite.card_pos (α := 𝓀[F])).ne'
    (∀ k : ℤ, dualRatFuncSubst q hq
        (mellinRatFunc (⟨q ^ (-k), χ.inv, 0, -(c - k)⟩ : FiniteFuncTerm F)) =
      tateGammaRatFunc F χ c * mellinRatFunc (⟨1, χ, 0, -k⟩ : FiniteFuncTerm F)) ∧
    SatisfiesLocalFunctionalEquation q hq
      (tateFractionalIdeal χ) (tateFractionalIdeal χ.inv) 1 (tateGammaRatFunc F χ c) ∧
    jpssEpsilonRatFunc q hq (tateFractionalIdeal χ) (tateFractionalIdeal χ.inv)
        (tateGammaRatFunc F χ c) =
      RatFunc.C (((χ.frobParam : ℂ) * q) ^ (-c)) * (RatFunc.X : RatFunc ℂ) ^ (-c) := by
  intro q hq; let α : ℂ := (χ.frobParam : ℂ); have hα : α ≠ 0 := χ.frobParam.ne_zero
  have h1 : (1 - rC α * rX : RatFunc ℂ) ≠ 0 := one_sub_frobParam_ne_zero α
  have h2 : (1 - rC α⁻¹ * (rC q * rX)⁻¹ : RatFunc ℂ) ≠ 0 := by
    rw [show (1 - rC α⁻¹ * (rC q * rX)⁻¹ : RatFunc ℂ) = dualRatFuncSubst q hq (1 - rC α⁻¹ * rX) by
      simp]
    exact (map_ne_zero_iff _ (dualRatFuncSubst q hq).injective).mpr (one_sub_frobParam_ne_zero α⁻¹)
  have hαinv : (χ.inv.frobParam : ℂ) = α⁻¹ := by
    rw [hχ.inv.frobParam_eq_eval_of_uniformizer (SmoothMulChar.normalizedValuation_uniformizer F),
      SmoothMulChar.eval_inv_char,
      ← hχ.frobParam_eq_eval_of_uniformizer (SmoothMulChar.normalizedValuation_uniformizer F)]
  have hL' : ∀ {χ' : SmoothMulChar F}, χ'.IsUnramified →
      localLFactorRatFunc (tateFractionalIdeal χ') = (1 - rC (χ'.frobParam : ℂ) * rX)⁻¹ :=
    fun hχ' ↦ by
      rw [localLFactorRatFunc_def, normalizedEulerPoly_tateFractionalIdeal_of_isUnramified hχ']
      simp [RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  have hγ_def : tateGammaRatFunc F χ c =
      (rC (α * q) * rX) ^ (-c) * (1 - rC α * rX) / (1 - rC α⁻¹ * (rC q * rX)⁻¹) := rfl
  have hε : jpssEpsilonRatFunc q hq (tateFractionalIdeal χ) (tateFractionalIdeal χ.inv)
      (tateGammaRatFunc F χ c) = rC ((α * q) ^ (-c)) * rX ^ (-c) := by
    rw [jpssEpsilonRatFunc, hL' hχ, hL' hχ.inv, hαinv, hγ_def]
    simp only [map_inv₀, map_sub, map_one, map_mul, dualRatFuncSubst_C, dualRatFuncSubst_X,
      div_inv_eq_mul, div_mul_eq_mul_div, mul_zpow, map_zpow₀]
    have h2' : (1 - (rC α)⁻¹ * (rC q * rX)⁻¹ : RatFunc ℂ) ≠ 0 := by
      rwa [← map_inv₀]
    change _ * (1 - rC α * rX) * (1 - rC α * rX)⁻¹ * (1 - (rC α)⁻¹ * (rC q * rX)⁻¹) /
      (1 - (rC α)⁻¹ * (rC q * rX)⁻¹) = _
    rw [mul_assoc (_ * _ * _) (1 - rC α * rX), mul_inv_cancel₀ h1, mul_one,
      mul_div_cancel_right₀ _ h2']
  have hball : ∀ {χ' : SmoothMulChar F}, χ'.IsUnramified → ∀ (c₀ : ℂ) (k : ℤ),
      mellinRatFunc (⟨c₀, χ', 0, -k⟩ : FiniteFuncTerm F) =
        rC c₀ * (rC (χ'.frobParam : ℂ) * rX) ^ k / (1 - rC (χ'.frobParam : ℂ) * rX) :=
    fun {χ'} hχ' c₀ k ↦ by
      rw [mellinRatFunc_of_isUnramified hχ', shiftedEulerRatFunc_zero (-k) χ'.frobParam.ne_zero,
        neg_neg]; ring
  have hpt : ∀ k : ℤ, dualRatFuncSubst q hq
        (mellinRatFunc (⟨q ^ (-k), χ.inv, 0, -(c - k)⟩ : FiniteFuncTerm F)) =
      tateGammaRatFunc F χ c * mellinRatFunc (⟨1, χ, 0, -k⟩ : FiniteFuncTerm F) := fun k ↦ by
    rw [hball hχ.inv, hball hχ, hαinv, hγ_def]
    simp only [map_div₀, map_mul, map_sub, map_one, map_zpow₀, dualRatFuncSubst_C,
      dualRatFuncSubst_X, one_mul]
    have hsplit : ∀ x : RatFunc ℂ, x ≠ 0 → x ^ (-(c - k)) = x ^ (-c) * x ^ k :=
      fun x hx ↦ by rw [← zpow_add₀ hx]; congr 1; omega
    have hqp : (rC q) ^ (-k) * (rC q) ^ (-(c - k)) = (rC q) ^ (-c) := by
      rw [← zpow_add₀ (ratFuncC_ne_zero hq)]; congr 1; omega
    have hpow : (rC q) ^ (-k) * (rC α⁻¹ * (rC q * rX)⁻¹) ^ (c - k) =
        (rC α * rC q * rX) ^ (-c) * (rC α * rX) ^ k := by
      simp only [mul_zpow, map_inv₀, inv_zpow, mul_inv, ← zpow_neg]
      rw [hsplit _ (ratFuncC_ne_zero hα), hsplit _ RatFunc.X_ne_zero]
      linear_combination (rC α ^ (-c) * rX ^ (-c) * (rC α ^ k * rX ^ k)) * hqp
    change ((rC q) ^ (-k) * (rC α⁻¹ * (rC q * rX)⁻¹) ^ (c - k)) / (1 - rC α⁻¹ * (rC q * rX)⁻¹) =
      ((rC α * rC q * rX) ^ (-c) * (1 - rC α * rX)) / (1 - rC α⁻¹ * (rC q * rX)⁻¹) *
        ((rC α * rX) ^ k / (1 - rC α * rX))
    rw [hpow]; field_simp [h1, h2]
  have hγ_ne : tateGammaRatFunc F χ c ≠ 0 := by
    rw [hγ_def]; exact div_ne_zero (mul_ne_zero
      (zpow_ne_zero _ (mul_ne_zero (ratFuncC_ne_zero (mul_ne_zero hα hq)) RatFunc.X_ne_zero)) h1) h2
  have hu := isUnit_laurentSubring_iff_monomial.mpr
    ⟨Units.mk0 _ (zpow_ne_zero _ (mul_ne_zero hα hq)), -c, hε⟩
  exact ⟨hpt, (satisfiesLocalFunctionalEquation_iff_epsilon_unit one_ne_zero hγ_ne).mpr
    ⟨hu.1, hu.2.1⟩, hε⟩
end TateFunctionalEquation

/-! ### Section 5: Multiplicativity, supercuspidal poles, and tempered holomorphy -/
section MultiplicativityAndAnalyticConsequences
/-- **Multiplicativity of JPSS $\varepsilon$-Factors**. -/
theorem jpssEpsilonRatFunc_mulFractionalIdeal (q : ℂ) (hq : q ≠ 0)
    (I₁ I₁_dual I₂ I₂_dual : LaurentFractionalIdeal) (γ₁ γ₂ : RatFunc ℂ) :
    jpssEpsilonRatFunc q hq
        (mulFractionalIdeal I₁ I₂) (mulFractionalIdeal I₁_dual I₂_dual) (γ₁ * γ₂) =
      jpssEpsilonRatFunc q hq I₁ I₁_dual γ₁ * jpssEpsilonRatFunc q hq I₂ I₂_dual γ₂ := by
  simp only [jpssEpsilonRatFunc, localLFactorRatFunc_def, normalizedEulerPoly_mulFractionalIdeal,
    map_mul, mul_inv]; ring
/-- **Multiplicativity of JPSS $\gamma$-Factors**. -/
theorem gammaFactor_multiplicative {q : ℂ} {hq : q ≠ 0}
    {I₁ I₁_dual I₂ I₂_dual : LaurentFractionalIdeal} {s₁ s₂ : ℂ} {γ₁ γ₂ : RatFunc ℂ}
    (h₁ : SatisfiesLocalFunctionalEquation q hq I₁ I₁_dual s₁ γ₁)
    (h₂ : SatisfiesLocalFunctionalEquation q hq I₂ I₂_dual s₂ γ₂) :
    SatisfiesLocalFunctionalEquation q hq
      (mulFractionalIdeal I₁ I₂) (mulFractionalIdeal I₁_dual I₂_dual) (s₁ * s₂) (γ₁ * γ₂) := by
  have ⟨hε₁, hε₁i⟩ := (satisfiesLocalFunctionalEquation_iff_epsilon_unit h₁.1 h₁.2.1).mp h₁
  have ⟨hε₂, hε₂i⟩ := (satisfiesLocalFunctionalEquation_iff_epsilon_unit h₂.1 h₂.2.1).mp h₂
  rw [satisfiesLocalFunctionalEquation_iff_epsilon_unit
    (mul_ne_zero h₁.1 h₂.1) (mul_ne_zero h₁.2.1 h₂.2.1),
    jpssEpsilonRatFunc_mulFractionalIdeal, mul_inv]
  exact ⟨laurentSubring.mul_mem hε₁ hε₂, laurentSubring.mul_mem hε₁i hε₂i⟩
/-- Iterated product of a list of fractional ideals. -/
noncomputable def prodFractionalIdeal : List LaurentFractionalIdeal → LaurentFractionalIdeal
  | [] => principalFractionalIdeal 1 (by simp)
  | I :: L => mulFractionalIdeal I (prodFractionalIdeal L)
@[simp] theorem normalizedEulerPoly_prodFractionalIdeal (L : List LaurentFractionalIdeal) :
    normalizedEulerPoly (prodFractionalIdeal L) = (L.map normalizedEulerPoly).prod := by
  induction L with | nil => simp [prodFractionalIdeal] | cons _ _ ih => simp [prodFractionalIdeal,
    ih]
/-- Finite-list inductivity of JPSS $\gamma$- and $\varepsilon$-factors. -/
theorem gammaFactor_list_prod {q : ℂ} {hq : q ≠ 0}
    (L : List (LaurentFractionalIdeal × LaurentFractionalIdeal × ℂ × RatFunc ℂ))
    (hL : ∀ x ∈ L, SatisfiesLocalFunctionalEquation q hq x.1 x.2.1 x.2.2.1 x.2.2.2) :
    SatisfiesLocalFunctionalEquation q hq
      (prodFractionalIdeal (L.map fun x ↦ x.1)) (prodFractionalIdeal (L.map fun x ↦ x.2.1))
      (L.map fun x ↦ x.2.2.1).prod (L.map fun x ↦ x.2.2.2).prod ∧
    jpssEpsilonRatFunc q hq
        (prodFractionalIdeal (L.map fun x ↦ x.1)) (prodFractionalIdeal (L.map fun x ↦ x.2.1))
        (L.map fun x ↦ x.2.2.2).prod =
      (L.map fun x ↦ jpssEpsilonRatFunc q hq x.1 x.2.1 x.2.2.2).prod := by
  induction L with
  | nil =>
    have h1 : jpssEpsilonRatFunc q hq (principalFractionalIdeal 1 (by simp))
        (principalFractionalIdeal 1 (by simp)) 1 = 1 := by
      simp [jpssEpsilonRatFunc, localLFactorRatFunc_def]
    simp only [List.map_nil, prodFractionalIdeal, List.prod_nil]
    exact ⟨(satisfiesLocalFunctionalEquation_iff_epsilon_unit one_ne_zero one_ne_zero).mpr
      ⟨by rw [h1]; exact laurentSubring.one_mem,
       by rw [h1, inv_one]; exact laurentSubring.one_mem⟩, h1⟩
  | cons x L ih =>
    have ⟨hFE_L, hε_L⟩ := ih fun y hy ↦ hL y (List.mem_cons_of_mem x hy)
    refine ⟨by simpa [prodFractionalIdeal] using
        gammaFactor_multiplicative (hL x List.mem_cons_self) hFE_L, ?_⟩
    simpa [prodFractionalIdeal, hε_L] using jpssEpsilonRatFunc_mulFractionalIdeal q hq x.1 x.2.1
      (prodFractionalIdeal (L.map fun y ↦ y.1)) (prodFractionalIdeal (L.map fun y ↦ y.2.1))
      x.2.2.2 (L.map fun y ↦ y.2.2.2).prod
/-- Finite-product inductivity over `Fin r`. -/
theorem gammaFactor_fin_prod {q : ℂ} {hq : q ≠ 0} {r : ℕ}
    (I I_dual : Fin r → LaurentFractionalIdeal) (s : Fin r → ℂ) (γ : Fin r → RatFunc ℂ)
    (h : ∀ i : Fin r, SatisfiesLocalFunctionalEquation q hq (I i) (I_dual i) (s i) (γ i)) :
    let L := (List.finRange r).map fun i ↦ (I i, I_dual i, s i, γ i)
    SatisfiesLocalFunctionalEquation q hq
      (prodFractionalIdeal (L.map fun x ↦ x.1)) (prodFractionalIdeal (L.map fun x ↦ x.2.1))
      (∏ i : Fin r, s i) (∏ i : Fin r, γ i) ∧
    jpssEpsilonRatFunc q hq
        (prodFractionalIdeal (L.map fun x ↦ x.1)) (prodFractionalIdeal (L.map fun x ↦ x.2.1))
        (∏ i : Fin r, γ i) = ∏ i : Fin r, jpssEpsilonRatFunc q hq (I i) (I_dual i) (γ i) := by
  intro L
  have hlist := gammaFactor_list_prod L fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact h i
  have hprod : ∀ {M : Type} [CommMonoid M] (f : Fin r → M),
      ((List.finRange r).map f).prod = ∏ i : Fin r, f i := fun f ↦ (Fin.prod_univ_def f).symm
  simpa only [L, List.map_map, Function.comp_def, hprod s, hprod γ,
    hprod (fun i ↦ jpssEpsilonRatFunc q hq (I i) (I_dual i) (γ i))] using hlist
/-- Double-product inductivity over `Fin r × Fin t`. -/
theorem gammaFactor_fin_prod_prod {q : ℂ} {hq : q ≠ 0} {r t : ℕ}
    (I I_dual : Fin r → Fin t → LaurentFractionalIdeal)
    (s : Fin r → Fin t → ℂ) (γ : Fin r → Fin t → RatFunc ℂ)
    (h : ∀ i j, SatisfiesLocalFunctionalEquation q hq (I i j) (I_dual i j) (s i j) (γ i j)) :
    let e : Fin (r * t) ≃ Fin r × Fin t := finProdFinEquiv.symm
    let L := (List.finRange (r * t)).map fun k ↦
      (I (e k).1 (e k).2, I_dual (e k).1 (e k).2, s (e k).1 (e k).2, γ (e k).1 (e k).2)
    SatisfiesLocalFunctionalEquation q hq
      (prodFractionalIdeal (L.map fun x ↦ x.1)) (prodFractionalIdeal (L.map fun x ↦ x.2.1))
      (∏ i : Fin r, ∏ j : Fin t, s i j) (∏ i : Fin r, ∏ j : Fin t, γ i j) ∧
    jpssEpsilonRatFunc q hq
        (prodFractionalIdeal (L.map fun x ↦ x.1)) (prodFractionalIdeal (L.map fun x ↦ x.2.1))
        (∏ i : Fin r, ∏ j : Fin t, γ i j) =
      ∏ i : Fin r, ∏ j : Fin t, jpssEpsilonRatFunc q hq (I i j) (I_dual i j) (γ i j) := by
  intro e L
  have hreidx : ∀ {M : Type} [CommMonoid M] (f : Fin r → Fin t → M),
      (∏ k : Fin (r * t), f (e k).1 (e k).2) = ∏ i : Fin r, ∏ j : Fin t, f i j := fun f ↦ by
    rw [← Fintype.prod_prod_type']
    exact Fintype.prod_equiv e (fun k ↦ f (e k).1 (e k).2) (fun p ↦ f p.1 p.2) (fun _ ↦ rfl)
  simpa only [L, hreidx s, hreidx γ,
    hreidx (fun i j ↦ jpssEpsilonRatFunc q hq (I i j) (I_dual i j) (γ i j))] using
    gammaFactor_fin_prod (q := q) (hq := hq) (fun k ↦ I (e k).1 (e k).2)
      (fun k ↦ I_dual (e k).1 (e k).2) (fun k ↦ s (e k).1 (e k).2)
      (fun k ↦ γ (e k).1 (e k).2) (fun k ↦ h (e k).1 (e k).2)

section LocalFieldAnalytic
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
/-- Exact unramified $\mathrm{GL}_n \times \mathrm{GL}_m$ Rankin–Selberg functional equation
factoring into $\prod_{i, j} \gamma_{\mathrm{Tate}}(F, \alpha_i \beta_j, c)$. -/
theorem unramified_gl_prod_functionalEquation {n m : ℕ}
    (α : Fin n → SmoothMulChar F) (β : Fin m → SmoothMulChar F)
    (hα : ∀ i, (α i).IsUnramified) (hβ : ∀ j, (β j).IsUnramified) (c : ℤ) :
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    let hq : q ≠ 0 := Nat.cast_ne_zero.mpr (Finite.card_pos (α := 𝓀[F])).ne'
    let e : Fin (n * m) ≃ Fin n × Fin m := finProdFinEquiv.symm
    let I_prod := prodFractionalIdeal
      ((List.finRange (n * m)).map fun k ↦ tateFractionalIdeal ((α (e k).1).mul (β (e k).2)))
    let I_dual_prod := prodFractionalIdeal
      ((List.finRange (n * m)).map fun k ↦
        tateFractionalIdeal ((α (e k).1).mul (β (e k).2)).inv)
    SatisfiesLocalFunctionalEquation q hq I_prod I_dual_prod 1
      (∏ i : Fin n, ∏ j : Fin m, tateGammaRatFunc F ((α i).mul (β j)) c) ∧
    jpssEpsilonRatFunc q hq I_prod I_dual_prod
        (∏ i : Fin n, ∏ j : Fin m, tateGammaRatFunc F ((α i).mul (β j)) c) =
      ∏ i : Fin n, ∏ j : Fin m, (RatFunc.C (((((α i).mul (β j)).frobParam : ℂ) * q) ^ (-c)) *
        (RatFunc.X : RatFunc ℂ) ^ (-c)) := by
  intro q hq e I_prod I_dual_prod
  have hεprod := Finset.prod_congr (s₁ := Finset.univ) rfl fun i _ ↦
    Finset.prod_congr (s₁ := Finset.univ) rfl fun j _ ↦
      (tateLocalFunctionalEquation ((hα i).mul (hβ j)) c).2.2
  have h := gammaFactor_fin_prod_prod (q := q) (hq := hq)
      (fun i j ↦ tateFractionalIdeal ((α i).mul (β j)))
      (fun i j ↦ tateFractionalIdeal ((α i).mul (β j)).inv) (fun _ _ ↦ (1 : ℂ))
      (fun i j ↦ tateGammaRatFunc F ((α i).mul (β j)) c)
      (fun i j ↦ (tateLocalFunctionalEquation ((hα i).mul (hβ j)) c).2.1)
  simp only [List.map_map, Function.comp_def, Finset.prod_const_one] at h
  exact ⟨h.1, h.2.trans hεprod⟩
variable (F) in
/-- Unramified determinant character $g \mapsto \alpha^{v_F(\det g)}$ on $\mathrm{GL}_n(F)$. -/
noncomputable def unramifiedDetChar (n : ℕ) (α : ℂˣ) : GL (Fin n) F →* ℂˣ where
  toFun g := α ^ (TauCeti.normalizedValuation F g.det).toAdd
  map_one' := by simp
  map_mul' g₁ g₂ := by rw [map_mul, map_mul, toAdd_mul, zpow_add]
@[simp, grind =] theorem unramifiedDetChar_apply (n : ℕ) (α : ℂˣ) (g : GL (Fin n) F) :
    unramifiedDetChar F n α g = α ^ (TauCeti.normalizedValuation F g.det).toAdd := by rfl
@[simp, grind =] theorem unramifiedDetChar_one (n : ℕ) :
    unramifiedDetChar F n 1 = 1 := by ext g; simp
theorem unramifiedDetChar_scalarGL_uniformizer {n : ℕ} {ϖ : Fˣ}
    (hϖ : TauCeti.IsUniformizer (K := F) ϖ) (α : ℂˣ) :
    unramifiedDetChar F n α (ZelevinskyLanglands.scalarGL n ϖ) = α ^ n := by
  have hdet : (ZelevinskyLanglands.scalarGL n ϖ).det = ϖ ^ n :=
    Units.ext (by simp)
  have hv : (TauCeti.normalizedValuation F ϖ).toAdd = 1 := by
    rw [TauCeti.isUniformizer_def] at hϖ; rw [hϖ]; rfl
  rw [unramifiedDetChar_apply, hdet, map_pow, toAdd_pow, hv, nsmul_eq_mul, mul_one, zpow_natCast]
/-- Twist a representation of $\mathrm{GL}_n(F)$ by the unramified character
$g \mapsto \alpha^{v_F(\det g)}$. -/
noncomputable def unramifiedTwistRep {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (α : ℂˣ) (π : Representation ℂ (GL (Fin n) F) V) : Representation ℂ (GL (Fin n) F) V where
  toFun g := (unramifiedDetChar F n α g : ℂ) • π g
  map_one' := by simp
  map_mul' g₁ g₂ := by
    ext v
    change ((unramifiedDetChar F n α (g₁ * g₂) : ℂ) • π (g₁ * g₂) v) =
      (unramifiedDetChar F n α g₁ : ℂ) • π g₁ ((unramifiedDetChar F n α g₂ : ℂ) • π g₂ v)
    simp only [map_mul, Units.val_mul, map_smul, smul_smul]; rfl
@[simp, grind =] theorem unramifiedTwistRep_apply {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (α : ℂˣ) (π : Representation ℂ (GL (Fin n) F) V) (g : GL (Fin n) F) (v : V) :
    unramifiedTwistRep (F := F) α π g v = (unramifiedDetChar F n α g : ℂ) • π g v := by rfl
@[simp, grind =] theorem unramifiedTwistRep_one {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin n) F) V) : unramifiedTwistRep (F := F) 1 π = π := by
  ext g v; simp
/-- Set of unramified twist parameters $\alpha \in \mathbb{C}^\times$ for which
$(\rho_1^\vee \otimes \chi_\alpha) \cong \rho_2$ (JPSS 1983, Proposition 8.1). -/
def supercuspidalDualTwistParams (ρ₁ ρ₂ : ZelevinskyLanglands.SupercuspidalCentralRep F)
    (hdeg : ρ₁.deg = ρ₂.deg) : Set ℂˣ :=
  {α : ℂˣ | Nonempty (Representation.Equiv
    (unramifiedTwistRep (F := F) α ρ₁.rep.smoothDual)
    (ρ₂.rep.comp (PaperLib.ZelevinskyLanglands.glCastEquiv
      (congrArg PNat.val hdeg)).toMonoidHom))}
/-- **Central-Character Constraint (JPSS 1983, §8.1)**: every unramified twist parameter
$\alpha \in S(\rho_1, \rho_2)$ satisfies
$\alpha^n = \omega_{\rho_1}(\varpi I_n)\,\omega_{\rho_2}(\varpi I_n)$. -/
theorem pow_deg_eq_of_mem_supercuspidalDualTwistParams
    (ρ₁ ρ₂ : ZelevinskyLanglands.SupercuspidalCentralRep F) (hdeg : ρ₁.deg = ρ₂.deg)
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ) {α : ℂˣ}
    (hα : α ∈ supercuspidalDualTwistParams ρ₁ ρ₂ hdeg) :
    α ^ (ρ₁.deg : ℕ) =
      ρ₁.centralChar ⟨ZelevinskyLanglands.scalarGL ρ₁.deg ϖ,
          ZelevinskyLanglands.scalarGL_mem_center _ _⟩ *
        ρ₂.centralChar ⟨ZelevinskyLanglands.scalarGL ρ₂.deg ϖ,
          ZelevinskyLanglands.scalarGL_mem_center _ _⟩ := by
  rcases ρ₁ with ⟨deg₁, V₁, rep₁, _, _, _, cc₁, act₁⟩
  rcases ρ₂ with ⟨deg₂, V₂, rep₂, _, irr₂, _, cc₂, act₂⟩
  dsimp only at hdeg ⊢; subst hdeg
  obtain ⟨e⟩ := hα
  have hnt : Nontrivial V₂ := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hbot : (⊥ : Subrepresentation rep₂) = ⊤ :=
      Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _)
    exact @bot_ne_top (Subrepresentation rep₂) _ _ irr₂.toNontrivial hbot
  obtain ⟨v, hv⟩ := exists_ne (0 : V₂)
  let φ := e.toLinearEquiv.symm v
  let z : Subgroup.center (GL (Fin deg₁) F) :=
    ⟨ZelevinskyLanglands.scalarGL deg₁ ϖ, ZelevinskyLanglands.scalarGL_mem_center _ _⟩
  have hdual : rep₁.smoothDual z.1 φ = (cc₁ z : ℂ)⁻¹ • φ := by
    apply Subtype.ext; ext w
    rw [Representation.smoothDual_apply_apply]
    have hact := act₁ z⁻¹ w
    change (φ : Module.Dual ℂ V₁) (rep₁ z⁻¹.1 w) = _
    rw [hact, map_smul, map_inv, Units.val_inv_eq_inv_val]; rfl
  have hint := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap z.1 φ
  have heφ : e.toIntertwiningMap φ = v := e.toLinearEquiv.apply_symm_apply v
  change e.toIntertwiningMap (unramifiedTwistRep (F := F) α rep₁.smoothDual z.1 φ) =
    rep₂ (PaperLib.ZelevinskyLanglands.glCastEquiv rfl z.1) (e.toIntertwiningMap φ) at hint
  rw [unramifiedTwistRep_apply, hdual, map_smul, map_smul, heφ,
    PaperLib.ZelevinskyLanglands.glCastEquiv_rfl, act₂ z v, smul_smul,
    unramifiedDetChar_scalarGL_uniformizer hϖ α] at hint
  have hsc : ((α ^ (deg₁ : ℕ) : ℂˣ) : ℂ) * (cc₁ z : ℂ)⁻¹ = (cc₂ z : ℂ) :=
    smul_left_injective ℂ hv hint
  apply Units.ext
  rw [Units.val_mul]
  have h1 : (cc₁ z : ℂ) ≠ 0 := (cc₁ z).ne_zero
  have := congrArg (· * (cc₁ z : ℂ)) hsc
  simpa [mul_assoc, inv_mul_cancel₀ h1, mul_comm] using this
/-- **Finiteness of Supercuspidal Dual-Twist Poles**: the set $S(\rho_1, \rho_2)$ is finite. -/
theorem finite_supercuspidalDualTwistParams
    (ρ₁ ρ₂ : ZelevinskyLanglands.SupercuspidalCentralRep F) (hdeg : ρ₁.deg = ρ₂.deg) :
    (supercuspidalDualTwistParams ρ₁ ρ₂ hdeg).Finite := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := F)
  let c : ℂ := ((ρ₁.centralChar ⟨ZelevinskyLanglands.scalarGL ρ₁.deg ϖ,
      ZelevinskyLanglands.scalarGL_mem_center _ _⟩ *
    ρ₂.centralChar ⟨ZelevinskyLanglands.scalarGL ρ₂.deg ϖ,
      ZelevinskyLanglands.scalarGL_mem_center _ _⟩ : ℂˣ) : ℂ)
  let P : ℂ[X] := X ^ (ρ₁.deg : ℕ) - C c
  have hP0 : P ≠ 0 := fun h0 ↦ by
    have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff (ρ₁.deg : ℕ)) h0
    simp [P, Polynomial.coeff_C, (ρ₁.deg.pos).ne'] at hcoeff
  have hsub : (Units.val '' supercuspidalDualTwistParams ρ₁ ρ₂ hdeg) ⊆ {z : ℂ | P.IsRoot z} := by
    rintro _ ⟨α, hα, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, P, eval_sub, eval_pow, eval_X, eval_C]
    have hpow := congrArg Units.val
      (pow_deg_eq_of_mem_supercuspidalDualTwistParams ρ₁ ρ₂ hdeg hϖ hα)
    simpa [c, Units.val_pow_eq_pow_val] using sub_eq_zero.mpr hpow
  have hfin_img : (Units.val '' supercuspidalDualTwistParams ρ₁ ρ₂ hdeg).Finite :=
    (Polynomial.finite_setOfPred_isRoot hP0).subset hsub
  exact Set.Finite.of_finite_image hfin_img Units.val_injective.injOn
/-- Canonical supercuspidal Rankin–Selberg Euler polynomial
$P_{\rho_1, \rho_2}(X) = \prod_{\alpha \in S(\rho_1, \rho_2)} (1 - \alpha X)$
(JPSS 1983, Proposition 8.1). -/
noncomputable def supercuspidalEulerPoly
    (ρ₁ ρ₂ : ZelevinskyLanglands.SupercuspidalCentralRep F) (hdeg : ρ₁.deg = ρ₂.deg) : ℂ[X] :=
  ∏ α ∈ (finite_supercuspidalDualTwistParams ρ₁ ρ₂ hdeg).toFinset, (1 - C (α : ℂ) * X)
@[simp, grind =] theorem eval_zero_supercuspidalEulerPoly
    (ρ₁ ρ₂ : ZelevinskyLanglands.SupercuspidalCentralRep F) (hdeg : ρ₁.deg = ρ₂.deg) :
    (supercuspidalEulerPoly ρ₁ ρ₂ hdeg).eval 0 = 1 := by
  simp [supercuspidalEulerPoly, eval_prod]
private lemma isCoprime_one_sub_C_mul_X {a b : ℂ} (hne : a ≠ b) :
    IsCoprime (1 - C a * X) (1 - C b * X) := by
  have hsub : b - a ≠ 0 := sub_ne_zero.mpr hne.symm
  refine ⟨C (b * (b - a)⁻¹), C (-a * (b - a)⁻¹), ?_⟩
  rw [show C (b * (b - a)⁻¹) * (1 - C a * X) + C (-a * (b - a)⁻¹) * (1 - C b * X) =
      C ((b - a) * (b - a)⁻¹) by simp only [map_mul, map_sub, map_neg]; ring,
    mul_inv_cancel₀ hsub, map_one]
/-- **Central-Character Divisibility**: for any uniformizer $\varpi$,
$P_{\rho_1, \rho_2}(X) \mid 1 - \omega_{\rho_1}(\varpi I_n)\omega_{\rho_2}(\varpi I_n) X^n$. -/
theorem supercuspidalEulerPoly_dvd_central
    (ρ₁ ρ₂ : ZelevinskyLanglands.SupercuspidalCentralRep F) (hdeg : ρ₁.deg = ρ₂.deg)
    {ϖ : Fˣ} (hϖ : TauCeti.IsUniformizer (K := F) ϖ) :
    supercuspidalEulerPoly ρ₁ ρ₂ hdeg ∣
      1 - C ((ρ₁.centralChar ⟨ZelevinskyLanglands.scalarGL ρ₁.deg ϖ,
          ZelevinskyLanglands.scalarGL_mem_center _ _⟩ *
        ρ₂.centralChar ⟨ZelevinskyLanglands.scalarGL ρ₂.deg ϖ,
          ZelevinskyLanglands.scalarGL_mem_center _ _⟩ : ℂˣ) : ℂ) * X ^ (ρ₁.deg : ℕ) := by
  let c : ℂ := ((ρ₁.centralChar ⟨ZelevinskyLanglands.scalarGL ρ₁.deg ϖ,
      ZelevinskyLanglands.scalarGL_mem_center _ _⟩ *
    ρ₂.centralChar ⟨ZelevinskyLanglands.scalarGL ρ₂.deg ϖ,
      ZelevinskyLanglands.scalarGL_mem_center _ _⟩ : ℂˣ) : ℂ)
  refine Finset.prod_dvd_of_coprime
    (fun α _ β _ hne ↦ isCoprime_one_sub_C_mul_X (fun h ↦ hne (Units.ext h))) fun α hα ↦ ?_
  have hmem : α ∈ supercuspidalDualTwistParams ρ₁ ρ₂ hdeg :=
    (Set.Finite.mem_toFinset _).mp hα
  have hpow : (α : ℂ) ^ (ρ₁.deg : ℕ) = c := by
    simpa [c, Units.val_pow_eq_pow_val] using
      congrArg Units.val (pow_deg_eq_of_mem_supercuspidalDualTwistParams ρ₁ ρ₂ hdeg hϖ hmem)
  have hroot : (1 - C c * X ^ (ρ₁.deg : ℕ)).IsRoot ((α : ℂ)⁻¹) := by
    simp only [Polynomial.IsRoot, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X,
      inv_pow, ← hpow, mul_inv_cancel₀ (pow_ne_zero _ α.ne_zero), sub_self]
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  refine ⟨C (-(α : ℂ)⁻¹) * Q, ?_⟩
  rw [hQ, ← mul_assoc]
  congr 1
  rw [sub_mul, one_mul, mul_right_comm, ← map_mul, mul_neg, mul_inv_cancel₀ α.ne_zero]
  simp [sub_eq_add_neg, add_comm]
/-- Supercuspidal Rankin–Selberg fractional ideal attached to a pair of equal-degree
`SupercuspidalCentralRep F` representations (JPSS 1983, Proposition 8.1), generated by $\{1\}$
and $(1 - \alpha X)^{-1}$ over all $\alpha \in S(\rho_1, \rho_2)$. -/
noncomputable def supercuspidalFractionalIdeal
    (ρ₁ ρ₂ : ZelevinskyLanglands.SupercuspidalCentralRep F) (hdeg : ρ₁.deg = ρ₂.deg) :
    LaurentFractionalIdeal :=
  spanFractionalIdeal
    ({1} ∪ {f : RatFunc ℂ | ∃ α ∈ supercuspidalDualTwistParams ρ₁ ρ₂ hdeg,
      f = (toRF (1 - C (α : ℂ) * X))⁻¹})
    (Set.mem_union_left _ rfl)
    ⟨supercuspidalEulerPoly ρ₁ ρ₂ hdeg,
      fun h0 ↦ by
        have := congrArg (eval 0) h0; rw [eval_zero_supercuspidalEulerPoly] at this
        simp at this,
      fun f hf ↦ by
        rcases hf with rfl | ⟨α, hα, rfl⟩
        · rw [mul_one]; exact algebraMap_mem_laurentSubring _
        · have hmem : α ∈ (finite_supercuspidalDualTwistParams ρ₁ ρ₂ hdeg).toFinset :=
            (Set.Finite.mem_toFinset _).mpr hα
          obtain ⟨R, hR⟩ := Finset.dvd_prod_of_mem (fun β : ℂˣ ↦ 1 - C (β : ℂ) * X) hmem
          have hfac0 : toRF (1 - C (α : ℂ) * X) ≠ 0 := RatFunc.algebraMap_ne_zero fun h0 ↦ by
            have := congrArg (eval 0) h0; simp at this
          rw [show supercuspidalEulerPoly ρ₁ ρ₂ hdeg = (1 - C (α : ℂ) * X) * R from hR,
            map_mul, mul_comm (toRF (1 - C (α : ℂ) * X)), mul_assoc, mul_inv_cancel₀ hfac0,
            mul_one]
          exact algebraMap_mem_laurentSubring R⟩
theorem normalizedEulerPoly_supercuspidalFractionalIdeal
    (ρ₁ ρ₂ : ZelevinskyLanglands.SupercuspidalCentralRep F) (hdeg : ρ₁.deg = ρ₂.deg) :
    normalizedEulerPoly (supercuspidalFractionalIdeal ρ₁ ρ₂ hdeg) =
      supercuspidalEulerPoly ρ₁ ρ₂ hdeg := by
  have hQ0 : (supercuspidalEulerPoly ρ₁ ρ₂ hdeg).eval 0 = 1 :=
    eval_zero_supercuspidalEulerPoly ρ₁ ρ₂ hdeg
  refine eq_of_dvd_of_eval_zero_eq_one (eval_zero_normalizedEulerPoly _) hQ0 ?_ ?_
  · rw [supercuspidalFractionalIdeal, normalizedEulerPoly_span_dvd_iff _ _ hQ0]
    rintro f (rfl | ⟨α, hα, rfl⟩)
    · rw [mul_one]; exact algebraMap_mem_laurentSubring _
    · have hmem : α ∈ (finite_supercuspidalDualTwistParams ρ₁ ρ₂ hdeg).toFinset :=
        (Set.Finite.mem_toFinset _).mpr hα
      obtain ⟨R, hR⟩ := Finset.dvd_prod_of_mem (fun β : ℂˣ ↦ 1 - C (β : ℂ) * X) hmem
      have hfac0 : toRF (1 - C (α : ℂ) * X) ≠ 0 := RatFunc.algebraMap_ne_zero fun h0 ↦ by
        have := congrArg (eval 0) h0; simp at this
      rw [show supercuspidalEulerPoly ρ₁ ρ₂ hdeg = (1 - C (α : ℂ) * X) * R from hR,
        map_mul, mul_comm (toRF (1 - C (α : ℂ) * X)), mul_assoc, mul_inv_cancel₀ hfac0, mul_one]
      exact algebraMap_mem_laurentSubring R
  · refine Finset.prod_dvd_of_coprime
      (fun α _ β _ hne ↦ isCoprime_one_sub_C_mul_X (fun h ↦ hne (Units.ext h))) fun α hα ↦ ?_
    have hmem : α ∈ supercuspidalDualTwistParams ρ₁ ρ₂ hdeg :=
      (Set.Finite.mem_toFinset _).mp hα
    refine dvd_of_div_mem_laurentSubring
      (by simp : ((1 - C (α : ℂ) * X : ℂ[X]).eval 0) ≠ 0) ?_
    have hrfl : normalizedEulerPoly (supercuspidalFractionalIdeal ρ₁ ρ₂ hdeg) ∣
        normalizedEulerPoly (supercuspidalFractionalIdeal ρ₁ ρ₂ hdeg) := dvd_rfl
    conv_lhs at hrfl => rw [supercuspidalFractionalIdeal]
    rw [normalizedEulerPoly_span_dvd_iff _ _ (eval_zero_normalizedEulerPoly _)] at hrfl
    have hmul := hrfl _ (Set.mem_union_right _ ⟨α, hmem, rfl⟩)
    rwa [← div_eq_mul_inv] at hmul
/-- **Supercuspidal Pole Characterization at $s = 0$ (JPSS 1983, Proposition 8.1)**:
for equal-degree smooth irreducible supercuspidal representations $\rho_1, \rho_2$ of
$\mathrm{GL}_n(F)$, the Euler polynomial $P_{\rho_1, \rho_2}(q^{-s})$ vanishes at $s = 0$ if and
only if $\rho_1^\vee \cong \rho_2$. -/
theorem supercuspidal_pole_at_zero_iff
    (ρ₁ ρ₂ : ZelevinskyLanglands.SupercuspidalCentralRep F) (hdeg : ρ₁.deg = ρ₂.deg) :
    (normalizedEulerPoly (supercuspidalFractionalIdeal ρ₁ ρ₂ hdeg)).eval
        ((Nat.card 𝓀[F] : ℂ) ^ (-(0 : ℂ))) = 0 ↔
      Nonempty (Representation.Equiv ρ₁.rep.smoothDual
        (ρ₂.rep.comp (PaperLib.ZelevinskyLanglands.glCastEquiv
          (congrArg PNat.val hdeg)).toMonoidHom)) := by
  rw [normalizedEulerPoly_supercuspidalFractionalIdeal, neg_zero, Complex.cpow_zero,
    supercuspidalEulerPoly, eval_prod, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨α, hα, h0⟩
    simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_one, sub_eq_zero] at h0
    have hα1 : α = 1 := Units.ext h0.symm
    have hmem := (Set.Finite.mem_toFinset _).mp hα
    rwa [supercuspidalDualTwistParams, Set.mem_ofPred_eq, hα1, unramifiedTwistRep_one] at hmem
  · intro heq
    have hmem : (1 : ℂˣ) ∈ supercuspidalDualTwistParams ρ₁ ρ₂ hdeg := by
      rwa [supercuspidalDualTwistParams, Set.mem_ofPred_eq, unramifiedTwistRep_one]
    exact ⟨1, (Set.Finite.mem_toFinset _).mpr hmem, by simp⟩
/-- One-dimensional representation of $\mathrm{GL}_1(F)$ on `ULift.{u} ℂ` attached to a smooth
multiplicative character $\chi$ of $F^\times$. -/
@[expose] noncomputable def gl1CharRep (χ : SmoothMulChar F) :
    Representation ℂ (GL (Fin 1) F) (ULift.{u} ℂ) where
  toFun g :=
    ((χ.toMonoidHom (PaperLib.ZelevinskyLanglands.gl1MulEquivUnits F g) : ℂˣ) : ℂ) • LinearMap.id
  map_one' := by ext ⟨z⟩; simp
  map_mul' g₁ g₂ := LinearMap.ext fun ⟨z⟩ ↦ by
    apply ULift.ext
    simp only [LinearMap.smul_apply, LinearMap.id_apply, map_mul, Units.val_mul,
      mul_apply_eq_comp, map_smul, ULift.smul_down, smul_eq_mul]
    ring
omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
@[simp, grind =] theorem gl1CharRep_apply (χ : SmoothMulChar F) (g : GL (Fin 1) F)
    (v : ULift.{u} ℂ) :
    gl1CharRep χ g v =
      ((χ.toMonoidHom (PaperLib.ZelevinskyLanglands.gl1MulEquivUnits F g) : ℂˣ) : ℂ) • v := rfl
/-- Realization of a smooth multiplicative character $\chi$ of $F^\times$ as a degree-$1$
`ZelevinskyLanglands.SupercuspidalCentralRep F` on `ULift.{u} ℂ`. -/
@[expose] noncomputable def gl1SupercuspidalRep (χ : SmoothMulChar F) :
    ZelevinskyLanglands.SupercuspidalCentralRep F :=
  let χGL : GL (Fin 1) F →* ℂˣ :=
    χ.toMonoidHom.comp (PaperLib.ZelevinskyLanglands.gl1MulEquivUnits F).toMonoidHom
  let χC : GL (Fin 1) F →* ℂ := (Units.coeHom ℂ).comp χGL
  let eqC : (gl1CharRep χ).Equiv (PaperLib.ZelevinskyLanglands.charRep χC) :=
    { toLinearEquiv := ULift.moduleEquiv
      isIntertwining' := fun g ↦ LinearMap.ext fun ⟨z⟩ ↦ by
        simp [gl1CharRep_apply, PaperLib.ZelevinskyLanglands.charRep_apply, χC, χGL] }
  have hsmooth : (gl1CharRep χ).IsSmooth := by
    rw [Representation.isSmooth_iff]
    intro ⟨z⟩
    have hcont : Continuous (PaperLib.ZelevinskyLanglands.gl1MulEquivUnits F) := by
      refine Units.continuous_iff.mpr ⟨?_, ?_⟩
      · exact (continuous_apply (0 : Fin 1)).comp
          ((continuous_apply (0 : Fin 1)).comp
            (Units.continuous_val (M := Matrix (Fin 1) (Fin 1) F)))
      · have hinv : ∀ g : GL (Fin 1) F,
            ((PaperLib.ZelevinskyLanglands.gl1MulEquivUnits F g)⁻¹ : Fˣ).val = g.inv 0 0 :=
            fun g ↦ by
          have h1 : g.val 0 0 * g.inv 0 0 = 1 := by
            have hmul : (g.val * g.inv) 0 0 = 1 := by rw [g.val_inv]; rfl
            simpa [Matrix.mul_apply, Fintype.sum_unique] using hmul
          have hne : g.val 0 0 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at h1; exact zero_ne_one h1
          have hcoe : (PaperLib.ZelevinskyLanglands.gl1MulEquivUnits F g : F) = g.val 0 0 :=
            PaperLib.ZelevinskyLanglands.gl1MulEquivUnits_apply g
          have hmul2 : (PaperLib.ZelevinskyLanglands.gl1MulEquivUnits F g : F) *
              ((PaperLib.ZelevinskyLanglands.gl1MulEquivUnits F g)⁻¹ : Fˣ).val = 1 := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          rw [hcoe] at hmul2
          exact mul_left_cancel₀ hne (hmul2.trans h1.symm)
        exact ((continuous_apply (0 : Fin 1)).comp
          ((continuous_apply (0 : Fin 1)).comp
            (Units.continuous_coe_inv (M := Matrix (Fin 1) (Fin 1) F)))).congr
          fun g ↦ (hinv g).symm
    have hopen : IsOpen (χGL.ker : Set (GL (Fin 1) F)) := χ.isOpen_ker.preimage hcont
    refine ⟨⟨χGL.ker, hopen⟩, fun g hg ↦ ?_⟩
    have hg1 : χGL g = 1 := hg
    rw [gl1CharRep_apply]
    change (χGL g : ℂ) • (⟨z⟩ : ULift.{u} ℂ) = ⟨z⟩
    rw [hg1, Units.val_one, one_smul]
  { deg := 1
    Carrier := ULift.{u} ℂ
    addCommGroup := inferInstance
    module := inferInstance
    rep := gl1CharRep χ
    isSmooth := hsmooth
    isIrreducible :=
      eqC.symm.isIrreducible (PaperLib.ZelevinskyLanglands.isIrreducible_charRep χC)
    isSupercuspidal := PaperLib.ZelevinskyLanglands.isSupercuspidal_gl1_of_isSmooth hsmooth
    centralChar := χGL.comp (Subgroup.center (GL (Fin 1) F)).subtype
    central_act := fun _ _ ↦ rfl }
/-- Degree of `gl1SupercuspidalRep χ` is $1$. -/
@[simp, grind =] theorem gl1SupercuspidalRep_deg (χ : SmoothMulChar F) :
    (gl1SupercuspidalRep χ).deg = 1 := rfl
/-- Duality equivalence for `gl1SupercuspidalRep`:
`ρ(χ₁)∨ ≅ ρ(χ₂)` holds if and only if `χ₂ = χ₁⁻¹`. -/
theorem gl1SupercuspidalRep_smoothDual_equiv_iff (χ₁ χ₂ : SmoothMulChar F) :
    Nonempty (Representation.Equiv (gl1SupercuspidalRep χ₁).rep.smoothDual
        ((gl1SupercuspidalRep χ₂).rep.comp
          (PaperLib.ZelevinskyLanglands.glCastEquiv (rfl : (1 : ℕ) = 1)).toMonoidHom)) ↔
      χ₂ = χ₁.inv := by
  change Nonempty (Representation.Equiv (gl1CharRep χ₁).smoothDual
      ((gl1CharRep χ₂).comp (PaperLib.ZelevinskyLanglands.glCastEquiv
        (rfl : (1 : ℕ) = 1)).toMonoidHom)) ↔ _
  have hcast : ∀ g : GL (Fin 1) F,
      PaperLib.ZelevinskyLanglands.glCastEquiv (rfl : (1 : ℕ) = 1) g = g :=
    PaperLib.ZelevinskyLanglands.glCastEquiv_rfl rfl
  constructor
  · rintro ⟨e⟩
    have hhom : χ₂.toMonoidHom = χ₁.inv.toMonoidHom := by
      ext u
      let g : GL (Fin 1) F := (PaperLib.ZelevinskyLanglands.gl1MulEquivUnits F).symm u
      have hgl1 : PaperLib.ZelevinskyLanglands.gl1MulEquivUnits F g = u :=
        (PaperLib.ZelevinskyLanglands.gl1MulEquivUnits F).apply_symm_apply u
      let v : ULift.{u} ℂ := ULift.up 1
      have hv : v ≠ 0 := fun h0 ↦ one_ne_zero (congrArg ULift.down h0)
      let φ := e.toLinearEquiv.symm v
      have hdual : (gl1CharRep χ₁).smoothDual g φ = (χ₁.toMonoidHom u : ℂ)⁻¹ • φ := by
        apply Subtype.ext; ext w
        rw [Representation.smoothDual_apply_apply, gl1CharRep_apply, map_inv, hgl1, map_inv,
          Units.val_inv_eq_inv_val, map_smul]; rfl
      have hint := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap g φ
      have heφ : e.toIntertwiningMap φ = v := e.toLinearEquiv.apply_symm_apply v
      change e.toIntertwiningMap ((gl1CharRep χ₁).smoothDual g φ) =
        gl1CharRep χ₂ (PaperLib.ZelevinskyLanglands.glCastEquiv rfl g) (e.toIntertwiningMap φ)
          at hint
      rw [hdual, map_smul, heφ, hcast, gl1CharRep_apply, hgl1] at hint
      have hsc := smul_left_injective ℂ hv hint
      rw [← hsc]; exact (Units.val_inv_eq_inv_val (χ₁.toMonoidHom u)).symm
    cases χ₂; congr 1
  · rintro rfl
    let ev1 : (gl1CharRep χ₁).dual.smoothSubmodule →ₗ[ℂ] ULift.{u} ℂ :=
      { toFun := fun φ ↦ ULift.up (φ.1 (ULift.up 1))
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let baseDual : Module.Dual ℂ (ULift.{u} ℂ) := (ULift.moduleEquiv (R := ℂ) (M := ℂ)).toLinearMap
    have hsm : ∀ c : ℂ, (c • baseDual) ∈ (gl1CharRep χ₁).dual.smoothSubmodule := by
      intro c
      rw [Representation.mem_smoothSubmodule_iff]
      obtain ⟨U, hU⟩ := (Representation.isSmooth_iff.mp (gl1SupercuspidalRep χ₁).isSmooth)
        (ULift.up 1)
      refine ⟨U, fun g hg ↦ ?_⟩
      ext ⟨z⟩
      change (c • baseDual) (gl1CharRep χ₁ g⁻¹ ⟨z⟩) = c * z
      have hgi : g⁻¹ ∈ U := U.inv_mem hg
      have h1 := hU g⁻¹ hgi
      have hsc :
          ((χ₁.toMonoidHom
            (PaperLib.ZelevinskyLanglands.gl1MulEquivUnits F g⁻¹) : ℂ) * 1) = 1 :=
        congrArg ULift.down h1
      rw [mul_one] at hsc
      change c *
          ((χ₁.toMonoidHom
            (PaperLib.ZelevinskyLanglands.gl1MulEquivUnits F g⁻¹) : ℂ) * z) = c * z
      rw [hsc, one_mul]
    let inv1 : ULift.{u} ℂ →ₗ[ℂ] (gl1CharRep χ₁).dual.smoothSubmodule :=
      { toFun := fun ⟨c⟩ ↦ ⟨c • baseDual, hsm c⟩
        map_add' := fun ⟨a⟩ ⟨b⟩ ↦ Subtype.ext (add_smul a b baseDual)
        map_smul' := fun a ⟨b⟩ ↦ Subtype.ext (mul_smul a b baseDual) }
    have hli : Function.LeftInverse inv1 ev1 := fun φ ↦ Subtype.ext <| by
      ext ⟨z⟩
      change (φ.1 (ULift.up 1)) * z = φ.1 ⟨z⟩
      rw [show (⟨z⟩ : ULift.{u} ℂ) = z • ULift.up 1 by apply ULift.ext; simp, map_smul,
        smul_eq_mul, mul_comm]
    have hri : Function.RightInverse inv1 ev1 := fun ⟨c⟩ ↦ by
      apply ULift.ext; change c * 1 = c; exact mul_one c
    refine ⟨{ toLinearEquiv := LinearEquiv.ofLinearMap ev1 inv1
                (LinearMap.ext fun x ↦ hri x) (LinearMap.ext fun x ↦ hli x)
              isIntertwining' := fun g ↦ LinearMap.ext fun φ ↦ ?_ }⟩
    apply ULift.ext
    change φ.1 (gl1CharRep χ₁ g⁻¹ (ULift.up 1)) =
      (χ₁.inv.toMonoidHom
          (PaperLib.ZelevinskyLanglands.gl1MulEquivUnits F
            (PaperLib.ZelevinskyLanglands.glCastEquiv rfl g)) : ℂ) *
        φ.1 (ULift.up 1)
    rw [hcast, gl1CharRep_apply, map_inv, map_inv, Units.val_inv_eq_inv_val, map_smul, smul_eq_mul]
    congr 1
    exact (Units.val_inv_eq_inv_val _).symm
/-- **Tempered / Generic Holomorphy on $\mathrm{Re}(s) > 0$**:
if every generator $t \in T$ satisfies $t.\mathrm{char}.\mathrm{abscissa} \le 0$,
then $P_I(q^{-s}) \neq 0$ and $L(s, I) \neq 0$ for all $\mathrm{Re}(s) > 0$. -/
theorem tempered_localLFactor_holomorphic_rightHalfPlane
    (T : Finset (FiniteFuncTerm F)) (hT : ∀ t ∈ T, t.char.abscissa ≤ 0)
    (I : LaurentFractionalIdeal)
    (hI :
      let S : Set (RatFunc ℂ) := {1} ∪ (fun t : FiniteFuncTerm F ↦ mellinRatFunc t) '' (T : Set _)
      ∃ (h1 : (1 : RatFunc ℂ) ∈ S)
        (hD : ∃ D : ℂ[X], D ≠ 0 ∧ ∀ f ∈ S, algebraMap ℂ[X] (RatFunc ℂ) D * f ∈ laurentSubring),
        I ≤ spanFractionalIdeal S h1 hD)
    {s : ℂ} (hs : 0 < s.re) :
    (normalizedEulerPoly I).eval ((Nat.card 𝓀[F] : ℂ) ^ (-s)) ≠ 0 ∧
      localLFactor (Nat.card 𝓀[F] : ℝ) I s ≠ 0 := by
  classical
  obtain ⟨h1, hD, hle⟩ := hI
  let fac : FiniteFuncTerm F → ℂ[X] := fun t ↦
    if t.char.IsUnramified then (1 - C (t.char.frobParam : ℂ) * X) ^ (t.deg + 1) else 1
  let Q : ℂ[X] := ∏ t ∈ T, fac t
  have hQ0 : Q.eval 0 = 1 := by
    simp only [Q, eval_prod]; exact Finset.prod_eq_one fun t _ ↦ by dsimp [fac]; split_ifs <;> simp
  have hQ_dvd : normalizedEulerPoly
      (spanFractionalIdeal ({1} ∪ (fun t : FiniteFuncTerm F ↦ mellinRatFunc t) '' (T : Set _))
        h1 hD) ∣ Q := by
    rw [normalizedEulerPoly_span_dvd_iff _ _ hQ0]
    rintro f (rfl | ⟨t, ht, rfl⟩)
    · rw [mul_one]; exact algebraMap_mem_laurentSubring Q
    · dsimp only; by_cases hu : t.char.IsUnramified
      · rw [mellinRatFunc_of_isUnramified hu]
        obtain ⟨p, hp⟩ := shiftedEulerRatFunc_mul_denom_mem_poly t.deg t.cutoff
          t.char.frobParam.ne_zero
        obtain ⟨R, hR⟩ : (1 - C (t.char.frobParam : ℂ) * X) ^ (t.deg + 1) ∣ Q := by
          simpa only [fac, hu, ↓reduceIte] using Finset.dvd_prod_of_mem fac ht
        have hstep : toRF ((1 - C (t.char.frobParam : ℂ) * X) ^ (t.deg + 1)) *
            shiftedEulerRatFunc t.deg t.cutoff (t.char.frobParam : ℂ) ∈ laurentSubring := by
          rw [← mul_X_zpow_mem_laurentSubring_iff (t.cutoff.toNat : ℤ), zpow_natCast,
            ← RatFunc.algebraMap_X, ← map_pow, ← mul_assoc, ← map_mul, hp]
          exact algebraMap_mem_laurentSubring p
        rw [hR, map_mul, show toRF ((1 - C (t.char.frobParam : ℂ) * X) ^ (t.deg + 1)) * toRF R *
            (rC t.coeff * shiftedEulerRatFunc t.deg t.cutoff (t.char.frobParam : ℂ)) =
            (toRF R * rC t.coeff) * (toRF ((1 - C (t.char.frobParam : ℂ) * X) ^ (t.deg + 1)) *
              shiftedEulerRatFunc t.deg t.cutoff (t.char.frobParam : ℂ)) by ring]
        exact laurentSubring.mul_mem (laurentSubring.mul_mem
          (algebraMap_mem_laurentSubring R) (ratFuncC_mem_laurentSubring t.coeff)) hstep
      · rw [mellinRatFunc_of_not_isUnramified hu, mul_zero]; exact laurentSubring.zero_mem
  have hq_gt : (1 : ℝ) < (Nat.card 𝓀[F] : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := 𝓀[F]))
  have hroots : ∀ ρ : ℂ, (normalizedEulerPoly I).eval ρ = 0 → 1 ≤ ‖ρ‖ := fun ρ hρ ↦ by
    obtain ⟨S, hS⟩ := (normalizedEulerPoly_dvd_of_le hle).trans hQ_dvd
    have hQρ : Q.eval ρ = 0 := by rw [hS, eval_mul, hρ, zero_mul]
    rw [eval_prod, Finset.prod_eq_zero_iff] at hQρ; obtain ⟨t, ht, ht0⟩ := hQρ
    by_cases hu : t.char.IsUnramified
    · simp only [fac, hu, ↓reduceIte, eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X,
        pow_eq_zero_iff'] at ht0
      have hnorm : ‖(t.char.frobParam : ℂ)‖ * ‖ρ‖ = 1 := by
        rw [← norm_mul, (sub_eq_zero.mp ht0.1).symm, norm_one]
      have hα_le : ‖(t.char.frobParam : ℂ)‖ ≤ 1 := by
        have hϖ := SmoothMulChar.normalizedValuation_uniformizer F
        rw [hu.frobParam_eq_eval_of_uniformizer hϖ, SmoothMulChar.norm_eval_eq_rpow_abscissa,
          TauCeti.normalizedAbsoluteValue_coe, hϖ, toAdd_ofAdd,
          show (((Nat.card 𝓀[F] : ℚ≥0) ^ (-(1 : ℤ)) : ℚ≥0) : ℝ) = (Nat.card 𝓀[F] : ℝ)⁻¹ by
            push_cast; rw [zpow_neg_one], Real.inv_rpow (lt_trans zero_lt_one hq_gt).le,
          ← Real.rpow_neg (lt_trans zero_lt_one hq_gt).le, neg_neg]
        exact Real.rpow_le_one_of_one_le_of_nonpos hq_gt.le (hT t ht)
      nlinarith [norm_nonneg ρ]
    · simp only [fac, hu, ↓reduceIte, eval_one] at ht0; exact absurd ht0 one_ne_zero
  have hne := eval_normalizedEulerPoly_ne_zero_of_roots_ge_one hq_gt I hroots hs
  exact ⟨by simpa using hne, by rw [localLFactor_def]; exact inv_ne_zero (by simpa using hne)⟩
end LocalFieldAnalytic

/-- Non-vacuity witness over $\mathbb{Q}_2$ using genuine `SupercuspidalCentralRep ℚ_[2]`
representations (both dual and non-dual pairs). -/
theorem exists_jpss_local_fe_witness_padic :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let q : ℂ := (Nat.card 𝓀[ℚ_[2]] : ℂ)
    let hq : q ≠ 0 := Nat.cast_ne_zero.mpr (Finite.card_pos (α := 𝓀[ℚ_[2]])).ne'
    let χ : SmoothMulChar ℚ_[2] := SmoothMulChar.one ℚ_[2]
    let χ₂ : SmoothMulChar ℚ_[2] := SmoothMulChar.unramifiedOfVal ℚ_[2] (Units.mk0 2 two_ne_zero)
    let ρ₁ := gl1SupercuspidalRep χ
    let ρ₂ := gl1SupercuspidalRep χ₂
    SatisfiesLocalFunctionalEquation q hq
      (tateFractionalIdeal χ) (tateFractionalIdeal χ.inv) 1 (tateGammaRatFunc ℚ_[2] χ 0) ∧
    jpssEpsilonRatFunc q hq (tateFractionalIdeal χ) (tateFractionalIdeal χ.inv)
      (tateGammaRatFunc ℚ_[2] χ 0) = 1 ∧
    (normalizedEulerPoly (supercuspidalFractionalIdeal ρ₁ ρ₁ rfl)).eval (q ^ (-(0 : ℂ))) = 0 ∧
    (normalizedEulerPoly (supercuspidalFractionalIdeal ρ₁ ρ₂ rfl)).eval (q ^ (-(0 : ℂ))) ≠ 0 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; dsimp only
  let χ : SmoothMulChar ℚ_[2] := SmoothMulChar.one ℚ_[2]
  let χ₂ : SmoothMulChar ℚ_[2] := SmoothMulChar.unramifiedOfVal ℚ_[2] (Units.mk0 2 two_ne_zero)
  have hχ : χ.IsUnramified := SmoothMulChar.isUnramified_one
  have hT := tateLocalFunctionalEquation hχ 0
  have h1inv : χ = χ.inv := by
    change (⟨1, _⟩ : SmoothMulChar ℚ_[2]) = ⟨1⁻¹, _⟩
    congr 1
  have h2ne : χ₂ ≠ χ.inv := fun heq ↦ by
    have hfr := congrArg (fun c : SmoothMulChar ℚ_[2] ↦ (c.frobParam : ℂ)) heq
    have h2v : (χ₂.frobParam : ℂ) = 2 := by
      simp [χ₂, SmoothMulChar.frobParam_unramifiedOfVal]
    have h1v : (χ.inv.frobParam : ℂ) = 1 := by
      rw [← h1inv]; simp [χ, SmoothMulChar.frobParam_one]
    rw [h2v, h1v] at hfr; norm_num at hfr
  refine ⟨hT.2.1, by simpa using hT.2.2,
    (supercuspidal_pole_at_zero_iff (gl1SupercuspidalRep χ) (gl1SupercuspidalRep χ) rfl).mpr
      ((gl1SupercuspidalRep_smoothDual_equiv_iff χ χ).mpr h1inv),
    fun h0 ↦ h2ne ((gl1SupercuspidalRep_smoothDual_equiv_iff χ χ₂).mp
      ((supercuspidal_pole_at_zero_iff (gl1SupercuspidalRep χ) (gl1SupercuspidalRep χ₂) rfl).mp
        h0))⟩
end MultiplicativityAndAnalyticConsequences

end PaperLib.LocalRankinSelberg

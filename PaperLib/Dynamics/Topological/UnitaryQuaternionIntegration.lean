module

public import PaperLib.Dynamics.Topological.SO3Triples
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid

/-!
# Symmetric-Power Integration of $\mathfrak{so}(3)$-Triples

Explicit integration of skew-adjoint $\mathfrak{so}(3)$-triples $(e_1, e_2, e_3)$ on a
finite-dimensional complex Hilbert space $V$ to continuous unitary homomorphisms
$\psi \colon \mathcal{U}(\mathbb{H}) \to \mathcal{U}(V)$ via the symmetric-power representations
$\mathrm{Sym}^m(\mathbb{C}^2)$ of $\mathrm{SU}(2) \simeq \mathcal{U}(\mathbb{H})$.

All results in this module are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Dynamics.Topological.quatToMat`

## Main results

- `PaperLib.Dynamics.Topological.exists_hom_unitaryQuaternion_of_isSO3Triple`

## References

- B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, 2nd ed., Graduate Texts in
  Mathematics **222**, Springer, 2015, Chapters 4--6, DOI: `10.1007/978-3-319-13467-3`.
- K. H. Hofmann and S. A. Morris, *The Structure of Compact Groups*, 4th ed., de Gruyter Studies
  in Mathematics **25**, De Gruyter, 2020, Chapters 6 and 9, DOI: `10.1515/9783110695991`.
-/

public section

open Filter Function Set Topology NormedSpace
open scoped BigOperators ComplexConjugate InnerProductSpace Matrix Real

namespace PaperLib.Dynamics.Topological

/-! ### Section 1: Symmetric-Power Integration of $\mathfrak{so}(3)$-Triples -/

section Integration

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [CompleteSpace V]

/-- The standard $\mathbb{R}$-algebra embedding $\mathbb{H} \hookrightarrow M_2(\mathbb{C})$. -/
def quatToMat (q : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(q.re : ℂ) + (q.imI : ℂ) * Complex.I, (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I;
     -((q.imJ : ℂ) - (q.imK : ℂ) * Complex.I), (q.re : ℂ) - (q.imI : ℂ) * Complex.I]

lemma quatToMat_one : quatToMat 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatToMat]

lemma quatToMat_mul (p q : Quaternion ℝ) :
    quatToMat (p * q) = quatToMat p * quatToMat q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatToMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring

lemma quatToMat_add (p q : Quaternion ℝ) :
    quatToMat (p + q) = quatToMat p + quatToMat q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatToMat] <;> ring

lemma quatToMat_smul (c : ℝ) (q : Quaternion ℝ) :
    quatToMat (c • q) = (c : ℂ) • quatToMat q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatToMat] <;> ring

lemma quatToMat_star (q : Quaternion ℝ) :
    quatToMat (star q) = (quatToMat q)ᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatToMat, Matrix.conjTranspose_apply, Complex.conj_ofReal] <;> ring

lemma quatToMat_injective : Function.Injective quatToMat := by
  intro p q h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
  simp only [quatToMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
  have hre : p.re = q.re := by simpa using congrArg Complex.re h00
  have himI : p.imI = q.imI := by simpa using congrArg Complex.im h00
  have himJ : p.imJ = q.imJ := by simpa using congrArg Complex.re h01
  have himK : p.imK = q.imK := by simpa using congrArg Complex.im h01
  ext <;> assumption

private lemma continuous_quatToMat : Continuous quatToMat := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  let L : Quaternion ℝ →ₗ[ℝ] ℂ :=
    { toFun := fun q ↦ quatToMat q i j
      map_add' := fun p q ↦ by simp [quatToMat_add]
      map_smul' := fun c q ↦ by simp [quatToMat_smul, Complex.real_smul] }
  exact LinearMap.continuous_of_finiteDimensional L

lemma hasDerivAt_exp_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (v : 𝔸) :
    HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • v)) v 0 := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have hsmul : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h1 : HasFDerivAt (NormedSpace.exp (𝔸 := 𝔸)) (1 : 𝔸 →L[ℝ] 𝔸) ((0 : ℝ) • v) := by
    rw [zero_smul]
    exact (hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := 𝔸)).hasFDerivAt
  have hc := h1.comp_hasDerivAt (0 : ℝ) hsmul
  exact hc

private lemma hasDerivAt_quatToMat_exp (v : Quaternion ℝ) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ ↦ quatToMat (NormedSpace.exp (t • v)) i j)
      (quatToMat v i j) 0 := by
  let L : Quaternion ℝ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun q ↦ quatToMat q i j
        map_add' := fun p q ↦ by simp [quatToMat_add]
        map_smul' := fun c q ↦ by simp [quatToMat_smul, Complex.real_smul] }
  exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_smul v)

private noncomputable def symAct (M : Matrix (Fin 2) (Fin 2) ℂ) :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval fun i : Fin 2 ↦
    match i with
    | 0 => M 0 0 • MvPolynomial.X 0 + M 1 0 • MvPolynomial.X 1
    | 1 => M 0 1 • MvPolynomial.X 0 + M 1 1 • MvPolynomial.X 1

private lemma symAct_one : symAct 1 = AlgHom.id ℂ (MvPolynomial (Fin 2) ℂ) := by
  apply MvPolynomial.algHom_ext
  intro i; fin_cases i <;> simp [symAct]

private lemma symAct_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    symAct (M * N) = (symAct M).comp (symAct N) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;>
    simp [symAct, Matrix.mul_apply, Fin.sum_univ_two, Algebra.smul_def] <;> ring

private noncomputable def monoExp (m : ℕ) (j : Fin (m + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (m - j.1) + Finsupp.single 1 j.1

private lemma monoExp_injective (m : ℕ) : Function.Injective (monoExp m) := by
  intro i j h
  have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
  have h2 : i.1 = j.1 := by
    simpa [monoExp, Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)] using h1
  exact Fin.ext h2

private noncomputable def symBasisPoly (m : ℕ) (k : Fin (m + 1)) : MvPolynomial (Fin 2) ℂ :=
  (((m - k.1).factorial : ℂ)⁻¹) • (MvPolynomial.X 0 ^ (m - k.1) * MvPolynomial.X 1 ^ k.1)

private lemma coeff_monoExp_symBasisPoly (m : ℕ) (j k : Fin (m + 1)) :
    (symBasisPoly m k).coeff (monoExp m j) =
      if j = k then (((m - k.1).factorial : ℂ)⁻¹) else 0 := by
  have hmon : MvPolynomial.X (R := ℂ) (0 : Fin 2) ^ (m - k.1) *
      MvPolynomial.X (R := ℂ) (1 : Fin 2) ^ k.1 =
      MvPolynomial.monomial (monoExp m k) (1 : ℂ) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one, monoExp]
  rw [symBasisPoly, hmon, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (monoExp_injective m h1).symm h2
  · exact absurd (congrArg (monoExp m) h2.symm) h1
  · simp

private noncomputable def symmPowMat (m : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  fun j k ↦
    ((m - j.1).factorial : ℂ) *
      (symAct M (symBasisPoly m k)).coeff (monoExp m j)

private lemma symAct_symBasisPoly_expand (m : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (k : Fin (m + 1)) :
    symAct M (symBasisPoly m k) =
      (((m - k.1).factorial : ℂ)⁻¹) •
        ∑ p ∈ Finset.range (m - k.1 + 1), ∑ q ∈ Finset.range (k.1 + 1),
          (((m - k.1).choose p : ℂ) * (k.1.choose q : ℂ) *
            M 0 0 ^ p * M 1 0 ^ (m - k.1 - p) * M 0 1 ^ q * M 1 1 ^ (k.1 - q)) •
          MvPolynomial.monomial
            (Finsupp.single 0 (p + q) + Finsupp.single 1 ((m - k.1 - p) + (k.1 - q))) (1 : ℂ) := by
  have h0 : symAct M (symBasisPoly m k) =
      (((m - k.1).factorial : ℂ)⁻¹) •
        ((M 0 0 • MvPolynomial.X 0 + M 1 0 • MvPolynomial.X 1) ^ (m - k.1) *
         (M 0 1 • MvPolynomial.X 0 + M 1 1 • MvPolynomial.X 1) ^ k.1) := by
    simp [symBasisPoly, symAct]
  rw [h0, add_pow, add_pow, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have hexp_eq :
      Finsupp.single (0 : Fin 2) p + Finsupp.single (1 : Fin 2) (m - k.1 - p) +
        (Finsupp.single (0 : Fin 2) q + Finsupp.single (1 : Fin 2) (k.1 - q)) =
      Finsupp.single (0 : Fin 2) (p + q) +
        Finsupp.single (1 : Fin 2) ((m - k.1 - p) + (k.1 - q)) := by
    ext i; fin_cases i <;> simp
  rw [smul_pow, smul_pow, smul_pow, smul_pow]
  simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.X_pow_eq_monomial]
  have h1 : MvPolynomial.C (M 0 0 ^ p) * MvPolynomial.monomial (Finsupp.single 0 p) (1 : ℂ) *
      (MvPolynomial.C (M 1 0 ^ (m - k.1 - p)) *
        MvPolynomial.monomial (Finsupp.single 1 (m - k.1 - p)) (1 : ℂ)) *
      ((m - k.1).choose p : MvPolynomial (Fin 2) ℂ) *
      (MvPolynomial.C (M 0 1 ^ q) * MvPolynomial.monomial (Finsupp.single 0 q) (1 : ℂ) *
        (MvPolynomial.C (M 1 1 ^ (k.1 - q)) *
          MvPolynomial.monomial (Finsupp.single 1 (k.1 - q)) (1 : ℂ)) *
        (k.1.choose q : MvPolynomial (Fin 2) ℂ)) =
      (MvPolynomial.C (((m - k.1).choose p : ℂ) * (k.1.choose q : ℂ) *
          M 0 0 ^ p * M 1 0 ^ (m - k.1 - p) * M 0 1 ^ q * M 1 1 ^ (k.1 - q))) *
      ((MvPolynomial.monomial (Finsupp.single 0 p) (1 : ℂ) *
        MvPolynomial.monomial (Finsupp.single 1 (m - k.1 - p)) (1 : ℂ)) *
       (MvPolynomial.monomial (Finsupp.single 0 q) (1 : ℂ) *
        MvPolynomial.monomial (Finsupp.single 1 (k.1 - q)) (1 : ℂ))) := by
    simp only [map_mul, map_pow, map_natCast]; ring
  rw [h1, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, hexp_eq]
  simp only [mul_one]

private lemma symAct_symBasisPoly_eq_sum (m : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (k : Fin (m + 1)) :
    symAct M (symBasisPoly m k) =
      ∑ j : Fin (m + 1), symmPowMat m M j k • symBasisPoly m j := by
  have hexp : ∃ c : Fin (m + 1) → ℂ,
      symAct M (symBasisPoly m k) = ∑ j : Fin (m + 1), c j • symBasisPoly m j := by
    let S := Submodule.span ℂ (Set.range (symBasisPoly m))
    have hmem : symAct M (symBasisPoly m k) ∈ S := by
      rw [symAct_symBasisPoly_expand]
      refine S.smul_mem _ (Submodule.sum_mem S fun p hp ↦ Submodule.sum_mem S fun q hq ↦ ?_)
      rw [Finset.mem_range] at hp hq
      have hp_le : p ≤ m - k.1 := Nat.lt_succ_iff.mp hp
      have hq_le : q ≤ k.1 := Nat.lt_succ_iff.mp hq
      let j : Fin (m + 1) := ⟨m - (p + q), by omega⟩
      have hexp_j : Finsupp.single (0 : Fin 2) (p + q) +
          Finsupp.single (1 : Fin 2) ((m - k.1 - p) + (k.1 - q)) = monoExp m j := by
        ext i; fin_cases i <;> simp [monoExp, j] <;> omega
      have hmon_j : MvPolynomial.monomial (monoExp m j) (1 : ℂ) =
          ((m - j.1).factorial : ℂ) • symBasisPoly m j := by
        have hfac_ne : ((m - j.1).factorial : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [symBasisPoly, smul_smul, mul_inv_cancel₀ hfac_ne, one_smul,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one, monoExp]
      rw [hexp_j, hmon_j, smul_smul]
      exact S.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, hc.symm⟩
  obtain ⟨c, hc⟩ := hexp
  have hc_eq : ∀ j : Fin (m + 1), c j = symmPowMat m M j k := by
    intro j
    have hcoeff : (symAct M (symBasisPoly m k)).coeff (monoExp m j) =
        (∑ l : Fin (m + 1), c l • symBasisPoly m l).coeff (monoExp m j) :=
      congrArg (fun P : MvPolynomial (Fin 2) ℂ ↦ P.coeff (monoExp m j)) hc
    rw [MvPolynomial.coeff_sum] at hcoeff
    simp only [MvPolynomial.coeff_smul, coeff_monoExp_symBasisPoly, smul_eq_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hcoeff
    have hfac_ne : ((m - j.1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    dsimp only [symmPowMat]
    rw [hcoeff]
    field_simp [hfac_ne]
  rw [hc]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hc_eq j]

private lemma symmPowMat_one (m : ℕ) : symmPowMat m 1 = 1 := by
  ext j k
  dsimp only [symmPowMat]
  rw [symAct_one, AlgHom.id_apply, coeff_monoExp_symBasisPoly]
  have hfac_ne : ((m - j.1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  by_cases h : j = k
  · subst h; simp [mul_inv_cancel₀ hfac_ne]
  · simp [h, Matrix.one_apply_ne h]

private lemma symmPowMat_mul (m : ℕ) (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    symmPowMat m (M * N) = symmPowMat m M * symmPowMat m N := by
  ext j k
  have h1 : symAct (M * N) (symBasisPoly m k) =
      ∑ l : Fin (m + 1), symmPowMat m N l k • symAct M (symBasisPoly m l) := by
    rw [symAct_mul, AlgHom.comp_apply, symAct_symBasisPoly_eq_sum m N k, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ map_smul (symAct M) _ _
  dsimp only [Matrix.mul_apply]
  rw [show symmPowMat m (M * N) j k =
      ((m - j.1).factorial : ℂ) * (symAct (M * N) (symBasisPoly m k)).coeff (monoExp m j) from rfl]
  rw [h1, MvPolynomial.coeff_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul]
  dsimp only [symmPowMat]
  ring

private lemma symmPowMat_eq_sum (m : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ) (j k : Fin (m + 1)) :
    symmPowMat m M j k =
      ((m - j.1).factorial : ℂ) * (((m - k.1).factorial : ℂ)⁻¹) *
        ∑ p ∈ Finset.range (m - k.1 + 1), ∑ q ∈ Finset.range (k.1 + 1),
          if p + q = m - j.1 then
            ((m - k.1).choose p : ℂ) * (k.1.choose q : ℂ) *
              M 0 0 ^ p * M 1 0 ^ (m - k.1 - p) * M 0 1 ^ q * M 1 1 ^ (k.1 - q)
          else 0 := by
  dsimp only [symmPowMat]
  rw [symAct_symBasisPoly_expand, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_sum,
    ← mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial]
  rw [Finset.mem_range] at hp hq
  have hp_le : p ≤ m - k.1 := Nat.lt_succ_iff.mp hp
  have hq_le : q ≤ k.1 := Nat.lt_succ_iff.mp hq
  have hiff : Finsupp.single (0 : Fin 2) (p + q) +
      Finsupp.single (1 : Fin 2) ((m - k.1 - p) + (k.1 - q)) = monoExp m j ↔
      p + q = m - j.1 := by
    constructor
    · intro h
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      simpa [monoExp] using h0
    · intro h
      ext i; fin_cases i
      · simpa [monoExp] using h
      · change (Finsupp.single (0 : Fin 2) (p + q) +
            Finsupp.single (1 : Fin 2) ((m - k.1 - p) + (k.1 - q))) 1 = (monoExp m j) 1
        simp only [monoExp, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_add]
        omega
  by_cases hcond : p + q = m - j.1
  · simp only [hiff.mpr hcond, ↓reduceIte, mul_one]
    simp only [hcond, ↓reduceIte]
  · simp only [mt hiff.mp hcond, ↓reduceIte, mul_zero]
    simp only [hcond, ↓reduceIte]

private lemma continuous_sum_finset {α β ι : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (s : Finset ι) (f : ι → α → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  induction s using Finset.cons_induction with
  | empty => simp [continuous_const]
  | cons a s ha ih =>
      simp only [Finset.sum_cons]
      exact (hf a (Finset.mem_cons_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma continuous_symmPowMat (m : ℕ) : Continuous (symmPowMat m) := by
  refine continuous_pi fun j ↦ continuous_pi fun k ↦ ?_
  have heq : (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ symmPowMat m M j k) =
      fun M ↦ ((m - j.1).factorial : ℂ) * (((m - k.1).factorial : ℂ)⁻¹) *
        ∑ p ∈ Finset.range (m - k.1 + 1), ∑ q ∈ Finset.range (k.1 + 1),
          if p + q = m - j.1 then
            ((m - k.1).choose p : ℂ) * (k.1.choose q : ℂ) *
              M 0 0 ^ p * M 1 0 ^ (m - k.1 - p) * M 0 1 ^ q * M 1 1 ^ (k.1 - q)
          else 0 := funext fun M ↦ symmPowMat_eq_sum m M j k
  rw [heq]
  refine continuous_const.mul (continuous_sum_finset _ _ fun p _ ↦
    continuous_sum_finset _ _ fun q _ ↦ ?_)
  split_ifs
  · have h00 : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) :=
      (continuous_apply 0).comp (continuous_apply 0)
    have h10 : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) :=
      (continuous_apply 0).comp (continuous_apply 1)
    have h01 : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) :=
      (continuous_apply 1).comp (continuous_apply 0)
    have h11 : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) :=
      (continuous_apply 1).comp (continuous_apply 1)
    fun_prop
  · exact continuous_const

private lemma hasDerivAt_complex_pow {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' 0) (n : ℕ) :
    HasDerivAt (fun t ↦ f t ^ n) ((n : ℂ) * f 0 ^ (n - 1) * f') 0 := by
  induction n with
  | zero =>
      simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ)
  | succ n ih =>
      have hmul := ih.mul hf
      have hfun : (fun t ↦ f t ^ n * f t) = fun t ↦ f t ^ (n + 1) := by
        ext t; rw [pow_succ]
      change HasDerivAt (fun t ↦ f t ^ n * f t) _ 0 at hmul
      rw [hfun] at hmul
      refine hmul.congr_deriv ?_
      cases n with
      | zero => simp
      | succ k =>
          simp only [Nat.add_sub_cancel]
          rw [pow_succ (f 0) k]
          push_cast; ring

private lemma hasDerivAt_symmPowMat (m : ℕ)
    (M : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hM0 : M 0 = 1)
    (hMd : ∀ i j : Fin 2, HasDerivAt (fun t : ℝ ↦ M t i j) (A i j) 0)
    (j k : Fin (m + 1)) :
    HasDerivAt (fun t : ℝ ↦ symmPowMat m (M t) j k)
      ((if j.1 = k.1 then ((m - k.1 : ℕ) : ℂ) * A 0 0 + (k.1 : ℂ) * A 1 1 else 0) +
       (if j.1 = k.1 + 1 then A 1 0 else 0) +
       (if j.1 + 1 = k.1 then (k.1 : ℂ) * ((m - k.1 + 1 : ℕ) : ℂ) * A 0 1 else 0)) 0 := by
  have heq : (fun t : ℝ ↦ symmPowMat m (M t) j k) =
      fun t ↦ ((m - j.1).factorial : ℂ) * (((m - k.1).factorial : ℂ)⁻¹) *
        ∑ p ∈ Finset.range (m - k.1 + 1), ∑ q ∈ Finset.range (k.1 + 1),
          if p + q = m - j.1 then
            ((m - k.1).choose p : ℂ) * (k.1.choose q : ℂ) *
              M t 0 0 ^ p * M t 1 0 ^ (m - k.1 - p) * M t 0 1 ^ q * M t 1 1 ^ (k.1 - q)
          else 0 := funext fun t ↦ symmPowMat_eq_sum m (M t) j k
  rw [heq]
  have h00 : M 0 0 0 = 1 := by simp [hM0]
  have h10 : M 0 1 0 = 0 := by simp [hM0]
  have h01 : M 0 0 1 = 0 := by simp [hM0]
  have h11 : M 0 1 1 = 1 := by simp [hM0]
  have hterm : ∀ p ∈ Finset.range (m - k.1 + 1), ∀ q ∈ Finset.range (k.1 + 1),
      HasDerivAt
        (fun t : ℝ ↦
          if p + q = m - j.1 then
            ((m - k.1).choose p : ℂ) * (k.1.choose q : ℂ) *
              M t 0 0 ^ p * M t 1 0 ^ (m - k.1 - p) * M t 0 1 ^ q * M t 1 1 ^ (k.1 - q)
          else 0)
        (if p + q = m - j.1 then
          ((m - k.1).choose p : ℂ) * (k.1.choose q : ℂ) *
          (if p = m - k.1 ∧ q = 0 then (p : ℂ) * A 0 0 + (k.1 : ℂ) * A 1 1
           else if p + 1 = m - k.1 ∧ q = 0 then A 1 0
           else if p = m - k.1 ∧ q = 1 then A 0 1
           else 0)
         else 0) 0 := by
    intro p hp q hq
    rw [Finset.mem_range] at hp hq
    have hp_le : p ≤ m - k.1 := Nat.lt_succ_iff.mp hp
    have hq_le : q ≤ k.1 := Nat.lt_succ_iff.mp hq
    by_cases hcond : p + q = m - j.1
    · simp only [hcond, ↓reduceIte]
      have d1 := hasDerivAt_complex_pow (hMd 0 0) p
      have d2 := hasDerivAt_complex_pow (hMd 1 0) (m - k.1 - p)
      have d3 := hasDerivAt_complex_pow (hMd 0 1) q
      have d4 := hasDerivAt_complex_pow (hMd 1 1) (k.1 - q)
      have dprod := (((d1.fun_mul d2).fun_mul d3).fun_mul d4).const_mul
        (((m - k.1).choose p : ℂ) * (k.1.choose q : ℂ))
      have hfun : (fun t : ℝ ↦
          ((m - k.1).choose p : ℂ) * (k.1.choose q : ℂ) *
            (M t 0 0 ^ p * M t 1 0 ^ (m - k.1 - p) * M t 0 1 ^ q * M t 1 1 ^ (k.1 - q))) =
          (fun t : ℝ ↦
            ((m - k.1).choose p : ℂ) * (k.1.choose q : ℂ) *
              M t 0 0 ^ p * M t 1 0 ^ (m - k.1 - p) * M t 0 1 ^ q * M t 1 1 ^ (k.1 - q)) := by
        ext t; ring
      rw [hfun] at dprod
      refine dprod.congr_deriv ?_
      rw [h00, h10, h01, h11]
      by_cases h1 : p = m - k.1 ∧ q = 0
      · rcases h1 with ⟨rfl, rfl⟩
        simp [one_pow]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : p + 1 = m - k.1 ∧ q = 0
        · rcases h2 with ⟨hp1, rfl⟩
          simp only [hp1, and_self, ↓reduceIte]
          have hsub : m - k.1 - p = 1 := by omega
          simp [hsub, one_pow]
        · simp only [h2, ↓reduceIte]
          by_cases h3 : p = m - k.1 ∧ q = 1
          · rcases h3 with ⟨rfl, rfl⟩
            simp [one_pow]
          · simp only [h3, ↓reduceIte]
            have hge : 2 ≤ (m - k.1 - p) + q := by omega
            have hzero :
                (((p : ℂ) * 1 ^ (p - 1) * A 0 0 * (0 : ℂ) ^ (m - k.1 - p) +
                  1 ^ p * (((m - k.1 - p : ℕ) : ℂ) * (0 : ℂ) ^ (m - k.1 - p - 1) * A 1 0)) *
                    (0 : ℂ) ^ q +
                  1 ^ p * (0 : ℂ) ^ (m - k.1 - p) *
                    ((q : ℂ) * (0 : ℂ) ^ (q - 1) * A 0 1)) * 1 ^ (k.1 - q) +
                  1 ^ p * (0 : ℂ) ^ (m - k.1 - p) * (0 : ℂ) ^ q *
                    (((k.1 - q : ℕ) : ℂ) * 1 ^ (k.1 - q - 1) * A 1 1) = 0 := by
              by_cases ha : m - k.1 - p = 0
              · have hq0 : q ≠ 0 := by omega
                have hq1 : q - 1 ≠ 0 := by omega
                simp [ha, zero_pow hq0, zero_pow hq1]
              · by_cases hb : q = 0
                · have ha1 : m - k.1 - p - 1 ≠ 0 := by omega
                  simp [hb, zero_pow ha, zero_pow ha1]
                · simp [zero_pow ha, zero_pow hb]
            rw [hzero, mul_zero]
    · simp only [hcond, ↓reduceIte]
      exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
  have hsum := (HasDerivAt.fun_sum fun p hp ↦
    HasDerivAt.fun_sum fun q hq ↦ hterm p hp q hq).const_mul
      (((m - j.1).factorial : ℂ) * (((m - k.1).factorial : ℂ)⁻¹))
  refine hsum.congr_deriv ?_
  have hfac_ne : ∀ n : ℕ, (n.factorial : ℂ) ≠ 0 := fun n ↦
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsplit :
      ∑ p ∈ Finset.range (m - k.1 + 1), ∑ q ∈ Finset.range (k.1 + 1),
        (if p + q = m - j.1 then
          ((m - k.1).choose p : ℂ) * (k.1.choose q : ℂ) *
          (if p = m - k.1 ∧ q = 0 then (p : ℂ) * A 0 0 + (k.1 : ℂ) * A 1 1
           else if p + 1 = m - k.1 ∧ q = 0 then A 1 0
           else if p = m - k.1 ∧ q = 1 then A 0 1
           else 0)
         else 0) =
      (if j.1 = k.1 then ((m - k.1 : ℕ) : ℂ) * A 0 0 + (k.1 : ℂ) * A 1 1 else 0) +
      (if j.1 = k.1 + 1 then ((m - k.1 : ℕ) : ℂ) * A 1 0 else 0) +
      (if j.1 + 1 = k.1 then (k.1 : ℂ) * A 0 1 else 0) := by
    have hinner : ∀ p ∈ Finset.range (m - k.1 + 1),
        ∑ q ∈ Finset.range (k.1 + 1),
          (if p + q = m - j.1 then
            ((m - k.1).choose p : ℂ) * (k.1.choose q : ℂ) *
            (if p = m - k.1 ∧ q = 0 then (p : ℂ) * A 0 0 + (k.1 : ℂ) * A 1 1
             else if p + 1 = m - k.1 ∧ q = 0 then A 1 0
             else if p = m - k.1 ∧ q = 1 then A 0 1
             else 0)
           else 0) =
        (if p = m - k.1 ∧ m - k.1 = m - j.1 then
          ((m - k.1 : ℕ) : ℂ) * A 0 0 + (k.1 : ℂ) * A 1 1 else 0) +
        (if p + 1 = m - k.1 ∧ p = m - j.1 then
          ((m - k.1 : ℕ) : ℂ) * A 1 0 else 0) +
        (if p = m - k.1 ∧ 1 ≤ k.1 ∧ m - k.1 + 1 = m - j.1 then
          (k.1 : ℂ) * A 0 1 else 0) := by
      intro p hp
      rw [Finset.mem_range] at hp
      have hterm_eq : ∀ q ∈ Finset.range (k.1 + 1),
          (if p + q = m - j.1 then
            ((m - k.1).choose p : ℂ) * (k.1.choose q : ℂ) *
            (if p = m - k.1 ∧ q = 0 then (p : ℂ) * A 0 0 + (k.1 : ℂ) * A 1 1
             else if p + 1 = m - k.1 ∧ q = 0 then A 1 0
             else if p = m - k.1 ∧ q = 1 then A 0 1
             else 0)
           else 0) =
          (if q = 0 then
            (if p = m - k.1 ∧ m - k.1 = m - j.1 then
              ((m - k.1 : ℕ) : ℂ) * A 0 0 + (k.1 : ℂ) * A 1 1 else 0) +
            (if p + 1 = m - k.1 ∧ p = m - j.1 then
              ((m - k.1 : ℕ) : ℂ) * A 1 0 else 0)
           else 0) +
          (if q = 1 then
            (if p = m - k.1 ∧ m - k.1 + 1 = m - j.1 then
              (k.1 : ℂ) * A 0 1 else 0)
           else 0) := by
        intro q _
        by_cases hq0 : q = 0
        · subst hq0
          simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, ↓reduceIte,
            zero_ne_one]
          by_cases hpm : p = m - k.1
          · subst hpm
            by_cases hjm : m - k.1 = m - j.1 <;> simp [hjm]
          · by_cases hp1 : p + 1 = m - k.1
            · have hch : (m - k.1).choose p = m - k.1 := by
                rw [← hp1, Nat.choose_succ_self_right]
              by_cases hjm : p = m - j.1
              · rw [hch]
                simp only [hpm, hp1, false_and, ↓reduceIte, and_true, zero_add]
                simp [hjm]
              · simp [hpm, hp1, hjm]
            · simp [hpm, hp1]
        · by_cases hq1 : q = 1
          · subst hq1
            simp only [hq0, ↓reduceIte, zero_add, Nat.choose_one_right]
            by_cases hpm : p = m - k.1
            · subst hpm
              by_cases hjm : m - k.1 + 1 = m - j.1 <;> simp [hjm]
            · simp [hpm]
          · simp [hq0, hq1]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib]
      have h0mem : 0 ∈ Finset.range (k.1 + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      rw [Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [h0mem, ↓reduceIte]
      by_cases hk1 : 1 ≤ k.1
      · have h1mem : 1 ∈ Finset.range (k.1 + 1) := Finset.mem_range.mpr (by omega)
        simp [h1mem, hk1, add_assoc]
      · have h1not : 1 ∉ Finset.range (k.1 + 1) := by
          intro h; rw [Finset.mem_range] at h; omega
        simp [h1not, hk1]
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_add_distrib]
    have h1 : ∑ p ∈ Finset.range (m - k.1 + 1),
        (if p = m - k.1 ∧ m - k.1 = m - j.1 then
          ((m - k.1 : ℕ) : ℂ) * A 0 0 + (k.1 : ℂ) * A 1 1 else 0) =
        if j.1 = k.1 then ((m - k.1 : ℕ) : ℂ) * A 0 0 + (k.1 : ℂ) * A 1 1 else 0 := by
      have hcongr : ∀ p ∈ Finset.range (m - k.1 + 1),
          (if p = m - k.1 ∧ m - k.1 = m - j.1 then
            ((m - k.1 : ℕ) : ℂ) * A 0 0 + (k.1 : ℂ) * A 1 1 else 0) =
          (if p = m - k.1 then
            (if j.1 = k.1 then ((m - k.1 : ℕ) : ℂ) * A 0 0 + (k.1 : ℂ) * A 1 1 else 0)
           else 0) := by
        intro p _
        have hiff : m - k.1 = m - j.1 ↔ j.1 = k.1 := by omega
        by_cases hpm : p = m - k.1 <;> simp [hpm, hiff]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
      simp [Finset.mem_range.mpr (Nat.lt_succ_self _)]
    have h2 : ∑ p ∈ Finset.range (m - k.1 + 1),
        (if p + 1 = m - k.1 ∧ p = m - j.1 then ((m - k.1 : ℕ) : ℂ) * A 1 0 else 0) =
        if j.1 = k.1 + 1 then ((m - k.1 : ℕ) : ℂ) * A 1 0 else 0 := by
      by_cases hjk : j.1 = k.1 + 1
      · have hmem : m - j.1 ∈ Finset.range (m - k.1 + 1) := Finset.mem_range.mpr (by omega)
        have hcongr : ∀ p ∈ Finset.range (m - k.1 + 1),
            (if p + 1 = m - k.1 ∧ p = m - j.1 then ((m - k.1 : ℕ) : ℂ) * A 1 0 else 0) =
            (if p = m - j.1 then ((m - k.1 : ℕ) : ℂ) * A 1 0 else 0) := by
          intro p _
          by_cases hpj : p = m - j.1
          · subst hpj; have : m - j.1 + 1 = m - k.1 := by omega
            simp [this]
          · simp [hpj]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
        simp only [hmem, ↓reduceIte]
        simp only [hjk, ↓reduceIte]
      · simp only [hjk, ↓reduceIte]
        refine Finset.sum_eq_zero fun p _ ↦ ?_
        have hnot : ¬ (p + 1 = m - k.1 ∧ p = m - j.1) := fun ⟨h1, h2⟩ ↦ hjk (by omega)
        simp [hnot]
    have h3 : ∑ p ∈ Finset.range (m - k.1 + 1),
        (if p = m - k.1 ∧ 1 ≤ k.1 ∧ m - k.1 + 1 = m - j.1 then (k.1 : ℂ) * A 0 1 else 0) =
        if j.1 + 1 = k.1 then (k.1 : ℂ) * A 0 1 else 0 := by
      have hcongr : ∀ p ∈ Finset.range (m - k.1 + 1),
          (if p = m - k.1 ∧ 1 ≤ k.1 ∧ m - k.1 + 1 = m - j.1 then (k.1 : ℂ) * A 0 1 else 0) =
          (if p = m - k.1 then
            (if j.1 + 1 = k.1 then (k.1 : ℂ) * A 0 1 else 0) else 0) := by
        intro p _
        have hiff : (1 ≤ k.1 ∧ m - k.1 + 1 = m - j.1) ↔ j.1 + 1 = k.1 := by omega
        by_cases hpm : p = m - k.1 <;> simp [hpm, hiff]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
      simp [Finset.mem_range.mpr (Nat.lt_succ_self _)]
    rw [h1, h2, h3]
  rw [hsplit, mul_add, mul_add]
  congr 1
  · congr 1
    · by_cases hjk : j.1 = k.1
      · simp only [hjk, ↓reduceIte]
        rw [mul_inv_cancel₀ (hfac_ne _), one_mul]
      · simp [hjk]
    · by_cases hjk : j.1 = k.1 + 1
      · have hfac : ((m - k.1).factorial : ℂ) =
            ((m - k.1 : ℕ) : ℂ) * ((m - j.1).factorial : ℂ) := by
          have hsub : m - k.1 = (m - j.1) + 1 := by omega
          rw [hsub, Nat.factorial_succ]
          push_cast; ring
        have hmk_ne : ((m - k.1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        simp only [hjk, ↓reduceIte]
        rw [hjk] at hfac
        rw [hfac]
        field_simp [hfac_ne (m - (k.1 + 1)), hmk_ne]
      · simp [hjk]
  · by_cases hjk : j.1 + 1 = k.1
    · simp only [hjk, ↓reduceIte]
      have hfac : ((m - j.1).factorial : ℂ) =
          ((m - k.1 + 1 : ℕ) : ℂ) * ((m - k.1).factorial : ℂ) := by
        have hsub : m - j.1 = (m - k.1) + 1 := by omega
        rw [hsub, Nat.factorial_succ]
        push_cast; ring
      rw [hfac]
      field_simp [hfac_ne (m - k.1)]
    · simp [hjk]

private noncomputable def directSumOp (W : Submodule ℂ V)
    (uW : W →L[ℂ] W) (uP : Wᗮ →L[ℂ] Wᗮ) : V →L[ℂ] V :=
  W.subtypeL.comp (uW.comp W.orthogonalProjectionOnto) +
    Wᗮ.subtypeL.comp (uP.comp Wᗮ.orthogonalProjectionOnto)

omit [CompleteSpace V] in
private lemma directSumOp_apply (W : Submodule ℂ V) (uW : W →L[ℂ] W) (uP : Wᗮ →L[ℂ] Wᗮ) (x : V) :
    directSumOp W uW uP x =
      (uW (W.orthogonalProjectionOnto x) : V) + (uP (Wᗮ.orthogonalProjectionOnto x) : V) := rfl

omit [CompleteSpace V] in
private lemma directSumOp_one (W : Submodule ℂ V) : directSumOp W 1 1 = 1 := by
  ext x
  rw [directSumOp_apply]
  change (W.orthogonalProjectionOnto x : V) + (Wᗮ.orthogonalProjectionOnto x : V) = x
  rw [← W.starProjection_apply, ← Wᗮ.starProjection_apply,
    W.starProjection_orthogonal_val, add_sub_cancel]

omit [CompleteSpace V] in
private lemma directSumOp_mul (W : Submodule ℂ V)
    (u₁ u₂ : W →L[ℂ] W) (v₁ v₂ : Wᗮ →L[ℂ] Wᗮ) :
    directSumOp W (u₁ * u₂) (v₁ * v₂) = directSumOp W u₁ v₁ * directSumOp W u₂ v₂ := by
  ext x
  change (u₁ (u₂ (W.orthogonalProjectionOnto x)) : V) +
      (v₁ (v₂ (Wᗮ.orthogonalProjectionOnto x)) : V) =
    (u₁ (W.orthogonalProjectionOnto
        ((u₂ (W.orthogonalProjectionOnto x) : V) +
          (v₂ (Wᗮ.orthogonalProjectionOnto x) : V))) : V) +
    (v₁ (Wᗮ.orthogonalProjectionOnto
        ((u₂ (W.orthogonalProjectionOnto x) : V) +
          (v₂ (Wᗮ.orthogonalProjectionOnto x) : V))) : V)
  have hW_mem : W.orthogonalProjectionOnto (u₂ (W.orthogonalProjectionOnto x) : V) =
      u₂ (W.orthogonalProjectionOnto x) :=
    W.orthogonalProjectionOnto_mem_subspace_eq_self _
  have hW_zero : W.orthogonalProjectionOnto (v₂ (Wᗮ.orthogonalProjectionOnto x) : V) = 0 :=
    W.orthogonalProjectionOnto_eq_zero_iff.mpr (v₂ (Wᗮ.orthogonalProjectionOnto x)).2
  have hP_mem : Wᗮ.orthogonalProjectionOnto (v₂ (Wᗮ.orthogonalProjectionOnto x) : V) =
      v₂ (Wᗮ.orthogonalProjectionOnto x) :=
    Wᗮ.orthogonalProjectionOnto_mem_subspace_eq_self _
  have hP_zero : Wᗮ.orthogonalProjectionOnto (u₂ (W.orthogonalProjectionOnto x) : V) = 0 := by
    rw [Wᗮ.orthogonalProjectionOnto_eq_zero_iff, W.orthogonal_orthogonal]
    exact (u₂ (W.orthogonalProjectionOnto x)).2
  rw [map_add, hW_mem, hW_zero, add_zero, map_add, hP_zero, hP_mem, zero_add]

private lemma directSumOp_mem_unitary (W : Submodule ℂ V)
    (uW : unitary (W →L[ℂ] W)) (uP : unitary (Wᗮ →L[ℂ] Wᗮ)) :
    directSumOp W uW.1 uP.1 ∈ unitary (V →L[ℂ] V) := by
  have hstar : star (directSumOp W uW.1 uP.1) = directSumOp W (star uW.1) (star uP.1) := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    refine ((ContinuousLinearMap.eq_adjoint_iff
      (directSumOp W (star uW.1) (star uP.1)) (directSumOp W uW.1 uP.1)).mpr fun x y ↦ ?_).symm
    rw [directSumOp_apply, directSumOp_apply]
    have hx : x = (W.orthogonalProjectionOnto x : V) + (Wᗮ.orthogonalProjectionOnto x : V) := by
      rw [← W.starProjection_apply, ← Wᗮ.starProjection_apply,
        W.starProjection_orthogonal_val, add_sub_cancel]
    have hy : y = (W.orthogonalProjectionOnto y : V) + (Wᗮ.orthogonalProjectionOnto y : V) := by
      rw [← W.starProjection_apply, ← Wᗮ.starProjection_apply,
        W.starProjection_orthogonal_val, add_sub_cancel]
    have h1 : ⟪(star uW.1 (W.orthogonalProjectionOnto x) : V),
        (Wᗮ.orthogonalProjectionOnto y : V)⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (star uW.1 _).2 (Wᗮ.orthogonalProjectionOnto y).2
    have h2 : ⟪(star uP.1 (Wᗮ.orthogonalProjectionOnto x) : V),
        (W.orthogonalProjectionOnto y : V)⟫_ℂ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (W.orthogonalProjectionOnto y).2 (star uP.1 _).2
    have h3 : ⟪(W.orthogonalProjectionOnto x : V),
        (uP.1 (Wᗮ.orthogonalProjectionOnto y) : V)⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (W.orthogonalProjectionOnto x).2 (uP.1 _).2
    have h4 : ⟪(Wᗮ.orthogonalProjectionOnto x : V),
        (uW.1 (W.orthogonalProjectionOnto y) : V)⟫_ℂ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (uW.1 _).2 (Wᗮ.orthogonalProjectionOnto x).2
    conv_lhs => rw [hy]
    conv_rhs => rw [hx]
    rw [inner_add_left, inner_add_right, inner_add_right, h1, h2, add_zero, zero_add]
    rw [inner_add_left, inner_add_right, inner_add_right, h3, h4, add_zero, zero_add]
    congr 1
    · exact ContinuousLinearMap.adjoint_inner_left uW.1 _ _
    · exact ContinuousLinearMap.adjoint_inner_left uP.1 _ _
  refine ⟨?_, ?_⟩
  · rw [hstar, ← directSumOp_mul, uW.2.1, uP.2.1, directSumOp_one]
  · rw [hstar, ← directSumOp_mul, uW.2.2, uP.2.2, directSumOp_one]

omit [CompleteSpace V] in
private lemma continuous_directSumOp (W : Submodule ℂ V) :
    Continuous (fun p : (W →L[ℂ] W) × (Wᗮ →L[ℂ] Wᗮ) ↦ directSumOp W p.1 p.2) := by
  have h1 : Continuous (fun uW : W →L[ℂ] W ↦
      W.subtypeL.comp (uW.comp W.orthogonalProjectionOnto)) :=
    ((ContinuousLinearMap.compL ℂ V W V W.subtypeL).continuous).comp
      ((ContinuousLinearMap.compL ℂ V W W).flip W.orthogonalProjectionOnto).continuous
  have h2 : Continuous (fun uP : Wᗮ →L[ℂ] Wᗮ ↦
      Wᗮ.subtypeL.comp (uP.comp Wᗮ.orthogonalProjectionOnto)) :=
    ((ContinuousLinearMap.compL ℂ V Wᗮ V Wᗮ.subtypeL).continuous).comp
      ((ContinuousLinearMap.compL ℂ V Wᗮ Wᗮ).flip Wᗮ.orthogonalProjectionOnto).continuous
  exact (h1.comp continuous_fst).add (h2.comp continuous_snd)

lemma eq_exp_of_continuous_monoid_hom_deriv
    {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (γ : ℝ → 𝔸) (A : 𝔸)
    (hadd : ∀ s t : ℝ, γ (s + t) = γ s * γ t)
    (h0 : γ 0 = 1)
    (hderiv0 : HasDerivAt γ A 0) :
    ∀ t : ℝ, γ t = NormedSpace.exp (t • A) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  have hderiv : ∀ t : ℝ, HasDerivAt γ (A * γ t) t := by
    intro t
    have h1 : (fun s : ℝ ↦ γ (s + t)) = fun s ↦ γ s * γ t := funext fun s ↦ hadd s t
    have hd : HasDerivAt (fun s : ℝ ↦ γ (s + t)) (A * γ t) 0 := by
      rw [h1]; exact hderiv0.mul_const (γ t)
    have hd' : HasDerivAt (fun s : ℝ ↦ γ (s + t)) (A * γ t) (t - t) := by
      rw [sub_self]; exact hd
    have hcomp := HasDerivAt.scomp (g₁ := fun s : ℝ ↦ γ (s + t)) (h := fun x : ℝ ↦ x - t)
      t hd' ((hasDerivAt_id t).sub_const t)
    simpa [Function.comp_def, sub_add_cancel] using hcomp
  have hexp_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • A))
      (NormedSpace.exp ((-t) • A) * (-A)) t := by
    intro t
    have h0' : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-A))) (-A) 0 :=
      hasDerivAt_exp_smul (-A)
    have hmul : ∀ s : ℝ, NormedSpace.exp ((t + s) • (-A)) =
        NormedSpace.exp (t • (-A)) * NormedSpace.exp (s • (-A)) := fun s ↦ by
      rw [add_smul, NormedSpace.exp_add_of_commute ((Commute.refl _).smul_left _ |>.smul_right _)]
    have hd0 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((t + s) • (-A)))
        (NormedSpace.exp (t • (-A)) * (-A)) 0 := by
      have : (fun s : ℝ ↦ NormedSpace.exp ((t + s) • (-A))) =
          fun s ↦ NormedSpace.exp (t • (-A)) * NormedSpace.exp (s • (-A)) := funext hmul
      rw [this]; exact h0'.const_mul _
    have hd0' : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((t + s) • (-A)))
        (NormedSpace.exp (t • (-A)) * (-A)) (t - t) := by
      rw [sub_self]; exact hd0
    have hcomp := HasDerivAt.scomp
      (g₁ := fun s : ℝ ↦ NormedSpace.exp ((t + s) • (-A))) (h := fun x : ℝ ↦ x - t)
      t hd0' ((hasDerivAt_id t).sub_const t)
    have hfun : (fun s : ℝ ↦ NormedSpace.exp ((t + (s - t)) • (-A))) =
        fun s : ℝ ↦ NormedSpace.exp ((-s) • A) := by
      ext s; rw [add_sub_cancel, smul_neg, neg_smul]
    simpa [Function.comp_def, hfun, smul_neg, neg_smul] using hcomp
  let g : ℝ → 𝔸 := fun t ↦ NormedSpace.exp ((-t) • A) * γ t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have hd := (hexp_d t).mul (hderiv t)
    refine hd.congr_deriv ?_
    simp [mul_assoc, neg_mul, mul_neg]
  have hg_const : ∀ t : ℝ, g t = g 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  intro t
  have hgt := hg_const t
  simp only [g, neg_zero, zero_smul, NormedSpace.exp_zero, h0, mul_one] at hgt
  calc γ t = 1 * γ t := (one_mul _).symm
    _ = (NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A)) * γ t := by
        rw [← NormedSpace.exp_add_of_commute ((Commute.refl A).smul_left _ |>.smul_right _),
          ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
    _ = NormedSpace.exp (t • A) * (NormedSpace.exp ((-t) • A) * γ t) := mul_assoc _ _ _
    _ = NormedSpace.exp (t • A) := by rw [hgt, mul_one]

/-- **Integration of $\mathfrak{so}(3)$-triples**: every skew-adjoint $\mathfrak{so}(3)$-triple
$(e_1, e_2, e_3)$ on a finite-dimensional complex Hilbert space $V$ integrates to a continuous
unitary homomorphism $\psi \colon \mathcal{U}(\mathbb{H}) \to \mathcal{U}(V)$ with
$\psi(\exp(v)) = \exp(2 v_i e_1 + 2 v_j e_2 + 2 v_k e_3)$ for every pure imaginary $v$. -/
theorem exists_hom_unitaryQuaternion_of_isSO3Triple {e₁ e₂ e₃ : V →L[ℂ] V}
    (h : IsSO3Triple e₁ e₂ e₃) :
    ∃ ψ : unitary (Quaternion ℝ) →ₜ* unitary (V →L[ℂ] V),
      ∀ v : Quaternion ℝ, (hv : v.re = 0) →
        (ψ ⟨NormedSpace.exp v, exp_mem_unitary_quaternion_of_re_eq_zero hv⟩ : V →L[ℂ] V) =
          NormedSpace.exp ((2 * v.imI) • e₁ + (2 * v.imJ) • e₂ + (2 * v.imK) • e₃) := by
  let _ : NormedAlgebra ℚ (V →L[ℂ] V) := NormedAlgebra.restrictScalars ℚ ℝ (V →L[ℂ] V)
  induction hdim : Module.finrank ℂ V using Nat.strong_induction_on generalizing V with
  | ind d ih =>
    by_cases hd0 : d = 0
    · have : Subsingleton V := Module.finrank_zero_iff.mp (hdim.trans hd0)
      refine ⟨⟨1, continuous_const⟩, fun v _ ↦ ?_⟩
      exact ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _
    have hpos : 0 < Module.finrank ℂ V := hdim ▸ Nat.pos_of_ne_zero hd0
    obtain ⟨m, v, hv_li, hHv, hFv, hEv0, hEvs, _⟩ :=
      exists_highestWeight_ladder_of_isSO3Triple h hpos
    let H : V →L[ℂ] V := (-2 * Complex.I) • e₁
    let E : V →L[ℂ] V := e₂ - Complex.I • e₃
    let F : V →L[ℂ] V := -e₂ - Complex.I • e₃
    let W : Submodule ℂ V := Submodule.span ℂ (Set.range v)
    let bW : Module.Basis (Fin (m + 1)) ℂ W := Module.Basis.span hv_li
    have hbW_val : ∀ k : Fin (m + 1), (bW k : V) = v k := fun k ↦
      congrArg Subtype.val (Module.Basis.span_apply hv_li k)
    have hW_H : ∀ x ∈ W, H x ∈ W := by
      intro x hx
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add]; exact W.add_mem ha hb)
        (fun c a _ ha ↦ by rw [map_smul]; exact W.smul_mem c ha) hx
      rintro _ ⟨k, rfl⟩
      rw [hHv k]
      exact W.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
    have hW_F : ∀ x ∈ W, F x ∈ W := by
      intro x hx
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add]; exact W.add_mem ha hb)
        (fun c a _ ha ↦ by rw [map_smul]; exact W.smul_mem c ha) hx
      rintro _ ⟨k, rfl⟩
      rw [hFv k]
      split_ifs with hk
      · exact Submodule.subset_span ⟨⟨k.1 + 1, hk⟩, rfl⟩
      · exact W.zero_mem
    have hW_E : ∀ x ∈ W, E x ∈ W := by
      intro x hx
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add]; exact W.add_mem ha hb)
        (fun c a _ ha ↦ by rw [map_smul]; exact W.smul_mem c ha) hx
      rintro _ ⟨k, rfl⟩
      rcases k with ⟨kval, hkval⟩
      cases kval with
      | zero => rw [hEv0]; exact W.zero_mem
      | succ k' =>
          rw [hEvs k' hkval]
          exact W.smul_mem _ (Submodule.subset_span ⟨⟨k', by omega⟩, rfl⟩)
    have he₁_eq : e₁ = (Complex.I / 2) • H := by
      dsimp only [H]; rw [smul_smul]
      have hc : Complex.I / 2 * (-2 * Complex.I) = 1 := by
        calc Complex.I / 2 * (-2 * Complex.I) = -(Complex.I * Complex.I) := by ring
          _ = 1 := by rw [Complex.I_mul_I, neg_neg]
      rw [hc, one_smul]
    have he₂_eq : e₂ = ((1 / 2 : ℂ)) • (E - F) := by
      dsimp only [E, F]
      have hEF : (e₂ - Complex.I • e₃) - (-e₂ - Complex.I • e₃) = (2 : ℂ) • e₂ := by
        rw [two_smul]; abel
      rw [hEF, smul_smul]; norm_num
    have he₃_eq : e₃ = (Complex.I / 2) • (E + F) := by
      dsimp only [E, F]
      have hEF : (e₂ - Complex.I • e₃) + (-e₂ - Complex.I • e₃) = (-2 * Complex.I) • e₃ := by
        rw [show (-2 * Complex.I) = -Complex.I + -Complex.I by ring, add_smul, neg_smul]
        abel
      rw [hEF, smul_smul]
      have hc : Complex.I / 2 * (-2 * Complex.I) = 1 := by
        calc Complex.I / 2 * (-2 * Complex.I) = -(Complex.I * Complex.I) := by ring
          _ = 1 := by rw [Complex.I_mul_I, neg_neg]
      rw [hc, one_smul]
    have hW_e₁ : ∀ x ∈ W, e₁ x ∈ W := fun x hx ↦ by rw [he₁_eq]; exact W.smul_mem _ (hW_H x hx)
    have hW_e₂ : ∀ x ∈ W, e₂ x ∈ W := fun x hx ↦ by
      rw [he₂_eq]; exact W.smul_mem _ (W.sub_mem (hW_E x hx) (hW_F x hx))
    have hW_e₃ : ∀ x ∈ W, e₃ x ∈ W := fun x hx ↦ by
      rw [he₃_eq]; exact W.smul_mem _ (W.add_mem (hW_E x hx) (hW_F x hx))
    have hP_inv : ∀ T : V →L[ℂ] V, star T = -T → (∀ x ∈ W, T x ∈ W) → ∀ x ∈ Wᗮ, T x ∈ Wᗮ := by
      intro T hTskew hTW x hx y hy
      have h1 : ⟪y, T x⟫_ℂ = ⟪(star T) y, x⟫_ℂ := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      rw [h1, hTskew, neg_apply, inner_neg_left,
        Submodule.inner_right_of_mem_orthogonal (hTW y hy) hx, neg_zero]
    let resW (T : V →L[ℂ] V) (hTW : ∀ x ∈ W, T x ∈ W) : W →L[ℂ] W :=
      LinearMap.toContinuousLinearMap (T.toLinearMap.restrict hTW)
    let resP (T : V →L[ℂ] V) (hTP : ∀ x ∈ Wᗮ, T x ∈ Wᗮ) : Wᗮ →L[ℂ] Wᗮ :=
      LinearMap.toContinuousLinearMap (T.toLinearMap.restrict hTP)
    have hres_skew : ∀ (U : Submodule ℂ V) (T : V →L[ℂ] V) (_ : star T = -T)
        (hTU : ∀ x ∈ U, T x ∈ U),
        star (LinearMap.toContinuousLinearMap (T.toLinearMap.restrict hTU)) =
          -(LinearMap.toContinuousLinearMap (T.toLinearMap.restrict hTU)) := by
      intro U T hTskew hTU
      rw [ContinuousLinearMap.star_eq_adjoint]
      refine ((ContinuousLinearMap.eq_adjoint_iff
        (-(LinearMap.toContinuousLinearMap (T.toLinearMap.restrict hTU)))
        (LinearMap.toContinuousLinearMap (T.toLinearMap.restrict hTU))).mpr fun x y ↦ ?_).symm
      change ⟪-T x.1, y.1⟫_ℂ = ⟪x.1, T y.1⟫_ℂ
      rw [← ContinuousLinearMap.adjoint_inner_left]
      have : (ContinuousLinearMap.adjoint T) x.1 = -T x.1 := by
        rw [← ContinuousLinearMap.star_eq_adjoint, hTskew]; rfl
      rw [this]
    let e₁W := resW e₁ hW_e₁
    let e₂W := resW e₂ hW_e₂
    let e₃W := resW e₃ hW_e₃
    have heW_skew₁ : star e₁W = -e₁W := hres_skew W e₁ h.skew₁ hW_e₁
    have heW_skew₂ : star e₂W = -e₂W := hres_skew W e₂ h.skew₂ hW_e₂
    have heW_skew₃ : star e₃W = -e₃W := hres_skew W e₃ h.skew₃ hW_e₃
    let matToOp : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ →ₗ[ℂ] (W →L[ℂ] W) :=
      { toFun := fun M ↦ LinearMap.toContinuousLinearMap (Matrix.toLin bW bW M)
        map_add' := fun M N ↦ ContinuousLinearMap.ext fun x ↦ by simp [map_add]
        map_smul' := fun c M ↦ ContinuousLinearMap.ext fun x ↦ by simp [map_smul] }
    have hmatToOp_cont : Continuous matToOp := LinearMap.continuous_of_finiteDimensional matToOp
    let φW : unitary (Quaternion ℝ) → (W →L[ℂ] W) :=
      fun q ↦ matToOp (symmPowMat m (quatToMat q.1))
    have hφW_cont : Continuous φW :=
      hmatToOp_cont.comp ((continuous_symmPowMat m).comp
        (continuous_quatToMat.comp continuous_subtype_val))
    have hφW_one : φW 1 = 1 := by
      ext x; simp [φW, matToOp, quatToMat_one, symmPowMat_one]
    let _ : NormedAlgebra ℚ (Quaternion ℝ) := NormedAlgebra.restrictScalars ℚ ℝ (Quaternion ℝ)
    have hφW_mul : ∀ p q : unitary (Quaternion ℝ), φW (p * q) = φW p * φW q := by
      intro p q
      apply ContinuousLinearMap.ext; intro x
      change Matrix.toLin bW bW (symmPowMat m (quatToMat (p * q : Quaternion ℝ))) x =
        Matrix.toLin bW bW (symmPowMat m (quatToMat p.1))
          (Matrix.toLin bW bW (symmPowMat m (quatToMat q.1)) x)
      rw [quatToMat_mul, symmPowMat_mul, Matrix.toLin_mul bW bW bW,
        LinearMap.comp_apply]
    let _ : NormedAlgebra ℚ (W →L[ℂ] W) := NormedAlgebra.restrictScalars ℚ ℝ (W →L[ℂ] W)
    let _ : NormedAlgebra ℚ (Wᗮ →L[ℂ] Wᗮ) := NormedAlgebra.restrictScalars ℚ ℝ (Wᗮ →L[ℂ] Wᗮ)
    have hφW_exp : ∀ q : Quaternion ℝ, (hq : q.re = 0) →
        φW ⟨NormedSpace.exp q, exp_mem_unitary_quaternion_of_re_eq_zero hq⟩ =
          NormedSpace.exp ((2 * q.imI) • e₁W + (2 * q.imJ) • e₂W + (2 * q.imK) • e₃W) := by
      intro q hq
      let AW : W →L[ℂ] W := (2 * q.imI) • e₁W + (2 * q.imJ) • e₂W + (2 * q.imK) • e₃W
      let γ : ℝ → (W →L[ℂ] W) := fun t ↦
        φW ⟨NormedSpace.exp (t • q), exp_mem_unitary_quaternion_of_re_eq_zero (by simp [hq])⟩
      have hγ_add : ∀ s t : ℝ, γ (s + t) = γ s * γ t := by
        intro s t
        dsimp only [γ]
        rw [← hφW_mul]; congr 1; apply Subtype.ext
        rw [Submonoid.coe_mul]
        dsimp only
        rw [add_smul,
          NormedSpace.exp_add_of_commute ((Commute.refl q).smul_left _ |>.smul_right _)]
      have hγ_zero : γ 0 = 1 := by
        dsimp only [γ]
        have h1 : (⟨NormedSpace.exp ((0 : ℝ) • q),
            exp_mem_unitary_quaternion_of_re_eq_zero (by simp)⟩ :
            unitary (Quaternion ℝ)) = 1 :=
          Subtype.ext (by simp [zero_smul, NormedSpace.exp_zero])
        rw [h1, hφW_one]
      let D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun j k ↦
        (if j.1 = k.1 then ((m - k.1 : ℕ) : ℂ) * quatToMat q 0 0 + (k.1 : ℂ) * quatToMat q 1 1
         else 0) +
        (if j.1 = k.1 + 1 then quatToMat q 1 0 else 0) +
        (if j.1 + 1 = k.1 then (k.1 : ℂ) * ((m - k.1 + 1 : ℕ) : ℂ) * quatToMat q 0 1 else 0)
      have hD_entry : ∀ j k : Fin (m + 1),
          HasDerivAt (fun t : ℝ ↦ symmPowMat m (quatToMat (NormedSpace.exp (t • q))) j k)
            (D j k) 0 := fun j k ↦
        hasDerivAt_symmPowMat m (fun t ↦ quatToMat (NormedSpace.exp (t • q)))
          (quatToMat q) (by simp [NormedSpace.exp_zero, quatToMat_one])
          (fun a b ↦ hasDerivAt_quatToMat_exp q a b) j k
      have hD_eq_AW : matToOp D = AW := by
        have hlin : (matToOp D).toLinearMap = AW.toLinearMap := by
          refine bW.ext fun k ↦ Subtype.ext ?_
          change ((Matrix.toLin bW bW D (bW k) : W) : V) =
            ((2 * q.imI) • e₁ + (2 * q.imJ) • e₂ + (2 * q.imK) • e₃) (bW k : V)
          rw [Matrix.toLin_self, Submodule.coe_sum, hbW_val k]
          simp_rw [Submodule.coe_smul_of_tower, hbW_val, D, add_smul]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          have hsum1 : ∑ j : Fin (m + 1),
              (if j.1 = k.1 then ((m - k.1 : ℕ) : ℂ) * quatToMat q 0 0 +
                (k.1 : ℂ) * quatToMat q 1 1 else 0) • v j =
              (((m - k.1 : ℕ) : ℂ) * quatToMat q 0 0 + (k.1 : ℂ) * quatToMat q 1 1) • v k := by
            have hcongr : ∀ j : Fin (m + 1),
                (if j.1 = k.1 then ((m - k.1 : ℕ) : ℂ) * quatToMat q 0 0 +
                  (k.1 : ℂ) * quatToMat q 1 1 else 0) • v j =
                if j = k then (((m - k.1 : ℕ) : ℂ) * quatToMat q 0 0 +
                  (k.1 : ℂ) * quatToMat q 1 1) • v j else 0 := fun j ↦ by
              by_cases hj : j = k
              · subst hj; simp
              · have hne : j.1 ≠ k.1 := fun hval ↦ hj (Fin.ext hval)
                simp [hj, hne]
            simp only [hcongr, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hsum2 : ∑ j : Fin (m + 1),
              (if j.1 = k.1 + 1 then quatToMat q 1 0 else 0) • v j =
              quatToMat q 1 0 • F (v k) := by
            rw [hFv k]
            by_cases hk : k.1 + 1 < m + 1
            · simp only [hk, ↓reduceDIte]
              let k1 : Fin (m + 1) := ⟨k.1 + 1, hk⟩
              have hcongr : ∀ j : Fin (m + 1),
                  (if j.1 = k.1 + 1 then quatToMat q 1 0 else 0) • v j =
                  if j = k1 then quatToMat q 1 0 • v j else 0 := fun j ↦ by
                by_cases hj : j = k1
                · subst hj; simp [k1]
                · have hne : j.1 ≠ k.1 + 1 := fun hval ↦ hj (Fin.ext hval)
                  simp [hj, hne]
              simp only [hcongr, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
            · simp only [hk, ↓reduceDIte, smul_zero]
              refine Finset.sum_eq_zero fun j _ ↦ ?_
              have hne : j.1 ≠ k.1 + 1 := by omega
              simp [hne]
          have hsum3 : ∑ j : Fin (m + 1),
              (if j.1 + 1 = k.1 then
                (k.1 : ℂ) * ((m - k.1 + 1 : ℕ) : ℂ) * quatToMat q 0 1 else 0) • v j =
              quatToMat q 0 1 • E (v k) := by
            rcases k with ⟨kval, hkval⟩
            cases kval with
            | zero =>
                rw [hEv0, smul_zero]
                refine Finset.sum_eq_zero fun j _ ↦ by simp
            | succ k' =>
                let k0 : Fin (m + 1) := ⟨k', by omega⟩
                have hcongr : ∀ j : Fin (m + 1),
                    (if j.1 + 1 = k' + 1 then
                      ((k' + 1 : ℕ) : ℂ) * ((m - (k' + 1) + 1 : ℕ) : ℂ) *
                        quatToMat q 0 1 else 0) • v j =
                    if j = k0 then
                      (((k' + 1 : ℕ) : ℂ) * ((m - (k' + 1) + 1 : ℕ) : ℂ) *
                        quatToMat q 0 1) • v j else 0 := fun j ↦ by
                  by_cases hj : j = k0
                  · subst hj; simp [k0]
                  · have hne : j.1 ≠ k' := fun hval ↦ hj (Fin.ext hval)
                    simp [hj, hne]
                simp only [hcongr, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                rw [hEvs k' hkval, smul_smul]
                congr 1
                have hsub : m - (k' + 1) + 1 = m - k' := by omega
                rw [hsub]
                have hk'_le : k' ≤ m := by omega
                push_cast [Nat.cast_sub hk'_le]
                ring
          rw [hsum1, hsum2, hsum3]
          have hHv' : H (v k) = (((m : ℝ) - 2 * (k.1 : ℝ) : ℝ) : ℂ) • v k := hHv k
          simp only [add_apply, smul_apply, he₁_eq, he₂_eq, he₃_eq, sub_apply, hHv',
            smul_add, smul_sub, quatToMat, hq, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Complex.ofReal_zero, zero_add, zero_sub]
          simp only [← Complex.coe_smul, smul_smul]
          have h1c :
              (((m - k.1 : ℕ) : ℂ) * ((q.imI : ℂ) * Complex.I) +
                (k.1 : ℂ) * -((q.imI : ℂ) * Complex.I)) =
              ((2 * q.imI : ℝ) : ℂ) * (Complex.I / 2 *
                (((m : ℝ) - 2 * (k.1 : ℝ) : ℝ) : ℂ)) := by
            have hk_le : k.1 ≤ m := Nat.lt_succ_iff.mp k.2
            push_cast [Nat.cast_sub hk_le]
            ring
          have h2c :
              -(((q.imJ : ℂ) - (q.imK : ℂ) * Complex.I)) • F (v k) +
                ((q.imJ : ℂ) + (q.imK : ℂ) * Complex.I) • E (v k) =
              (((2 * q.imJ : ℝ) : ℂ) * (1 / 2 : ℂ)) • E (v k) -
                (((2 * q.imJ : ℝ) : ℂ) * (1 / 2 : ℂ)) • F (v k) +
              ((((2 * q.imK : ℝ) : ℂ) * (Complex.I / 2)) • E (v k) +
                (((2 * q.imK : ℝ) : ℂ) * (Complex.I / 2)) • F (v k)) := by
            have hE : ((q.imJ : ℂ) + (q.imK : ℂ) * Complex.I) =
                ((2 * q.imJ : ℝ) : ℂ) * (1 / 2 : ℂ) +
                  ((2 * q.imK : ℝ) : ℂ) * (Complex.I / 2) := by push_cast; ring
            have hF : -((q.imJ : ℂ) - (q.imK : ℂ) * Complex.I) =
                -(((2 * q.imJ : ℝ) : ℂ) * (1 / 2 : ℂ)) +
                  ((2 * q.imK : ℝ) : ℂ) * (Complex.I / 2) := by push_cast; ring
            rw [hE, hF, add_smul, add_smul, neg_smul]
            abel
          rw [h1c, add_assoc, h2c]
          abel
        exact ContinuousLinearMap.coe_inj.mp hlin
      have hγ_deriv : HasDerivAt γ AW 0 := by
        let Emat : Fin (m + 1) → Fin (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
          fun j k ↦ Matrix.of fun a b ↦ if a = j ∧ b = k then (1 : ℂ) else 0
        have hdecomp : ∀ M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ,
            matToOp M = ∑ j : Fin (m + 1), ∑ k : Fin (m + 1), M j k • matToOp (Emat j k) := by
          intro M
          have hM : M = ∑ j : Fin (m + 1), ∑ k : Fin (m + 1), M j k • Emat j k := by
            ext a b
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Emat, Matrix.of_apply,
              mul_ite, mul_one, mul_zero, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
              Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          conv_lhs => rw [hM]
          simp only [map_sum, map_smul]
        have hγ_eq : γ = fun t ↦ ∑ j : Fin (m + 1), ∑ k : Fin (m + 1),
            (symmPowMat m (quatToMat (NormedSpace.exp (t • q))) j k) • matToOp (Emat j k) :=
          funext fun t ↦ hdecomp _
        rw [hγ_eq, ← hD_eq_AW, hdecomp D]
        refine HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun k _ ↦ ?_
        let smulL : ℂ →L[ℝ] (W →L[ℂ] W) :=
          ((ContinuousLinearMap.id ℂ ℂ).smulRight (matToOp (Emat j k))).restrictScalars ℝ
        exact smulL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hD_entry j k)
      simpa [γ, one_smul] using eq_exp_of_continuous_monoid_hom_deriv γ AW hγ_add hγ_zero hγ_deriv 1
    have hφW_unit : ∀ q : unitary (Quaternion ℝ), φW q ∈ unitary (W →L[ℂ] W) := by
      intro q
      obtain ⟨u, hu, _, hexp⟩ := exists_re_eq_zero_exp_eq_of_mem_unitary q
      have hq : q = ⟨NormedSpace.exp u, exp_mem_unitary_quaternion_of_re_eq_zero hu⟩ :=
        Subtype.ext hexp.symm
      rw [hq, hφW_exp u hu]
      let AW : W →L[ℂ] W := (2 * u.imI) • e₁W + (2 * u.imJ) • e₂W + (2 * u.imK) • e₃W
      have hAW_skew : star AW = -AW := by
        dsimp only [AW]
        rw [star_add, star_add, star_smul, star_smul, star_smul, heW_skew₁, heW_skew₂, heW_skew₃]
        simp only [star_trivial, smul_neg]
        abel
      refine ⟨?_, ?_⟩
      · rw [NormedSpace.star_exp, hAW_skew,
          ← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl AW)),
          neg_add_cancel, NormedSpace.exp_zero]
      · rw [NormedSpace.star_exp, hAW_skew,
          ← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl AW)),
          add_neg_cancel, NormedSpace.exp_zero]
    have hP_e₁ : ∀ x ∈ Wᗮ, e₁ x ∈ Wᗮ := hP_inv e₁ h.skew₁ hW_e₁
    have hP_e₂ : ∀ x ∈ Wᗮ, e₂ x ∈ Wᗮ := hP_inv e₂ h.skew₂ hW_e₂
    have hP_e₃ : ∀ x ∈ Wᗮ, e₃ x ∈ Wᗮ := hP_inv e₃ h.skew₃ hW_e₃
    let e₁P := resP e₁ hP_e₁
    let e₂P := resP e₂ hP_e₂
    let e₃P := resP e₃ hP_e₃
    have hP_triple : IsSO3Triple e₁P e₂P e₃P := by
      refine ⟨hres_skew Wᗮ e₁ h.skew₁ hP_e₁, hres_skew Wᗮ e₂ h.skew₂ hP_e₂,
        hres_skew Wᗮ e₃ h.skew₃ hP_e₃, ?_, ?_, ?_⟩
      · ext x; exact congrArg (fun T : V →L[ℂ] V ↦ T x.1) h.bracket₁₂
      · ext x; exact congrArg (fun T : V →L[ℂ] V ↦ T x.1) h.bracket₂₃
      · ext x; exact congrArg (fun T : V →L[ℂ] V ↦ T x.1) h.bracket₃₁
    have hdimW_pos : 0 < Module.finrank ℂ W := by rw [Module.finrank_eq_card_basis bW]; simp
    have hdimP_lt : Module.finrank ℂ Wᗮ < d := by
      have hsum := W.finrank_add_finrank_orthogonal
      omega
    obtain ⟨ψP, hψP⟩ := ih (Module.finrank ℂ Wᗮ) hdimP_lt hP_triple rfl
    let ψ_fun : unitary (Quaternion ℝ) → unitary (V →L[ℂ] V) := fun q ↦
      ⟨directSumOp W (φW q) (ψP q).1, directSumOp_mem_unitary W ⟨φW q, hφW_unit q⟩ (ψP q)⟩
    have hψ_cont : Continuous ψ_fun :=
      Continuous.subtype_mk
        ((continuous_directSumOp W).comp
          (hφW_cont.prodMk (continuous_subtype_val.comp ψP.continuous))) _
    let ψ : unitary (Quaternion ℝ) →ₜ* unitary (V →L[ℂ] V) :=
      { toFun := ψ_fun
        map_one' := Subtype.ext (by
          dsimp only [ψ_fun]
          rw [hφW_one, map_one, Submonoid.coe_one, directSumOp_one]
          rfl)
        map_mul' := fun p q ↦ Subtype.ext (by
          dsimp only [ψ_fun]
          rw [hφW_mul, map_mul, Submonoid.coe_mul, directSumOp_mul]
          rfl)
        continuous_toFun := hψ_cont }
    refine ⟨ψ, fun q hq ↦ ?_⟩
    let A : V →L[ℂ] V := (2 * q.imI) • e₁ + (2 * q.imJ) • e₂ + (2 * q.imK) • e₃
    let AW : W →L[ℂ] W := (2 * q.imI) • e₁W + (2 * q.imJ) • e₂W + (2 * q.imK) • e₃W
    let AP : Wᗮ →L[ℂ] Wᗮ := (2 * q.imI) • e₁P + (2 * q.imJ) • e₂P + (2 * q.imK) • e₃P
    have hA_eq : A = directSumOp W AW AP := by
      ext x
      have hx : x = (W.orthogonalProjectionOnto x : V) + (Wᗮ.orthogonalProjectionOnto x : V) := by
        rw [← W.starProjection_apply, ← Wᗮ.starProjection_apply,
          W.starProjection_orthogonal_val, add_sub_cancel]
      conv_lhs => rw [hx]
      rw [map_add, directSumOp_apply]; rfl
    have hpow_ds : ∀ n : ℕ, A ^ n = directSumOp W (AW ^ n) (AP ^ n) := by
      intro n
      induction n with
      | zero => simp [directSumOp_one]
      | succ n ihn => rw [pow_succ, pow_succ, pow_succ, ihn, hA_eq, ← directSumOp_mul]
    have hds_exp : NormedSpace.exp A = directSumOp W (NormedSpace.exp AW) (NormedSpace.exp AP) := by
      let dsW : (W →L[ℂ] W) →L[ℝ] (V →L[ℂ] V) :=
        ((ContinuousLinearMap.compL ℂ V W V W.subtypeL).comp
          ((ContinuousLinearMap.compL ℂ V W W).flip W.orthogonalProjectionOnto)).restrictScalars ℝ
      let dsP : (Wᗮ →L[ℂ] Wᗮ) →L[ℝ] (V →L[ℂ] V) :=
        ((ContinuousLinearMap.compL ℂ V Wᗮ V Wᗮ.subtypeL).comp
          ((ContinuousLinearMap.compL ℂ V Wᗮ Wᗮ).flip
            Wᗮ.orthogonalProjectionOnto)).restrictScalars ℝ
      have h1 : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (AW ^ n)) (NormedSpace.exp AW) := by
        rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
        exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) AW).hasSum
      have h2 : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (AP ^ n)) (NormedSpace.exp AP) := by
        rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
        exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) AP).hasSum
      have h3 : HasSum (fun n : ℕ ↦
          dsW (((n.factorial : ℝ)⁻¹) • (AW ^ n)) + dsP (((n.factorial : ℝ)⁻¹) • (AP ^ n)))
          (directSumOp W (NormedSpace.exp AW) (NormedSpace.exp AP)) :=
        (h1.map dsW dsW.continuous).add (h2.map dsP dsP.continuous)
      have h4 : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (A ^ n)) (NormedSpace.exp A) := by
        rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
        exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) A).hasSum
      have hfun : (fun n : ℕ ↦
          dsW (((n.factorial : ℝ)⁻¹) • (AW ^ n)) + dsP (((n.factorial : ℝ)⁻¹) • (AP ^ n))) =
          (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (A ^ n)) := by
        ext n
        rw [dsW.map_smul, dsP.map_smul, ← smul_add, hpow_ds n]
        rfl
      rw [hfun] at h3
      exact h4.unique h3
    change directSumOp W (φW ⟨NormedSpace.exp q, exp_mem_unitary_quaternion_of_re_eq_zero hq⟩)
        (ψP ⟨NormedSpace.exp q, exp_mem_unitary_quaternion_of_re_eq_zero hq⟩).1 = NormedSpace.exp A
    rw [hφW_exp q hq, hψP q hq]
    exact hds_exp.symm

end Integration

end PaperLib.Dynamics.Topological

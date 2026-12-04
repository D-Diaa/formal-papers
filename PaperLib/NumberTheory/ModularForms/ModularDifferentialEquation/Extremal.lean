module

public import PaperLib.NumberTheory.ModularForms.QuasiModular

import PaperLib.NumberTheory.ModularForms.ModularDifferentialEquation.Basic
import PaperLib.NumberTheory.ModularForms.ModularDifferentialEquation.Wronskian

/-!
# Low-Depth Quasimodular Sturm Bound and Truncated $q$-Expansion Isomorphism

For level-one quasimodular forms $f \in \widetilde{M}_w^{\le r}(\mathrm{SL}_2(\mathbb{Z}))$ of
depth $r \le 4$, we establish the Sturm-type vanishing bound: $f = 0$ whenever the first
$d = \dim_{\mathbb{C}} \widetilde{M}_w^{\le r}(\mathrm{SL}_2(\mathbb{Z}))$ Fourier coefficients
of $f$ at $i\infty$ vanish, yielding a $\mathbb{C}$-linear isomorphism from
$\widetilde{M}_w^{\le r}(\mathrm{SL}_2(\mathbb{Z}))$ onto $\mathbb{C}^d$ via truncated
$q$-expansions, proved completely under standard Lean axioms.

## Main definitions

- `PaperLib.ModularForm.truncatedQExpansionLinearMap`,
  `PaperLib.ModularForm.truncatedQExpansionEquiv`: truncated width-$1$ $q$-expansion linear map
  and $\mathbb{C}$-linear isomorphism
  $\widetilde{M}_w^{\le r}(\mathrm{SL}_2(\mathbb{Z})) \simeq_{\mathbb{C}} \mathbb{C}^d$ for
  $r \le 4$.

## Main results

- `PaperLib.ModularForm.eq_zero_of_mem_quasiModularSubmodule_top_of_qExpansion_coeff_eq_zero`:
  low-depth quasimodular Sturm bound for $r \le 4$.
- `PaperLib.ModularForm.truncatedQExpansionLinearMap_apply`,
  `PaperLib.ModularForm.toLinearMap_truncatedQExpansionEquiv`,
  `PaperLib.ModularForm.truncatedQExpansionEquiv_apply`,
  `PaperLib.ModularForm.truncatedQExpansionEquiv_symm_apply_coeff`: API and coefficient-extraction
  formulas for the truncated $q$-expansion isomorphism.

## References

- J. Sturm, *On the congruence of modular forms*, in *Number Theory*, Lecture Notes in Math. 1240,
  Springer, 1987, DOI:10.1007/bfb0072985.
- M. Kaneko and M. Koike, *On Extremal Quasimodular Forms*, Kyushu J. Math. 60 (2006),
  457–470, DOI:10.2206/kyushujm.60.457.
- P. J. Grabner, *Quasimodular forms as solutions of modular differential equations*,
  Int. J. Number Theory 16 (2020), DOI:10.1142/s1793042120501158.
-/

public noncomputable section

namespace PaperLib

open UpperHalfPlane hiding I
open Real Complex Matrix.SpecialLinearGroup ModularGroup EisensteinSeries
open _root_.Derivative _root_.ModularForm PaperLib.Derivative PaperLib.PowerSeries
open scoped Manifold Matrix MatrixGroups ModularForm Polynomial Topology

namespace ModularForm

/-! ### 1. Low-Depth Quasimodular Sturm Bound and Truncated $q$-Expansion Isomorphism -/

section SturmBound

private noncomputable def serreLowerCoeff (κ : ℂ) : ℕ → ℕ → ℍ → ℂ
  | 0, _, _ => 0
  | j + 1, i, τ =>
      (if i < j then normalizedDerivOfComplex (serreLowerCoeff κ j i) τ else 0) +
        (if 0 < i ∧ i ≤ j then serreLowerCoeff κ j (i - 1) τ else 0) -
        ((κ + 2 * (j : ℂ)) * 12⁻¹) * EisensteinSeries.E2 τ *
          (if i < j then serreLowerCoeff κ j i τ else if i = j then 1 else 0)

private lemma mdifferentiable_serreLowerCoeff (κ : ℂ) (j i : ℕ) :
    MDiff (serreLowerCoeff κ j i) := by
  induction j generalizing i with
  | zero => intro _; exact mdifferentiableAt_const
  | succ j ih =>
    have h1 : MDiff (fun τ ↦ if i < j then normalizedDerivOfComplex (serreLowerCoeff κ j i) τ
        else 0) := by
      split_ifs with h
      · exact normalizedDerivOfComplex_mdifferentiable (ih i)
      · intro _; exact mdifferentiableAt_const
    have h2 : MDiff (fun τ ↦ if 0 < i ∧ i ≤ j then serreLowerCoeff κ j (i - 1) τ else 0) := by
      split_ifs with h
      · exact ih (i - 1)
      · intro _; exact mdifferentiableAt_const
    have h4 :
        MDiff (fun τ ↦ if i < j then serreLowerCoeff κ j i τ else if i = j then 1 else 0) := by
      split_ifs with h1' h2'
      · exact ih i
      · intro _; exact mdifferentiableAt_const
      · intro _; exact mdifferentiableAt_const
    exact (h1.add h2).sub ((mdifferentiable_const.mul E2_mdifferentiable).mul h4)

private lemma mdifferentiable_iterate_D {g : ℍ → ℂ} (hg : MDiff g) (j : ℕ) :
    MDiff ((normalizedDerivOfComplex)^[j] g) := by
  induction j with
  | zero => simpa using hg
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact normalizedDerivOfComplex_mdifferentiable ih

private lemma iteratedSerreDerivative_eq_D_add_sum (κ : ℂ) (j : ℕ) {g : ℍ → ℂ} (hg : MDiff g)
    (τ : ℍ) :
    Derivative.iteratedSerreDerivative j κ g τ =
      ((normalizedDerivOfComplex)^[j] g) τ +
        ∑ i ∈ Finset.range j,
          serreLowerCoeff κ j i τ * ((normalizedDerivOfComplex)^[i] g) τ := by
  induction j generalizing τ with
  | zero => simp
  | succ j ih =>
    have hfn : Derivative.iteratedSerreDerivative j κ g =
        (normalizedDerivOfComplex)^[j] g +
          ∑ i ∈ Finset.range j, serreLowerCoeff κ j i * (normalizedDerivOfComplex)^[i] g := by
      ext z
      simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply]
      exact ih z
    have hDsum : normalizedDerivOfComplex
        (∑ i ∈ Finset.range j, serreLowerCoeff κ j i * (normalizedDerivOfComplex)^[i] g) =
        ∑ i ∈ Finset.range j,
          (normalizedDerivOfComplex (serreLowerCoeff κ j i) * (normalizedDerivOfComplex)^[i] g +
            serreLowerCoeff κ j i * (normalizedDerivOfComplex)^[i + 1] g) := by
      have hterm (i : ℕ) :
          normalizedDerivOfComplex
              (serreLowerCoeff κ j i * (normalizedDerivOfComplex)^[i] g) =
            normalizedDerivOfComplex (serreLowerCoeff κ j i) * (normalizedDerivOfComplex)^[i] g +
              serreLowerCoeff κ j i * (normalizedDerivOfComplex)^[i + 1] g := by
        rw [normalizedDerivOfComplex_mul _ _ (mdifferentiable_serreLowerCoeff κ j i)
          (mdifferentiable_iterate_D hg i), Function.iterate_succ_apply']
      induction Finset.range j using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact normalizedDerivOfComplex_const 0
      | insert a s ha ihs =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          normalizedDerivOfComplex_add _ _
            ((mdifferentiable_serreLowerCoeff κ j a).mul (mdifferentiable_iterate_D hg a))
            (MDifferentiable.sum fun i _ ↦
              (mdifferentiable_serreLowerCoeff κ j i).mul (mdifferentiable_iterate_D hg i)),
          hterm a, ihs]
    rw [Derivative.iteratedSerreDerivative_succ, _root_.Derivative.serreDerivative_apply, hfn,
      normalizedDerivOfComplex_add _ _ (mdifferentiable_iterate_D hg j)
        (MDifferentiable.sum fun i _ ↦
          (mdifferentiable_serreLowerCoeff κ j i).mul (mdifferentiable_iterate_D hg i)),
      hDsum]
    simp only [Pi.add_apply, Pi.mul_apply, Finset.sum_apply, Function.iterate_succ_apply']
    have hsplit : ∑ i ∈ Finset.range (j + 1), serreLowerCoeff κ (j + 1) i τ *
        ((normalizedDerivOfComplex)^[i] g) τ =
        ((∑ i ∈ Finset.range j,
          (normalizedDerivOfComplex (serreLowerCoeff κ j i) τ *
              ((normalizedDerivOfComplex)^[i] g) τ -
            ((κ + 2 * (j : ℂ)) * 12⁻¹) * EisensteinSeries.E2 τ *
              (serreLowerCoeff κ j i τ * ((normalizedDerivOfComplex)^[i] g) τ))) +
        (∑ i ∈ Finset.range j,
          if 0 < i ∧ i ≤ j then
            serreLowerCoeff κ j (i - 1) τ * ((normalizedDerivOfComplex)^[i] g) τ
          else 0)) +
        ((if 0 < j then
            serreLowerCoeff κ j (j - 1) τ * ((normalizedDerivOfComplex)^[j] g) τ
          else 0) -
        ((κ + 2 * (j : ℂ)) * 12⁻¹) * EisensteinSeries.E2 τ *
          ((normalizedDerivOfComplex)^[j] g) τ) := by
      rw [Finset.sum_range_succ]
      simp only [serreLowerCoeff, lt_self_iff_false, ↓reduceIte, le_refl, and_true, zero_add]
      conv_rhs => rw [← Finset.sum_add_distrib]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi ↦ ?_) ?_
      · have hij : i < j := Finset.mem_range.mp hi
        simp only [hij, ↓reduceIte]
        by_cases h0i : 0 < i ∧ i ≤ j <;> simp [h0i] <;> ring
      · by_cases hj : 0 < j <;> simp [hj]; ring
    have hshift : ∑ i ∈ Finset.range j,
        serreLowerCoeff κ j i τ * ((normalizedDerivOfComplex)^[i + 1] g) τ =
        (∑ i ∈ Finset.range j,
          if 0 < i ∧ i ≤ j then
            serreLowerCoeff κ j (i - 1) τ * ((normalizedDerivOfComplex)^[i] g) τ
          else 0) +
        (if 0 < j then
          serreLowerCoeff κ j (j - 1) τ * ((normalizedDerivOfComplex)^[j] g) τ
        else 0) := by
      rcases j with _ | j
      · simp
      · rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, lt_self_iff_false, false_and,
          add_zero]
        congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i < j := Finset.mem_range.mp hi
        simp [Nat.succ_le_succ (Nat.le_of_lt hij)]
    have hsum_shift : (∑ x ∈ Finset.range j,
        serreLowerCoeff κ j x τ *
          normalizedDerivOfComplex ((normalizedDerivOfComplex)^[x] g) τ) =
        ∑ i ∈ Finset.range j,
          serreLowerCoeff κ j i τ * ((normalizedDerivOfComplex)^[i + 1] g) τ :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Function.iterate_succ_apply' normalizedDerivOfComplex i g]
    rw [Finset.sum_add_distrib, hsum_shift, hsplit, hshift]
    ring_nf
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
    have h1 : (∑ i ∈ Finset.range j, κ * E2 τ * (serreLowerCoeff κ j i τ *
        ((normalizedDerivOfComplex)^[i] g) τ) * (-1 / 12)) =
        ∑ x ∈ Finset.range j, κ * E2 τ * ((normalizedDerivOfComplex)^[x] g) τ *
          serreLowerCoeff κ j x τ * (-1 / 12) := Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : (∑ i ∈ Finset.range j, ↑j * E2 τ * (serreLowerCoeff κ j i τ *
        ((normalizedDerivOfComplex)^[i] g) τ) * (-1 / 6)) =
        ∑ x ∈ Finset.range j, E2 τ * ↑j * ((normalizedDerivOfComplex)^[x] g) τ *
          serreLowerCoeff κ j x τ * (-1 / 6) := Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, h2]
    ring

private lemma serreDet_eq_wronskianDet {m : ℕ} (κ : ℂ) {y : Fin (m + 1) → ℍ → ℂ}
    (hy : ∀ s, MDiff (y s)) (τ : ℍ) :
    (Matrix.of fun j s : Fin (m + 1) ↦
      Derivative.iteratedSerreDerivative (j : ℕ) κ (y s) τ).det =
      Derivative.wronskianDet y τ := by
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun j i ↦
    if i = j then 1 else if (i : ℕ) < (j : ℕ) then serreLowerCoeff κ (j : ℕ) (i : ℕ) τ else 0
  have hL_tri : Lᵀ.BlockTriangular id := by
    intro j i hji
    have hlt : (i : ℕ) < (j : ℕ) := hji
    have hne : j ≠ i := ne_of_gt hlt
    simp only [Matrix.transpose_apply, Matrix.of_apply, L, hne, ↓reduceIte]
    exact ite_eq_right fun h ↦ absurd h (not_lt_of_gt hlt)
  have hL_det : L.det = 1 := by
    rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular hL_tri]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    simp [L]
  have hmat : (Matrix.of fun j s : Fin (m + 1) ↦
      Derivative.iteratedSerreDerivative (j : ℕ) κ (y s) τ) =
      L * Derivative.wronskianMatrix y τ := by
    ext j s
    rw [Matrix.of_apply, iteratedSerreDerivative_eq_D_add_sum κ (j : ℕ) (hy s) τ,
      Matrix.mul_apply,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin (m + 1) ↦ (i : ℕ) ≤ (j : ℕ))]
    have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ ¬ (i : ℕ) ≤ (j : ℕ)),
        L j i * Derivative.wronskianMatrix y τ i s) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hgt : (j : ℕ) < (i : ℕ) := Nat.lt_of_not_le (Finset.mem_filter.mp hi).2
      have hne : i ≠ j := Fin.ne_of_val_ne (ne_of_gt hgt)
      simp only [L, Matrix.of_apply, hne, ↓reduceIte, mul_eq_zero]
      exact Or.inl (ite_eq_right fun h ↦ absurd h (not_lt_of_gt hgt))
    rw [hzero, add_zero]
    have hbij : (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) ↦ (i : ℕ) ≤ (j : ℕ)),
        L j i * Derivative.wronskianMatrix y τ i s) =
        ∑ n ∈ Finset.range ((j : ℕ) + 1),
          (if n = (j : ℕ) then 1 else serreLowerCoeff κ (j : ℕ) n τ) *
            ((normalizedDerivOfComplex)^[n] (y s)) τ := by
      refine Finset.sum_nbij (fun i : Fin (m + 1) ↦ (i : ℕ))
        (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
        (fun a _ b _ hab ↦ Fin.ext hab)
        (fun n hn ↦ ?_)
        (fun i hi ↦ ?_)
      · have hn_le : n ≤ (j : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        exact ⟨⟨n, Nat.lt_of_le_of_lt hn_le j.isLt⟩,
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn_le⟩), rfl⟩
      · have hle : (i : ℕ) ≤ (j : ℕ) := (Finset.mem_filter.mp hi).2
        by_cases hij : i = j
        · subst hij; simp [L, Derivative.wronskianMatrix_apply]
        · have hne_val : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
          have hlt : i < j := Fin.lt_def.mpr (Nat.lt_of_le_of_ne hle hne_val)
          simp [L, hij, hne_val, hlt, Derivative.wronskianMatrix_apply]
    rw [hbij, Finset.sum_range_succ]
    simp only [↓reduceIte, one_mul, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hne : n ≠ (j : ℕ) := ne_of_lt (Finset.mem_range.mp hn)
    simp [hne]
  rw [hmat, Matrix.det_mul, hL_det, one_mul, Derivative.wronskianDet_apply]

private lemma zpow_fin_sum {z : ℂ} (hz : z ≠ 0) {n : ℕ} (e : Fin n → ℤ) :
    (∏ j : Fin n, z ^ e j) = z ^ (∑ j : Fin n, e j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih, zpow_add₀ hz]

private lemma serreMinor_slash {w : ℤ} {r : ℕ} {f : ℍ → ℂ} {F : Fin (r + 1) → ℍ → ℂ}
    (hF : IsQuasiModularWitness ⊤ w r f F) (rows : Fin (r + 1) → ℕ)
    (γ : SL(2, ℤ)) :
    ((fun τ : ℍ ↦ (Matrix.of fun i s : Fin (r + 1) ↦
        Derivative.iteratedSerreDerivative (rows i) (w - (r : ℤ))
          (quasiModularOrbitBasis r F s) τ).det)
      ∣[∑ i : Fin (r + 1), ((w - (r : ℤ)) + 2 * (rows i : ℤ))] γ) =
      fun τ : ℍ ↦ (Matrix.of fun i s : Fin (r + 1) ↦
        Derivative.iteratedSerreDerivative (rows i) (w - (r : ℤ))
          (quasiModularOrbitBasis r F s) τ).det := by
  ext τ
  let K : ℤ := ∑ i : Fin (r + 1), ((w - (r : ℤ)) + 2 * (rows i : ℤ))
  let y := quasiModularOrbitBasis r F
  have hy_holo : ∀ s, MDiff (y s) :=
    mdifferentiable_quasiModularOrbitBasis (isQuasiModularWitness_iff.mp hF).1
  let M_slash : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ := Matrix.of fun i t ↦
    ((Derivative.iteratedSerreDerivative (rows i) (w - (r : ℤ)) (y t))
      ∣[(w - (r : ℤ)) + 2 * (rows i : ℤ)] γ) τ
  have hleft : M_slash.det =
      ((fun z : ℍ ↦ (Matrix.of fun i s : Fin (r + 1) ↦
        Derivative.iteratedSerreDerivative (rows i) (w - (r : ℤ)) (y s) z).det) ∣[K] γ) τ := by
    have hmat : M_slash =
        Matrix.diagonal (fun i : Fin (r + 1) ↦
          denom γ τ ^ (-((w - (r : ℤ)) + 2 * (rows i : ℤ)))) *
          Matrix.of fun i s : Fin (r + 1) ↦
            Derivative.iteratedSerreDerivative (rows i) (w - (r : ℤ)) (y s) (γ • τ) := by
      ext i t
      simp only [M_slash, Matrix.of_apply, SL_slash_apply, Matrix.diagonal_mul]
      ring
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal, zpow_fin_sum (denom_ne_zero γ τ), SL_slash_apply]
    have hsum : (∑ i : Fin (r + 1), -((w - (r : ℤ)) + 2 * (rows i : ℤ))) = -K := by
      dsimp only [K]; rw [← Finset.sum_neg_distrib]
    rw [hsum, mul_comm]
  have hright : M_slash.det =
      (Matrix.of fun i s : Fin (r + 1) ↦
        Derivative.iteratedSerreDerivative (rows i) (w - (r : ℤ)) (y s) τ).det := by
    have hmat : M_slash =
        (Matrix.of fun i s : Fin (r + 1) ↦
          Derivative.iteratedSerreDerivative (rows i) (w - (r : ℤ)) (y s) τ) *
          symPowMatrix r γ := by
      ext i t
      have h1 : M_slash i t =
          Derivative.iteratedSerreDerivative (rows i) (w - (r : ℤ))
            (y t ∣[w - (r : ℤ)] γ) τ := by
        dsimp only [M_slash]
        rw [Matrix.of_apply,
          show (w : ℂ) - (r : ℤ) = ((w - (r : ℤ) : ℤ) : ℂ) by push_cast; rfl,
          Derivative.iteratedSerreDerivative_slash_equivariant (hy_holo t) (rows i) γ]
      rw [h1, quasiModularOrbitBasis_slash hF γ t,
        Derivative.iteratedSerreDerivative_finset_sum _ _ Finset.univ
          fun s _ ↦ (hy_holo s).const_smul _,
        Finset.sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Derivative.iteratedSerreDerivative_smul _ _ _ (hy_holo s), Pi.smul_apply,
        smul_eq_mul, mul_comm, Matrix.of_apply]
    rw [hmat, Matrix.det_mul, det_symPowMatrix r γ, mul_one]
  exact hleft.symm.trans hright

private lemma isBoundedAtImInfty_zero_fn : IsBoundedAtImInfty (0 : ℍ → ℂ) :=
  Asymptotics.isBigO_zero (1 : ℍ → ℝ) UpperHalfPlane.atImInfty

private lemma isBoundedAtImInfty_one_fn : IsBoundedAtImInfty (1 : ℍ → ℂ) :=
  Asymptotics.isBigO_of_le UpperHalfPlane.atImInfty fun _ ↦ by simp

private lemma T_smul_eq_one_vadd (τ : ℍ) : ModularGroup.T • τ = (1 : ℝ) +ᵥ τ := by
  ext
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_one, add_comm]

private lemma coe_T_smul (τ : ℍ) : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd, Complex.ofReal_one, add_comm]

private lemma analyticAt_cuspFunction_zero_fn :
    AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (0 : ℍ → ℂ)) 0 := by
  have h0 : UpperHalfPlane.cuspFunction 1 (0 : ℍ → ℂ) = fun _ ↦ 0 := by
    ext z; simp [UpperHalfPlane.cuspFunction]
  rw [h0]
  exact analyticAt_const

private def IsTauPolyCusp (d : ℕ) (φ : ℍ → ℂ) : Prop :=
  ∃ (M : ℕ) (G : Fin M → ℍ → ℂ),
    (∀ k, MDiff (G k)) ∧
    (∀ k τ, G k (ModularGroup.T • τ) = G k τ) ∧
    (∀ k, IsBoundedAtImInfty (G k)) ∧
    (∀ k n, n < d → (UpperHalfPlane.qExpansion 1 (G k)).coeff n = 0) ∧
    ∀ τ : ℍ, φ τ = ∑ k : Fin M, G k τ * (τ : ℂ) ^ (k : ℕ)

private lemma isTauPolyCusp_zero (d : ℕ) : IsTauPolyCusp d 0 :=
  ⟨0, Fin.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0, fun k ↦ k.elim0,
    fun k ↦ k.elim0, fun _ ↦ by simp⟩

private lemma isTauPolyCusp_add {d : ℕ} {φ₁ φ₂ : ℍ → ℂ}
    (h₁ : IsTauPolyCusp d φ₁) (h₂ : IsTauPolyCusp d φ₂) : IsTauPolyCusp d (φ₁ + φ₂) := by
  obtain ⟨M₁, G₁, hhol₁, hper₁, hbdd₁, hq₁, heq₁⟩ := h₁
  obtain ⟨M₂, G₂, hhol₂, hper₂, hbdd₂, hq₂, heq₂⟩ := h₂
  let M := max M₁ M₂
  let G : Fin M → ℍ → ℂ := fun k ↦
    (if hk₁ : (k : ℕ) < M₁ then G₁ ⟨k, hk₁⟩ else 0) +
      (if hk₂ : (k : ℕ) < M₂ then G₂ ⟨k, hk₂⟩ else 0)
  refine ⟨M, G, fun k ↦ ?_, fun k τ ↦ ?_, fun k ↦ ?_, fun k n hn ↦ ?_, fun τ ↦ ?_⟩
  · dsimp only [G]
    refine MDifferentiable.add ?_ ?_ <;> split_ifs
    exacts [hhol₁ _, fun _ ↦ mdifferentiableAt_const, hhol₂ _, fun _ ↦ mdifferentiableAt_const]
  · dsimp only [G, Pi.add_apply]
    refine congrArg₂ (· + ·) ?_ ?_
    · split_ifs with hk₁
      · exact hper₁ ⟨k, hk₁⟩ τ
      · rfl
    · split_ifs with hk₂
      · exact hper₂ ⟨k, hk₂⟩ τ
      · rfl
  · dsimp only [G]
    refine Asymptotics.IsBigO.add ?_ ?_ <;> split_ifs
    exacts [hbdd₁ _, isBoundedAtImInfty_zero_fn, hbdd₂ _, isBoundedAtImInfty_zero_fn]
  · have han1 : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1
        (if hk₁ : (k : ℕ) < M₁ then G₁ ⟨k, hk₁⟩ else 0)) 0 := by
      split_ifs with hk₁
      · exact UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
          (UpperHalfPlane.periodic_comp_ofComplex fun z ↦ by
            rw [← T_smul_eq_one_vadd]; exact hper₁ ⟨k, hk₁⟩ z)
          (hhol₁ _) (hbdd₁ _)
      · exact analyticAt_cuspFunction_zero_fn
    have han2 : AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1
        (if hk₂ : (k : ℕ) < M₂ then G₂ ⟨k, hk₂⟩ else 0)) 0 := by
      split_ifs with hk₂
      · exact UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
          (UpperHalfPlane.periodic_comp_ofComplex fun z ↦ by
            rw [← T_smul_eq_one_vadd]; exact hper₂ ⟨k, hk₂⟩ z)
          (hhol₂ _) (hbdd₂ _)
      · exact analyticAt_cuspFunction_zero_fn
    dsimp only [G]
    rw [UpperHalfPlane.qExpansion_add han1 han2, map_add]
    have c1 : (UpperHalfPlane.qExpansion 1
        (if hk₁ : (k : ℕ) < M₁ then G₁ ⟨k, hk₁⟩ else 0)).coeff n = 0 := by
      split_ifs with hk₁
      · exact hq₁ _ n hn
      · simp [UpperHalfPlane.qExpansion_zero]
    have c2 : (UpperHalfPlane.qExpansion 1
        (if hk₂ : (k : ℕ) < M₂ then G₂ ⟨k, hk₂⟩ else 0)).coeff n = 0 := by
      split_ifs with hk₂
      · exact hq₂ _ n hn
      · simp [UpperHalfPlane.qExpansion_zero]
    rw [c1, c2, add_zero]
  · simp only [Pi.add_apply, heq₁ τ, heq₂ τ, G, add_mul, Finset.sum_add_distrib]
    congr 1
    · let emb₁ : Fin M₁ → Fin M := fun k ↦ ⟨k, lt_of_lt_of_le k.isLt (le_max_left _ _)⟩
      have himg₁ : (∑ x ∈ Finset.univ.image emb₁,
          (if hk₁ : (x : ℕ) < M₁ then G₁ ⟨x, hk₁⟩ else 0) τ * (τ : ℂ) ^ (x : ℕ)) =
          ∑ k : Fin M₁, G₁ k τ * (τ : ℂ) ^ (k : ℕ) := by
        rw [Finset.sum_image (g := emb₁) (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [emb₁, k.isLt]
      rw [← himg₁, Finset.sum_subset (Finset.subset_univ _)]
      intro k _ hk
      have hnot : ¬ (k : ℕ) < M₁ := fun hlt ↦ hk (Finset.mem_image.mpr
        ⟨⟨k, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hnot]
    · let emb₂ : Fin M₂ → Fin M := fun k ↦ ⟨k, lt_of_lt_of_le k.isLt (le_max_right _ _)⟩
      have himg₂ : (∑ x ∈ Finset.univ.image emb₂,
          (if hk₂ : (x : ℕ) < M₂ then G₂ ⟨x, hk₂⟩ else 0) τ * (τ : ℂ) ^ (x : ℕ)) =
          ∑ k : Fin M₂, G₂ k τ * (τ : ℂ) ^ (k : ℕ) := by
        rw [Finset.sum_image (g := emb₂) (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [emb₂, k.isLt]
      rw [← himg₂, Finset.sum_subset (Finset.subset_univ _)]
      intro k _ hk
      have hnot : ¬ (k : ℕ) < M₂ := fun hlt ↦ hk (Finset.mem_image.mpr
        ⟨⟨k, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [hnot]

private lemma isTauPolyCusp_smul {d : ℕ} (c : ℂ) {φ : ℍ → ℂ} (h : IsTauPolyCusp d φ) :
    IsTauPolyCusp d (c • φ) := by
  obtain ⟨M, G, hhol, hper, hbdd, hq, heq⟩ := h
  refine ⟨M, fun k ↦ c • G k, fun k ↦ (hhol k).const_smul c,
    fun k τ ↦ by simp only [Pi.smul_apply, hper k τ], fun k ↦ (hbdd k).const_smul_left c,
    fun k n hn ↦ ?_, fun τ ↦ ?_⟩
  · have han := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
      (UpperHalfPlane.periodic_comp_ofComplex fun z ↦ by
        rw [← T_smul_eq_one_vadd]; exact hper k z)
      (hhol k) (hbdd k)
    rw [UpperHalfPlane.qExpansion_smul han, map_smul, hq k n hn, smul_zero]
  · simp [heq τ, Finset.mul_sum, mul_assoc]

private lemma isTauPolyCusp_mul {d₁ d₂ : ℕ} {φ₁ φ₂ : ℍ → ℂ}
    (h₁ : IsTauPolyCusp d₁ φ₁) (h₂ : IsTauPolyCusp d₂ φ₂) : IsTauPolyCusp (d₁ + d₂) (φ₁ * φ₂) := by
  classical
  obtain ⟨M₁, G₁, hhol₁, hper₁, hbdd₁, hq₁, heq₁⟩ := h₁
  obtain ⟨M₂, G₂, hhol₂, hper₂, hbdd₂, hq₂, heq₂⟩ := h₂
  let M := M₁ + M₂
  let G : Fin M → ℍ → ℂ := fun k ↦
    ∑ ab ∈ Finset.univ.filter
        (fun ab : Fin M₁ × Fin M₂ ↦ (ab.1 : ℕ) + (ab.2 : ℕ) = (k : ℕ)),
      G₁ ab.1 * G₂ ab.2
  have hanTerm (ab : Fin M₁ × Fin M₂) :
      AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (G₁ ab.1 * G₂ ab.2)) 0 := by
    have han1 := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
      (UpperHalfPlane.periodic_comp_ofComplex fun z ↦ by
        rw [← T_smul_eq_one_vadd]; exact hper₁ ab.1 z)
      (hhol₁ ab.1) (hbdd₁ ab.1)
    have han2 := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
      (UpperHalfPlane.periodic_comp_ofComplex fun z ↦ by
        rw [← T_smul_eq_one_vadd]; exact hper₂ ab.2 z)
      (hhol₂ ab.2) (hbdd₂ ab.2)
    rw [UpperHalfPlane.cuspFunction_mul han1.differentiableAt.continuousAt
      han2.differentiableAt.continuousAt]
    exact han1.mul han2
  have hanSum (t : Finset (Fin M₁ × Fin M₂)) :
      AnalyticAt ℂ (UpperHalfPlane.cuspFunction 1 (∑ ab ∈ t, G₁ ab.1 * G₂ ab.2)) 0 := by
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact analyticAt_cuspFunction_zero_fn
    | insert b s hb iht =>
      rw [Finset.sum_insert hb, UpperHalfPlane.cuspFunction_add
        (hanTerm b).differentiableAt.continuousAt iht.differentiableAt.continuousAt]
      exact (hanTerm b).add iht
  refine ⟨M, G, fun k ↦ MDifferentiable.sum fun ab _ ↦ (hhol₁ ab.1).mul (hhol₂ ab.2),
    fun k τ ↦ by
      simp only [G, Finset.sum_apply, Pi.mul_apply, hper₁, hper₂],
    fun k ↦ by
      dsimp only [G]
      set S := Finset.univ.filter
        (fun ab : Fin M₁ × Fin M₂ ↦ (ab.1 : ℕ) + (ab.2 : ℕ) = (k : ℕ))
      induction S using Finset.induction_on with
      | empty => simpa using isBoundedAtImInfty_zero_fn
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact ((hbdd₁ a.1).mul (hbdd₂ a.2)).add ih,
    fun k n hn ↦ ?_, fun τ ↦ ?_⟩
  · dsimp only [G]
    set S := Finset.univ.filter
      (fun ab : Fin M₁ × Fin M₂ ↦ (ab.1 : ℕ) + (ab.2 : ℕ) = (k : ℕ))
    induction S using Finset.induction_on with
    | empty => simp [UpperHalfPlane.qExpansion_zero]
    | insert a s ha ih =>
      have han1 := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
        (UpperHalfPlane.periodic_comp_ofComplex fun z ↦ by
          rw [← T_smul_eq_one_vadd]; exact hper₁ a.1 z)
        (hhol₁ a.1) (hbdd₁ a.1)
      have han2 := UpperHalfPlane.analyticAt_cuspFunction_zero one_pos
        (UpperHalfPlane.periodic_comp_ofComplex fun z ↦ by
          rw [← T_smul_eq_one_vadd]; exact hper₂ a.2 z)
        (hhol₂ a.2) (hbdd₂ a.2)
      rw [Finset.sum_insert ha, UpperHalfPlane.qExpansion_add (hanTerm a) (hanSum s),
        UpperHalfPlane.qExpansion_mul han1 han2, map_add, _root_.PowerSeries.coeff_mul, ih,
        add_zero]
      refine Finset.sum_eq_zero fun uv huv ↦ ?_
      have huv_sum : uv.1 + uv.2 = n := Finset.mem_antidiagonal.mp huv
      by_cases hu : uv.1 < d₁
      · rw [hq₁ a.1 uv.1 hu, zero_mul]
      · rw [hq₂ a.2 uv.2 (by omega), mul_zero]
  · simp only [Pi.mul_apply, heq₁ τ, heq₂ τ, Finset.sum_mul_sum, ← Finset.sum_product']
    change (∑ ab ∈ (Finset.univ : Finset (Fin M₁ × Fin M₂)), _) = _
    let fib : Fin M₁ × Fin M₂ → Fin M := fun ab ↦ ⟨(ab.1 : ℕ) + (ab.2 : ℕ), by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := fib)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [G, Finset.sum_apply, Pi.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hval' : (ab.1 : ℕ) + (ab.2 : ℕ) = (k : ℕ) := (Finset.mem_filter.mp hab).2
    rw [← hval', pow_add]; ring

private lemma isTauPolyCusp_single {d : ℕ} {g : ℍ → ℂ} (hg_hol : MDiff g)
    (hg_per : ∀ τ, g (ModularGroup.T • τ) = g τ) (hg_bdd : IsBoundedAtImInfty g)
    (hg_q : ∀ n < d, (UpperHalfPlane.qExpansion 1 g).coeff n = 0) (k : ℕ) :
    IsTauPolyCusp d (fun τ : ℍ ↦ g τ * (τ : ℂ) ^ k) := by
  let G : Fin (k + 1) → ℍ → ℂ := fun j ↦ if (j : ℕ) = k then g else 0
  refine ⟨k + 1, G, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; dsimp only [G]; split_ifs
    exacts [hg_hol, fun _ ↦ mdifferentiableAt_const]
  · intro j τ; dsimp only [G]; split_ifs
    exacts [hg_per τ, rfl]
  · intro j; dsimp only [G]; split_ifs
    exacts [hg_bdd, isBoundedAtImInfty_zero_fn]
  · intro j n hn; dsimp only [G]; split_ifs
    · exact hg_q n hn
    · simp [UpperHalfPlane.qExpansion_zero]
  · intro τ
    rw [Finset.sum_eq_single (Fin.last k)]
    · simp [G]
    · intro j _ hj
      have hne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
      simp [G, hne]
    · simp

private lemma isTauPolyCusp_D {d : ℕ} {φ : ℍ → ℂ} (h : IsTauPolyCusp d φ) :
    IsTauPolyCusp d (normalizedDerivOfComplex φ) := by
  obtain ⟨M, G, hhol, hper, hbdd, hq, heq⟩ := h
  have hfn : φ = ∑ k : Fin M, fun τ : ℍ ↦ G k τ * (τ : ℂ) ^ (k : ℕ) := by
    ext τ; simp [heq τ, Finset.sum_apply]
  rw [hfn]
  induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, show (0 : ℍ → ℂ) = fun _ ↦ 0 from rfl, normalizedDerivOfComplex_const]
    exact isTauPolyCusp_zero d
  | insert k s hk ih =>
    have hterm_hol (j : Fin M) : MDiff (fun τ : ℍ ↦ G j τ * (τ : ℂ) ^ (j : ℕ)) :=
      (hhol j).mul (UpperHalfPlane.mdifferentiable_coe.pow _)
    rw [Finset.sum_insert hk, normalizedDerivOfComplex_add _ _ (hterm_hol k)
      (MDifferentiable.sum fun j _ ↦ hterm_hol j)]
    refine isTauPolyCusp_add ?_ ih
    have hD_term : normalizedDerivOfComplex (fun τ : ℍ ↦ G k τ * (τ : ℂ) ^ (k : ℕ)) =
        (fun τ : ℍ ↦ normalizedDerivOfComplex (G k) τ * (τ : ℂ) ^ (k : ℕ)) +
          ((k : ℂ) * (2 * Real.pi * Complex.I)⁻¹) •
            (fun τ : ℍ ↦ G k τ * (τ : ℂ) ^ ((k : ℕ) - 1)) := by
      have hprod_fn : (fun τ : ℍ ↦ G k τ * (τ : ℂ) ^ (k : ℕ)) =
          G k * (UpperHalfPlane.coe ^ (k : ℕ)) := rfl
      rw [hprod_fn,
        normalizedDerivOfComplex_mul _ _ (hhol k) (UpperHalfPlane.mdifferentiable_coe.pow _)]
      have hD_pow : normalizedDerivOfComplex (UpperHalfPlane.coe ^ (k : ℕ)) =
          fun τ : ℍ ↦ (k : ℂ) * (2 * Real.pi * Complex.I)⁻¹ * (τ : ℂ) ^ ((k : ℕ) - 1) := by
        rcases _hk0 : (k : ℕ) with _ | m
        · ext τ
          change normalizedDerivOfComplex (fun _ : ℍ ↦ (1 : ℂ)) τ = _
          rw [normalizedDerivOfComplex_const]; simp
        · rw [normalizedDerivOfComplex_pow _ (m + 1) UpperHalfPlane.mdifferentiable_coe]
          ext τ
          have hDcoe : _root_.Derivative.normalizedDerivOfComplex UpperHalfPlane.coe τ =
              (2 * Real.pi * Complex.I)⁻¹ := by
            have hev : (UpperHalfPlane.coe ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (τ : ℂ)] id := by
              filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with w hw
              exact congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hw)
            rw [_root_.Derivative.normalizedDerivOfComplex, hev.deriv_eq, deriv_id]
            ring
          simp [hDcoe]
          ring
      rw [hD_pow]
      ext τ
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hD_term]
    have hDG_hol : MDiff (normalizedDerivOfComplex (G k)) :=
      normalizedDerivOfComplex_mdifferentiable (hhol k)
    have hDG_per : ∀ τ, normalizedDerivOfComplex (G k) (ModularGroup.T • τ) =
        normalizedDerivOfComplex (G k) τ := by
      have hp := Derivative.periodic_iteratedSerreDerivative_comp_ofComplex 1 0
        (UpperHalfPlane.periodic_comp_ofComplex fun z ↦ by
          rw [← T_smul_eq_one_vadd]; exact hper k z)
        (hhol k)
      simp only [Derivative.iteratedSerreDerivative_one] at hp
      intro τ
      have h1 := hp (τ : ℂ)
      rw [Function.comp_apply, Function.comp_apply, UpperHalfPlane.ofComplex_apply,
        ← coe_T_smul τ, UpperHalfPlane.ofComplex_apply] at h1
      simpa [_root_.Derivative.serreDerivative_apply] using h1
    have hDG_bdd : IsBoundedAtImInfty (normalizedDerivOfComplex (G k)) :=
      isBoundedAtImInfty_normalizedDerivOfComplex (hhol k) (hbdd k)
    have hDG_q : ∀ n < d,
        (UpperHalfPlane.qExpansion 1 (normalizedDerivOfComplex (G k))).coeff n = 0 := by
      have hq_eq := PowerSeries.qExpansion_iteratedSerreDerivative 1 0
        (UpperHalfPlane.periodic_comp_ofComplex fun z ↦ by
          rw [← T_smul_eq_one_vadd]; exact hper k z)
        (hhol k) (hbdd k)
      simp only [Derivative.iteratedSerreDerivative_one, _root_.Derivative.serreDerivative_eq,
        PowerSeries.iteratedQSerreDeriv_one, PowerSeries.qSerreDeriv_zero_left, zero_mul,
        sub_zero] at hq_eq
      intro n hn
      rw [hq_eq, PowerSeries.coeff_qEulerDeriv, hq k n hn, mul_zero]
    exact isTauPolyCusp_add (isTauPolyCusp_single hDG_hol hDG_per hDG_bdd hDG_q (k : ℕ))
      (isTauPolyCusp_smul _
        (isTauPolyCusp_single (hhol k) (hper k) (hbdd k) (hq k) ((k : ℕ) - 1)))

private lemma isTauPolyCusp_iterate_D {d : ℕ} {φ : ℍ → ℂ} (h : IsTauPolyCusp d φ) (j : ℕ) :
    IsTauPolyCusp d ((normalizedDerivOfComplex)^[j] φ) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact isTauPolyCusp_D ih

private lemma isTauPolyCusp_serreDerivative (κ : ℂ) {d : ℕ} {φ : ℍ → ℂ}
    (h : IsTauPolyCusp d φ) : IsTauPolyCusp d (_root_.Derivative.serreDerivative κ φ) := by
  have hE2 : IsTauPolyCusp 0 EisensteinSeries.E2 := by
    have hper : ∀ τ, EisensteinSeries.E2 (ModularGroup.T • τ) = EisensteinSeries.E2 τ := fun τ ↦ by
      have hp := EisensteinSeries.E2_periodic (τ : ℂ)
      rw [Function.comp_apply, Function.comp_apply, UpperHalfPlane.ofComplex_apply,
        ← coe_T_smul τ, UpperHalfPlane.ofComplex_apply] at hp
      exact hp
    simpa using isTauPolyCusp_single E2_mdifferentiable hper
      EisensteinSeries.isBoundedAtImInfty_E2 (fun _ h0 ↦ absurd h0 (Nat.not_lt_zero _)) 0
  have heq : _root_.Derivative.serreDerivative κ φ =
      normalizedDerivOfComplex φ + (-(κ * 12⁻¹)) • (EisensteinSeries.E2 * φ) := by
    ext τ; simp [_root_.Derivative.serreDerivative_apply]; ring
  rw [heq]
  exact isTauPolyCusp_add (isTauPolyCusp_D h)
    (isTauPolyCusp_smul _ (by simpa using isTauPolyCusp_mul hE2 h))

private lemma isTauPolyCusp_iteratedSerreDerivative (j : ℕ) (κ : ℂ) {d : ℕ} {φ : ℍ → ℂ}
    (h : IsTauPolyCusp d φ) : IsTauPolyCusp d (Derivative.iteratedSerreDerivative j κ φ) := by
  induction j with
  | zero => rw [Derivative.iteratedSerreDerivative_zero]; exact h
  | succ j ih =>
    rw [Derivative.iteratedSerreDerivative_succ]
    exact isTauPolyCusp_serreDerivative _ ih

private lemma bdd_and_qExpansion_of_isTauPolyCusp_of_periodic {d : ℕ} {φ : ℍ → ℂ}
    (h : IsTauPolyCusp d φ) (hper : ∀ τ : ℍ, φ (ModularGroup.T • τ) = φ τ) :
    IsBoundedAtImInfty φ ∧ ∀ n < d, (UpperHalfPlane.qExpansion 1 φ).coeff n = 0 := by
  obtain ⟨M, G, _, hperG, hbddG, hqG, heq⟩ := h
  rcases M with _ | N
  · have h0 : φ = 0 := by ext τ; simp [heq τ]
    subst h0
    exact ⟨isBoundedAtImInfty_zero_fn, fun n _ ↦ by simp [UpperHalfPlane.qExpansion_zero]⟩
  · have hGk_zero : ∀ k : Fin (N + 1), 1 ≤ (k : ℕ) → G k = 0 := by
      intro k hk1
      generalize hd : N - (k : ℕ) = diff
      induction diff using Nat.strong_induction_on generalizing k with
      | _ diff ih =>
        let m := (k : ℕ) - 1
        have hm_lt : m < N + 1 := by omega
        let H : Fin (N + 1) → ℍ → ℂ := fun u ↦
          ∑ j : Fin (N + 1),
            if (u : ℕ) < (j : ℕ) ∧ (j : ℕ) ≤ (k : ℕ) then
              (((j : ℕ).choose (u : ℕ) : ℂ)) • G j
            else 0
        have hH_per : ∀ u τ, H u (ModularGroup.T • τ) = H u τ := by
          intro u τ
          simp only [H, Finset.sum_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs
          · simp only [Pi.smul_apply, hperG j τ]
          · rfl
        have hH_sum : ∀ τ : ℍ, ∑ u : Fin (N + 1), H u τ * (τ : ℂ) ^ (u : ℕ) = 0 := by
          intro τ
          have hT : φ (ModularGroup.T • τ) - φ τ = 0 := sub_eq_zero.mpr (hper τ)
          rw [heq (ModularGroup.T • τ), heq τ, ← Finset.sum_sub_distrib] at hT
          rw [← hT]
          have htrunc : ∑ j : Fin (N + 1),
              (G j (ModularGroup.T • τ) * ((ModularGroup.T • τ : ℍ) : ℂ) ^ (j : ℕ) -
                G j τ * (τ : ℂ) ^ (j : ℕ)) =
              ∑ j : Fin (N + 1),
                if (j : ℕ) ≤ (k : ℕ) then
                  G j τ * (((τ : ℂ) + 1) ^ (j : ℕ) - (τ : ℂ) ^ (j : ℕ))
                else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hperG j τ, coe_T_smul τ]
            by_cases hjk : (j : ℕ) ≤ (k : ℕ)
            · simp [hjk, mul_sub]
            · have hGj : G j = 0 := ih (N - (j : ℕ)) (by omega) j (by omega) rfl
              simp [hjk, hGj]
          rw [htrunc]
          simp only [H, Finset.sum_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hjk : (j : ℕ) ≤ (k : ℕ)
          · simp only [hjk, ↓reduceIte, and_true]
            conv_rhs => rw [add_pow, ← Fin.sum_univ_eq_sum_range, Fin.sum_univ_castSucc]
            simp only [Fin.val_last, Fin.val_castSucc, Nat.sub_self, pow_zero, mul_one,
              Nat.choose_self, Nat.cast_one, add_sub_cancel_right]
            let emb : Fin (j : ℕ) → Fin (N + 1) := fun u ↦ ⟨u, by omega⟩
            have himg : (∑ x ∈ Finset.univ.image emb,
                (if (x : ℕ) < (j : ℕ) then (((j : ℕ).choose (x : ℕ) : ℂ)) • G j else 0) τ *
                  (τ : ℂ) ^ (x : ℕ)) =
                G j τ * ∑ i : Fin (j : ℕ),
                  (τ : ℂ) ^ (i : ℕ) * 1 ^ ((j : ℕ) - (i : ℕ)) *
                    (((j : ℕ).choose (i : ℕ) : ℂ)) := by
              rw [Finset.sum_image (g := emb) (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab)),
                Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              simp only [emb, u.isLt, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
              ring
            rw [← himg, ← Finset.sum_subset (Finset.subset_univ _)]
            intro u _ hu
            have hnot : ¬ (u : ℕ) < (j : ℕ) := fun hlt ↦ hu (Finset.mem_image.mpr
              ⟨⟨u, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp [hnot]
          · simp [hjk]
        have hHm := congrFun (eq_zero_of_periodic_sum_tau_pow_eq_zero hH_per hH_sum ⟨m, hm_lt⟩)
        ext τ
        have hτ := hHm τ
        simp only [H, Finset.sum_apply, Pi.zero_apply] at hτ
        rw [Finset.sum_eq_single k] at hτ
        · have hm_lt_k : m < (k : ℕ) := by omega
          simp only [hm_lt_k, le_refl, and_true, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at hτ
          have hch : (((k : ℕ).choose m : ℕ) : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
          exact (mul_eq_zero.mp hτ).resolve_left hch
        · intro j _ hjk
          split_ifs with hcond
          · exfalso; have := Fin.val_ne_of_ne hjk; omega
          · rfl
        · simp
    have hφ_eq : φ = G 0 := by
      ext τ
      rw [heq τ, Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0
        have hk1 : 1 ≤ (k : ℕ) := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hk0)
        simp [hGk_zero k hk1]
      · simp
    rw [hφ_eq]
    exact ⟨hbddG 0, hqG 0⟩

private lemma isTauPolyCusp_quasiModularOrbitBasis {w : ℤ} {r : ℕ} {f : ℍ → ℂ}
    {F : Fin (r + 1) → ℍ → ℂ} (hF : IsQuasiModularWitness ⊤ w r f F)
    {d : ℕ} (hf_q : ∀ n < d, (UpperHalfPlane.qExpansion 1 f).coeff n = 0)
    (s : Fin (r + 1)) :
    IsTauPolyCusp (if s = 0 then d else 0) (quasiModularOrbitBasis r F s) := by
  by_cases hs0 : s = 0
  · subst hs0
    rw [ite_eq_left rfl, quasiModularOrbitBasis_zero, hF.apply_zero]
    have hf_mem : f ∈ quasiModularSubmodule ⊤ w r := mem_quasiModularSubmodule_iff.mpr ⟨F, hF⟩
    simpa using isTauPolyCusp_single
      (mdifferentiable_of_mem_quasiModularSubmodule_top hf_mem)
      (fun τ ↦ by
        have hp := periodic_comp_ofComplex_of_mem_quasiModularSubmodule_top hf_mem (τ : ℂ)
        rw [Function.comp_apply, Function.comp_apply, UpperHalfPlane.ofComplex_apply,
          ← coe_T_smul τ, UpperHalfPlane.ofComplex_apply] at hp
        exact hp)
      (isBoundedAtImInfty_of_mem_quasiModularSubmodule_top hf_mem) hf_q 0
  · rw [ite_eq_right hs0]
    have hfn : quasiModularOrbitBasis r F s = ∑ m : Fin (r + 1),
        if (m : ℕ) ≤ (s : ℕ) then
          (((r - (m : ℕ)).choose ((s : ℕ) - (m : ℕ)) : ℂ) *
            (2 * Real.pi * Complex.I)⁻¹ ^ (m : ℕ)) •
            fun τ : ℍ ↦ F m τ * (τ : ℂ) ^ ((s : ℕ) - (m : ℕ))
        else 0 := by
      ext τ
      simp only [quasiModularOrbitBasis_apply, Finset.sum_apply]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs
      · simp only [Pi.smul_apply, smul_eq_mul]; ring
      · rfl
    rw [hfn]
    induction (Finset.univ : Finset (Fin (r + 1))) using Finset.induction_on with
    | empty => simp [isTauPolyCusp_zero]
    | insert m t hm ih =>
      rw [Finset.sum_insert hm]
      refine isTauPolyCusp_add ?_ ih
      split_ifs with hms
      · exact isTauPolyCusp_smul _ (isTauPolyCusp_single
          ((isQuasiModularWitness_iff.mp hF).1 m) (IsQuasiModularWitness.periodic hF m)
          (IsQuasiModularWitness.isBoundedAtImInfty hF m)
          (fun _ h ↦ absurd h (Nat.not_lt_zero _)) _)
      · exact isTauPolyCusp_zero 0

private lemma isTauPolyCusp_serreMinor {w : ℤ} {r : ℕ} {f : ℍ → ℂ} {F : Fin (r + 1) → ℍ → ℂ}
    (hF : IsQuasiModularWitness ⊤ w r f F)
    {d : ℕ} (hf_q : ∀ n < d, (UpperHalfPlane.qExpansion 1 f).coeff n = 0)
    (rows : Fin (r + 1) → ℕ) :
    IsTauPolyCusp d (fun τ : ℍ ↦ (Matrix.of fun i s : Fin (r + 1) ↦
      Derivative.iteratedSerreDerivative (rows i) (w - (r : ℤ))
        (quasiModularOrbitBasis r F s) τ).det) := by
  have hfn : (fun τ : ℍ ↦ (Matrix.of fun i s : Fin (r + 1) ↦
      Derivative.iteratedSerreDerivative (rows i) (w - (r : ℤ))
        (quasiModularOrbitBasis r F s) τ).det) =
      ∑ σ : Equiv.Perm (Fin (r + 1)),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) •
          ((fun τ : ℍ ↦ Derivative.iteratedSerreDerivative (rows (σ 0)) (w - (r : ℤ))
            (quasiModularOrbitBasis r F 0) τ) *
            ∏ s : Fin r, fun τ : ℍ ↦
              Derivative.iteratedSerreDerivative (rows (σ s.succ)) (w - (r : ℤ))
                (quasiModularOrbitBasis r F s.succ) τ) := by
    ext τ
    simp only [Matrix.det_apply, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply,
      Finset.prod_apply, Fin.prod_univ_succ, Units.smul_def, zsmul_eq_mul, Matrix.of_apply,
      smul_eq_mul]
  rw [hfn]
  induction (Finset.univ : Finset (Equiv.Perm (Fin (r + 1)))) using Finset.induction_on with
  | empty => simp [isTauPolyCusp_zero]
  | insert σ S hσ ih =>
    rw [Finset.sum_insert hσ]
    refine isTauPolyCusp_add (isTauPolyCusp_smul _ ?_) ih
    have h0 : IsTauPolyCusp d (Derivative.iteratedSerreDerivative (rows (σ 0)) (w - (r : ℤ))
        (quasiModularOrbitBasis r F 0)) :=
      isTauPolyCusp_iteratedSerreDerivative _ _
        (by simpa using isTauPolyCusp_quasiModularOrbitBasis hF hf_q 0)
    have hprod : IsTauPolyCusp 0 (∏ s : Fin r,
        Derivative.iteratedSerreDerivative (rows (σ s.succ)) (w - (r : ℤ))
          (quasiModularOrbitBasis r F s.succ)) := by
      induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty]
        have h1 : IsTauPolyCusp 0 (1 : ℍ → ℂ) := by
          have hs := isTauPolyCusp_single mdifferentiable_const (fun _ ↦ rfl)
            isBoundedAtImInfty_one_fn (fun _ hlt ↦ absurd hlt (Nat.not_lt_zero _)) 0
          have heq1 : (fun τ : ℍ ↦ ({ re := 1, im := 0 } : ℂ) * (τ : ℂ) ^ 0) = (1 : ℍ → ℂ) := by
            ext τ
            simp [show ({ re := 1, im := 0 } : ℂ) = 1 from Complex.ext rfl rfl]
          rwa [heq1] at hs
        exact h1
      | insert s T hs ihT =>
        rw [Finset.prod_insert hs]
        have hs' : IsTauPolyCusp 0 (Derivative.iteratedSerreDerivative (rows (σ s.succ))
            (w - (r : ℤ)) (quasiModularOrbitBasis r F s.succ)) :=
          isTauPolyCusp_iteratedSerreDerivative _ _
            (by simpa using isTauPolyCusp_quasiModularOrbitBasis hF hf_q s.succ)
        simpa using isTauPolyCusp_mul hs' ihT
    simpa [add_zero] using isTauPolyCusp_mul h0 hprod

private lemma serreMinor_isModularForm {w : ℤ} {r : ℕ} {f : ℍ → ℂ} {F : Fin (r + 1) → ℍ → ℂ}
    (hF : IsQuasiModularWitness ⊤ w r f F)
    {d : ℕ} (hf_q : ∀ n < d, (UpperHalfPlane.qExpansion 1 f).coeff n = 0)
    (rows : Fin (r + 1) → ℕ) :
    ∃ M : _root_.ModularForm 𝒮ℒ (∑ i : Fin (r + 1), ((w - (r : ℤ)) + 2 * (rows i : ℤ))),
      (M : ℍ → ℂ) = (fun τ : ℍ ↦ (Matrix.of fun i s : Fin (r + 1) ↦
        Derivative.iteratedSerreDerivative (rows i) (w - (r : ℤ))
          (quasiModularOrbitBasis r F s) τ).det) ∧
      ∀ n < d, (UpperHalfPlane.qExpansion 1 M).coeff n = 0 := by
  let K : ℤ := ∑ i : Fin (r + 1), ((w - (r : ℤ)) + 2 * (rows i : ℤ))
  let φ : ℍ → ℂ := fun τ ↦ (Matrix.of fun i s : Fin (r + 1) ↦
    Derivative.iteratedSerreDerivative (rows i) (w - (r : ℤ))
      (quasiModularOrbitBasis r F s) τ).det
  have hy_holo : ∀ s, MDiff (quasiModularOrbitBasis r F s) :=
    mdifferentiable_quasiModularOrbitBasis (isQuasiModularWitness_iff.mp hF).1
  have hφ_holo : MDiff φ := by
    have hfn : φ = ∑ σ : Equiv.Perm (Fin (r + 1)),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) •
          ∏ s : Fin (r + 1),
            Derivative.iteratedSerreDerivative (rows (σ s)) (w - (r : ℤ))
              (quasiModularOrbitBasis r F s) := by
      ext τ; simp [φ, Matrix.det_apply, Finset.sum_apply, Finset.prod_apply, Units.smul_def,
        zsmul_eq_mul]
    rw [hfn]
    refine MDifferentiable.sum fun σ _ ↦ MDifferentiable.const_smul _ ?_
    classical
    exact Finset.prod_induction _ (fun g : ℍ → ℂ ↦ MDiff g) (fun _ _ h₁ h₂ ↦ h₁.mul h₂)
      mdifferentiable_const fun s _ ↦
        Derivative.iteratedSerreDerivative_mdifferentiable _ _ (hy_holo s)
  have hφ_slash : ∀ γ : SL(2, ℤ), φ ∣[K] γ = φ := serreMinor_slash hF rows
  have hφ_per : ∀ τ : ℍ, φ (ModularGroup.T • τ) = φ τ := fun τ ↦ by
    have hT := congrFun (hφ_slash ModularGroup.T) τ
    have hT10 : (ModularGroup.T 1 0 : ℤ) = 0 := by decide
    have hT11 : (ModularGroup.T 1 1 : ℤ) = 1 := by decide
    have hdT : denom ModularGroup.T τ = 1 := by
      rw [ModularGroup.denom_apply, hT10, hT11]; simp
    simpa [SL_slash_apply, hdT] using hT
  obtain ⟨hφ_bdd, hφ_q⟩ := bdd_and_qExpansion_of_isTauPolyCusp_of_periodic
    (isTauPolyCusp_serreMinor hF hf_q rows) hφ_per
  refine ⟨⟨⟨φ, ?_⟩, hφ_holo, ?_⟩, rfl, hφ_q⟩
  · rintro _ ⟨γ, rfl⟩
    exact hφ_slash γ
  · intro c hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [hφ_slash γ]
    exact hφ_bdd

/-- **Low-depth quasimodular Sturm bound**: for $r \le 4$, $w \in \mathbb{Z}$, and
$f \in \widetilde{M}_w^{\le r}(\mathrm{SL}_2(\mathbb{Z}))$, if the $q$-expansion coefficients
$(f(q))_n$ vanish for all
$n < \dim_{\mathbb{C}} \widetilde{M}_w^{\le r}(\mathrm{SL}_2(\mathbb{Z}))$, then $f = 0$. -/
theorem eq_zero_of_mem_quasiModularSubmodule_top_of_qExpansion_coeff_eq_zero
    {w : ℤ} {r : ℕ} (hr : r ≤ 4) {f : ℍ → ℂ}
    (hf : f ∈ quasiModularSubmodule ⊤ w r)
    (hcoeff : ∀ n < Module.finrank ℂ (quasiModularSubmodule ⊤ w r),
      (UpperHalfPlane.qExpansion 1 f).coeff n = 0) :
    f = 0 := by
  by_contra hf0
  have hwe : Even w := Int.not_odd_iff_even.mp fun hw_odd ↦ by
    rw [quasiModularSubmodule_top_eq_bot_of_odd hw_odd r] at hf
    exact hf0 ((Submodule.mem_bot ℂ).mp hf)
  have hw0 : 0 ≤ w := by
    by_contra hlt; push Not at hlt
    rw [eq_bot_quasiModularSubmodule_of_neg ⊤ hlt r] at hf
    exact hf0 ((Submodule.mem_bot ℂ).mp hf)
  set d := Module.finrank ℂ (quasiModularSubmodule ⊤ w r)
  have hd1 : 1 ≤ d :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨f, hf⟩, by simpa using hf0⟩
  obtain ⟨F, hF⟩ := mem_quasiModularSubmodule_iff.mp hf
  have hrow_sum : (∑ i : Fin (r + 1), ((w - (r : ℤ)) + 2 * ((i : ℕ) : ℤ))) =
      ((r + 1 : ℕ) : ℤ) * w := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    have hsum_id : (∑ i : Fin (r + 1), (i : ℕ)) = (r + 1) * r / 2 :=
      (Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) (r + 1)).trans (Finset.sum_range_id (r + 1))
    have hsum_idZ : (∑ i : Fin (r + 1), ((i : ℕ) : ℤ)) =
        (((r + 1) * r / 2 : ℕ) : ℤ) := by
      exact_mod_cast hsum_id
    rw [hsum_idZ]
    have h2 : 2 * (((r + 1) * r / 2 : ℕ) : ℤ) = ((r + 1 : ℕ) : ℤ) * (r : ℤ) := by
      have hev := Nat.even_mul_pred_self (r + 1)
      exact_mod_cast Nat.two_mul_div_two_of_even hev
    linear_combination h2
  obtain ⟨W₀, hW₀_eq, hW₀_q⟩ :=
    serreMinor_isModularForm hF hcoeff (fun i : Fin (r + 1) ↦ (i : ℕ))
  let W : _root_.ModularForm 𝒮ℒ (((r + 1 : ℕ) : ℤ) * w) := W₀.mcast hrow_sum rfl
  have hW_coe : (W : ℍ → ℂ) = Derivative.wronskianDet (quasiModularOrbitBasis r F) := by
    ext τ
    rw [_root_.ModularForm.mcast_apply, congrFun hW₀_eq τ]
    exact serreDet_eq_wronskianDet _
      (mdifferentiable_quasiModularOrbitBasis (isQuasiModularWitness_iff.mp hF).1) τ
  have hW_ne : W ≠ 0 := by
    intro h0
    apply Derivative.wronskianDet_ne_zero_of_linearIndependent
      (mdifferentiable_quasiModularOrbitBasis (isQuasiModularWitness_iff.mp hF).1)
      (linearIndependent_quasiModularOrbitBasis hF hf0)
    rw [← hW_coe, h0]; rfl
  have hW_q : ∀ n < d, (UpperHalfPlane.qExpansion 1 W).coeff n = 0 := fun n hn ↦ by
    rw [_root_.ModularForm.qExpansion_mcast]
    exact hW₀_q n hn
  obtain ⟨hle, hne2, _⟩ := weight_ge_and_ne_two_of_qExpansion_coeff_eq_zero hW_ne hW_q
  rcases eq_or_ne r 0 with rfl | hr0
  · have hd_eq : d = (w / 12).toNat + if w % 12 = 2 then 0 else 1 :=
      finrank_quasiModularSubmodule_top_zero hw0 hwe
    simp only [zero_add, Nat.cast_one, one_mul] at hle hne2
    have hdiv : 0 ≤ w / 12 := Int.ediv_nonneg hw0 (by norm_num)
    split_ifs at hd_eq with hmod <;> omega
  · have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
    have hd_eq : d = (w * ((r : ℤ) + 1) / 12).toNat + if r = 4 ∧ w % 12 = 10 then 0 else 1 :=
      finrank_quasiModularSubmodule_top_of_le_four hr1 hr hw0 hwe
    have hdiv : 0 ≤ w * ((r : ℤ) + 1) / 12 :=
      Int.ediv_nonneg (mul_nonneg hw0 (by positivity)) (by norm_num)
    have hcomm : ((r + 1 : ℕ) : ℤ) * w = w * ((r : ℤ) + 1) := by push_cast; ring
    rw [hcomm] at hle hne2
    split_ifs at hd_eq with h410
    · obtain ⟨rfl, hmod⟩ := h410
      omega
    · omega

/-- Truncated width-$1$ $q$-expansion map
$f \mapsto ((f(q))_0, \dots, (f(q))_{d-1})$ on
$\widetilde{M}_w^{\le r}(\mathrm{SL}_2(\mathbb{Z}))$, where
$d = \dim_{\mathbb{C}} \widetilde{M}_w^{\le r}(\mathrm{SL}_2(\mathbb{Z}))$. -/
def truncatedQExpansionLinearMap (w : ℤ) (r : ℕ) :
    quasiModularSubmodule ⊤ w r →ₗ[ℂ]
      (Fin (Module.finrank ℂ (quasiModularSubmodule ⊤ w r)) → ℂ) where
  toFun f i := (UpperHalfPlane.qExpansion 1 f.1).coeff (i : ℕ)
  map_add' f g := by
    ext i
    rw [Submodule.coe_add, UpperHalfPlane.qExpansion_add
      (analyticAt_cuspFunction_of_mem_quasiModularSubmodule_top f.2)
      (analyticAt_cuspFunction_of_mem_quasiModularSubmodule_top g.2), map_add, Pi.add_apply]
  map_smul' c f := by
    ext i
    rw [Submodule.coe_smul, UpperHalfPlane.qExpansion_smul
      (analyticAt_cuspFunction_of_mem_quasiModularSubmodule_top f.2), map_smul, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, smul_eq_mul]

/-- Entrywise evaluation of `PaperLib.ModularForm.truncatedQExpansionLinearMap`. -/
@[grind =] theorem truncatedQExpansionLinearMap_apply (w : ℤ) (r : ℕ)
    (f : quasiModularSubmodule ⊤ w r)
    (i : Fin (Module.finrank ℂ (quasiModularSubmodule ⊤ w r))) :
    truncatedQExpansionLinearMap w r f i = (UpperHalfPlane.qExpansion 1 f.1).coeff (i : ℕ) := (rfl)

/-- **Truncated $q$-expansion isomorphism**: for $r \le 4$ and $w \in \mathbb{Z}$, projecting onto
the first $d = \dim_{\mathbb{C}} \widetilde{M}_w^{\le r}(\mathrm{SL}_2(\mathbb{Z}))$ Fourier
coefficients is a $\mathbb{C}$-linear isomorphism
$\widetilde{M}_w^{\le r}(\mathrm{SL}_2(\mathbb{Z})) \simeq_{\mathbb{C}} \mathbb{C}^d$. -/
def truncatedQExpansionEquiv {r : ℕ} (hr : r ≤ 4) (w : ℤ) :
    quasiModularSubmodule ⊤ w r ≃ₗ[ℂ]
      (Fin (Module.finrank ℂ (quasiModularSubmodule ⊤ w r)) → ℂ) :=
  have hinj : Function.Injective (truncatedQExpansionLinearMap w r) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    rw [LinearMap.mem_ker] at hf
    exact Subtype.ext (eq_zero_of_mem_quasiModularSubmodule_top_of_qExpansion_coeff_eq_zero hr f.2
      fun n hn ↦ congrFun hf ⟨n, hn⟩)
  (LinearEquiv.ofInjective (truncatedQExpansionLinearMap w r) hinj).trans
    (LinearEquiv.ofTop (LinearMap.range (truncatedQExpansionLinearMap w r))
      (Submodule.eq_top_of_finrank_eq
        ((LinearEquiv.ofInjective (truncatedQExpansionLinearMap w r) hinj).finrank_eq.symm.trans
          (by simp))))

/-- Underlying linear map of `PaperLib.ModularForm.truncatedQExpansionEquiv`. -/
theorem toLinearMap_truncatedQExpansionEquiv {r : ℕ} (hr : r ≤ 4) (w : ℤ) :
    (truncatedQExpansionEquiv hr w :
      quasiModularSubmodule ⊤ w r →ₗ[ℂ]
        (Fin (Module.finrank ℂ (quasiModularSubmodule ⊤ w r)) → ℂ)) =
      truncatedQExpansionLinearMap w r := by
  ext f i; rfl

/-- Forward application of `PaperLib.ModularForm.truncatedQExpansionEquiv`. -/
@[grind =] theorem truncatedQExpansionEquiv_apply {r : ℕ} (hr : r ≤ 4) (w : ℤ)
    (f : quasiModularSubmodule ⊤ w r)
    (i : Fin (Module.finrank ℂ (quasiModularSubmodule ⊤ w r))) :
    truncatedQExpansionEquiv hr w f i = (UpperHalfPlane.qExpansion 1 f.1).coeff (i : ℕ) := (rfl)

/-- Inverse coefficient extraction for `PaperLib.ModularForm.truncatedQExpansionEquiv`. -/
@[simp] theorem truncatedQExpansionEquiv_symm_apply_coeff {r : ℕ} (hr : r ≤ 4) (w : ℤ)
    (v : Fin (Module.finrank ℂ (quasiModularSubmodule ⊤ w r)) → ℂ)
    (i : Fin (Module.finrank ℂ (quasiModularSubmodule ⊤ w r))) :
    (UpperHalfPlane.qExpansion 1 ((truncatedQExpansionEquiv hr w).symm v : ℍ → ℂ)).coeff (i : ℕ) =
      v i :=
  congrFun ((truncatedQExpansionEquiv hr w).apply_symm_apply v) i

end SturmBound

end ModularForm

end PaperLib

end

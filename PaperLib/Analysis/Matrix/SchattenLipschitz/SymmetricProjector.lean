module

public import PaperLib.Analysis.Matrix.SchattenLipschitz.ProductBounds
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite

import Mathlib.Data.Sym.Card
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Data.Sym.Basic

/-!
# Symmetric-Subspace Orthogonal Projectors and Rank-Restricted Schatten Bounds

For a finite index set `I` and copy count `t : ℕ`, this module constructs the tensor-copy
permutation unitaries `Matrix.permTensorMatrix` on `Fin t → I`, the orthogonal projector
`Matrix.symProjector` onto the symmetric subspace $\mathrm{Sym}_t(\mathbb{K}^I)$, Burnside's
orbit-counting formula $\mathrm{Tr}(\Pi_{I,t}) = \binom{|I|+t-1}{t}$, commutation and support
identities with uniform $t$-fold Kronecker powers, exact Schatten $p$-norms and matrix rank of
idempotent Hermitian projections, and the projector-supported Schatten bound
$\|M\|_p \le (\mathrm{Re}\,\mathrm{Tr}\,P)^{1/p}\|M\|_\infty$, all proved under standard Lean
axioms.

## Main declarations

- `Matrix.permTensorMatrix`, `Matrix.symProjector`, `Matrix.isHermitian_symProjector`,
  `Matrix.posSemidef_symProjector`, `Matrix.symProjector_mul_self`,
  `Matrix.l2_opNorm_symProjector_le_one`, `Matrix.schattenNorm_of_isHermitian_idem`,
  `Matrix.schattenNorm_symProjector`:
  the symmetric-subspace orthogonal projector $\Pi_{I,t}$ and its spectral/Schatten norms.
- `Matrix.trace_symProjector`, `Matrix.rank_symProjector`,
  `Matrix.commute_symProjector_piKronecker`, `Matrix.symProjector_mul_piKronecker_rankOne`,
  `Matrix.piKronecker_rankOne_mul_symProjector`,
  `Matrix.schattenNorm_le_trace_rpow_mul_l2_opNorm`,
  `Matrix.schattenNorm_le_choose_rpow_mul_l2_opNorm_of_symProjector`:
  Burnside's trace formula $\mathrm{Tr}(\Pi_{I,t}) = \binom{|I|+t-1}{t}$, Kronecker
  commutation/support identities, and projector-supported norm bounds
  $\|M\|_p \le (\mathrm{Re}\,\mathrm{Tr}\,P)^{1/p}\|M\|_\infty$.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

/-! ### 1. Tensor-permutation matrices and the symmetric-subspace projector -/

section SymmetricProjector

variable {𝕜 I : Type*} [RCLike 𝕜] (t : ℕ)

/-- Permutation matrix acting on `Fin t → I` by permuting tensor copies via
`σ ∈ Equiv.Perm (Fin t)`: `(permTensorMatrix t σ) i j = if i ∘ σ = j then 1 else 0`. -/
def permTensorMatrix [DecidableEq I] (σ : Equiv.Perm (Fin t)) :
    Matrix (Fin t → I) (Fin t → I) 𝕜 :=
  of fun i j ↦ if i ∘ σ = j then 1 else 0

/-- Definitional expansion of `Matrix.permTensorMatrix`. -/
theorem permTensorMatrix_def [DecidableEq I] (σ : Equiv.Perm (Fin t)) :
    (permTensorMatrix t σ : Matrix (Fin t → I) (Fin t → I) 𝕜) =
      of fun i j ↦ if i ∘ σ = j then 1 else 0 := rfl

@[simp, grind =]
theorem permTensorMatrix_apply [DecidableEq I] (σ : Equiv.Perm (Fin t)) (i j : Fin t → I) :
    (permTensorMatrix t σ : Matrix (Fin t → I) (Fin t → I) 𝕜) i j =
      if i ∘ σ = j then 1 else 0 := rfl

@[simp]
theorem permTensorMatrix_one [DecidableEq I] :
    (permTensorMatrix (𝕜 := 𝕜) (I := I) t 1) = 1 := by
  classical
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

@[simp]
theorem permTensorMatrix_conjTranspose [DecidableEq I] (σ : Equiv.Perm (Fin t)) :
    (permTensorMatrix (𝕜 := 𝕜) (I := I) t σ)ᴴ = permTensorMatrix t σ⁻¹ := by
  classical
  ext i j
  simp only [conjTranspose_apply, permTensorMatrix_apply, Equiv.Perm.inv_def]
  have hiff : j ∘ ⇑σ = i ↔ i ∘ ⇑σ.symm = j := by
    constructor
    · intro h; ext k; simpa using (congrFun h (σ.symm k)).symm
    · intro h; ext k; simpa using (congrFun h (σ k)).symm
  by_cases h : i ∘ ⇑σ.symm = j <;> simp [hiff, h]

end SymmetricProjector

section SymProj

variable (𝕜 I : Type*) [RCLike 𝕜] [DecidableEq I] (t : ℕ)

/-- Orthogonal projector onto the symmetric subspace $\mathrm{Sym}_t(\mathbb{K}^I)$ inside
$(\mathbb{K}^I)^{\otimes t}$:
$$\Pi_{I,t} = \frac{1}{t!} \sum_{\sigma \in S_t} P_\sigma.$$ -/
def symProjector : Matrix (Fin t → I) (Fin t → I) 𝕜 :=
  ((Nat.factorial t : 𝕜)⁻¹) • ∑ σ : Equiv.Perm (Fin t), permTensorMatrix t σ

/-- Definitional expansion of `Matrix.symProjector`. -/
theorem symProjector_def :
    symProjector 𝕜 I t =
      ((Nat.factorial t : 𝕜)⁻¹) • ∑ σ : Equiv.Perm (Fin t), permTensorMatrix t σ := rfl

end SymProj

section SymmetricProjector

variable {𝕜 I : Type*} [RCLike 𝕜] (t : ℕ)

theorem isHermitian_symProjector [DecidableEq I] : (symProjector 𝕜 I t).IsHermitian := by
  rw [Matrix.IsHermitian, symProjector_def, conjTranspose_smul, conjTranspose_sum]
  have hc : star ((Nat.factorial t : 𝕜)⁻¹) = ((Nat.factorial t : 𝕜)⁻¹) := by
    rw [star_inv₀, RCLike.star_def, map_natCast]
  rw [hc]
  congr 1
  simp_rw [permTensorMatrix_conjTranspose]
  exact Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin t))) _ _ fun _ ↦ rfl

@[simp]
theorem symProjector_conjTranspose [DecidableEq I] : (symProjector 𝕜 I t)ᴴ = symProjector 𝕜 I t :=
  isHermitian_symProjector t

section PermMul

variable [Fintype I] [DecidableEq I]

@[simp]
theorem permTensorMatrix_mul (σ τ : Equiv.Perm (Fin t)) :
    (permTensorMatrix (𝕜 := 𝕜) (I := I) t σ) * permTensorMatrix t τ =
      permTensorMatrix t (σ * τ) := by
  classical
  ext i j
  simp only [Matrix.mul_apply, permTensorMatrix_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rfl

theorem permTensorMatrix_mem_unitaryGroup (σ : Equiv.Perm (Fin t)) :
    (permTensorMatrix (𝕜 := 𝕜) (I := I) t σ) ∈ Matrix.unitaryGroup (Fin t → I) 𝕜 := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, permTensorMatrix_conjTranspose,
    permTensorMatrix_mul, mul_inv_cancel, permTensorMatrix_one]

theorem l2_opNorm_permTensorMatrix_le_one (σ : Equiv.Perm (Fin t)) :
    ‖(permTensorMatrix (𝕜 := 𝕜) (I := I) t σ)‖ ≤ 1 := by
  have hmem := permTensorMatrix_mem_unitaryGroup (𝕜 := 𝕜) (I := I) t σ
  have hsq : ‖(permTensorMatrix (𝕜 := 𝕜) (I := I) t σ)‖ ^ 2 ≤ 1 := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self]
    have hmul : (permTensorMatrix (𝕜 := 𝕜) (I := I) t σ)ᴴ * permTensorMatrix t σ = 1 :=
      Unitary.coe_star_mul_self ⟨_, hmem⟩
    rw [hmul]
    exact l2_opNorm_one_le
  nlinarith [norm_nonneg (permTensorMatrix (𝕜 := 𝕜) (I := I) t σ)]

@[simp]
theorem permTensorMatrix_mul_symProjector (σ : Equiv.Perm (Fin t)) :
    permTensorMatrix t σ * symProjector 𝕜 I t = symProjector 𝕜 I t := by
  rw [symProjector_def, Matrix.mul_smul, Finset.mul_sum]
  simp_rw [permTensorMatrix_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ ↦ rfl

@[simp]
theorem symProjector_mul_permTensorMatrix (σ : Equiv.Perm (Fin t)) :
    symProjector 𝕜 I t * permTensorMatrix t σ = symProjector 𝕜 I t := by
  rw [symProjector_def, Matrix.smul_mul, Finset.sum_mul]
  simp_rw [permTensorMatrix_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun _ ↦ rfl

@[simp]
theorem symProjector_mul_self :
    symProjector 𝕜 I t * symProjector 𝕜 I t = symProjector 𝕜 I t := by
  conv_lhs => arg 1; rw [symProjector_def]
  rw [Matrix.smul_mul, Finset.sum_mul]
  have hsum : (∑ σ : Equiv.Perm (Fin t),
      permTensorMatrix (𝕜 := 𝕜) (I := I) t σ * symProjector 𝕜 I t) =
      ∑ _σ : Equiv.Perm (Fin t), symProjector 𝕜 I t :=
    Finset.sum_congr rfl fun σ _ ↦ permTensorMatrix_mul_symProjector t σ
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos t).ne'), one_smul]

omit [Fintype I] in
theorem posSemidef_symProjector [Finite I] : (symProjector 𝕜 I t).PosSemidef := by
  have := Fintype.ofFinite I
  have hsq : symProjector 𝕜 I t = (symProjector 𝕜 I t)ᴴ * symProjector 𝕜 I t := by
    rw [symProjector_conjTranspose, symProjector_mul_self]
  rw [hsq]
  exact posSemidef_conjTranspose_mul_self _

theorem l2_opNorm_symProjector_le_one : ‖symProjector 𝕜 I t‖ ≤ 1 := by
  have heq : ‖symProjector 𝕜 I t‖ ^ 2 = 1 * ‖symProjector 𝕜 I t‖ := by
    calc ‖symProjector 𝕜 I t‖ ^ 2
        = ‖(symProjector 𝕜 I t)ᴴ * symProjector 𝕜 I t‖ := by
          rw [sq, l2_opNorm_conjTranspose_mul_self]
      _ = ‖symProjector 𝕜 I t‖ := by
          rw [symProjector_conjTranspose, symProjector_mul_self]
      _ = 1 * ‖symProjector 𝕜 I t‖ := (one_mul _).symm
  have hsq : ‖symProjector 𝕜 I t‖ ^ 2 ≤ 1 * ‖symProjector 𝕜 I t‖ := heq.le
  rcases eq_or_lt_of_le (norm_nonneg (symProjector 𝕜 I t)) with h0 | hpos
  · rw [← h0]; exact zero_le_one
  · nlinarith

/-- Burnside-type trace formula for the symmetric-subspace projector:
`Tr(symProjector 𝕜 I t) = ((Fintype.card I + t - 1).choose t : 𝕜)`. -/
theorem trace_symProjector :
    (symProjector 𝕜 I t).trace = (((Fintype.card I + t - 1).choose t : ℕ) : 𝕜) := by
  classical
  have hsum_nat :
      ∑ σ : Equiv.Perm (Fin t), (Finset.univ.filter fun f : Fin t → I ↦ f ∘ σ = f).card =
        Nat.factorial t * Fintype.card (Sym I t) := by
    have hswap :
        ∑ σ : Equiv.Perm (Fin t), (Finset.univ.filter fun f : Fin t → I ↦ f ∘ σ = f).card =
          ∑ f : Fin t → I, (Finset.univ.filter fun σ : Equiv.Perm (Fin t) ↦ f ∘ σ = f).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, ← Finset.sum_fiberwise Finset.univ Sym.ofFn]
    have hterm (s : Sym I t) :
        (∑ f : Fin t → I with Sym.ofFn f = s,
          (Finset.univ.filter fun σ : Equiv.Perm (Fin t) ↦ f ∘ σ = f).card) =
          Nat.factorial t := by
      obtain ⟨f₀, rfl⟩ := Sym.ofFn_surjective s
      let choosePerm (f : Fin t → I) (hf : Sym.ofFn f = Sym.ofFn f₀) : Equiv.Perm (Fin t) :=
        Classical.choose (Sym.ofFn_eq_ofFn_iff.mp hf.symm)
      have hchoosePerm (f : Fin t → I) (hf : Sym.ofFn f = Sym.ofFn f₀) :
          f₀ ∘ ⇑(choosePerm f hf) = f :=
        Classical.choose_spec (Sym.ofFn_eq_ofFn_iff.mp hf.symm)
      have hchoosePerm_congr {f₁ f₂ : Fin t → I} (hf₁ : Sym.ofFn f₁ = Sym.ofFn f₀)
          (hf₂ : Sym.ofFn f₂ = Sym.ofFn f₀) (heq : f₁ = f₂) :
          choosePerm f₁ hf₁ = choosePerm f₂ hf₂ := by
        subst heq; rfl
      have hconst : ∀ f ∈ Finset.univ.filter (fun f : Fin t → I ↦ Sym.ofFn f = Sym.ofFn f₀),
          (Finset.univ.filter fun σ : Equiv.Perm (Fin t) ↦ f ∘ σ = f).card =
            (Finset.univ.filter fun σ : Equiv.Perm (Fin t) ↦ f₀ ∘ σ = f₀).card := by
        intro f hf
        rw [Finset.mem_filter] at hf
        let τ₀ := choosePerm f hf.2
        have hτ₀ : f₀ ∘ ⇑τ₀ = f := hchoosePerm f hf.2
        refine Finset.card_bij (fun σ _ ↦ τ₀ * σ * τ₀⁻¹) ?_ ?_ ?_
        · intro σ hσ
          rw [Finset.mem_filter] at hσ ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          ext k
          have hk := congrFun hσ.2 (τ₀⁻¹ k)
          calc (f₀ ∘ ⇑(τ₀ * σ * τ₀⁻¹)) k = (f₀ ∘ ⇑τ₀) (σ (τ₀⁻¹ k)) := rfl
            _ = f (σ (τ₀⁻¹ k)) := by rw [hτ₀]
            _ = f (τ₀⁻¹ k) := hk
            _ = f₀ k := by
              have := congrFun hτ₀ (τ₀⁻¹ k)
              simpa using this.symm
        · intro σ₁ _ σ₂ _ h
          exact mul_right_cancel (mul_left_cancel h)
        · intro μ hμ
          rw [Finset.mem_filter] at hμ
          refine ⟨τ₀⁻¹ * μ * τ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · ext k
            calc (f ∘ ⇑(τ₀⁻¹ * μ * τ₀)) k = f (τ₀⁻¹ (μ (τ₀ k))) := rfl
              _ = f₀ (μ (τ₀ k)) := by rw [← hτ₀]; simp
              _ = f₀ (τ₀ k) := congrFun hμ.2 (τ₀ k)
              _ = f k := congrFun hτ₀ k
          · simp [mul_assoc]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      have hbij : Equiv.Perm (Fin t) ≃
          {f : Fin t → I // Sym.ofFn f = Sym.ofFn f₀} ×
          {σ : Equiv.Perm (Fin t) // f₀ ∘ σ = f₀} :=
        { toFun := fun τ ↦
            let f := f₀ ∘ ⇑τ
            ⟨⟨f, Sym.ofFn_comp_perm τ f₀⟩,
              ⟨τ * (choosePerm f (Sym.ofFn_comp_perm τ f₀))⁻¹, by
                ext k
                have hk := congrFun (hchoosePerm f (Sym.ofFn_comp_perm τ f₀))
                  ((choosePerm f (Sym.ofFn_comp_perm τ f₀))⁻¹ k)
                simpa [f, Equiv.Perm.mul_apply] using hk.symm⟩⟩
          invFun := fun p ↦ p.2.1 * choosePerm p.1.1 p.1.2
          left_inv := fun τ ↦ by simp
          right_inv := by
            intro ⟨⟨f, hf⟩, ⟨μ, hμ⟩⟩
            have hfc : f₀ ∘ ⇑(μ * choosePerm f hf) = f := by
              ext k
              calc f₀ (μ (choosePerm f hf k)) = (f₀ ∘ ⇑μ) (choosePerm f hf k) := rfl
                _ = f₀ (choosePerm f hf k) := by rw [hμ]
                _ = f k := congrFun (hchoosePerm f hf) k
            refine Prod.ext (Subtype.ext hfc) (Subtype.ext ?_)
            dsimp only
            rw [hchoosePerm_congr (Sym.ofFn_comp_perm (μ * choosePerm f hf) f₀) hf hfc]
            simp }
      have hcard_prod := Fintype.card_congr hbij
      rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin, Fintype.card_subtype,
        Fintype.card_subtype] at hcard_prod
      exact hcard_prod.symm
    rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm]
  have htr_sum :
      (symProjector 𝕜 I t).trace =
        ((Nat.factorial t : 𝕜)⁻¹) *
          ((Nat.factorial t * Fintype.card (Sym I t) : ℕ) : 𝕜) := by
    rw [symProjector_def, trace_smul, trace_sum, smul_eq_mul]
    congr 1
    have hperm (σ : Equiv.Perm (Fin t)) :
        (permTensorMatrix (𝕜 := 𝕜) (I := I) t σ).trace =
          ((Finset.univ.filter fun f : Fin t → I ↦ f ∘ σ = f).card : 𝕜) := by
      simp only [trace, diag_apply, permTensorMatrix_apply, Finset.sum_boole]
    simp_rw [hperm, ← Nat.cast_sum, hsum_nat]
  rw [htr_sum, Nat.cast_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos t).ne'), one_mul,
    Sym.card_sym_eq_choose]

/-- `symProjector 𝕜 I t` commutes with the `t`-fold Kronecker power of any matrix `M`. -/
theorem commute_symProjector_piKronecker (M : Matrix I I 𝕜) :
    Commute (symProjector 𝕜 I t) (piKronecker fun _ : Fin t ↦ M) := by
  have hperm (σ : Equiv.Perm (Fin t)) :
      permTensorMatrix t σ * piKronecker (fun _ : Fin t ↦ M) =
        piKronecker (fun _ : Fin t ↦ M) * permTensorMatrix t σ := by
    ext i j
    simp only [Matrix.mul_apply, permTensorMatrix_apply, piKronecker_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    have hinv : (∑ x : Fin t → I, if x ∘ ⇑σ = j then ∏ r, M (i r) (x r) else 0) =
        ∏ r, M (i r) ((j ∘ ⇑σ.symm) r) := by
      rw [Finset.sum_eq_single (j ∘ ⇑σ.symm)]
      · have hcomp : (j ∘ ⇑σ.symm) ∘ ⇑σ = j := by
          ext r; simp [Function.comp_apply]
        simp [hcomp]
      · intro x _ hx
        have hne : x ∘ ⇑σ ≠ j := fun h ↦ hx (by
          ext r; simpa [Function.comp_apply] using congrFun h (σ.symm r))
        split_ifs with h
        · exact absurd h hne
        · rfl
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    simp only [Finset.mem_univ, ↓reduceIte, hinv]
    refine Fintype.prod_equiv σ _ _ fun r ↦ ?_
    simp [Function.comp_apply]
  rw [Commute, SemiconjBy, symProjector_def, Matrix.smul_mul, Matrix.mul_smul,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun σ _ ↦ hperm σ

/-- Any rank-1 `t`-fold Kronecker tensor `piKronecker (fun _ ↦ of fun a b ↦ v a * star (v b))` is
supported in the symmetric subspace: multiplying on the left by `symProjector` fixes it. -/
theorem symProjector_mul_piKronecker_rankOne (v : I → 𝕜) :
    symProjector 𝕜 I t *
        piKronecker (fun _ : Fin t ↦ of fun a b ↦ v a * star (v b)) =
      piKronecker (fun _ : Fin t ↦ of fun a b ↦ v a * star (v b)) := by
  let R : Matrix I I 𝕜 := of fun a b ↦ v a * star (v b)
  have hperm (σ : Equiv.Perm (Fin t)) :
      permTensorMatrix t σ * piKronecker (fun _ : Fin t ↦ R) =
        piKronecker (fun _ : Fin t ↦ R) := by
    ext i j
    simp only [Matrix.mul_apply, permTensorMatrix_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, piKronecker_apply, R, of_apply,
      Finset.prod_mul_distrib]
    congr 1
    exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl
  rw [symProjector_def, Matrix.smul_mul, Finset.sum_mul]
  have hsum : (∑ σ : Equiv.Perm (Fin t),
      permTensorMatrix (𝕜 := 𝕜) (I := I) t σ * piKronecker (fun _ : Fin t ↦ R)) =
      ∑ _σ : Equiv.Perm (Fin t), piKronecker (fun _ : Fin t ↦ R) :=
    Finset.sum_congr rfl fun σ _ ↦ hperm σ
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_pos t).ne'), one_smul]

/-- Right multiplication of a rank-1 `t`-fold Kronecker tensor by `symProjector 𝕜 I t` fixes it. -/
theorem piKronecker_rankOne_mul_symProjector (v : I → 𝕜) :
    piKronecker (fun _ : Fin t ↦ of fun a b ↦ v a * star (v b)) *
        symProjector 𝕜 I t =
      piKronecker (fun _ : Fin t ↦ of fun a b ↦ v a * star (v b)) := by
  rw [← (commute_symProjector_piKronecker t _).eq, symProjector_mul_piKronecker_rankOne]

end PermMul

end SymmetricProjector

/-! ### 2. Orthogonal projector Schatten norms and rank-restricted bounds -/

section ProjectorNorms

variable {𝕜 N : Type*} [RCLike 𝕜] [Fintype N] [DecidableEq N]

private lemma eigenvalues_eq_zero_or_one_of_idem {P : Matrix N N 𝕜} (hH : P.IsHermitian)
    (hId : P * P = P) (i : N) :
    hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
  let U : Matrix N N 𝕜 := (hH.eigenvectorUnitary : Matrix N N 𝕜)
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hspec : P = U * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * Uᴴ := by
    have hst := hH.spectral_theorem
    rwa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose] at hst
  have hdiag_sq : (diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix N N 𝕜) *
      diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
      diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    have h1 : Uᴴ * (P * P) * U = diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
        diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      calc Uᴴ * (P * P) * U
          = (Uᴴ * U) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (Uᴴ * U) *
              diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (Uᴴ * U) := by
            conv_lhs => rw [hspec]
            simp only [Matrix.mul_assoc]
        _ = diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
              diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
            rw [hU, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, Matrix.one_mul]
    have h2 : Uᴴ * P * U = diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
      calc Uᴴ * P * U
          = (Uᴴ * U) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (Uᴴ * U) := by
            conv_lhs => rw [hspec]
            simp only [Matrix.mul_assoc]
        _ = diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
            rw [hU, Matrix.one_mul, Matrix.mul_one]
    rw [← h1, hId, h2]
  have hii := congrFun₂ hdiag_sq i i
  simp only [diagonal_mul_diagonal, diagonal_apply_eq, Function.comp_apply,
    ← RCLike.ofReal_mul] at hii
  have hre : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i :=
    RCLike.ofReal_injective hii
  have hfac : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- Schatten `p`-norm of any orthogonal projector `P` (`Pᴴ = P` and `P * P = P`):
`‖P‖_p = (Re P.trace) ^ (1 / p)` for all `p > 0`. -/
theorem schattenNorm_of_isHermitian_idem {p : ℝ} (hp : 0 < p) {P : Matrix N N 𝕜}
    (hH : P.IsHermitian) (hId : P * P = P) :
    schattenNorm p P = (RCLike.re P.trace) ^ (1 / p) := by
  have hpsd : P.PosSemidef := by
    have h1 : P = Pᴴ * P := by rw [hH.eq, hId]
    rw [h1]
    exact posSemidef_conjTranspose_mul_self P
  rw [schattenNorm_eq_re_trace_rpow, abs_of_posSemidef hpsd,
    CFC.rpow_eq_cfc_real hpsd.nonneg, hH.trace_cfc]
  have htr : (∑ i : N, (hH.eigenvalues i ^ p : ℝ)) = RCLike.re P.trace := by
    have htr_id : P.trace = ∑ i : N, ((hH.eigenvalues i : ℝ) : 𝕜) := by
      have h1 := hH.trace_cfc (fun x : ℝ ↦ x)
      rwa [cfc_id' ℝ P hH.isSelfAdjoint] at h1
    have hre_tr : RCLike.re P.trace = ∑ i : N, hH.eigenvalues i := by
      rw [htr_id, map_sum]
      simp
    rw [hre_tr]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eigenvalues_eq_zero_or_one_of_idem hH hId i with h0 | h1
    · rw [h0, Real.zero_rpow hp.ne']
    · rw [h1, Real.one_rpow]
  rw [map_sum]
  simp_rw [RCLike.ofReal_re]
  rw [htr]

/-- Schatten `p`-norm of `symProjector 𝕜 I t`:
`‖symProjector 𝕜 I t‖_p = ((Fintype.card I + t - 1).choose t : ℝ) ^ (1 / p)` for `p > 0`. -/
theorem schattenNorm_symProjector {I : Type*} [Fintype I] [DecidableEq I] (t : ℕ) {p : ℝ}
    (hp : 0 < p) :
    schattenNorm p (symProjector 𝕜 I t) =
      (((Fintype.card I + t - 1).choose t : ℕ) : ℝ) ^ (1 / p) := by
  rw [schattenNorm_of_isHermitian_idem hp (isHermitian_symProjector t) (symProjector_mul_self t),
    trace_symProjector, ← RCLike.ofReal_natCast, RCLike.ofReal_re]

/-- Matrix rank of `symProjector 𝕜 I t` equals `(Fintype.card I + t - 1).choose t`. -/
theorem rank_symProjector {I : Type*} [Fintype I] [DecidableEq I] (t : ℕ) :
    (symProjector 𝕜 I t).rank = (Fintype.card I + t - 1).choose t := by
  have hH := isHermitian_symProjector (𝕜 := 𝕜) (I := I) t
  have hId := symProjector_mul_self (𝕜 := 𝕜) (I := I) t
  have hcard : (symProjector 𝕜 I t).rank =
      (Finset.univ.filter fun i : Fin (Fintype.card (Fin t → I)) ↦
        hH.eigenvalues₀ i ≠ 0).card := by
    rw [hH.rank_eq_card_non_zero_eigenvalues₀, Fintype.card_subtype]
  have htr : RCLike.re (symProjector 𝕜 I t).trace =
      ((Finset.univ.filter fun i : Fin t → I ↦ hH.eigenvalues i ≠ 0).card : ℝ) := by
    have htr_id : (symProjector 𝕜 I t).trace =
        ∑ i : Fin t → I, ((hH.eigenvalues i : ℝ) : 𝕜) := by
      have h1 := hH.trace_cfc (fun x : ℝ ↦ x)
      rwa [cfc_id' ℝ _ hH.isSelfAdjoint] at h1
    rw [htr_id, map_sum]
    simp only [RCLike.ofReal_re, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases eigenvalues_eq_zero_or_one_of_idem hH hId i with h0 | h1
    · simp [h0]
    · simp [h1]
  have heq_card : (Finset.univ.filter fun i : Fin t → I ↦ hH.eigenvalues i ≠ 0).card =
      (Finset.univ.filter fun i : Fin (Fintype.card (Fin t → I)) ↦ hH.eigenvalues₀ i ≠ 0).card := by
    symm
    refine Finset.card_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin t → I))))
      fun i ↦ ?_
    rw [Finset.mem_filter, Finset.mem_filter, hH.eigenvalues_apply_equivOfCardEq i]
    simp
  have hnat_real : ((symProjector 𝕜 I t).rank : ℝ) =
      ((Fintype.card I + t - 1).choose t : ℝ) := by
    rw [hcard, ← heq_card, ← htr, trace_symProjector, ← RCLike.ofReal_natCast, RCLike.ofReal_re]
  exact Nat.cast_injective hnat_real

/-- Rank-restricted Schatten `p`-norm bound via left support projection: if `P` is an orthogonal
projector (`Pᴴ = P`, `P * P = P`) and `P * M = M`, then for `1 ≤ p`:
`‖M‖_p ≤ (Re P.trace) ^ (1 / p) * ‖M‖`. -/
theorem schattenNorm_le_trace_rpow_mul_l2_opNorm {p : ℝ} (hp : 1 ≤ p) {P M : Matrix N N 𝕜}
    (hH : P.IsHermitian) (hId : P * P = P) (hPM : P * M = M) :
    schattenNorm p M ≤ (RCLike.re P.trace) ^ (1 / p) * ‖M‖ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  calc schattenNorm p M = schattenNorm p (P * M) := by rw [hPM]
    _ ≤ schattenNorm p P * ‖M‖ := (schattenNorm_mul_le_min hp P M).trans (min_le_left _ _)
    _ = (RCLike.re P.trace) ^ (1 / p) * ‖M‖ := by rw [schattenNorm_of_isHermitian_idem hp0 hH hId]

/-- Specialization of `schattenNorm_le_trace_rpow_mul_l2_opNorm` to the symmetric projector
`symProjector 𝕜 I t`: if `symProjector 𝕜 I t * M = M` and `1 ≤ p`, then
`‖M‖_p ≤ ((Fintype.card I + t - 1).choose t : ℝ) ^ (1 / p) * ‖M‖`. -/
theorem schattenNorm_le_choose_rpow_mul_l2_opNorm_of_symProjector {I : Type*} [Fintype I]
    [DecidableEq I] (t : ℕ) {p : ℝ} (hp : 1 ≤ p) {M : Matrix (Fin t → I) (Fin t → I) 𝕜}
    (hPM : symProjector 𝕜 I t * M = M) :
    schattenNorm p M ≤ (((Fintype.card I + t - 1).choose t : ℕ) : ℝ) ^ (1 / p) * ‖M‖ := by
  calc schattenNorm p M
      ≤ (RCLike.re (symProjector 𝕜 I t).trace) ^ (1 / p) * ‖M‖ :=
        schattenNorm_le_trace_rpow_mul_l2_opNorm hp (isHermitian_symProjector t)
          (symProjector_mul_self t) hPM
    _ = (((Fintype.card I + t - 1).choose t : ℕ) : ℝ) ^ (1 / p) * ‖M‖ := by
        rw [trace_symProjector, ← RCLike.ofReal_natCast, RCLike.ofReal_re]

end ProjectorNorms

end Matrix

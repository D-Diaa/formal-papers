module

public import PaperLib.Combinatorics.Matroid.QPolymatroid.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Orthogonal

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Bilinear Duality and Minors of `q`-Polymatroids

Bilinear duality of `q`-polymatroids with respect to a non-degenerate symmetric bilinear form on a
finite-dimensional vector space, preservation of integer denominators and `q`-matroids, independence
of the dual up to linear equivalence on the choice of bilinear form, duality of uniform
`q`-matroids, restriction, deletion, contraction, and deletion--contraction duality.

## Main definitions

- `PaperLib.QPolymatroid.dual`, `PaperLib.QPolymatroid.dualEquiv`,
  `PaperLib.QPolymatroid.Equiv.dual`: the bilinear dual `q`-polymatroid, canonical equivalence
  between duals for different bilinear forms, and functoriality of duality.
- `PaperLib.QPolymatroid.restrict`, `PaperLib.QPolymatroid.delete`,
  `PaperLib.QPolymatroid.contract`, `PaperLib.QPolymatroid.deleteDualEquiv`: restriction, deletion,
  contraction minors, and the canonical deletion--contraction duality equivalence.

## Main results

- `PaperLib.QPolymatroid.orthogonal_sup`, `PaperLib.QPolymatroid.orthogonal_inf_eq_sup`,
  `PaperLib.QPolymatroid.finrank_add_finrank_orthogonal`,
  `PaperLib.QPolymatroid.orthogonal_orthogonal_eq`: lattice and dimension identities for orthogonal
  complements under non-degenerate symmetric bilinear forms.
- `PaperLib.QPolymatroid.dual_rk`, `PaperLib.QPolymatroid.dual_rank`,
  `PaperLib.QPolymatroid.dual_dual`, `PaperLib.QPolymatroid.isDenominator_dual_iff_of_nat`,
  `PaperLib.QPolymatroid.isQMatroid_dual_iff`,
  `PaperLib.QPolymatroid.exists_dual_not_isDenominator_non_int`: dual rank formula, biduality,
  invariance of natural-number denominators and `q`-matroids, and a non-integer denominator
  counterexample over `ZMod 2`.
- `PaperLib.QPolymatroid.dual_isEquiv`, `PaperLib.QPolymatroid.IsEquiv.dual`,
  `PaperLib.QPolymatroid.dual_uniform`: independence of the dual on the bilinear form up to
  equivalence, equivalence invariance, and duality for uniform `q`-matroids.
- `PaperLib.QPolymatroid.restrict_rk`, `PaperLib.QPolymatroid.restrict_rank`,
  `PaperLib.QPolymatroid.restrict_isQMatroid`, `PaperLib.QPolymatroid.delete_rk`,
  `PaperLib.QPolymatroid.delete_rank`, `PaperLib.QPolymatroid.delete_isQMatroid`,
  `PaperLib.QPolymatroid.contract_rk`, `PaperLib.QPolymatroid.contract_rank`,
  `PaperLib.QPolymatroid.contract_isQMatroid`: rank formulas and `q`-matroid preservation for
  minors.
- `PaperLib.QPolymatroid.exists_nondegenerate_isSymm_bilinForm`,
  `PaperLib.QPolymatroid.delete_dual_isEquiv_dual_contract`,
  `PaperLib.QPolymatroid.delete_isEquiv_dual_contract_dual`,
  `PaperLib.QPolymatroid.contract_dual_isEquiv_dual_delete`,
  `PaperLib.QPolymatroid.contract_isEquiv_dual_delete_dual`: existence of non-degenerate symmetric
  bilinear forms on finite-dimensional spaces and deletion--contraction duality.

## References

- H. Gluesing-Luerssen and B. Jany, *$q$-polymatroids and their relation to rank-metric codes*
  (2022), Journal of Algebraic Combinatorics, doi:10.1007/s10801-022-01129-y.
- R. Lidl and H. Niederreiter, *Finite Fields* (1996), Cambridge University Press,
  doi:10.1017/cbo9780511525926.
- J. Oxley, *Matroid Theory* (2011), 2nd ed., Oxford University Press,
  doi:10.1093/acprof:oso/9780198566946.001.0001.
- A. Ravagnani, *Rank-metric codes and their duality theory* (2015), Designs, Codes and
  Cryptography 80(1), 197–216, doi:10.1007/s10623-015-0077-3.
- K. Shiromoto, *Codes with the rank metric and matroids* (2018), Designs, Codes and
  Cryptography 87(8), 1765–1776, doi:10.1007/s10623-018-0576-0.
-/

public section

namespace PaperLib

namespace QPolymatroid

/-! ### 1. Orthogonal Complements for Non-degenerate Symmetric Bilinear Forms -/

section OrthogonalHelpers
variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- The orthogonal complement of a sum of two subspaces is the intersection of their orthogonal
complements. -/
theorem orthogonal_sup (B : LinearMap.BilinForm F E) (V W : Submodule F E) :
    B.orthogonal (V ⊔ W) = B.orthogonal V ⊓ B.orthogonal W :=
  Submodule.orthogonalBilin_sup (B := B) V W

/-- Dimension identity for orthogonal complements under a non-degenerate bilinear form in finite
dimension. -/
theorem finrank_add_finrank_orthogonal [FiniteDimensional F E] {B : LinearMap.BilinForm F E}
    (hB : B.Nondegenerate) (V : Submodule F E) :
    Module.finrank F V + Module.finrank F (B.orthogonal V) = Module.finrank F E := by
  have h1 := B.finrank_orthogonal hB V
  have h2 := Submodule.finrank_le V
  omega

/-- Double orthogonal complement equals the original subspace for a non-degenerate symmetric
bilinear form in finite dimension. -/
theorem orthogonal_orthogonal_eq [FiniteDimensional F E] {B : LinearMap.BilinForm F E}
    (hB : B.Nondegenerate) (hSymm : B.IsSymm) (V : Submodule F E) :
    B.orthogonal (B.orthogonal V) = V :=
  B.orthogonal_orthogonal hB hSymm.isRefl V

/-- The orthogonal complement of an intersection of two subspaces is the sum of their orthogonal
complements for a non-degenerate symmetric bilinear form in finite dimension. -/
theorem orthogonal_inf_eq_sup [FiniteDimensional F E] {B : LinearMap.BilinForm F E}
    (hB : B.Nondegenerate) (hSymm : B.IsSymm) (V W : Submodule F E) :
    B.orthogonal (V ⊓ W) = B.orthogonal V ⊔ B.orthogonal W := by
  calc
    B.orthogonal (V ⊓ W)
        = B.orthogonal (B.orthogonal (B.orthogonal V) ⊓ B.orthogonal (B.orthogonal W)) := by
          rw [orthogonal_orthogonal_eq hB hSymm V, orthogonal_orthogonal_eq hB hSymm W]
    _ = B.orthogonal (B.orthogonal (B.orthogonal V ⊔ B.orthogonal W)) := by
          rw [← orthogonal_sup]
    _ = B.orthogonal V ⊔ B.orthogonal W :=
          orthogonal_orthogonal_eq hB hSymm (B.orthogonal V ⊔ B.orthogonal W)

end OrthogonalHelpers

/-! ### 2. Bilinear Duality of `q`-Polymatroids -/

section Dual
variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

private lemma exists_subspace_isCompl_of_le [FiniteDimensional F E] {A C : Submodule F E}
    (hAC : A ≤ C) :
    ∃ U : Submodule F E, A ⊔ U = C ∧ A ⊓ U = ⊥ ∧
      Module.finrank F A + Module.finrank F U = Module.finrank F C := by
  obtain ⟨U', hCompl⟩ := Submodule.exists_isCompl (A.comap C.subtype)
  let U : Submodule F E := U'.map C.subtype
  have hmapA : (A.comap C.subtype).map C.subtype = A :=
    Submodule.map_comap_eq_self (by simpa [Submodule.range_subtype] using hAC)
  have hsup : A ⊔ U = C := by
    rw [← hmapA, ← Submodule.map_sup, hCompl.sup_eq_top, Submodule.map_subtype_top]
  have hinf : A ⊓ U = ⊥ := by
    rw [← hmapA, ← Submodule.map_inf _ (Submodule.injective_subtype C),
      hCompl.inf_eq_bot, Submodule.map_bot]
  have hdim : Module.finrank F A + Module.finrank F U = Module.finrank F C := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq A U
    rw [hsup, hinf, finrank_bot, add_zero] at h
    exact h.symm
  exact ⟨U, hsup, hinf, hdim⟩

/-- The bilinear dual `q`-polymatroid of `M` with respect to a non-degenerate symmetric bilinear
form `B`, defined by `rk V = Module.finrank F V + M.rk (B.orthogonal V) - M.rk ⊤`. -/
@[expose]
noncomputable def dual [FiniteDimensional F E] (M : QPolymatroid F E) (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hSymm : B.IsSymm) : QPolymatroid F E where
  rk V := Module.finrank F V + M.rk (B.orthogonal V) - M.rk ⊤
  rk_nonneg V := by
    obtain ⟨W, hCompl⟩ := Submodule.exists_isCompl (B.orthogonal V)
    have hdim1 : Module.finrank F (B.orthogonal V) + Module.finrank F W = Module.finrank F E :=
      Submodule.finrank_add_eq_of_isCompl hCompl
    have hdim2 : Module.finrank F V + Module.finrank F (B.orthogonal V) = Module.finrank F E :=
      finrank_add_finrank_orthogonal hB V
    have hdimWV : Module.finrank F W = Module.finrank F V := by omega
    have hsub := M.rk_submod (B.orthogonal V) W
    rw [hCompl.sup_eq_top, hCompl.inf_eq_bot, rk_bot, add_zero] at hsub
    have hWle : M.rk W ≤ Module.finrank F V := by
      rw [← hdimWV]
      exact M.rk_le_finrank W
    linarith
  rk_le_finrank' V _ := by
    have hle : M.rk (B.orthogonal V) ≤ M.rk ⊤ := M.rk_le_top (B.orthogonal V)
    linarith
  rk_mono' V W hVW := by
    obtain ⟨U, hsup, hinf, hdimU⟩ := exists_subspace_isCompl_of_le (B.orthogonal_le hVW)
    have hdimV := finrank_add_finrank_orthogonal hB V
    have hdimW := finrank_add_finrank_orthogonal hB W
    have hdim_nat : Module.finrank F V + Module.finrank F U = Module.finrank F W := by omega
    have hdim_rat : (Module.finrank F V : ℚ) + (Module.finrank F U : ℚ) =
        (Module.finrank F W : ℚ) := by exact_mod_cast hdim_nat
    have hsub := M.rk_submod (B.orthogonal W) U
    rw [hsup, hinf, rk_bot, add_zero] at hsub
    have hUle : M.rk U ≤ Module.finrank F U := M.rk_le_finrank U
    linarith
  rk_submod' V W := by
    rw [orthogonal_sup B V W, orthogonal_inf_eq_sup hB hSymm V W]
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq V W
    have hdim_rat : (Module.finrank F ↥(V ⊔ W) : ℚ) + (Module.finrank F ↥(V ⊓ W) : ℚ) =
        (Module.finrank F V : ℚ) + (Module.finrank F W : ℚ) := by
      simp only [← Nat.cast_add, hdim]
    have hsub := M.rk_submod (B.orthogonal V) (B.orthogonal W)
    linarith

/-- Evaluation of the rank function of the bilinear dual `M.dual B hB hSymm`. -/
@[simp] lemma dual_rk [FiniteDimensional F E] (M : QPolymatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hSymm : B.IsSymm)
    (V : Submodule F E) :
    (M.dual B hB hSymm).rk V = Module.finrank F V + M.rk (B.orthogonal V) - M.rk ⊤ := rfl

/-- The total rank of the bilinear dual equals `Module.finrank F E - M.rank`. -/
theorem dual_rank [FiniteDimensional F E] (M : QPolymatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hSymm : B.IsSymm) :
    (M.dual B hB hSymm).rank = Module.finrank F E - M.rank := by
  rw [rank_def, dual_rk, finrank_top, B.orthogonal_top_eq_bot hB, rk_bot, add_zero, rank_def]

/-- Biduality: taking the bilinear dual twice with respect to the same non-degenerate symmetric
bilinear form recovers `M`. -/
theorem dual_dual [FiniteDimensional F E] (M : QPolymatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hSymm : B.IsSymm) :
    (M.dual B hB hSymm).dual B hB hSymm = M := by
  ext V
  rw [dual_rk, dual_rk, orthogonal_orthogonal_eq hB hSymm V, rk_top, rk_top, dual_rank, rank_def]
  have hdim : (Module.finrank F V : ℚ) + (Module.finrank F (B.orthogonal V) : ℚ) =
      (Module.finrank F E : ℚ) := by
    exact_mod_cast finrank_add_finrank_orthogonal hB V
  linarith

private lemma isDenominator_dual_of_nat [FiniteDimensional F E] (M : QPolymatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hSymm : B.IsSymm)
    {k : ℕ} (hk : 0 < k) (hM : M.IsDenominator k) :
    (M.dual B hB hSymm).IsDenominator k := by
  have hk_pos : (0 : ℚ) < k := Nat.cast_pos.mpr hk
  refine ⟨hk_pos, fun V ↦ ?_⟩
  obtain ⟨a, ha⟩ := hM.2 (B.orthogonal V)
  obtain ⟨b, hb⟩ := hM.2 ⊤
  have hnn : 0 ≤ (k : ℚ) * (M.dual B hB hSymm).rk V :=
    mul_nonneg hk_pos.le ((M.dual B hB hSymm).rk_nonneg V)
  have hcalc : (k : ℚ) * (M.dual B hB hSymm).rk V =
      ((k * Module.finrank F V + a : ℕ) : ℚ) - (b : ℚ) := by
    rw [dual_rk, mul_sub, mul_add, ha, hb]
    push_cast
    ring
  have hle : b ≤ k * Module.finrank F V + a := by
    rw [← Nat.cast_le (α := ℚ)]
    linarith
  refine ⟨k * Module.finrank F V + a - b, ?_⟩
  rw [Nat.cast_sub hle, hcalc]

/-- A positive natural number `k` is a denominator of `M.dual B hB hSymm` if and only if it is a
denominator of `M`. -/
theorem isDenominator_dual_iff_of_nat [FiniteDimensional F E] (M : QPolymatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hSymm : B.IsSymm)
    (k : ℕ) (hk : 0 < k) :
    (M.dual B hB hSymm).IsDenominator k ↔ M.IsDenominator k := by
  refine ⟨fun hD ↦ ?_, isDenominator_dual_of_nat M B hB hSymm hk⟩
  rw [← M.dual_dual B hB hSymm]
  exact isDenominator_dual_of_nat (M.dual B hB hSymm) B hB hSymm hk hD

/-- The bilinear dual of `M` is a `q`-matroid if and only if `M` is a `q`-matroid. -/
theorem isQMatroid_dual_iff [FiniteDimensional F E] (M : QPolymatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hSymm : B.IsSymm) :
    (M.dual B hB hSymm).IsQMatroid ↔ M.IsQMatroid := by
  rw [isQMatroid_iff_isDenominator_one, isQMatroid_iff_isDenominator_one]
  simpa using M.isDenominator_dual_iff_of_nat B hB hSymm 1 zero_lt_one

/-- Counterexample showing that non-integer denominators are not preserved by duality: on
`Fin 2 → ZMod 2` equipped with the standard dot product, the `q`-polymatroid with
`rk V = (2 / 3) * finrank V` has denominator `3 / 2`, whereas its dual assigns rank `1 / 3` to
every `1`-dimensional subspace and therefore does not have denominator `3 / 2`. -/
theorem exists_dual_not_isDenominator_non_int :
    ∃ (M : QPolymatroid (ZMod 2) (Fin 2 → ZMod 2))
      (B : LinearMap.BilinForm (ZMod 2) (Fin 2 → ZMod 2))
      (hB : B.Nondegenerate) (hSymm : B.IsSymm),
      M.IsDenominator (3 / 2) ∧ ¬ (M.dual B hB hSymm).IsDenominator (3 / 2) := by
  let M : QPolymatroid (ZMod 2) (Fin 2 → ZMod 2) :=
    { rk := fun V ↦ (2 / 3 : ℚ) * Module.finrank (ZMod 2) V
      rk_nonneg := fun V ↦ mul_nonneg (by norm_num) (Nat.cast_nonneg _)
      rk_le_finrank' := fun V _ ↦ by
        linarith [Nat.cast_nonneg (α := ℚ) (Module.finrank (ZMod 2) V)]
      rk_mono' := fun V W hVW ↦ by
        have hle : (Module.finrank (ZMod 2) V : ℚ) ≤ Module.finrank (ZMod 2) W :=
          Nat.cast_le.mpr (Submodule.finrank_mono hVW)
        linarith
      rk_submod' := fun V W ↦ by
        have hdim := Submodule.finrank_sup_add_finrank_inf_eq V W
        have hdim_rat : (Module.finrank (ZMod 2) ↥(V ⊔ W) : ℚ) +
            (Module.finrank (ZMod 2) ↥(V ⊓ W) : ℚ) =
            Module.finrank (ZMod 2) V + Module.finrank (ZMod 2) W := by
          simp only [← Nat.cast_add, hdim]
        linarith }
  let B : LinearMap.BilinForm (ZMod 2) (Fin 2 → ZMod 2) :=
    (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)).toBilin'
  have hB : B.Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' 1 (by simp)
  have hSymm : B.IsSymm :=
    (Matrix.isSymm_toBilin'_iff_isSymm (M := (1 : Matrix (Fin 2) (Fin 2) (ZMod 2)))).mpr
      Matrix.transpose_one
  refine ⟨M, B, hB, hSymm, ?_, ?_⟩
  · refine ⟨by norm_num, fun V ↦ ⟨Module.finrank (ZMod 2) V, ?_⟩⟩
    change (3 / 2 : ℚ) * ((2 / 3 : ℚ) * Module.finrank (ZMod 2) V) = Module.finrank (ZMod 2) V
    ring
  · intro hD
    let v₀ : Fin 2 → ZMod 2 := Pi.single 0 1
    have hv₀ : v₀ ≠ 0 := by
      intro h0
      have h00 := congrFun h0 0
      simp [v₀] at h00
    let L : Submodule (ZMod 2) (Fin 2 → ZMod 2) := Submodule.span (ZMod 2) {v₀}
    have hL_dim : Module.finrank (ZMod 2) L = 1 := finrank_span_singleton hv₀
    have hE_dim : Module.finrank (ZMod 2) (Fin 2 → ZMod 2) = 2 := by simp
    have hOrth_dim : Module.finrank (ZMod 2) (B.orthogonal L) = 1 := by
      have h := finrank_add_finrank_orthogonal hB L
      omega
    have hL_dual : (M.dual B hB hSymm).rk L = 1 / 3 := by
      rw [dual_rk]
      change (Module.finrank (ZMod 2) L : ℚ) +
        (2 / 3 : ℚ) * Module.finrank (ZMod 2) (B.orthogonal L) -
        (2 / 3 : ℚ) * Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) = 1 / 3
      rw [hL_dim, hOrth_dim, finrank_top, hE_dim]
      norm_num
    obtain ⟨k, hk⟩ := hD.2 L
    rw [hL_dual] at hk
    have h2 : (1 : ℚ) = (2 * k : ℕ) := by
      push_cast
      linarith
    have hnat : 1 = 2 * k := Nat.cast_injective h2
    omega

/-- Canonical equivalence between the bilinear duals of `M` formed with respect to two
non-degenerate symmetric bilinear forms `B₁` and `B₂` on `E`. -/
@[expose]
noncomputable def dualEquiv [FiniteDimensional F E] (M : QPolymatroid F E)
    (B₁ : LinearMap.BilinForm F E) (hB₁ : B₁.Nondegenerate) (hSymm₁ : B₁.IsSymm)
    (B₂ : LinearMap.BilinForm F E) (hB₂ : B₂.Nondegenerate) (hSymm₂ : B₂.IsSymm) :
    (M.dual B₁ hB₁ hSymm₁).Equiv (M.dual B₂ hB₂ hSymm₂) where
  toLinearEquiv := (B₁.toDual hB₁).trans (B₂.toDual hB₂).symm
  rk_map' V := by
    let φ : E ≃ₗ[F] E := (B₁.toDual hB₁).trans (B₂.toDual hB₂).symm
    have hpair : ∀ v w : E, B₂ (φ v) w = B₁ v w := by
      intro v w
      change B₂ ((B₂.toDual hB₂).symm (B₁.toDual hB₁ v)) w = B₁ v w
      rw [LinearMap.BilinForm.apply_toDual_symm_apply]
      rfl
    have horth : B₂.orthogonal (V.map φ.toLinearMap) = B₁.orthogonal V := by
      ext w
      simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_map,
        LinearEquiv.coe_coe, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact forall₂_congr fun v _ ↦ by rw [hpair v w]
    rw [dual_rk, dual_rk, horth, φ.finrank_map_eq V]

/-- Up to linear equivalence, the bilinear dual of `M` is independent of the choice of
non-degenerate symmetric bilinear form. -/
theorem dual_isEquiv [FiniteDimensional F E] (M : QPolymatroid F E)
    (B₁ : LinearMap.BilinForm F E) (hB₁ : B₁.Nondegenerate) (hSymm₁ : B₁.IsSymm)
    (B₂ : LinearMap.BilinForm F E) (hB₂ : B₂.Nondegenerate) (hSymm₂ : B₂.IsSymm) :
    (M.dual B₁ hB₁ hSymm₁).IsEquiv (M.dual B₂ hB₂ hSymm₂) :=
  ⟨M.dualEquiv B₁ hB₁ hSymm₁ B₂ hB₂ hSymm₂⟩

/-- Functoriality of bilinear duality along a `q`-polymatroid equivalence. -/
@[expose]
noncomputable def Equiv.dual {E₁ E₂ : Type*} [AddCommGroup E₁] [Module F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₁] [FiniteDimensional F E₂]
    {M₁ : QPolymatroid F E₁} {M₂ : QPolymatroid F E₂} (e : Equiv M₁ M₂)
    (B₁ : LinearMap.BilinForm F E₁) (hB₁ : B₁.Nondegenerate) (hSymm₁ : B₁.IsSymm)
    (B₂ : LinearMap.BilinForm F E₂) (hB₂ : B₂.Nondegenerate) (hSymm₂ : B₂.IsSymm) :
    Equiv (M₁.dual B₁ hB₁ hSymm₁) (M₂.dual B₂ hB₂ hSymm₂) where
  toLinearEquiv :=
    (B₁.toDual hB₁).trans (e.toLinearEquiv.dualMap.symm.trans (B₂.toDual hB₂).symm)
  rk_map' V := by
    let ψ : E₁ ≃ₗ[F] E₂ := e.toLinearEquiv
    let φ : E₁ ≃ₗ[F] E₂ := (B₁.toDual hB₁).trans (ψ.dualMap.symm.trans (B₂.toDual hB₂).symm)
    have hpair : ∀ u w : E₁, B₂ (φ u) (ψ w) = B₁ u w := by
      intro u w
      change B₂ ((B₂.toDual hB₂).symm (ψ.dualMap.symm (B₁.toDual hB₁ u))) (ψ w) = B₁ u w
      rw [LinearMap.BilinForm.apply_toDual_symm_apply]
      have hdual := LinearEquiv.dualMap_apply ψ (ψ.dualMap.symm (B₁.toDual hB₁ u)) w
      rw [LinearEquiv.apply_symm_apply] at hdual
      exact hdual.symm
    have horth : B₂.orthogonal (V.map φ.toLinearMap) = (B₁.orthogonal V).map ψ.toLinearMap := by
      ext y
      rw [Submodule.mem_map_equiv]
      simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_map,
        LinearEquiv.coe_coe, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      refine forall₂_congr fun u _ ↦ ?_
      have hy : y = ψ (ψ.symm y) := (ψ.apply_symm_apply y).symm
      conv_lhs => rw [hy, hpair u (ψ.symm y)]
    have htop_rk : M₂.rk ⊤ = M₁.rk ⊤ := by
      have htop : (⊤ : Submodule F E₁).map ψ.toLinearMap = (⊤ : Submodule F E₂) := by
        rw [Submodule.map_top, LinearEquiv.range]
      rw [← htop, e.rk_map ⊤]
    rw [dual_rk, dual_rk, horth, φ.finrank_map_eq V, e.rk_map (B₁.orthogonal V), htop_rk]

/-- Equivalence invariance of bilinear duality: if `M₁` and `M₂` are equivalent, then their
bilinear duals with respect to any non-degenerate symmetric bilinear forms are equivalent. -/
theorem IsEquiv.dual {E₁ E₂ : Type*} [AddCommGroup E₁] [Module F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₁] [FiniteDimensional F E₂]
    {M₁ : QPolymatroid F E₁} {M₂ : QPolymatroid F E₂} (h : IsEquiv M₁ M₂)
    (B₁ : LinearMap.BilinForm F E₁) (hB₁ : B₁.Nondegenerate) (hSymm₁ : B₁.IsSymm)
    (B₂ : LinearMap.BilinForm F E₂) (hB₂ : B₂.Nondegenerate) (hSymm₂ : B₂.IsSymm) :
    IsEquiv (M₁.dual B₁ hB₁ hSymm₁) (M₂.dual B₂ hB₂ hSymm₂) :=
  let ⟨e⟩ := h; ⟨e.dual B₁ hB₁ hSymm₁ B₂ hB₂ hSymm₂⟩

/-- The bilinear dual of the uniform `q`-matroid `uniform F E k` (`k ≤ Module.finrank F E`) is
`uniform F E (Module.finrank F E - k)`. -/
theorem dual_uniform [FiniteDimensional F E] (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hSymm : B.IsSymm) {k : ℕ} (hk : k ≤ Module.finrank F E) :
    (uniform F E k).dual B hB hSymm = uniform F E (Module.finrank F E - k) := by
  ext V
  rw [dual_rk, rk_top, uniform_rank hk, uniform_rk, uniform_rk]
  have hdim := finrank_add_finrank_orthogonal hB V
  have hnat : Module.finrank F V + min k (Module.finrank F (B.orthogonal V)) =
      min (Module.finrank F E - k) (Module.finrank F V) + k := by
    simp only [Nat.min_def]
    split_ifs <;> omega
  have hrat : (Module.finrank F V : ℚ) + (min k (Module.finrank F (B.orthogonal V)) : ℕ) =
      (min (Module.finrank F E - k) (Module.finrank F V) : ℕ) + (k : ℚ) := by
    exact_mod_cast hnat
  rw [Nat.cast_min, Nat.cast_min] at hrat
  linarith

end Dual

/-! ### 3. Restriction, Deletion, and Contraction -/

section Minors
variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- Restriction `M |_ X` of a `q`-polymatroid `M` to a subspace `X ≤ E`, with rank
`rk W = M.rk (W.map X.subtype)` for `W ≤ X`. -/
@[expose]
def restrict (M : QPolymatroid F E) (X : Submodule F E) : QPolymatroid F X where
  rk W := M.rk (W.map X.subtype)
  rk_nonneg W := M.rk_nonneg (W.map X.subtype)
  rk_le_finrank' W _ := by
    rw [← Submodule.finrank_map_subtype_eq X W]
    exact M.rk_le_finrank' (W.map X.subtype) inferInstance
  rk_mono' _ _ hVW := M.rk_mono (Submodule.map_mono hVW)
  rk_submod' V W := by
    rw [Submodule.map_sup, Submodule.map_inf _ (Submodule.injective_subtype X)]
    exact M.rk_submod (V.map X.subtype) (W.map X.subtype)

/-- Evaluation of the rank function of the restriction `M.restrict X`. -/
@[simp] lemma restrict_rk (M : QPolymatroid F E) (X : Submodule F E) (W : Submodule F X) :
    (M.restrict X).rk W = M.rk (W.map X.subtype) := rfl

/-- The total rank of `M.restrict X` equals `M.rk X`. -/
lemma restrict_rank (M : QPolymatroid F E) (X : Submodule F E) :
    (M.restrict X).rank = M.rk X := by
  rw [rank_def, restrict_rk, Submodule.map_subtype_top]

/-- Restriction preserves the property of being a `q`-matroid. -/
lemma restrict_isQMatroid (M : QPolymatroid F E) (X : Submodule F E) (hM : M.IsQMatroid) :
    (M.restrict X).IsQMatroid :=
  fun W ↦ hM (W.map X.subtype)

/-- Deletion `M \ X` of a subspace `X ≤ E` with respect to a non-degenerate symmetric bilinear
form `B`, defined as the restriction of `M` to `B.orthogonal X`. -/
@[expose]
def delete [FiniteDimensional F E] (M : QPolymatroid F E) (B : LinearMap.BilinForm F E)
    (hB : B.Nondegenerate) (hSymm : B.IsSymm) (X : Submodule F E) :
    QPolymatroid F (B.orthogonal X) where
  rk W := M.rk (W.map (B.orthogonal X).subtype)
  rk_nonneg W := (M.restrict (B.orthogonal X)).rk_nonneg W
  rk_le_finrank' W _ := by
    rw [← Submodule.finrank_map_subtype_eq (B.orthogonal X) W,
      ← orthogonal_orthogonal_eq hB hSymm (W.map (B.orthogonal X).subtype)]
    exact M.rk_le_finrank (B.orthogonal (B.orthogonal (W.map (B.orthogonal X).subtype)))
  rk_mono' _ _ hVW := (M.restrict (B.orthogonal X)).rk_mono hVW
  rk_submod' V W := (M.restrict (B.orthogonal X)).rk_submod V W

/-- Evaluation of the rank function of the deletion `M.delete B hB hSymm X`. -/
@[simp] lemma delete_rk [FiniteDimensional F E] (M : QPolymatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hSymm : B.IsSymm)
    (X : Submodule F E) (W : Submodule F (B.orthogonal X)) :
    (M.delete B hB hSymm X).rk W = M.rk (W.map (B.orthogonal X).subtype) := rfl

/-- The total rank of `M.delete B hB hSymm X` equals `M.rk (B.orthogonal X)`. -/
lemma delete_rank [FiniteDimensional F E] (M : QPolymatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hSymm : B.IsSymm)
    (X : Submodule F E) :
    (M.delete B hB hSymm X).rank = M.rk (B.orthogonal X) :=
  M.restrict_rank (B.orthogonal X)

/-- Deletion preserves the property of being a `q`-matroid. -/
lemma delete_isQMatroid [FiniteDimensional F E] (M : QPolymatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hSymm : B.IsSymm)
    (X : Submodule F E) (hM : M.IsQMatroid) :
    (M.delete B hB hSymm X).IsQMatroid :=
  M.restrict_isQMatroid (B.orthogonal X) hM

private lemma finrank_comap_mkQ [FiniteDimensional F E] (X : Submodule F E)
    (V : Submodule F (E ⧸ X)) :
    Module.finrank F (V.comap X.mkQ) = Module.finrank F V + Module.finrank F X := by
  let f : V.comap X.mkQ →ₗ[F] E ⧸ X := X.mkQ.domRestrict (V.comap X.mkQ)
  have hrange : LinearMap.range f = V := by
    ext y
    simp only [LinearMap.mem_range, f, LinearMap.domRestrict_apply, Subtype.exists,
      Submodule.mem_comap]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · obtain ⟨x, rfl⟩ := X.mkQ_surjective y
      exact ⟨x, hy, rfl⟩
  have hker_map : (LinearMap.ker f).map (V.comap X.mkQ).subtype = X := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, hyker, rfl⟩
      have hy0 : f ⟨y, hy⟩ = 0 := hyker
      exact (Submodule.Quotient.mk_eq_zero X).mp hy0
    · intro hx
      have hx0 : X.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero X).mpr hx
      exact ⟨⟨x, by simp [Submodule.mem_comap, hx0]⟩,
        by simpa [f, LinearMap.mem_ker] using hx0, rfl⟩
  have hker_dim : Module.finrank F (LinearMap.ker f) = Module.finrank F X := by
    rw [← Submodule.finrank_map_subtype_eq (V.comap X.mkQ) (LinearMap.ker f), hker_map]
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker_dim] at h
  exact h.symm

private lemma comap_mkQ_sup (X : Submodule F E) (V W : Submodule F (E ⧸ X)) :
    (V ⊔ W).comap X.mkQ = V.comap X.mkQ ⊔ W.comap X.mkQ := by
  have hV : V = (V.comap X.mkQ).map X.mkQ :=
    (Submodule.map_comap_eq_of_surjective X.mkQ_surjective V).symm
  have hW : W = (W.comap X.mkQ).map X.mkQ :=
    (Submodule.map_comap_eq_of_surjective X.mkQ_surjective W).symm
  conv_lhs => rw [hV, hW, ← Submodule.map_sup, Submodule.comap_map_mkQ]
  rw [← sup_assoc, sup_eq_right.mpr (Submodule.le_comap_mkQ X V)]

/-- Contraction `M / X` of a subspace `X ≤ E` from a `q`-polymatroid `M`, defined on `E ⧸ X` by
`rk V = M.rk (V.comap X.mkQ) - M.rk X`. -/
@[expose]
def contract [FiniteDimensional F E] (M : QPolymatroid F E) (X : Submodule F E) :
    QPolymatroid F (E ⧸ X) where
  rk V := M.rk (V.comap X.mkQ) - M.rk X
  rk_nonneg V := sub_nonneg.mpr (M.rk_mono (Submodule.le_comap_mkQ X V))
  rk_le_finrank' V _ := by
    obtain ⟨W, hsup, hinf, hdim⟩ := exists_subspace_isCompl_of_le (Submodule.le_comap_mkQ X V)
    have hdimV := finrank_comap_mkQ X V
    have hdimW : Module.finrank F W = Module.finrank F V := by omega
    have hsub := M.rk_submod X W
    rw [hsup, hinf, rk_bot, add_zero] at hsub
    have hWle : M.rk W ≤ Module.finrank F V := by
      rw [← hdimW]
      exact M.rk_le_finrank W
    linarith
  rk_mono' _ _ hVW := sub_le_sub_right (M.rk_mono (Submodule.comap_mono hVW)) (M.rk X)
  rk_submod' V W := by
    rw [comap_mkQ_sup X V W, Submodule.comap_inf]
    have hsub := M.rk_submod (V.comap X.mkQ) (W.comap X.mkQ)
    linarith

/-- Evaluation of the rank function of the contraction `M.contract X`. -/
@[simp] lemma contract_rk [FiniteDimensional F E] (M : QPolymatroid F E) (X : Submodule F E)
    (V : Submodule F (E ⧸ X)) :
    (M.contract X).rk V = M.rk (V.comap X.mkQ) - M.rk X := rfl

/-- The total rank of `M.contract X` equals `M.rk ⊤ - M.rk X`. -/
lemma contract_rank [FiniteDimensional F E] (M : QPolymatroid F E) (X : Submodule F E) :
    (M.contract X).rank = M.rk ⊤ - M.rk X := by
  rw [rank_def, contract_rk, Submodule.comap_top]

/-- Contraction preserves the property of being a `q`-matroid. -/
lemma contract_isQMatroid [FiniteDimensional F E] (M : QPolymatroid F E) (X : Submodule F E)
    (hM : M.IsQMatroid) :
    (M.contract X).IsQMatroid := by
  intro V
  obtain ⟨a, ha⟩ := hM (V.comap X.mkQ)
  obtain ⟨b, hb⟩ := hM X
  have hle : b ≤ a := by
    rw [← Nat.cast_le (α := ℚ), ← hb, ← ha]
    exact M.rk_mono (Submodule.le_comap_mkQ X V)
  refine ⟨a - b, ?_⟩
  rw [contract_rk, ha, hb, Nat.cast_sub hle]

end Minors

/-! ### 4. Deletion--Contraction Duality -/

section DeletionContractionDuality
variable {F E : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- Every finite-dimensional vector space over a field admits a non-degenerate symmetric bilinear
form (constructed as the standard dot product in a finite basis). -/
theorem exists_nondegenerate_isSymm_bilinForm [FiniteDimensional F E] :
    ∃ B : LinearMap.BilinForm F E, B.Nondegenerate ∧ B.IsSymm := by
  let b := Module.finBasis F E
  refine ⟨Matrix.toBilin b 1, ?_, ?_⟩
  · exact LinearMap.BilinForm.nondegenerate_of_det_ne_zero (Matrix.toBilin b 1) b (by simp)
  · exact (Matrix.isSymm_toBilin_iff_isSymm b).mpr Matrix.transpose_one

/-- Canonical equivalence `((M.delete B hB hSymm X).dual B₀ hB₀ hSymm₀).Equiv
((M.dual B hB hSymm).contract X)` for any non-degenerate symmetric bilinear forms `B` on `E` and
`B₀` on `B.orthogonal X`. -/
@[expose]
noncomputable def deleteDualEquiv [FiniteDimensional F E] (M : QPolymatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hSymm : B.IsSymm)
    (X : Submodule F E)
    (B₀ : LinearMap.BilinForm F (B.orthogonal X)) (hB₀ : B₀.Nondegenerate) (hSymm₀ : B₀.IsSymm) :
    ((M.delete B hB hSymm X).dual B₀ hB₀ hSymm₀).Equiv ((M.dual B hB hSymm).contract X) where
  toLinearEquiv :=
    ((X.liftQ ((B.orthogonal X).subtype.dualMap.comp (B.toDual hB).toLinearMap) (by
      intro x hx
      rw [LinearMap.mem_ker]
      ext z
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.dualMap_apply,
        Submodule.coe_subtype, LinearMap.BilinForm.toDual_def, LinearMap.zero_apply]
      exact (LinearMap.BilinForm.mem_orthogonal_iff.mp z.2) x hx)).linearEquivOfInjective
      (by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro q hq
        obtain ⟨v, rfl⟩ := X.mkQ_surjective q
        rw [LinearMap.mem_ker] at hq
        have hv : v ∈ B.orthogonal (B.orthogonal X) := by
          rw [LinearMap.BilinForm.mem_orthogonal_iff]
          intro z hz
          have h0 := congrFun (congrArg DFunLike.coe hq) ⟨z, hz⟩
          rw [Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
            LinearEquiv.coe_coe, LinearMap.dualMap_apply, Submodule.coe_subtype,
            LinearMap.BilinForm.toDual_def, LinearMap.zero_apply] at h0
          exact hSymm.eq v z ▸ h0
        rw [orthogonal_orthogonal_eq hB hSymm X] at hv
        exact (Submodule.Quotient.mk_eq_zero X).mpr hv)
      (by
        rw [Subspace.dual_finrank_eq]
        have h1 := Submodule.finrank_quotient_add_finrank X
        have h2 := finrank_add_finrank_orthogonal hB X
        omega)).trans (B₀.toDual hB₀).symm |>.symm
  rk_map' W := by
    let ψ_map := X.liftQ ((B.orthogonal X).subtype.dualMap.comp (B.toDual hB).toLinearMap) (by
      intro x hx
      rw [LinearMap.mem_ker]
      ext z
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.dualMap_apply,
        Submodule.coe_subtype, LinearMap.BilinForm.toDual_def, LinearMap.zero_apply]
      exact (LinearMap.BilinForm.mem_orthogonal_iff.mp z.2) x hx)
    let ψ := ψ_map.linearEquivOfInjective
      (by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro q hq
        obtain ⟨v, rfl⟩ := X.mkQ_surjective q
        rw [LinearMap.mem_ker] at hq
        have hv : v ∈ B.orthogonal (B.orthogonal X) := by
          rw [LinearMap.BilinForm.mem_orthogonal_iff]
          intro z hz
          have h0 := congrFun (congrArg DFunLike.coe hq) ⟨z, hz⟩
          rw [Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.comp_apply,
            LinearEquiv.coe_coe, LinearMap.dualMap_apply, Submodule.coe_subtype,
            LinearMap.BilinForm.toDual_def, LinearMap.zero_apply] at h0
          exact hSymm.eq v z ▸ h0
        rw [orthogonal_orthogonal_eq hB hSymm X] at hv
        exact (Submodule.Quotient.mk_eq_zero X).mpr hv)
      (by
        rw [Subspace.dual_finrank_eq]
        have h1 := Submodule.finrank_quotient_add_finrank X
        have h2 := finrank_add_finrank_orthogonal hB X
        omega)
    let ξ : (E ⧸ X) ≃ₗ[F] B.orthogonal X := ψ.trans (B₀.toDual hB₀).symm
    have hξ : ∀ (v : E) (z : B.orthogonal X), B₀ (ξ (X.mkQ v)) z = B v z.1 := by
      intro v z
      change B₀ ((B₀.toDual hB₀).symm (ψ_map (X.mkQ v))) z = B v z.1
      rw [LinearMap.BilinForm.apply_toDual_symm_apply]
      rfl
    let Z : Submodule F E := (B₀.orthogonal W).map (B.orthogonal X).subtype
    have hcomap : (W.map ξ.symm.toLinearMap).comap X.mkQ = B.orthogonal Z := by
      ext v
      rw [Submodule.mem_comap, Submodule.mem_map_equiv, LinearEquiv.symm_symm,
        ← orthogonal_orthogonal_eq hB₀ hSymm₀ W, LinearMap.BilinForm.mem_orthogonal_iff,
        LinearMap.BilinForm.mem_orthogonal_iff]
      simp only [Z, Submodule.mem_map, Submodule.coe_subtype, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      refine forall₂_congr fun z _ ↦ ?_
      rw [hSymm₀.eq z (ξ (X.mkQ v)), hξ v z, hSymm.eq v z.1]
    have horth : B.orthogonal ((W.map ξ.symm.toLinearMap).comap X.mkQ) = Z := by
      rw [hcomap, orthogonal_orthogonal_eq hB hSymm Z]
    have hdim_rat : (Module.finrank F ((W.map ξ.symm.toLinearMap).comap X.mkQ) : ℚ) =
        (Module.finrank F W : ℚ) + (Module.finrank F X : ℚ) := by
      have hdim_nat : Module.finrank F ((W.map ξ.symm.toLinearMap).comap X.mkQ) =
          Module.finrank F W + Module.finrank F X := by
        rw [finrank_comap_mkQ X (W.map ξ.symm.toLinearMap), ξ.symm.finrank_map_eq W]
      exact_mod_cast hdim_nat
    rw [contract_rk, dual_rk, dual_rk, dual_rk, delete_rk, delete_rk, Submodule.map_subtype_top]
    change (Module.finrank F ((W.map ξ.symm.toLinearMap).comap X.mkQ) : ℚ) +
        M.rk (B.orthogonal ((W.map ξ.symm.toLinearMap).comap X.mkQ)) - M.rk ⊤ -
        ((Module.finrank F X : ℚ) + M.rk (B.orthogonal X) - M.rk ⊤) =
      Module.finrank F W + M.rk Z - M.rk (B.orthogonal X)
    rw [horth]
    linarith

/-- Duality of deletion and contraction: `(M.delete B hB hSymm X).dual B₀ hB₀ hSymm₀` is
equivalent to `(M.dual B hB hSymm).contract X`. -/
theorem delete_dual_isEquiv_dual_contract [FiniteDimensional F E] (M : QPolymatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hSymm : B.IsSymm)
    (X : Submodule F E)
    (B₀ : LinearMap.BilinForm F (B.orthogonal X)) (hB₀ : B₀.Nondegenerate) (hSymm₀ : B₀.IsSymm) :
    ((M.delete B hB hSymm X).dual B₀ hB₀ hSymm₀).IsEquiv ((M.dual B hB hSymm).contract X) :=
  ⟨M.deleteDualEquiv B hB hSymm X B₀ hB₀ hSymm₀⟩

/-- Duality of deletion and contraction in bidual form: `M.delete B hB hSymm X` is equivalent to
`((M.dual B hB hSymm).contract X).dual B₀ hB₀ hSymm₀` for any non-degenerate symmetric bilinear
form `B₀` on `E ⧸ X`. -/
theorem delete_isEquiv_dual_contract_dual [FiniteDimensional F E] (M : QPolymatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hSymm : B.IsSymm)
    (X : Submodule F E)
    (B₀ : LinearMap.BilinForm F (E ⧸ X)) (hB₀ : B₀.Nondegenerate) (hSymm₀ : B₀.IsSymm) :
    (M.delete B hB hSymm X).IsEquiv (((M.dual B hB hSymm).contract X).dual B₀ hB₀ hSymm₀) := by
  obtain ⟨B', hB', hSymm'⟩ := exists_nondegenerate_isSymm_bilinForm (F := F) (E := B.orthogonal X)
  have h1 := M.delete_dual_isEquiv_dual_contract B hB hSymm X B' hB' hSymm'
  have h2 := h1.dual B' hB' hSymm' B₀ hB₀ hSymm₀
  rwa [(M.delete B hB hSymm X).dual_dual B' hB' hSymm'] at h2

/-- Duality of contraction and deletion: `((M.contract X).dual B₀ hB₀ hSymm₀)` is equivalent to
`(M.dual B hB hSymm).delete B hB hSymm X`. -/
theorem contract_dual_isEquiv_dual_delete [FiniteDimensional F E] (M : QPolymatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hSymm : B.IsSymm)
    (X : Submodule F E)
    (B₀ : LinearMap.BilinForm F (E ⧸ X)) (hB₀ : B₀.Nondegenerate) (hSymm₀ : B₀.IsSymm) :
    ((M.contract X).dual B₀ hB₀ hSymm₀).IsEquiv ((M.dual B hB hSymm).delete B hB hSymm X) := by
  have h := (M.dual B hB hSymm).delete_isEquiv_dual_contract_dual B hB hSymm X B₀ hB₀ hSymm₀
  rw [M.dual_dual B hB hSymm] at h
  exact h.symm

/-- Duality of contraction and deletion in bidual form: `M.contract X` is equivalent to
`((M.dual B hB hSymm).delete B hB hSymm X).dual B₀ hB₀ hSymm₀`. -/
theorem contract_isEquiv_dual_delete_dual [FiniteDimensional F E] (M : QPolymatroid F E)
    (B : LinearMap.BilinForm F E) (hB : B.Nondegenerate) (hSymm : B.IsSymm)
    (X : Submodule F E)
    (B₀ : LinearMap.BilinForm F (B.orthogonal X)) (hB₀ : B₀.Nondegenerate) (hSymm₀ : B₀.IsSymm) :
    (M.contract X).IsEquiv (((M.dual B hB hSymm).delete B hB hSymm X).dual B₀ hB₀ hSymm₀) := by
  have h := (M.dual B hB hSymm).delete_dual_isEquiv_dual_contract B hB hSymm X B₀ hB₀ hSymm₀
  rw [M.dual_dual B hB hSymm] at h
  exact h.symm

end DeletionContractionDuality

end QPolymatroid

end PaperLib

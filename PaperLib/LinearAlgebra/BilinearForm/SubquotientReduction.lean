module

public import PaperLib.LinearAlgebra.BilinearForm.CotangentLagrangian
public import PaperLib.LinearAlgebra.BilinearMap.Quotient
public import PaperLib.LinearAlgebra.Grassmannian.Lagrangian

import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Bilinear and Symplectic Subquotient Reduction

Given a bilinear form `B : LinearMap.BilinForm R M` over a commutative ring `R`, a submodule
`W ≤ M`, and a submodule `K ≤ M` that annihilates `W` on both sides under `B`, restricting `B` to
`W` and descending to the quotient `W ⧸ K.comap W.subtype` yields a canonical subquotient bilinear
form `B.subquotientForm W K hKl hKr`. When `B` is reflexive, one-sided annihilation suffices and
nondegeneracy of the descended form on `W ⧸ K.comap W.subtype` holds if and only if the radical
`W ⊓ B.orthogonal W` is contained in `K`.

This module develops quotient and subquotient reduction for bilinear forms and Lagrangian
Grassmannians under standard Lean axioms, covering both general radical quotients on degenerate
subspaces (such as odd-dimensional hyperplanes carrying a rank-`(2n - 2)` alternating form) and
classical Marsden–Weinstein coisotropic reductions on
`B.orthogonal K ⧸ K.comap (B.orthogonal K).subtype` associated with an isotropic submodule `K`.

## Main declarations

- `LinearMap.BilinForm.quotientForm`, `LinearMap.BilinForm.quotientFormOfRefl`: quotient descent
  of a bilinear form `B : LinearMap.BilinForm R W` modulo a two-sided (or reflexive) radical
  submodule `K ≤ W`, preserving and reflecting `IsAlt`, `IsSymm`, and `IsRefl`.
- `LinearMap.BilinForm.orthogonal_quotientForm_map_mkQ`,
  `LinearMap.BilinForm.isIsotropic_quotientForm_map_mkQ_iff`,
  `LinearMap.BilinForm.isCoisotropic_quotientForm_map_mkQ_iff`,
  `LinearMap.BilinForm.isLagrangian_quotientForm_map_mkQ_iff`,
  `LinearMap.BilinForm.separatingLeft_quotientForm_iff`: ring-level orthogonal, isotropic,
  coisotropic, Lagrangian, and radical-nondegeneracy characterizations on `W ⧸ K`.
- `LinearMap.BilinForm.isConformalMap_quotientEquivOfIsCompl_symm`,
  `LinearMap.BilinForm.quotientSplittingIsometryEquiv`: isometric identification of
  `B.quotientForm K hKl hKr` with `B.restrict V₀` for any complement `IsCompl K V₀`.
- `LinearMap.BilinForm.subquotientForm`, `LinearMap.BilinForm.subquotientFormOfRefl`,
  `LinearMap.BilinForm.coisotropicSubquotientForm`: ambient subquotient reduction on
  `W ⧸ K.comap W.subtype` and the coisotropic specialization on
  `B.orthogonal K ⧸ K.comap (B.orthogonal K).subtype`.
- `LinearMap.BilinForm.isLagrangian_subquotientForm_of_two_mul_finrank`,
  `LinearMap.BilinForm.nondegenerate_coisotropicSubquotientForm`,
  `LinearMap.BilinForm.isLagrangian_coisotropicSubquotientForm_of_two_mul_finrank`:
  finite-dimensional half-dimension Lagrangian reduction criteria for general subquotients and
  coisotropic quotients.
- `LagrangianGrassmannian.quotientFormEquiv`, `LagrangianGrassmannian.quotientSplittingEquiv`,
  `LagrangianGrassmannian.coisotropicSubquotientEquiv`,
  `LagrangianGrassmannian.ofQuotientFinrank`, `LagrangianGrassmannian.ofSubquotientFinrank`,
  `LagrangianGrassmannian.ofCoisotropicFinrank`: bundled Lagrangian Grassmannian equivalences and
  finite-dimensional constructors.
- `LinearMap.BilinForm.cyclicSkewFinThree`, `LinearMap.BilinForm.cyclicSkewRadical`: concrete
  rank-`2` alternating witness on `Fin 3 → ℚ` demonstrating radical nondegeneracy, Lagrangian
  quotient reduction, complementary splitting, and necessity of the inclusion `K ≤ U`.

## Source correspondence

- `\label{sec:bf-subquotient-reduction}`: bilinear and symplectic subquotient reduction.
  - `\label{def:bf-quotient-and-subquotient-forms}`: `LinearMap.BilinForm.quotientForm`,
    `LinearMap.BilinForm.quotientFormOfRefl`, `LinearMap.BilinForm.subquotientForm`,
    `LinearMap.BilinForm.subquotientFormOfRefl`, `LinearMap.BilinForm.coisotropicSubquotientForm`.
  - `\label{thm:bf-quotient-orthogonal-and-lagrangian}`:
    `LinearMap.BilinForm.isAlt_quotientForm_iff`, `LinearMap.BilinForm.isSymm_quotientForm_iff`,
    `LinearMap.BilinForm.isRefl_quotientForm_iff`,
    `LinearMap.BilinForm.orthogonal_quotientForm_map_mkQ`,
    `LinearMap.BilinForm.separatingLeft_quotientForm_iff`,
    `LinearMap.BilinForm.IsRefl.nondegenerate_quotientForm_iff`,
    `LinearMap.BilinForm.isIsotropic_quotientForm_map_mkQ_iff`,
    `LinearMap.BilinForm.isCoisotropic_quotientForm_map_mkQ_iff`,
    `LinearMap.BilinForm.isLagrangian_quotientForm_map_mkQ_iff`,
    `LagrangianGrassmannian.quotientFormEquiv`.
  - `\label{prop:bf-quotient-complementary-splitting}`:
    `LinearMap.BilinForm.isConformalMap_quotientEquivOfIsCompl_symm`,
    `LinearMap.BilinForm.quotientSplittingIsometryEquiv`,
    `LagrangianGrassmannian.quotientSplittingEquiv`.
  - `\label{thm:bf-subquotient-and-coisotropic-reduction}`:
    `LinearMap.BilinForm.IsRefl.nondegenerate_subquotientForm_iff`,
    `LinearMap.BilinForm.isIsotropic_subquotientForm_map_iff`,
    `LinearMap.BilinForm.isLagrangian_subquotientForm_map_iff`,
    `LinearMap.BilinForm.isLagrangian_coisotropicSubquotientForm_map_iff`,
    `LinearMap.BilinForm.isLagrangian_quotientForm_of_two_mul_finrank`,
    `LinearMap.BilinForm.isLagrangian_subquotientForm_of_two_mul_finrank`,
    `LinearMap.BilinForm.nondegenerate_coisotropicSubquotientForm`,
    `LinearMap.BilinForm.finrank_coisotropicSubquotient`,
    `LinearMap.BilinForm.isLagrangian_coisotropicSubquotientForm_of_two_mul_finrank`,
    `LagrangianGrassmannian.coisotropicSubquotientEquiv`,
    `LagrangianGrassmannian.ofQuotientFinrank`, `LagrangianGrassmannian.ofSubquotientFinrank`,
    `LagrangianGrassmannian.ofCoisotropicFinrank`.
  - `\label{prop:bf-cyclic-skew-three-witness}`:
    `LinearMap.BilinForm.cyclicSkewFinThree`, `LinearMap.BilinForm.cyclicSkewRadical`,
    `LinearMap.BilinForm.orthogonal_top_cyclicSkewFinThree`,
    `LinearMap.BilinForm.nondegenerate_quotientForm_cyclicSkewFinThree`,
    `LinearMap.BilinForm.isLagrangian_cyclicSkew_quotient_witness`,
    `LinearMap.BilinForm.not_isLagrangian_cyclicSkewNonContainingLine_witness`,
    `LinearMap.BilinForm.not_isIsotropic_cyclicSkewNonIsotropicPlane_witness`.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open PaperLib.LinearMap.BilinForm (IsIsotropic IsCoisotropic IsLagrangian
  isIsotropic_iff_forall isIsotropic_span_iff isCoisotropic_iff_le
  isLagrangian_iff_orthogonal_eq isLagrangian_iff_isIsotropic_and_isCoisotropic)

/-! ### 1. Quotient Descent Modulo a Radical Submodule -/

section QuotientRing

variable {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]

private lemma orthogonal_top_eq_ker_flip (B : BilinForm R W) :
    B.orthogonal ⊤ = LinearMap.ker B.flip := by
  ext x; simp [mem_orthogonal_iff, LinearMap.ext_iff]

private lemma le_ker_iff {B : BilinForm R W} {K : Submodule R W} :
    K ≤ LinearMap.ker B ↔ ∀ k ∈ K, ∀ w : W, B k w = 0 :=
  ⟨fun h k hk w ↦ by have hk' : B k = 0 := h hk; exact congr($hk' w),
    fun h k hk ↦ LinearMap.ext (h k hk)⟩

/-- Right annihilation of `W` by a submodule `K` is equivalent to `K ≤ B.orthogonal ⊤`. -/
theorem le_orthogonal_top_iff {B : BilinForm R W} {K : Submodule R W} :
    K ≤ B.orthogonal ⊤ ↔ ∀ w : W, ∀ k ∈ K, B w k = 0 :=
  ⟨fun h w _ hk ↦ mem_orthogonal_iff.mp (h hk) w Submodule.mem_top,
    fun h k hk ↦ mem_orthogonal_iff.mpr fun w _ ↦ h w k hk⟩

/-- Descent of a bilinear form `B : BilinForm R W` to the quotient `W ⧸ K` modulo a submodule `K`
that annihilates `W` on both the left and the right. -/
def quotientForm (B : BilinForm R W) (K : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0) :
    BilinForm R (W ⧸ K) :=
  B.liftQ₂ K K (fun k hk ↦ LinearMap.mem_ker.mpr (LinearMap.ext (hKl k hk)))
    (fun k hk ↦ LinearMap.mem_ker.mpr (LinearMap.ext fun w ↦ by simp [hKr w k hk]))

/-- Definitional expression of `LinearMap.BilinForm.quotientForm` via `LinearMap.liftQ₂`. -/
theorem quotientForm_def (B : BilinForm R W) (K : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0) :
    B.quotientForm K hKl hKr =
      B.liftQ₂ K K (fun k hk ↦ LinearMap.mem_ker.mpr (LinearMap.ext (hKl k hk)))
        (fun k hk ↦ LinearMap.mem_ker.mpr (LinearMap.ext fun w ↦ by simp [hKr w k hk])) :=
  Eq.refl _

@[simp, grind =] theorem quotientForm_mk (B : BilinForm R W) (K : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0) (x y : W) :
    B.quotientForm K hKl hKr (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x y :=
  Eq.refl _

@[grind =] theorem quotientForm_mkQ (B : BilinForm R W) (K : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0) (x y : W) :
    B.quotientForm K hKl hKr (K.mkQ x) (K.mkQ y) = B x y :=
  Eq.refl _

/-- Uniqueness characterization of `B.quotientForm K hKl hKr` by values on quotient classes. -/
theorem eq_quotientForm_iff {B : BilinForm R W} {K : Submodule R W}
    {hKl : ∀ k ∈ K, ∀ w : W, B k w = 0} {hKr : ∀ w : W, ∀ k ∈ K, B w k = 0}
    {C : BilinForm R (W ⧸ K)} :
    C = B.quotientForm K hKl hKr ↔
      ∀ x y : W, C (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x y :=
  LinearMap.eq_liftQ₂_iff

/-- The quotient projection `K.mkQ : W →ₗ[R] W ⧸ K` is conformal with multiplier `1`. -/
theorem isConformalMap_mkQ_quotientForm (B : BilinForm R W) (K : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0) :
    IsConformalMap B (B.quotientForm K hKl hKr) 1 K.mkQ :=
  isConformalMap_one_iff.mpr (quotientForm_mkQ B K hKl hKr)

/-- Quotient descent of a reflexive bilinear form `B` modulo any submodule `K ≤ B.orthogonal ⊤`. -/
def quotientFormOfRefl {B : BilinForm R W} (hB : B.IsRefl) (K : Submodule R W)
    (hK : K ≤ B.orthogonal ⊤) : BilinForm R (W ⧸ K) :=
  B.quotientForm K (fun k hk w ↦ hB w k (le_orthogonal_top_iff.mp hK w k hk))
    (le_orthogonal_top_iff.mp hK)

/-- Definitional unfolding of `LinearMap.BilinForm.quotientFormOfRefl`. -/
theorem quotientFormOfRefl_def {B : BilinForm R W} (hB : B.IsRefl) (K : Submodule R W)
    (hK : K ≤ B.orthogonal ⊤) :
    B.quotientFormOfRefl hB K hK =
      B.quotientForm K (fun k hk w ↦ hB w k (le_orthogonal_top_iff.mp hK w k hk))
        (le_orthogonal_top_iff.mp hK) :=
  Eq.refl _

@[simp, grind =] theorem quotientFormOfRefl_mk {B : BilinForm R W} (hB : B.IsRefl)
    (K : Submodule R W) (hK : K ≤ B.orthogonal ⊤) (x y : W) :
    B.quotientFormOfRefl hB K hK (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) = B x y :=
  Eq.refl _

/-- `B.quotientForm K hKl hKr` is alternating if and only if `B` is alternating. -/
@[simp, grind =] theorem isAlt_quotientForm_iff {B : BilinForm R W} {K : Submodule R W}
    {hKl : ∀ k ∈ K, ∀ w : W, B k w = 0} {hKr : ∀ w : W, ∀ k ∈ K, B w k = 0} :
    (B.quotientForm K hKl hKr).IsAlt ↔ B.IsAlt := by
  refine ⟨fun h x ↦ by simpa [quotientForm_mk] using h (Submodule.Quotient.mk x), fun h x ↦ ?_⟩
  induction x using Submodule.Quotient.induction_on with
  | H u => simpa [quotientForm_mk] using h u

/-- Quotient descent preserves alternativity. -/
theorem IsAlt.quotientForm {B : BilinForm R W} (hB : B.IsAlt) (K : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0) :
    (B.quotientForm K hKl hKr).IsAlt := isAlt_quotientForm_iff.mpr hB

/-- Reflexive quotient descent preserves alternativity. -/
theorem IsAlt.quotientFormOfRefl {B : BilinForm R W} (hB : B.IsAlt) (K : Submodule R W)
    (hK : K ≤ B.orthogonal ⊤) : (B.quotientFormOfRefl hB.isRefl K hK).IsAlt :=
  hB.quotientForm K _ _

/-- `B.quotientForm K hKl hKr` is symmetric if and only if `B` is symmetric. -/
@[simp, grind =] theorem isSymm_quotientForm_iff {B : BilinForm R W} {K : Submodule R W}
    {hKl : ∀ k ∈ K, ∀ w : W, B k w = 0} {hKr : ∀ w : W, ∀ k ∈ K, B w k = 0} :
    (B.quotientForm K hKl hKr).IsSymm ↔ B.IsSymm := by
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun h ↦ ⟨fun x y ↦ ?_⟩⟩
  · simpa [quotientForm_mk] using h.eq (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)
  · induction x using Submodule.Quotient.induction_on with
    | H u =>
    induction y using Submodule.Quotient.induction_on with
    | H v => simpa [quotientForm_mk] using h.eq u v

/-- Quotient descent preserves symmetry. -/
theorem IsSymm.quotientForm {B : BilinForm R W} (hB : B.IsSymm) (K : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0) :
    (B.quotientForm K hKl hKr).IsSymm := isSymm_quotientForm_iff.mpr hB

/-- Reflexive quotient descent preserves symmetry. -/
theorem IsSymm.quotientFormOfRefl {B : BilinForm R W} (hB : B.IsSymm) (K : Submodule R W)
    (hK : K ≤ B.orthogonal ⊤) : (B.quotientFormOfRefl hB.isRefl K hK).IsSymm :=
  hB.quotientForm K _ _

/-- `B.quotientForm K hKl hKr` is reflexive if and only if `B` is reflexive. -/
@[simp, grind =] theorem isRefl_quotientForm_iff {B : BilinForm R W} {K : Submodule R W}
    {hKl : ∀ k ∈ K, ∀ w : W, B k w = 0} {hKr : ∀ w : W, ∀ k ∈ K, B w k = 0} :
    (B.quotientForm K hKl hKr).IsRefl ↔ B.IsRefl := by
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · simpa [quotientForm_mk] using h (Submodule.Quotient.mk x) (Submodule.Quotient.mk y)
      (by simpa [quotientForm_mk] using hxy)
  · induction x using Submodule.Quotient.induction_on with
    | H u =>
    induction y using Submodule.Quotient.induction_on with
    | H v => rw [quotientForm_mk] at hxy ⊢; exact h u v hxy

/-- Quotient descent preserves reflexivity. -/
theorem IsRefl.quotientForm {B : BilinForm R W} (hB : B.IsRefl) (K : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0) :
    (B.quotientForm K hKl hKr).IsRefl := isRefl_quotientForm_iff.mpr hB

/-- `B.quotientFormOfRefl hB K hK` is always reflexive. -/
theorem isRefl_quotientFormOfRefl {B : BilinForm R W} (hB : B.IsRefl) (K : Submodule R W)
    (hK : K ≤ B.orthogonal ⊤) : (B.quotientFormOfRefl hB K hK).IsRefl :=
  hB.quotientForm K _ _

/-! ### 2. Orthogonal Complements, Separation, and Lagrangian Correspondence on Quotients -/

/-- Left kernel of `B.quotientForm K hKl hKr` as the `K.mkQ`-image of `LinearMap.ker B`. -/
theorem ker_quotientForm (B : BilinForm R W) (K : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0) :
    LinearMap.ker (B.quotientForm K hKl hKr) = (LinearMap.ker B).map K.mkQ :=
  LinearMap.ker_liftQ₂ _ _

/-- Ring-level commutation of right orthogonal complements with `K.mkQ`: for every submodule
`U ≤ W`, `(B.quotientForm K hKl hKr).orthogonal (U.map K.mkQ) = (B.orthogonal U).map K.mkQ`. -/
@[simp, grind =] theorem orthogonal_quotientForm_map_mkQ (B : BilinForm R W) (K : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0)
    (U : Submodule R W) :
    (B.quotientForm K hKl hKr).orthogonal (U.map K.mkQ) = (B.orthogonal U).map K.mkQ := by
  ext z
  induction z using Submodule.Quotient.induction_on with
  | H y =>
    simp only [mem_orthogonal_iff, Submodule.mem_map, Submodule.mkQ_apply,
      forall_exists_index, and_imp]
    refine ⟨fun hy ↦ ⟨y, fun u hu ↦ ?_, rfl⟩, ?_⟩
    · simpa [quotientForm_mk] using hy (Submodule.Quotient.mk u) u hu rfl
    · rintro ⟨y', hy', hyy'⟩ x u hu rfl
      have h0 : B u (y - y') = 0 := hKr u (y - y') ((Submodule.Quotient.eq K).mp hyy'.symm)
      rw [map_sub, sub_eq_zero] at h0
      rw [quotientForm_mk, h0, hy' u hu]

/-- Right radical of `B.quotientForm K hKl hKr` as the image of `B.orthogonal ⊤` under `K.mkQ`. -/
@[simp, grind =] theorem orthogonal_quotientForm_top (B : BilinForm R W) (K : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0) :
    (B.quotientForm K hKl hKr).orthogonal ⊤ = (B.orthogonal ⊤).map K.mkQ := by
  have htop : (⊤ : Submodule R W).map K.mkQ = ⊤ := by
    rw [Submodule.map_top, LinearMap.range_eq_top]; exact Submodule.mkQ_surjective K
  rw [← htop, orthogonal_quotientForm_map_mkQ]

/-- Preimage under `K.mkQ` of the right orthogonal complement of `Q ≤ W ⧸ K`. -/
@[simp, grind =] theorem comap_mkQ_orthogonal_quotientForm (B : BilinForm R W) (K : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0)
    (Q : Submodule R (W ⧸ K)) :
    ((B.quotientForm K hKl hKr).orthogonal Q).comap K.mkQ = B.orthogonal (Q.comap K.mkQ) := by
  ext y
  rw [Submodule.mem_comap, mem_orthogonal_iff, mem_orthogonal_iff]
  refine ⟨fun hy x hx ↦ by simpa [quotientForm_mkQ] using hy (K.mkQ x) hx, fun hy z hz ↦ ?_⟩
  induction z using Submodule.Quotient.induction_on with
  | H x => rw [Submodule.mkQ_apply, quotientForm_mk]; exact hy x hz

/-- Left separation of `B.quotientForm K hKl hKr` holds if and only if `LinearMap.ker B ≤ K`. -/
theorem separatingLeft_quotientForm_iff_ker {B : BilinForm R W} {K : Submodule R W}
    {hKl : ∀ k ∈ K, ∀ w : W, B k w = 0} {hKr : ∀ w : W, ∀ k ∈ K, B w k = 0} :
    (B.quotientForm K hKl hKr).SeparatingLeft ↔ LinearMap.ker B ≤ K := by
  rw [quotientForm_def, LinearMap.separatingLeft_liftQ₂_iff]
  exact ⟨fun h ↦ h.symm.le, fun h ↦ le_antisymm (le_ker_iff.mpr hKl) h⟩

/-- Right separation of `B.quotientForm K hKl hKr` holds if and only if `B.orthogonal ⊤ ≤ K`. -/
theorem separatingRight_quotientForm_iff {B : BilinForm R W} {K : Submodule R W}
    {hKl : ∀ k ∈ K, ∀ w : W, B k w = 0} {hKr : ∀ w : W, ∀ k ∈ K, B w k = 0} :
    (B.quotientForm K hKl hKr).SeparatingRight ↔ B.orthogonal ⊤ ≤ K := by
  rw [quotientForm_def, LinearMap.separatingRight_liftQ₂_iff]
  change K = LinearMap.ker B.flip ↔ B.orthogonal ⊤ ≤ K
  rw [← orthogonal_top_eq_ker_flip]
  exact ⟨fun h ↦ h.symm.le, fun h ↦ le_antisymm (le_orthogonal_top_iff.mpr hKr) h⟩

/-- For a reflexive bilinear form `B`, `B.quotientForm K hKl hKr` is left-separating if and only if
`B.orthogonal ⊤ ≤ K`. -/
theorem separatingLeft_quotientForm_iff {B : BilinForm R W} (hB : B.IsRefl) {K : Submodule R W}
    {hKl : ∀ k ∈ K, ∀ w : W, B k w = 0} {hKr : ∀ w : W, ∀ k ∈ K, B w k = 0} :
    (B.quotientForm K hKl hKr).SeparatingLeft ↔ B.orthogonal ⊤ ≤ K := by
  rw [separatingLeft_quotientForm_iff_ker, B.orthogonal_top_eq_ker hB]

/-- For a reflexive bilinear form `B`, `B.quotientForm K hKl hKr` is nondegenerate if and only if
`B.orthogonal ⊤ ≤ K`. -/
theorem IsRefl.nondegenerate_quotientForm_iff {B : BilinForm R W} (hB : B.IsRefl)
    {K : Submodule R W} {hKl : ∀ k ∈ K, ∀ w : W, B k w = 0}
    {hKr : ∀ w : W, ∀ k ∈ K, B w k = 0} :
    (B.quotientForm K hKl hKr).Nondegenerate ↔ B.orthogonal ⊤ ≤ K := by
  change (B.quotientForm K hKl hKr).SeparatingLeft ∧
    (B.quotientForm K hKl hKr).SeparatingRight ↔ _
  rw [separatingLeft_quotientForm_iff hB, separatingRight_quotientForm_iff, and_self]

/-- `B.quotientFormOfRefl hB K hK` is nondegenerate if and only if `B.orthogonal ⊤ = K`. -/
theorem nondegenerate_quotientFormOfRefl_iff {B : BilinForm R W} (hB : B.IsRefl)
    (K : Submodule R W) (hK : K ≤ B.orthogonal ⊤) :
    (B.quotientFormOfRefl hB K hK).Nondegenerate ↔ B.orthogonal ⊤ = K := by
  rw [quotientFormOfRefl_def, hB.nondegenerate_quotientForm_iff]
  exact ⟨fun h ↦ le_antisymm h hK, fun h ↦ h.le⟩

/-- For every submodule `U ≤ W` (without assuming `K ≤ U`), `U.map K.mkQ` is isotropic for
`B.quotientForm K hKl hKr` if and only if `U` is isotropic for `B`. -/
@[grind =] theorem isIsotropic_quotientForm_map_mkQ_iff (B : BilinForm R W) (K : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0)
    (U : Submodule R W) :
    IsIsotropic (B.quotientForm K hKl hKr) (U.map K.mkQ) ↔ IsIsotropic B U := by
  rw [isIsotropic_iff_forall, isIsotropic_iff_forall]
  refine ⟨fun h x hx y hy ↦ ?_, ?_⟩
  · simpa [quotientForm_mkQ] using
      h (K.mkQ x) (Submodule.mem_map_of_mem hx) (K.mkQ y) (Submodule.mem_map_of_mem hy)
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [quotientForm_mkQ]; exact h x hx y hy

/-- Adjoining a left-annihilating submodule `K` leaves right orthogonal complements unchanged. -/
theorem orthogonal_sup_eq_of_forall_apply_eq_zero (B : BilinForm R W) {K : Submodule R W}
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (U : Submodule R W) :
    B.orthogonal (U ⊔ K) = B.orthogonal U := by
  refine le_antisymm (B.orthogonal_le le_sup_left) fun y hy ↦ mem_orthogonal_iff.mpr ?_
  intro x hx
  rcases Submodule.mem_sup.mp hx with ⟨u, hu, k, hk, rfl⟩
  rw [map_add, LinearMap.add_apply, mem_orthogonal_iff.mp hy u hu, hKl k hk y, add_zero]

/-- Every `B`-coisotropic submodule contains any right-annihilating submodule `K`. -/
theorem IsCoisotropic.le_of_forall_apply_eq_zero {B : BilinForm R W} {U K : Submodule R W}
    (hU : IsCoisotropic B U) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0) : K ≤ U :=
  (le_orthogonal_top_iff.mpr hKr).trans ((B.orthogonal_le le_top).trans hU)

/-- Every `B`-Lagrangian submodule contains any right-annihilating submodule `K`. -/
theorem IsLagrangian.le_of_forall_apply_eq_zero {B : BilinForm R W} {U K : Submodule R W}
    (hU : IsLagrangian B U) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0) : K ≤ U :=
  LinearMap.BilinForm.IsCoisotropic.le_of_forall_apply_eq_zero hU.isCoisotropic hKr

/-- For an arbitrary submodule `U ≤ W`, `U.map K.mkQ` is coisotropic for
`B.quotientForm K hKl hKr` if and only if `U ⊔ K` is coisotropic for `B`. -/
theorem isCoisotropic_quotientForm_map_mkQ_iff_sup (B : BilinForm R W) (K : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0)
    (U : Submodule R W) :
    IsCoisotropic (B.quotientForm K hKl hKr) (U.map K.mkQ) ↔ IsCoisotropic B (U ⊔ K) := by
  rw [isCoisotropic_iff_le, isCoisotropic_iff_le, orthogonal_quotientForm_map_mkQ,
    orthogonal_sup_eq_of_forall_apply_eq_zero B hKl U, Submodule.map_le_iff_le_comap,
    Submodule.comap_map_eq, Submodule.ker_mkQ]

/-- For `K ≤ U ≤ W`, `U.map K.mkQ` is coisotropic for `B.quotientForm K hKl hKr` if and only if
`U` is coisotropic for `B`. -/
theorem isCoisotropic_quotientForm_map_mkQ_iff (B : BilinForm R W) (K : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0)
    {U : Submodule R W} (hKU : K ≤ U) :
    IsCoisotropic (B.quotientForm K hKl hKr) (U.map K.mkQ) ↔ IsCoisotropic B U := by
  rw [isCoisotropic_quotientForm_map_mkQ_iff_sup, sup_eq_left.mpr hKU]

/-- For an arbitrary submodule `U ≤ W`, `U.map K.mkQ` is Lagrangian for
`B.quotientForm K hKl hKr` if and only if `U ⊔ K` is Lagrangian for `B`. -/
theorem isLagrangian_quotientForm_map_mkQ_iff_sup (B : BilinForm R W) (K : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0)
    (U : Submodule R W) :
    IsLagrangian (B.quotientForm K hKl hKr) (U.map K.mkQ) ↔ IsLagrangian B (U ⊔ K) := by
  have hiso : IsIsotropic B (U ⊔ K) ↔ IsIsotropic B U := by
    refine ⟨fun h ↦ h.mono le_sup_left, fun h ↦ isIsotropic_iff_forall.mpr fun x hx y hy ↦ ?_⟩
    rcases Submodule.mem_sup.mp hx with ⟨u₁, hu₁, k₁, hk₁, rfl⟩
    rcases Submodule.mem_sup.mp hy with ⟨u₂, hu₂, k₂, hk₂, rfl⟩
    simp [isIsotropic_iff_forall.mp h u₁ hu₁ u₂ hu₂, hKl k₁ hk₁, hKr _ k₂ hk₂]
  rw [isLagrangian_iff_isIsotropic_and_isCoisotropic,
    isLagrangian_iff_isIsotropic_and_isCoisotropic,
    isIsotropic_quotientForm_map_mkQ_iff, isCoisotropic_quotientForm_map_mkQ_iff_sup, hiso]

/-- For `K ≤ U ≤ W`, `U.map K.mkQ` is Lagrangian for `B.quotientForm K hKl hKr` if and only if
`U` is Lagrangian for `B`. -/
theorem isLagrangian_quotientForm_map_mkQ_iff (B : BilinForm R W) (K : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0)
    {U : Submodule R W} (hKU : K ≤ U) :
    IsLagrangian (B.quotientForm K hKl hKr) (U.map K.mkQ) ↔ IsLagrangian B U := by
  rw [isLagrangian_quotientForm_map_mkQ_iff_sup, sup_eq_left.mpr hKU]

/-- Pulling back `Q ≤ W ⧸ K` along `K.mkQ` preserves and reflects Lagrangian submodules. -/
@[grind =] theorem isLagrangian_comap_mkQ_quotientForm_iff (B : BilinForm R W)
    (K : Submodule R W) (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0)
    (Q : Submodule R (W ⧸ K)) :
    IsLagrangian B (Q.comap K.mkQ) ↔ IsLagrangian (B.quotientForm K hKl hKr) Q := by
  have hKQ : K ≤ Q.comap K.mkQ := fun k hk ↦ by
    rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr hk]
    exact Q.zero_mem
  rw [← isLagrangian_quotientForm_map_mkQ_iff B K hKl hKr hKQ,
    Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective K)]

/-! ### 3. Complementary Section Splitting Isomorphism -/

/-- If `IsCompl K V₀`, the restricted quotient map `(K.quotientEquivOfIsCompl V₀ hKV₀).symm :
V₀ ≃ₗ[R] W ⧸ K` is conformal with multiplier `1` from `B.restrict V₀` to `B.quotientForm`. -/
theorem isConformalMap_quotientEquivOfIsCompl_symm (B : BilinForm R W) (K V₀ : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0)
    (hKV₀ : IsCompl K V₀) :
    IsConformalMap (B.restrict V₀) (B.quotientForm K hKl hKr) 1
      (K.quotientEquivOfIsCompl V₀ hKV₀).symm.toLinearMap := by
  rw [isConformalMap_one_iff]; intro x y; simp

/-- For `IsCompl K V₀`, `K.quotientEquivOfIsCompl V₀ hKV₀ : W ⧸ K ≃ₗ[R] V₀` is conformal with
multiplier `1` from `B.quotientForm K hKl hKr` to `B.restrict V₀`. -/
theorem isConformalMap_quotientEquivOfIsCompl (B : BilinForm R W) (K V₀ : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0)
    (hKV₀ : IsCompl K V₀) :
    IsConformalMap (B.quotientForm K hKl hKr) (B.restrict V₀) 1
      (K.quotientEquivOfIsCompl V₀ hKV₀).toLinearMap := by
  simpa using (isConformalMap_quotientEquivOfIsCompl_symm B K V₀ hKl hKr hKV₀).symm (u := 1)

/-- Bundled isometric equivalence between `B.quotientForm K hKl hKr` on `W ⧸ K` and
`B.restrict V₀` on any complement `V₀` satisfying `IsCompl K V₀`. -/
noncomputable def quotientSplittingIsometryEquiv (B : BilinForm R W) (K V₀ : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0)
    (hKV₀ : IsCompl K V₀) :
    (B.quotientForm K hKl hKr).IsometryEquiv (B.restrict V₀) where
  toLinearEquiv := K.quotientEquivOfIsCompl V₀ hKV₀
  map_app' x y := (isConformalMap_one_iff.mp
    (isConformalMap_quotientEquivOfIsCompl B K V₀ hKl hKr hKV₀)) x y

/-- Underlying linear equivalence of `quotientSplittingIsometryEquiv`. -/
theorem quotientSplittingIsometryEquiv_toLinearEquiv (B : BilinForm R W) (K V₀ : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0)
    (hKV₀ : IsCompl K V₀) :
    (B.quotientSplittingIsometryEquiv K V₀ hKl hKr hKV₀).toLinearEquiv =
      K.quotientEquivOfIsCompl V₀ hKV₀ :=
  Eq.refl _

@[simp, grind =] theorem quotientSplittingIsometryEquiv_symm_apply (B : BilinForm R W)
    (K V₀ : Submodule R W) (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0)
    (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0) (hKV₀ : IsCompl K V₀) (v : V₀) :
    (B.quotientSplittingIsometryEquiv K V₀ hKl hKr hKV₀).symm v = Submodule.Quotient.mk (v : W) :=
  Submodule.quotientEquivOfIsCompl_symm_apply K V₀ hKV₀ v

end QuotientRing

section QuotientField

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

private lemma finrank_comap_subtype_of_le {K U : Submodule F W} (hKU : K ≤ U) :
    Module.finrank F (K.comap U.subtype) = Module.finrank F K :=
  (Submodule.comapSubtypeEquivOfLe hKU).finrank_eq

variable [FiniteDimensional F W]

/-- Dimension identity `finrank (U.map K.mkQ) + finrank K = finrank U` when `K ≤ U`. -/
theorem finrank_map_mkQ_add_finrank_of_le {K U : Submodule F W} (hKU : K ≤ U) :
    Module.finrank F (U.map K.mkQ) + Module.finrank F K = Module.finrank F U := by
  let f : U →ₗ[F] W ⧸ K := K.mkQ.domRestrict U
  have hrange : LinearMap.range f = U.map K.mkQ := by ext z; simp [f, Submodule.mem_map]
  have hker : LinearMap.ker f = K.comap U.subtype := by
    ext u; simp [f, Submodule.Quotient.mk_eq_zero]
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, hker, finrank_comap_subtype_of_le hKU] at hrn
  exact hrn

/-- Over a finite-dimensional vector space, if `U ≤ W` is `B`-isotropic, `B.quotientForm K hKl hKr`
is nondegenerate on `W ⧸ K`, and `2 * finrank (U.map K.mkQ) = finrank (W ⧸ K)`, then `U.map K.mkQ`
is Lagrangian for `B.quotientForm K hKl hKr`. -/
theorem isLagrangian_quotientForm_of_two_mul_finrank_map {B : BilinForm F W} {K U : Submodule F W}
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0)
    (hU : IsIsotropic B U) (hnd : (B.quotientForm K hKl hKr).Nondegenerate)
    (hdim : 2 * Module.finrank F (U.map K.mkQ) = Module.finrank F (W ⧸ K)) :
    IsLagrangian (B.quotientForm K hKl hKr) (U.map K.mkQ) :=
  ((isIsotropic_quotientForm_map_mkQ_iff B K hKl hKr U).mpr hU).isLagrangian_of_two_mul_finrank_eq
    hnd hdim

/-- Over a finite-dimensional vector space, if `K ≤ U ≤ W`, `U` is `B`-isotropic,
`B.quotientForm K hKl hKr` is nondegenerate, and `2 * finrank U = finrank W + finrank K`, then
`U.map K.mkQ` is Lagrangian in `W ⧸ K` and `U` is Lagrangian in `W`. -/
theorem isLagrangian_quotientForm_of_two_mul_finrank {B : BilinForm F W} {K U : Submodule F W}
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0)
    (hKU : K ≤ U) (hU : IsIsotropic B U) (hnd : (B.quotientForm K hKl hKr).Nondegenerate)
    (hdim : 2 * Module.finrank F U = Module.finrank F W + Module.finrank F K) :
    IsLagrangian (B.quotientForm K hKl hKr) (U.map K.mkQ) ∧ IsLagrangian B U := by
  have hUdim := finrank_map_mkQ_add_finrank_of_le hKU
  have hWdim := Submodule.finrank_quotient_add_finrank K
  have hLagQ := isLagrangian_quotientForm_of_two_mul_finrank_map hKl hKr hU hnd (by omega)
  exact ⟨hLagQ, (isLagrangian_quotientForm_map_mkQ_iff B K hKl hKr hKU).mp hLagQ⟩

end QuotientField

/-! ### 4. Ambient Subquotient Reduction and Marsden–Weinstein Coisotropic Quotients -/

section SubquotientRing

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Ambient subquotient bilinear form on `W ⧸ K.comap W.subtype` obtained by restricting `B` to `W`
and descending modulo `K.comap W.subtype` whenever `K` annihilates `W` on both sides. -/
def subquotientForm (B : BilinForm R M) (W K : Submodule R M)
    (hKl : ∀ k ∈ K, ∀ w ∈ W, B k w = 0) (hKr : ∀ w ∈ W, ∀ k ∈ K, B w k = 0) :
    BilinForm R (W ⧸ K.comap W.subtype) :=
  (B.restrict W).quotientForm (K.comap W.subtype)
    (by intro k hk w; exact hKl k.1 (Submodule.mem_comap.mp hk) w.1 w.2)
    (by intro w k hk; exact hKr w.1 w.2 k.1 (Submodule.mem_comap.mp hk))

/-- Definitional expression of `subquotientForm` as `(B.restrict W).quotientForm`. -/
theorem subquotientForm_def (B : BilinForm R M) (W K : Submodule R M)
    (hKl : ∀ k ∈ K, ∀ w ∈ W, B k w = 0) (hKr : ∀ w ∈ W, ∀ k ∈ K, B w k = 0) :
    B.subquotientForm W K hKl hKr =
      (B.restrict W).quotientForm (K.comap W.subtype)
        (by intro k hk w; exact hKl k.1 (Submodule.mem_comap.mp hk) w.1 w.2)
        (by intro w k hk; exact hKr w.1 w.2 k.1 (Submodule.mem_comap.mp hk)) :=
  Eq.refl _

@[simp, grind =] theorem subquotientForm_mk (B : BilinForm R M) (W K : Submodule R M)
    (hKl : ∀ k ∈ K, ∀ w ∈ W, B k w = 0) (hKr : ∀ w ∈ W, ∀ k ∈ K, B w k = 0) (x y : W) :
    B.subquotientForm W K hKl hKr (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      B x.1 y.1 :=
  Eq.refl _

/-- Subquotient descent of a reflexive bilinear form `B` from one-sided annihilation on `W`. -/
def subquotientFormOfRefl {B : BilinForm R M} (hB : B.IsRefl) (W K : Submodule R M)
    (hKr : ∀ w ∈ W, ∀ k ∈ K, B w k = 0) : BilinForm R (W ⧸ K.comap W.subtype) :=
  B.subquotientForm W K (fun k hk w hw ↦ hB w k (hKr w hw k hk)) hKr

/-- Definitional unfolding of `subquotientFormOfRefl`. -/
theorem subquotientFormOfRefl_def {B : BilinForm R M} (hB : B.IsRefl) (W K : Submodule R M)
    (hKr : ∀ w ∈ W, ∀ k ∈ K, B w k = 0) :
    B.subquotientFormOfRefl hB W K hKr =
      B.subquotientForm W K (fun k hk w hw ↦ hB w k (hKr w hw k hk)) hKr :=
  Eq.refl _

@[simp, grind =] theorem subquotientFormOfRefl_mk {B : BilinForm R M} (hB : B.IsRefl)
    (W K : Submodule R M) (hKr : ∀ w ∈ W, ∀ k ∈ K, B w k = 0) (x y : W) :
    B.subquotientFormOfRefl hB W K hKr (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      B x.1 y.1 :=
  Eq.refl _

/-- Subquotient descent preserves alternativity. -/
theorem IsAlt.subquotientForm {B : BilinForm R M} (hB : B.IsAlt) (W K : Submodule R M)
    (hKl : ∀ k ∈ K, ∀ w ∈ W, B k w = 0) (hKr : ∀ w ∈ W, ∀ k ∈ K, B w k = 0) :
    (B.subquotientForm W K hKl hKr).IsAlt :=
  (show (B.restrict W).IsAlt from fun w ↦ hB w.1).quotientForm _ _ _

/-- Reflexive subquotient descent preserves alternativity. -/
theorem IsAlt.subquotientFormOfRefl {B : BilinForm R M} (hB : B.IsAlt) (W K : Submodule R M)
    (hKr : ∀ w ∈ W, ∀ k ∈ K, B w k = 0) :
    (B.subquotientFormOfRefl hB.isRefl W K hKr).IsAlt :=
  hB.subquotientForm W K _ hKr

/-- Subquotient descent preserves symmetry. -/
theorem IsSymm.subquotientForm {B : BilinForm R M} (hB : B.IsSymm) (W K : Submodule R M)
    (hKl : ∀ k ∈ K, ∀ w ∈ W, B k w = 0) (hKr : ∀ w ∈ W, ∀ k ∈ K, B w k = 0) :
    (B.subquotientForm W K hKl hKr).IsSymm := (hB.restrict W).quotientForm _ _ _

/-- Subquotient descent preserves reflexivity. -/
theorem IsRefl.subquotientForm {B : BilinForm R M} (hB : B.IsRefl) (W K : Submodule R M)
    (hKl : ∀ k ∈ K, ∀ w ∈ W, B k w = 0) (hKr : ∀ w ∈ W, ∀ k ∈ K, B w k = 0) :
    (B.subquotientForm W K hKl hKr).IsRefl :=
  (show (B.restrict W).IsRefl from fun x y h ↦ hB x.1 y.1 h).quotientForm _ _ _

private lemma orthogonal_top_restrict (B : BilinForm R M) (W : Submodule R M) :
    (B.restrict W).orthogonal ⊤ = (B.orthogonal W).comap W.subtype := by
  ext w; simp [mem_orthogonal_iff]

/-- For a reflexive bilinear form `B`, `B.subquotientForm W K hKl hKr` is nondegenerate on
`W ⧸ K.comap W.subtype` if and only if `W ⊓ B.orthogonal W ≤ K` (and `= K` when `K ≤ W`). -/
theorem IsRefl.nondegenerate_subquotientForm_iff {B : BilinForm R M} (hB : B.IsRefl)
    {W K : Submodule R M} {hKl : ∀ k ∈ K, ∀ w ∈ W, B k w = 0}
    {hKr : ∀ w ∈ W, ∀ k ∈ K, B w k = 0} :
    (B.subquotientForm W K hKl hKr).Nondegenerate ↔ W ⊓ B.orthogonal W ≤ K := by
  have hBW : (B.restrict W).IsRefl := fun x y h ↦ hB x.1 y.1 h
  rw [subquotientForm_def, hBW.nondegenerate_quotientForm_iff, orthogonal_top_restrict]
  exact ⟨fun h x hx ↦ Submodule.mem_comap.mp (h (x := ⟨x, hx.1⟩) hx.2),
    fun h w hw ↦ h ⟨w.2, Submodule.mem_comap.mp hw⟩⟩

/-- For any submodule `L ≤ W`, `(L.comap W.subtype).map (K.comap W.subtype).mkQ` is isotropic for
`B.subquotientForm W K hKl hKr` if and only if `L` is isotropic for `B`. -/
theorem isIsotropic_subquotientForm_map_iff {B : BilinForm R M} {W K L : Submodule R M}
    {hKl : ∀ k ∈ K, ∀ w ∈ W, B k w = 0} {hKr : ∀ w ∈ W, ∀ k ∈ K, B w k = 0} (hLW : L ≤ W) :
    IsIsotropic (B.subquotientForm W K hKl hKr)
      ((L.comap W.subtype).map (K.comap W.subtype).mkQ) ↔ IsIsotropic B L := by
  rw [subquotientForm_def, isIsotropic_quotientForm_map_mkQ_iff]
  simp only [isIsotropic_iff_forall, Submodule.mem_comap, Submodule.coe_subtype, restrict_apply,
    Subtype.forall]
  exact ⟨fun h x hx y hy ↦ h x (hLW hx) hx y (hLW hy) hy,
    fun h x _ hx y _ hy ↦ h x hx y hy⟩

/-- For `K ≤ L`, `(L.comap W.subtype).map (K.comap W.subtype).mkQ` is Lagrangian for
`B.subquotientForm W K hKl hKr` if and only if `L.comap W.subtype` is Lagrangian for
`B.restrict W`. -/
theorem isLagrangian_subquotientForm_map_iff {B : BilinForm R M} {W K L : Submodule R M}
    {hKl : ∀ k ∈ K, ∀ w ∈ W, B k w = 0} {hKr : ∀ w ∈ W, ∀ k ∈ K, B w k = 0} (hKL : K ≤ L) :
    IsLagrangian (B.subquotientForm W K hKl hKr)
      ((L.comap W.subtype).map (K.comap W.subtype).mkQ) ↔
      IsLagrangian (B.restrict W) (L.comap W.subtype) := by
  rw [subquotientForm_def]
  exact isLagrangian_quotientForm_map_mkQ_iff (B.restrict W) (K.comap W.subtype) _ _
    (Submodule.comap_mono hKL)

/-- Canonical Marsden–Weinstein / coisotropic subquotient form on
`B.orthogonal K ⧸ K.comap (B.orthogonal K).subtype` attached to any submodule `K ≤ M` of a
reflexive bilinear space `(M, B)`. -/
def coisotropicSubquotientForm {B : BilinForm R M} (hB : B.IsRefl) (K : Submodule R M) :
    BilinForm R (B.orthogonal K ⧸ K.comap (B.orthogonal K).subtype) :=
  B.subquotientForm (B.orthogonal K) K
    (fun _ hk _ hw ↦ mem_orthogonal_iff.mp hw _ hk)
    (fun _ hw _ hk ↦ hB _ _ (mem_orthogonal_iff.mp hw _ hk))

/-- Definitional unfolding of `coisotropicSubquotientForm`. -/
theorem coisotropicSubquotientForm_def {B : BilinForm R M} (hB : B.IsRefl) (K : Submodule R M) :
    B.coisotropicSubquotientForm hB K =
      B.subquotientForm (B.orthogonal K) K
        (fun _ hk _ hw ↦ mem_orthogonal_iff.mp hw _ hk)
        (fun _ hw _ hk ↦ hB _ _ (mem_orthogonal_iff.mp hw _ hk)) :=
  Eq.refl _

@[simp, grind =] theorem coisotropicSubquotientForm_mk {B : BilinForm R M} (hB : B.IsRefl)
    (K : Submodule R M) (x y : B.orthogonal K) :
    B.coisotropicSubquotientForm hB K (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      B x.1 y.1 :=
  Eq.refl _

/-- `coisotropicSubquotientForm` preserves alternativity. -/
theorem IsAlt.coisotropicSubquotientForm {B : BilinForm R M} (hB : B.IsAlt) (K : Submodule R M) :
    (B.coisotropicSubquotientForm hB.isRefl K).IsAlt := hB.subquotientForm _ _ _ _

/-- `coisotropicSubquotientForm` preserves symmetry. -/
theorem IsSymm.coisotropicSubquotientForm {B : BilinForm R M} (hB : B.IsSymm) (K : Submodule R M) :
    (B.coisotropicSubquotientForm hB.isRefl K).IsSymm := hB.subquotientForm _ _ _ _

/-- `coisotropicSubquotientForm` is always reflexive. -/
theorem isRefl_coisotropicSubquotientForm {B : BilinForm R M} (hB : B.IsRefl) (K : Submodule R M) :
    (B.coisotropicSubquotientForm hB K).IsRefl := hB.subquotientForm _ _ _ _

/-- Ring-level Marsden–Weinstein Lagrangian correspondence: for `K ≤ L ≤ B.orthogonal K`, the image
of `L` in `B.orthogonal K ⧸ K.comap (B.orthogonal K).subtype` is Lagrangian if and only if `L` is
Lagrangian for `B` in `M`. -/
theorem isLagrangian_coisotropicSubquotientForm_map_iff {B : BilinForm R M} (hB : B.IsRefl)
    {K L : Submodule R M} (hKL : K ≤ L) (hLK : L ≤ B.orthogonal K) :
    IsLagrangian (B.coisotropicSubquotientForm hB K)
      ((L.comap (B.orthogonal K).subtype).map (K.comap (B.orthogonal K).subtype).mkQ) ↔
      IsLagrangian B L := by
  rw [coisotropicSubquotientForm_def, isLagrangian_subquotientForm_map_iff hKL,
    isLagrangian_iff_orthogonal_eq, isLagrangian_iff_orthogonal_eq]
  have horth : (B.restrict (B.orthogonal K)).orthogonal (L.comap (B.orthogonal K).subtype) =
      (B.orthogonal L).comap (B.orthogonal K).subtype := by
    ext w
    simp only [mem_orthogonal_iff, Submodule.mem_comap, Submodule.coe_subtype, restrict_apply,
      Subtype.forall]
    exact ⟨fun hw x hx ↦ hw x (hLK hx) hx, fun hw x _ hx ↦ hw x hx⟩
  rw [horth]
  have hOLK : B.orthogonal L ≤ B.orthogonal K := B.orthogonal_le hKL
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hx' : (⟨x, hOLK hx⟩ : B.orthogonal K) ∈ L.comap (B.orthogonal K).subtype :=
      h ▸ Submodule.mem_comap.mpr hx
    exact Submodule.mem_comap.mp hx'
  · have hx' : (⟨x, hLK hx⟩ : B.orthogonal K) ∈
        (B.orthogonal L).comap (B.orthogonal K).subtype :=
      h.symm ▸ Submodule.mem_comap.mpr hx
    exact Submodule.mem_comap.mp hx'

end SubquotientRing

section SubquotientField

variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M] [FiniteDimensional F M]

/-- **Lagrangian Subquotient Reduction Theorem**: over a finite-dimensional vector space `M`, if
`K ≤ L ≤ W`, `L` is `B`-isotropic, `B.subquotientForm W K hKl hKr` is nondegenerate on
`W ⧸ K.comap W.subtype`, and `2 * finrank L = finrank W + finrank K`, then
`(L.comap W.subtype).map (K.comap W.subtype).mkQ` is Lagrangian in the subquotient and
`L.comap W.subtype` is Lagrangian for `B.restrict W`. -/
theorem isLagrangian_subquotientForm_of_two_mul_finrank {B : BilinForm F M}
    {W K L : Submodule F M} (hKl : ∀ k ∈ K, ∀ w ∈ W, B k w = 0)
    (hKr : ∀ w ∈ W, ∀ k ∈ K, B w k = 0) (hKL : K ≤ L) (hLW : L ≤ W) (hL : IsIsotropic B L)
    (hnd : (B.subquotientForm W K hKl hKr).Nondegenerate)
    (hdim : 2 * Module.finrank F L = Module.finrank F W + Module.finrank F K) :
    IsLagrangian (B.subquotientForm W K hKl hKr)
      ((L.comap W.subtype).map (K.comap W.subtype).mkQ) ∧
      IsLagrangian (B.restrict W) (L.comap W.subtype) := by
  have hKdim := finrank_comap_subtype_of_le (hKL.trans hLW)
  have hLdim := finrank_comap_subtype_of_le hLW
  have hLiso : IsIsotropic (B.restrict W) (L.comap W.subtype) :=
    isIsotropic_iff_forall.mpr fun x hx y hy ↦ isIsotropic_iff_forall.mp hL x.1 hx y.1 hy
  rw [subquotientForm_def] at hnd ⊢
  exact isLagrangian_quotientForm_of_two_mul_finrank _ _
    (Submodule.comap_mono hKL) hLiso hnd (by omega)

/-- Radical-of-`W` formulation of Lagrangian subquotient reduction for reflexive bilinear forms:
if `W ⊓ B.orthogonal W ≤ K`, `K ≤ L ≤ W`, `L` is `B`-isotropic, and
`2 * finrank L = finrank W + finrank K`, then the subquotient form is nondegenerate and
`(L.comap W.subtype).map (K.comap W.subtype).mkQ` is Lagrangian. -/
theorem isLagrangian_subquotientFormOfRefl_of_inf_orthogonal_le {B : BilinForm F M}
    (hB : B.IsRefl) {W K L : Submodule F M} (hKr : ∀ w ∈ W, ∀ k ∈ K, B w k = 0)
    (hrad : W ⊓ B.orthogonal W ≤ K) (hKL : K ≤ L) (hLW : L ≤ W) (hL : IsIsotropic B L)
    (hdim : 2 * Module.finrank F L = Module.finrank F W + Module.finrank F K) :
    (B.subquotientFormOfRefl hB W K hKr).Nondegenerate ∧
      IsLagrangian (B.subquotientFormOfRefl hB W K hKr)
        ((L.comap W.subtype).map (K.comap W.subtype).mkQ) := by
  have hnd : (B.subquotientFormOfRefl hB W K hKr).Nondegenerate :=
    (subquotientFormOfRefl_def hB W K hKr).symm ▸ hB.nondegenerate_subquotientForm_iff.mpr hrad
  exact ⟨hnd, (isLagrangian_subquotientForm_of_two_mul_finrank _ hKr hKL hLW hL hnd hdim).1⟩

/-- Over a finite-dimensional nondegenerate reflexive bilinear space `(M, B)`,
`B.coisotropicSubquotientForm hB K` is nondegenerate for every submodule `K ≤ M`. -/
theorem nondegenerate_coisotropicSubquotientForm {B : BilinForm F M} (hB : B.IsRefl)
    (hnd : B.Nondegenerate) (K : Submodule F M) :
    (B.coisotropicSubquotientForm hB K).Nondegenerate := by
  rw [coisotropicSubquotientForm_def, hB.nondegenerate_subquotientForm_iff,
    B.orthogonal_orthogonal hnd hB]
  exact inf_le_right

/-- Dimension formula `finrank (K⊥ ⧸ K) + 2 * finrank K = finrank M` for an isotropic `K`. -/
theorem finrank_coisotropicSubquotient {B : BilinForm F M}
    (hnd : B.Nondegenerate) {K : Submodule F M} (hK : IsIsotropic B K) :
    Module.finrank F (B.orthogonal K ⧸ K.comap (B.orthogonal K).subtype) +
      2 * Module.finrank F K = Module.finrank F M := by
  have horth := B.finrank_orthogonal hnd K
  have hKle := Submodule.finrank_le K
  have hquot := Submodule.finrank_quotient_add_finrank (K.comap (B.orthogonal K).subtype)
  have hcomap := finrank_comap_subtype_of_le (K := K) (U := B.orthogonal K) hK
  omega

/-- Classical Marsden–Weinstein Lagrangian Reduction: over a finite-dimensional nondegenerate
reflexive bilinear space `(M, B)`, if `K ≤ L`, `L` is `B`-isotropic, and
`2 * finrank L = finrank M`, then `L` is `B`-Lagrangian and projects to a Lagrangian in
`B.orthogonal K ⧸ K.comap (B.orthogonal K).subtype`. -/
theorem isLagrangian_coisotropicSubquotientForm_of_two_mul_finrank {B : BilinForm F M}
    (hB : B.IsRefl) (hnd : B.Nondegenerate) {K L : Submodule F M} (hKL : K ≤ L)
    (hL : IsIsotropic B L) (hdim : 2 * Module.finrank F L = Module.finrank F M) :
    IsLagrangian B L ∧
      IsLagrangian (B.coisotropicSubquotientForm hB K)
        ((L.comap (B.orthogonal K).subtype).map (K.comap (B.orthogonal K).subtype).mkQ) := by
  have hLagL : IsLagrangian B L := hL.isLagrangian_of_two_mul_finrank_eq hnd hdim
  exact ⟨hLagL, (isLagrangian_coisotropicSubquotientForm_map_iff hB hKL
    (hL.trans (B.orthogonal_le hKL))).mpr hLagL⟩

end SubquotientField

end LinearMap.BilinForm

/-! ### 5. Bundled `LagrangianGrassmannian` Equivalences and Constructors -/

namespace LagrangianGrassmannian

open LinearMap (BilinForm)
open PaperLib.LinearMap.BilinForm (IsIsotropic IsCoisotropic IsLagrangian)

section Ring

variable {R W M : Type*} [CommRing R] [AddCommGroup W] [Module R W]
  [AddCommGroup M] [Module R M]

/-- Canonical ring-level equivalence `LagrangianGrassmannian B ≃
LagrangianGrassmannian (B.quotientForm K hKl hKr)` via `L ↦ L.map K.mkQ` and `Q ↦ Q.comap K.mkQ`. -/
def quotientFormEquiv (B : BilinForm R W) (K : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0) :
    LagrangianGrassmannian B ≃ LagrangianGrassmannian (B.quotientForm K hKl hKr) where
  toFun L := ⟨(L : Submodule R W).map K.mkQ,
    (B.isLagrangian_quotientForm_map_mkQ_iff K hKl hKr
      (LinearMap.BilinForm.IsLagrangian.le_of_forall_apply_eq_zero L.2 hKr)).mpr L.2⟩
  invFun Q := ⟨(Q : Submodule R (W ⧸ K)).comap K.mkQ,
    (B.isLagrangian_comap_mkQ_quotientForm_iff K hKl hKr Q).mpr Q.2⟩
  left_inv L := ext <| by
    simp only [Submodule.comap_map_eq, Submodule.ker_mkQ]
    exact sup_eq_left.mpr (LinearMap.BilinForm.IsLagrangian.le_of_forall_apply_eq_zero L.2 hKr)
  right_inv Q := ext <| by
    simp only [Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective K)]

/-- Definitional unfolding of `LagrangianGrassmannian.quotientFormEquiv`. -/
theorem quotientFormEquiv_def (B : BilinForm R W) (K : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0)
    (L : LagrangianGrassmannian B) :
    quotientFormEquiv B K hKl hKr L =
      ⟨(L : Submodule R W).map K.mkQ,
        (B.isLagrangian_quotientForm_map_mkQ_iff K hKl hKr
          (LinearMap.BilinForm.IsLagrangian.le_of_forall_apply_eq_zero L.2 hKr)).mpr L.2⟩ :=
  Eq.refl _

@[simp, grind =] theorem coe_quotientFormEquiv (B : BilinForm R W) (K : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0)
    (L : LagrangianGrassmannian B) :
    (quotientFormEquiv B K hKl hKr L : Submodule R (W ⧸ K)) = (L : Submodule R W).map K.mkQ :=
  Eq.refl _

@[simp, grind =] theorem coe_quotientFormEquiv_symm (B : BilinForm R W) (K : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0)
    (Q : LagrangianGrassmannian (B.quotientForm K hKl hKr)) :
    ((quotientFormEquiv B K hKl hKr).symm Q : Submodule R W) =
      (Q : Submodule R (W ⧸ K)).comap K.mkQ :=
  Eq.refl _

/-- Equivalence `LagrangianGrassmannian (B.quotientForm K hKl hKr) ≃
LagrangianGrassmannian (B.restrict V₀)` induced by `IsCompl K V₀`. -/
noncomputable def quotientSplittingEquiv (B : BilinForm R W) (K V₀ : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0)
    (hKV₀ : IsCompl K V₀) :
    LagrangianGrassmannian (B.quotientForm K hKl hKr) ≃ LagrangianGrassmannian (B.restrict V₀) :=
  conformalMapEquiv (u := 1) (K.quotientEquivOfIsCompl V₀ hKV₀)
    (B.isConformalMap_quotientEquivOfIsCompl K V₀ hKl hKr hKV₀)

/-- Definitional expression of `quotientSplittingEquiv` via `conformalMapEquiv`. -/
theorem quotientSplittingEquiv_def (B : BilinForm R W) (K V₀ : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0)
    (hKV₀ : IsCompl K V₀) :
    quotientSplittingEquiv B K V₀ hKl hKr hKV₀ =
      conformalMapEquiv (u := 1) (K.quotientEquivOfIsCompl V₀ hKV₀)
        (B.isConformalMap_quotientEquivOfIsCompl K V₀ hKl hKr hKV₀) :=
  Eq.refl _

@[simp, grind =] theorem coe_quotientSplittingEquiv (B : BilinForm R W) (K V₀ : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0)
    (hKV₀ : IsCompl K V₀) (Q : LagrangianGrassmannian (B.quotientForm K hKl hKr)) :
    (quotientSplittingEquiv B K V₀ hKl hKr hKV₀ Q : Submodule R V₀) =
      (Q : Submodule R (W ⧸ K)).map (K.quotientEquivOfIsCompl V₀ hKV₀).toLinearMap :=
  Eq.refl _

@[simp, grind =] theorem coe_quotientSplittingEquiv_symm (B : BilinForm R W) (K V₀ : Submodule R W)
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0)
    (hKV₀ : IsCompl K V₀) (L₀ : LagrangianGrassmannian (B.restrict V₀)) :
    ((quotientSplittingEquiv B K V₀ hKl hKr hKV₀).symm L₀ : Submodule R (W ⧸ K)) =
      (L₀ : Submodule R V₀).map (K.quotientEquivOfIsCompl V₀ hKV₀).symm.toLinearMap :=
  Eq.refl _

/-- Canonical Marsden–Weinstein bijection between ambient `B`-Lagrangian submodules containing an
isotropic submodule `K` and `LagrangianGrassmannian (B.coisotropicSubquotientForm hB K)`. -/
def coisotropicSubquotientEquiv {B : BilinForm R M} (hB : B.IsRefl) {K : Submodule R M}
    (hK : IsIsotropic B K) :
    {L : LagrangianGrassmannian B // K ≤ (L : Submodule R M)} ≃
      LagrangianGrassmannian (B.coisotropicSubquotientForm hB K) where
  toFun L := ⟨((L.1 : Submodule R M).comap (B.orthogonal K).subtype).map
      (K.comap (B.orthogonal K).subtype).mkQ,
    (LinearMap.BilinForm.isLagrangian_coisotropicSubquotientForm_map_iff hB L.2
      (L.1.2.isIsotropic.trans (B.orthogonal_le L.2))).mpr L.1.2⟩
  invFun Q :=
    let Qsub : Submodule R (B.orthogonal K ⧸ K.comap (B.orthogonal K).subtype) := Q
    let U : Submodule R (B.orthogonal K) := Qsub.comap (K.comap (B.orthogonal K).subtype).mkQ
    let L : Submodule R M := U.map (B.orthogonal K).subtype
    have hKorth : K ≤ B.orthogonal K := PaperLib.LinearMap.BilinForm.isIsotropic_iff_le.mp hK
    have hKL : K ≤ L := fun k hk ↦ ⟨⟨k, hKorth hk⟩, by
      change (K.comap (B.orthogonal K).subtype).mkQ ⟨k, hKorth hk⟩ ∈ Qsub
      rw [Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero (K.comap (B.orthogonal K).subtype)).mpr
          (Submodule.mem_comap.mpr hk)]
      exact Qsub.zero_mem, rfl⟩
    have hLK : L ≤ B.orthogonal K := Submodule.map_subtype_le (B.orthogonal K) U
    have hmap : (L.comap (B.orthogonal K).subtype).map (K.comap (B.orthogonal K).subtype).mkQ =
        Qsub := by
      rw [Submodule.comap_map_eq_of_injective (B.orthogonal K).injective_subtype U,
        Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _)]
    ⟨⟨L, (LinearMap.BilinForm.isLagrangian_coisotropicSubquotientForm_map_iff hB hKL hLK).mp
      (hmap.symm ▸ Q.2)⟩, hKL⟩
  left_inv L := Subtype.ext <| ext <| by
    have hLK : (L.1 : Submodule R M) ≤ B.orthogonal K :=
      L.1.2.isIsotropic.trans (B.orthogonal_le L.2)
    have hKU : K.comap (B.orthogonal K).subtype ≤
        (L.1 : Submodule R M).comap (B.orthogonal K).subtype := Submodule.comap_mono L.2
    simp only [Submodule.comap_map_eq, Submodule.ker_mkQ, sup_eq_left.mpr hKU,
      Submodule.map_comap_subtype, inf_eq_right.mpr hLK]
  right_inv Q := ext <| by
    simp only [Submodule.comap_map_eq_of_injective (B.orthogonal K).injective_subtype,
      Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _)]

@[simp, grind =] theorem coe_coisotropicSubquotientEquiv {B : BilinForm R M} (hB : B.IsRefl)
    {K : Submodule R M} (hK : IsIsotropic B K)
    (L : {L : LagrangianGrassmannian B // K ≤ (L : Submodule R M)}) :
    (coisotropicSubquotientEquiv hB hK L :
      Submodule R (B.orthogonal K ⧸ K.comap (B.orthogonal K).subtype)) =
      ((L.1 : Submodule R M).comap (B.orthogonal K).subtype).map
        (K.comap (B.orthogonal K).subtype).mkQ :=
  Eq.refl _

@[simp, grind =] theorem coe_val_coisotropicSubquotientEquiv_symm {B : BilinForm R M}
    (hB : B.IsRefl) {K : Submodule R M} (hK : IsIsotropic B K)
    (Q : LagrangianGrassmannian (B.coisotropicSubquotientForm hB K)) :
    (((coisotropicSubquotientEquiv hB hK).symm Q).1 : Submodule R M) =
      ((Q : Submodule R (B.orthogonal K ⧸ K.comap (B.orthogonal K).subtype)).comap
        (K.comap (B.orthogonal K).subtype).mkQ).map (B.orthogonal K).subtype :=
  Eq.refl _

end Ring

section Field

variable {F W M : Type*} [Field F] [AddCommGroup W] [Module F W] [FiniteDimensional F W]
  [AddCommGroup M] [Module F M] [FiniteDimensional F M]

/-- Construct a point of `LagrangianGrassmannian (B.quotientForm K hKl hKr)` from an isotropic
subspace `U ≥ K` satisfying `2 * finrank U = finrank W + finrank K`. -/
def ofQuotientFinrank {B : BilinForm F W} {K U : Submodule F W}
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0)
    (hKU : K ≤ U) (hU : IsIsotropic B U) (hnd : (B.quotientForm K hKl hKr).Nondegenerate)
    (hdim : 2 * Module.finrank F U = Module.finrank F W + Module.finrank F K) :
    LagrangianGrassmannian (B.quotientForm K hKl hKr) :=
  ⟨U.map K.mkQ, (LinearMap.BilinForm.isLagrangian_quotientForm_of_two_mul_finrank
    hKl hKr hKU hU hnd hdim).1⟩

@[simp, grind =] theorem coe_ofQuotientFinrank {B : BilinForm F W} {K U : Submodule F W}
    (hKl : ∀ k ∈ K, ∀ w : W, B k w = 0) (hKr : ∀ w : W, ∀ k ∈ K, B w k = 0)
    (hKU : K ≤ U) (hU : IsIsotropic B U) (hnd : (B.quotientForm K hKl hKr).Nondegenerate)
    (hdim : 2 * Module.finrank F U = Module.finrank F W + Module.finrank F K) :
    (ofQuotientFinrank hKl hKr hKU hU hnd hdim : Submodule F (W ⧸ K)) = U.map K.mkQ :=
  Eq.refl _

/-- Construct a point of `LagrangianGrassmannian (B.subquotientForm W K hKl hKr)` from `K ≤ L ≤ W`,
`IsIsotropic B L`, nondegeneracy on the subquotient, and `2 * finrank L = finrank W + finrank K`. -/
def ofSubquotientFinrank {B : BilinForm F M} {W K L : Submodule F M}
    (hKl : ∀ k ∈ K, ∀ w ∈ W, B k w = 0) (hKr : ∀ w ∈ W, ∀ k ∈ K, B w k = 0)
    (hKL : K ≤ L) (hLW : L ≤ W) (hL : IsIsotropic B L)
    (hnd : (B.subquotientForm W K hKl hKr).Nondegenerate)
    (hdim : 2 * Module.finrank F L = Module.finrank F W + Module.finrank F K) :
    LagrangianGrassmannian (B.subquotientForm W K hKl hKr) :=
  ⟨(L.comap W.subtype).map (K.comap W.subtype).mkQ,
    (LinearMap.BilinForm.isLagrangian_subquotientForm_of_two_mul_finrank
      hKl hKr hKL hLW hL hnd hdim).1⟩

@[simp, grind =] theorem coe_ofSubquotientFinrank {B : BilinForm F M} {W K L : Submodule F M}
    (hKl : ∀ k ∈ K, ∀ w ∈ W, B k w = 0) (hKr : ∀ w ∈ W, ∀ k ∈ K, B w k = 0)
    (hKL : K ≤ L) (hLW : L ≤ W) (hL : IsIsotropic B L)
    (hnd : (B.subquotientForm W K hKl hKr).Nondegenerate)
    (hdim : 2 * Module.finrank F L = Module.finrank F W + Module.finrank F K) :
    (ofSubquotientFinrank hKl hKr hKL hLW hL hnd hdim :
      Submodule F (W ⧸ K.comap W.subtype)) =
      (L.comap W.subtype).map (K.comap W.subtype).mkQ :=
  Eq.refl _

/-- Construct a point of `LagrangianGrassmannian (B.coisotropicSubquotientForm hB K)` from an
isotropic subspace `L ≥ K` of half ambient dimension in a nondegenerate reflexive space. -/
def ofCoisotropicFinrank {B : BilinForm F M} (hB : B.IsRefl) (hnd : B.Nondegenerate)
    {K L : Submodule F M} (hKL : K ≤ L) (hL : IsIsotropic B L)
    (hdim : 2 * Module.finrank F L = Module.finrank F M) :
    LagrangianGrassmannian (B.coisotropicSubquotientForm hB K) :=
  ⟨(L.comap (B.orthogonal K).subtype).map (K.comap (B.orthogonal K).subtype).mkQ,
    (LinearMap.BilinForm.isLagrangian_coisotropicSubquotientForm_of_two_mul_finrank
      hB hnd hKL hL hdim).2⟩

@[simp, grind =] theorem coe_ofCoisotropicFinrank {B : BilinForm F M} (hB : B.IsRefl)
    (hnd : B.Nondegenerate) {K L : Submodule F M} (hKL : K ≤ L) (hL : IsIsotropic B L)
    (hdim : 2 * Module.finrank F L = Module.finrank F M) :
    (ofCoisotropicFinrank hB hnd hKL hL hdim :
      Submodule F (B.orthogonal K ⧸ K.comap (B.orthogonal K).subtype)) =
      (L.comap (B.orthogonal K).subtype).map (K.comap (B.orthogonal K).subtype).mkQ :=
  Eq.refl _

end Field

end LagrangianGrassmannian

/-! ### 6. Concrete Rank-`2` Alternating Witness on `Fin 3 → ℚ` -/

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open PaperLib.LinearMap.BilinForm (IsIsotropic IsCoisotropic IsLagrangian isIsotropic_span_iff)

/-- Cyclic skew-symmetric bilinear form of rank `2` on `Fin 3 → ℚ` with Gram matrix
`[[0, -1, 1], [1, 0, -1], [-1, 1, 0]]`. -/
def cyclicSkewFinThree : BilinForm ℚ (Fin 3 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun u v : Fin 3 → ℚ ↦
      -u 0 * v 1 + u 0 * v 2 + u 1 * v 0 - u 1 * v 2 - u 2 * v 0 + u 2 * v 1)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
    (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)

/-- Definitional unfolding of `cyclicSkewFinThree`. -/
theorem cyclicSkewFinThree_def :
    cyclicSkewFinThree = LinearMap.mk₂ ℚ
      (fun u v : Fin 3 → ℚ ↦
        -u 0 * v 1 + u 0 * v 2 + u 1 * v 0 - u 1 * v 2 - u 2 * v 0 + u 2 * v 1)
      (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring)
      (fun _ _ _ ↦ by dsimp; ring) (fun _ _ _ ↦ by dsimp; ring) :=
  Eq.refl _

@[simp, grind =] theorem cyclicSkewFinThree_apply (u v : Fin 3 → ℚ) :
    cyclicSkewFinThree u v =
      -u 0 * v 1 + u 0 * v 2 + u 1 * v 0 - u 1 * v 2 - u 2 * v 0 + u 2 * v 1 :=
  Eq.refl _

/-- `cyclicSkewFinThree` is alternating. -/
theorem isAlt_cyclicSkewFinThree : cyclicSkewFinThree.IsAlt :=
  fun u ↦ by rw [cyclicSkewFinThree_apply]; ring

/-- The diagonal line `ℚ ∙ ![1, 1, 1]` spanning the radical of `cyclicSkewFinThree`. -/
def cyclicSkewRadical : Submodule ℚ (Fin 3 → ℚ) :=
  Submodule.span ℚ ({![1, 1, 1]} : Set (Fin 3 → ℚ))

/-- Definitional unfolding of `cyclicSkewRadical`. -/
theorem cyclicSkewRadical_def :
    cyclicSkewRadical = Submodule.span ℚ ({![1, 1, 1]} : Set (Fin 3 → ℚ)) :=
  Eq.refl _

private lemma mem_cyclicSkewRadical_iff {v : Fin 3 → ℚ} :
    v ∈ cyclicSkewRadical ↔ v 0 = v 2 ∧ v 1 = v 2 := by
  rw [cyclicSkewRadical_def, Submodule.mem_span_singleton]
  refine ⟨fun ⟨_, hc⟩ ↦ by subst hc; simp, fun ⟨h0, h1⟩ ↦ ⟨v 2, ?_⟩⟩
  ext i; fin_cases i <;> simp [h0, h1]

/-- Exact radical computation: `cyclicSkewFinThree.orthogonal ⊤ = cyclicSkewRadical`. -/
theorem orthogonal_top_cyclicSkewFinThree :
    cyclicSkewFinThree.orthogonal ⊤ = cyclicSkewRadical := by
  ext v
  rw [mem_orthogonal_iff, mem_cyclicSkewRadical_iff]
  refine ⟨fun hv ↦ ?_, fun ⟨h0, h1⟩ u _ ↦ ?_⟩
  · have h₁ := hv ![1, 0, 0] Submodule.mem_top
    have h₂ := hv ![0, 1, 0] Submodule.mem_top
    simp at h₁ h₂
    exact ⟨by linarith, by linarith⟩
  · simp only [cyclicSkewFinThree_apply, h0, h1]; ring

/-- `cyclicSkewFinThree` is degenerate, with `1`-dimensional radical and `2`-dimensional quotient
carrying a nondegenerate alternating form. -/
theorem nondegenerate_quotientForm_cyclicSkewFinThree :
    ¬ cyclicSkewFinThree.Nondegenerate ∧
      Module.finrank ℚ cyclicSkewRadical = 1 ∧
      Module.finrank ℚ ((Fin 3 → ℚ) ⧸ cyclicSkewRadical) = 2 ∧
      (cyclicSkewFinThree.quotientFormOfRefl isAlt_cyclicSkewFinThree.isRefl cyclicSkewRadical
        orthogonal_top_cyclicSkewFinThree.ge).Nondegenerate ∧
      (cyclicSkewFinThree.quotientFormOfRefl isAlt_cyclicSkewFinThree.isRefl cyclicSkewRadical
        orthogonal_top_cyclicSkewFinThree.ge).IsAlt := by
  have hne : (![1, 1, 1] : Fin 3 → ℚ) ≠ 0 := fun h ↦ by
    have h1 : (1 : ℚ) = 0 := congr($h 0); norm_num at h1
  have hnot : ¬ cyclicSkewFinThree.Nondegenerate := fun hnd ↦ hne <|
    hnd.1 ![1, 1, 1] fun v ↦ by
      have hm : (![1, 1, 1] : Fin 3 → ℚ) ∈ cyclicSkewFinThree.orthogonal ⊤ := by
        rw [orthogonal_top_cyclicSkewFinThree, mem_cyclicSkewRadical_iff]; simp
      exact isAlt_cyclicSkewFinThree.isRefl v ![1, 1, 1]
        (mem_orthogonal_iff.mp hm v Submodule.mem_top)
  have hrad : Module.finrank ℚ cyclicSkewRadical = 1 := by
    rw [cyclicSkewRadical_def]; exact finrank_span_singleton hne
  have hquot := Submodule.finrank_quotient_add_finrank cyclicSkewRadical
  have htot : Module.finrank ℚ (Fin 3 → ℚ) = 3 := by simp
  exact ⟨hnot, hrad, by omega,
    (nondegenerate_quotientFormOfRefl_iff isAlt_cyclicSkewFinThree.isRefl cyclicSkewRadical
      orthogonal_top_cyclicSkewFinThree.ge).mpr orthogonal_top_cyclicSkewFinThree,
    isAlt_cyclicSkewFinThree.quotientFormOfRefl cyclicSkewRadical
      orthogonal_top_cyclicSkewFinThree.ge⟩

/-- Concrete verification of `isLagrangian_quotientForm_of_two_mul_finrank`: the `2`-dimensional
isotropic subspace `span {![1, 1, 1], ![1, 0, 0]}` contains `cyclicSkewRadical` and projects to a
`1`-dimensional Lagrangian in `(Fin 3 → ℚ) ⧸ cyclicSkewRadical`. -/
theorem isLagrangian_cyclicSkew_quotient_witness :
    let L := Submodule.span ℚ ({![1, 1, 1], ![1, 0, 0]} : Set (Fin 3 → ℚ))
    cyclicSkewRadical ≤ L ∧
      Module.finrank ℚ L = 2 ∧
      Module.finrank ℚ (L.map cyclicSkewRadical.mkQ) = 1 ∧
      IsLagrangian
        (cyclicSkewFinThree.quotientFormOfRefl isAlt_cyclicSkewFinThree.isRefl
          cyclicSkewRadical orthogonal_top_cyclicSkewFinThree.ge)
        (L.map cyclicSkewRadical.mkQ) ∧
      IsLagrangian cyclicSkewFinThree L := by
  intro L
  have hK := orthogonal_top_cyclicSkewFinThree.ge
  have hKL : cyclicSkewRadical ≤ L := by
    rw [cyclicSkewRadical_def]; exact Submodule.span_mono (by simp)
  have hmem : ∀ v : Fin 3 → ℚ, v ∈ L ↔ v 1 = v 2 := fun v ↦ by
    rw [Submodule.mem_span_pair]
    refine ⟨fun ⟨_, _, h⟩ ↦ by subst h; simp, fun hv ↦ ⟨v 1, v 0 - v 1, ?_⟩⟩
    ext i; fin_cases i <;> simp [hv]
  have hLdim : Module.finrank ℚ L = 2 := by
    let f : (Fin 3 → ℚ) →ₗ[ℚ] ℚ :=
      LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 ↦ ℚ) 1 -
        LinearMap.proj (R := ℚ) (φ := fun _ : Fin 3 ↦ ℚ) 2
    have hker : L = LinearMap.ker f := by ext v; simp [hmem, f, sub_eq_zero]
    have hrange : LinearMap.range f = ⊤ :=
      LinearMap.range_eq_top.mpr fun q ↦ ⟨![0, q, 0], by simp [f]⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker f
    rw [hrange, ← hker] at hrn
    have htop : Module.finrank ℚ (⊤ : Submodule ℚ ℚ) = 1 := by simp
    have h3 : Module.finrank ℚ (Fin 3 → ℚ) = 3 := by simp
    omega
  have hiso : IsIsotropic cyclicSkewFinThree L := by
    rw [isIsotropic_span_iff]; rintro x (rfl | rfl) y (rfl | rfl) <;> simp
  have hnd := nondegenerate_quotientForm_cyclicSkewFinThree.2.2.2.1
  rw [quotientFormOfRefl_def] at hnd ⊢
  have hKdim := nondegenerate_quotientForm_cyclicSkewFinThree.2.1
  have h3 : Module.finrank ℚ (Fin 3 → ℚ) = 3 := by simp
  have hLag := isLagrangian_quotientForm_of_two_mul_finrank
    (fun k hk w ↦ isAlt_cyclicSkewFinThree.isRefl w k (le_orthogonal_top_iff.mp hK w k hk))
    (le_orthogonal_top_iff.mp hK) hKL hiso hnd (by omega)
  have hmap_dim := finrank_map_mkQ_add_finrank_of_le hKL
  exact ⟨hKL, hLdim, by omega, hLag.1, hLag.2⟩

/-- Sharpness witness for `hKU : K ≤ U` in `isLagrangian_quotientForm_map_mkQ_iff`:
`ℚ ∙ ![1, 0, 0]` is isotropic and maps onto a Lagrangian line in `(Fin 3 → ℚ) ⧸ cyclicSkewRadical`,
yet fails to contain `cyclicSkewRadical` and is neither coisotropic nor Lagrangian in
`Fin 3 → ℚ`. -/
theorem not_isLagrangian_cyclicSkewNonContainingLine_witness :
    let U := Submodule.span ℚ ({![1, 0, 0]} : Set (Fin 3 → ℚ))
    ¬ cyclicSkewRadical ≤ U ∧
      IsIsotropic cyclicSkewFinThree U ∧
      IsLagrangian
        (cyclicSkewFinThree.quotientFormOfRefl isAlt_cyclicSkewFinThree.isRefl
          cyclicSkewRadical orthogonal_top_cyclicSkewFinThree.ge)
        (U.map cyclicSkewRadical.mkQ) ∧
      ¬ IsCoisotropic cyclicSkewFinThree U ∧
      ¬ IsLagrangian cyclicSkewFinThree U := by
  intro U
  have hK := orthogonal_top_cyclicSkewFinThree.ge
  have hnot_le : ¬ cyclicSkewRadical ≤ U := fun hle ↦ by
    rcases Submodule.mem_span_singleton.mp (hle (Submodule.subset_span rfl)) with ⟨c, hc⟩
    have hc1 : (0 : ℚ) = 1 := by simpa using congr($hc 1)
    norm_num at hc1
  have hiso : IsIsotropic cyclicSkewFinThree U := by
    rw [isIsotropic_span_iff]; rintro x rfl y rfl; simp
  have hsup : U ⊔ cyclicSkewRadical =
      Submodule.span ℚ ({![1, 1, 1], ![1, 0, 0]} : Set (Fin 3 → ℚ)) := by
    rw [cyclicSkewRadical_def, ← Submodule.span_union]
    exact congrArg (Submodule.span ℚ) (by ext x; simp [or_comm])
  have hLagQ : IsLagrangian
      (cyclicSkewFinThree.quotientFormOfRefl isAlt_cyclicSkewFinThree.isRefl
        cyclicSkewRadical hK) (U.map cyclicSkewRadical.mkQ) := by
    rw [quotientFormOfRefl_def, isLagrangian_quotientForm_map_mkQ_iff_sup, hsup]
    exact isLagrangian_cyclicSkew_quotient_witness.2.2.2.2
  have hnot_coiso : ¬ IsCoisotropic cyclicSkewFinThree U := fun hc ↦
    hnot_le (LinearMap.BilinForm.IsCoisotropic.le_of_forall_apply_eq_zero hc
      (le_orthogonal_top_iff.mp hK))
  exact ⟨hnot_le, hiso, hLagQ, hnot_coiso, fun hL ↦ hnot_coiso hL.isCoisotropic⟩

/-- Concrete witness for complementary section splitting and non-isotropy: the plane
`span {![1, 0, 0], ![0, 1, 0]}` is complementary to `cyclicSkewRadical`, yet is non-isotropic both
in `Fin 3 → ℚ` and in `(Fin 3 → ℚ) ⧸ cyclicSkewRadical`. -/
theorem not_isIsotropic_cyclicSkewNonIsotropicPlane_witness :
    let V₀ := Submodule.span ℚ ({![1, 0, 0], ![0, 1, 0]} : Set (Fin 3 → ℚ))
    IsCompl cyclicSkewRadical V₀ ∧
      ¬ IsIsotropic cyclicSkewFinThree V₀ ∧
      ¬ IsIsotropic
          (cyclicSkewFinThree.quotientFormOfRefl isAlt_cyclicSkewFinThree.isRefl
            cyclicSkewRadical orthogonal_top_cyclicSkewFinThree.ge)
          (V₀.map cyclicSkewRadical.mkQ) := by
  intro V₀
  have hmem : ∀ v : Fin 3 → ℚ, v ∈ V₀ ↔ v 2 = 0 := fun v ↦ by
    rw [Submodule.mem_span_pair]
    refine ⟨fun ⟨a, b, h⟩ ↦ by subst h; simp, fun hv ↦ ⟨v 0, v 1, ?_⟩⟩
    ext i; fin_cases i <;> simp [hv]
  have hcompl : IsCompl cyclicSkewRadical V₀ := by
    refine IsCompl.of_eq ?_ ?_
    · ext v
      simp only [Submodule.mem_inf, mem_cyclicSkewRadical_iff, hmem, Submodule.mem_bot]
      refine ⟨fun ⟨⟨h0, h1⟩, h2⟩ ↦ ?_, fun hv ↦ by simp [hv]⟩
      ext i; fin_cases i <;> simp [h0, h1, h2]
    · ext v
      simp only [Submodule.mem_top, iff_true, Submodule.mem_sup]
      refine ⟨v 2 • ![1, 1, 1], by rw [mem_cyclicSkewRadical_iff]; simp,
        ![v 0 - v 2, v 1 - v 2, 0], by rw [hmem]; simp, ?_⟩
      ext i; fin_cases i <;> simp
  have hnot_iso : ¬ IsIsotropic cyclicSkewFinThree V₀ := by
    rw [isIsotropic_span_iff]; intro h
    have h01 := h ![1, 0, 0] (by simp) ![0, 1, 0] (by simp)
    norm_num [cyclicSkewFinThree_apply] at h01
  exact ⟨hcompl, hnot_iso, by
    rwa [quotientFormOfRefl_def, isIsotropic_quotientForm_map_mkQ_iff]⟩

end LinearMap.BilinForm

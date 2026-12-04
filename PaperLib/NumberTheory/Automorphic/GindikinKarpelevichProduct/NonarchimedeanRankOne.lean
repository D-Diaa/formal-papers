module

public import PaperLib.NumberTheory.LocalField.TateIntegral
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-!
# Nonarchimedean Iwasawa Decomposition and the Rank-One Gindikin–Karpelevich Integral

Over any nonarchimedean local field $K$ with valuation ring $\mathcal{O}_K$, finite residue field
$\kappa_K$ of cardinality $q = |\kappa_K|$, normalized absolute value $|\cdot|_K$, and canonical
regular additive Haar measure $\mu_K$ normalized by $\mu_K(\mathcal{O}_K) = 1$
(`TauCeti.localAddHaar`), we formalize under the standard Lean axioms:

1. **Bruhat–Iwasawa Subgroups and Constructive Nonarchimedean Iwasawa Decomposition of
   $\mathrm{SL}_2(K)$**: upper-triangular unipotent matrices `unipotentSL2`, split diagonal torus
   matrices `torusSL2`, the long Weyl element `longWeylSL2`, the maximal compact subgroup
   `integralSL2Subgroup K` ($\mathrm{SL}_2(\mathcal{O}_K)$), the ultrametric bottom-row norm
   `bottomRowNorm`, the integer Iwasawa valuation exponent `iwasawaValuationExp`, Borel scaling and
   right $\mathrm{SL}_2(\mathcal{O}_K)$-invariance, and the constructive factorization
   $g = n(u) a(t) k$ (`exists_iwasawa_sl2`) together with uniqueness of the Iwasawa torus height.
2. **Satake-Twisted Spherical Principal-Series Section and Big-Bruhat-Cell Shell Stratification**:
   the canonical spherical vector $f_{\alpha, s}(g) = \alpha^{e_K(g)} \|g\|_{\mathrm{bot}}^{-(s+1)}$
   (`sphericalSection`), uniqueness of the $I_2$-normalized spherical vector in the unramified
   principal series (`eq_sphericalSection_of_iwasawa_invariance`), and exact evaluations on
   $w_0 n(x)$ across $B_K(0) = \mathcal{O}_K$ and the valuation spheres $S_K(-k)$.
3. **Genuine Bochner Haar Gindikin–Karpelevich Integral, Boundary Divergence, and Concrete Local
   Evaluations**: Bochner integrability and exact evaluation
   $\int_K f_{\alpha, s}(w_0 n(x))\,d\mu_K(x) = (1 - \alpha q^{-(s+1)}) / (1 - \alpha q^{-s})$
   whenever $\|\alpha\|\,q^{-\mathrm{Re}(s)} < 1$, the local Euler-factor ratio
   $\zeta_K(s) / \zeta_K(s + 1)$ at $\alpha = 1$ ($\mathrm{Re}(s) > 0$), sharpness via divergence
   for all $\mathrm{Re}(s) \le 0$, and concrete instantiations on $\mathbb{Q}_p$ and
   $(\mathbb{Z}/p\mathbb{Z})(\!(X)\!)$ including the witness value $3/2$ at $p = 2, s = 1$.

## References

* S. G. Gindikin and F. I. Karpelevich, *Plancherel measure for symmetric Riemannian spaces of
  non-positive curvature*, Dokl. Akad. Nauk SSSR **145** (1962), 252–255.
* R. P. Langlands, *Euler Products*, Yale Mathematical Monographs **1**, Yale Univ. Press, 1971.
* W. Casselman, *The unramified principal series of $\mathfrak{p}$-adic groups. I. The spherical
  function*, Compos. Math. **40** (1980), 387–406.
* F. Shahidi, *On certain $L$-functions*, Amer. J. Math. **103** (1981), 297–355.
-/

@[expose] public section

open Filter MeasureTheory Measure Set Topology ValuativeRel
open scoped ENNReal LaurentSeries NNRat NNReal Pointwise WithZero

namespace AutomorphicForm.GindikinKarpelevich.Nonarchimedean

/-! ### Bruhat–Iwasawa Subgroups of `SL(2)` and Algebraic Identities -/

section AlgebraicSubgroups
variable {R : Type*} [CommRing R]

private lemma sl2_ext {g h : Matrix.SpecialLinearGroup (Fin 2) R}
    (h00 : g.1 0 0 = h.1 0 0) (h01 : g.1 0 1 = h.1 0 1)
    (h10 : g.1 1 0 = h.1 1 0) (h11 : g.1 1 1 = h.1 1 1) : g = h := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private lemma sl2_mul_apply (g h : Matrix.SpecialLinearGroup (Fin 2) R) (i j : Fin 2) :
    (g * h).1 i j = g.1 i 0 * h.1 0 j + g.1 i 1 * h.1 1 j := by
  change (g.1 * h.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- The upper-triangular unipotent root subgroup element
$n(x) = \begin{pmatrix} 1 & x \\ 0 & 1 \end{pmatrix} \in \mathrm{SL}_2(R)$. -/
def unipotentSL2 (x : R) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨Matrix.of ![![1, x], ![0, 1]], by simp [Matrix.det_fin_two]⟩

/-- The split diagonal torus element
$a(t) = \begin{pmatrix} t & 0 \\ 0 & t^{-1} \end{pmatrix} \in \mathrm{SL}_2(R)$ for
$t \in R^\times$. -/
def torusSL2 (t : Rˣ) : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨Matrix.of ![![(t : R), 0], ![0, ((t⁻¹ : Rˣ) : R)]], by simp [Matrix.det_fin_two]⟩

/-- The standard long Weyl element
$w_0 = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix} \in \mathrm{SL}_2(R)$. -/
def longWeylSL2 : Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨Matrix.of ![![0, -1], ![1, 0]], by simp [Matrix.det_fin_two]⟩

/-- Unipotent identity law $n(0) = I_2$ in $\mathrm{SL}_2(R)$. -/
@[simp]
theorem unipotentSL2_zero : unipotentSL2 (0 : R) = 1 := by
  apply sl2_ext
  · rfl
  · simp [unipotentSL2]
  · simp [unipotentSL2]
  · rfl

/-- Unipotent additive homomorphism law $n(x + y) = n(x)\,n(y)$ in $\mathrm{SL}_2(R)$. -/
@[simp]
theorem unipotentSL2_add (x y : R) :
    unipotentSL2 (x + y) = unipotentSL2 x * unipotentSL2 y := by
  apply sl2_ext
  · rw [sl2_mul_apply]
    simp [unipotentSL2]
  · rw [sl2_mul_apply]
    simp [unipotentSL2, add_comm]
  · rw [sl2_mul_apply]
    simp [unipotentSL2]
  · rw [sl2_mul_apply]
    simp [unipotentSL2]

/-- Unipotent inversion law $n(x)^{-1} = n(-x)$ in $\mathrm{SL}_2(R)$. -/
@[simp]
theorem unipotentSL2_neg (x : R) : (unipotentSL2 x)⁻¹ = unipotentSL2 (-x) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← unipotentSL2_add, add_neg_cancel, unipotentSL2_zero]

/-- Torus identity law $a(1) = I_2$ in $\mathrm{SL}_2(R)$. -/
@[simp]
theorem torusSL2_one : torusSL2 (1 : Rˣ) = 1 := by
  apply sl2_ext
  · simp [torusSL2]
  · simp [torusSL2]
  · simp [torusSL2]
  · simp [torusSL2]

/-- Torus multiplicative homomorphism law $a(t_1 t_2) = a(t_1)\,a(t_2)$ in $\mathrm{SL}_2(R)$. -/
@[simp]
theorem torusSL2_mul (t₁ t₂ : Rˣ) :
    torusSL2 (t₁ * t₂) = torusSL2 t₁ * torusSL2 t₂ := by
  apply sl2_ext
  · rw [sl2_mul_apply]
    simp [torusSL2]
  · rw [sl2_mul_apply]
    simp [torusSL2]
  · rw [sl2_mul_apply]
    simp [torusSL2]
  · rw [sl2_mul_apply]
    simp [torusSL2, mul_comm]

/-- Torus inversion law $a(t)^{-1} = a(t^{-1})$ in $\mathrm{SL}_2(R)$. -/
@[simp]
theorem torusSL2_inv (t : Rˣ) : (torusSL2 t)⁻¹ = torusSL2 t⁻¹ := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [← torusSL2_mul, mul_inv_cancel, torusSL2_one]

variable (R) in
/-- The split diagonal torus embedding $a : R^\times \to \mathrm{SL}_2(R)$ bundled as a group
homomorphism. -/
def torusSL2Hom : Rˣ →* Matrix.SpecialLinearGroup (Fin 2) R where
  toFun := torusSL2
  map_one' := torusSL2_one
  map_mul' := torusSL2_mul

/-- Adjoint root-scaling identity $a(t)\,n(x)\,a(t)^{-1} = n(t^2 x)$ in $\mathrm{SL}_2(R)$. -/
theorem torusSL2_conj_unipotentSL2 (t : Rˣ) (x : R) :
    torusSL2 t * unipotentSL2 x * (torusSL2 t)⁻¹ = unipotentSL2 ((t : R) ^ 2 * x) := by
  rw [torusSL2_inv]
  apply sl2_ext
  · rw [sl2_mul_apply, sl2_mul_apply, sl2_mul_apply]
    simp [torusSL2, unipotentSL2]
  · rw [sl2_mul_apply, sl2_mul_apply, sl2_mul_apply]
    simp only [torusSL2, unipotentSL2, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero, zero_add, mul_one, inv_inv]
    ring
  · rw [sl2_mul_apply, sl2_mul_apply, sl2_mul_apply]
    simp [torusSL2, unipotentSL2]
  · rw [sl2_mul_apply, sl2_mul_apply, sl2_mul_apply]
    simp [torusSL2, unipotentSL2]

/-- The long Weyl element satisfies $w_0^2 = -I_2$ in $\mathrm{SL}_2(R)$. -/
@[simp]
theorem longWeylSL2_sq :
    (longWeylSL2 : Matrix.SpecialLinearGroup (Fin 2) R) * longWeylSL2 = -1 := by
  apply sl2_ext
  · rw [sl2_mul_apply]
    simp [longWeylSL2]
  · rw [sl2_mul_apply]
    simp [longWeylSL2]
  · rw [sl2_mul_apply]
    simp [longWeylSL2]
  · rw [sl2_mul_apply]
    simp [longWeylSL2]

/-- Explicit matrix coordinates of a big-Bruhat-cell element
$w_0 n(x) = \begin{pmatrix} 0 & -1 \\ 1 & x \end{pmatrix}$. -/
theorem longWeylSL2_mul_unipotentSL2_coe (x : R) :
    ((longWeylSL2 * unipotentSL2 x : Matrix.SpecialLinearGroup (Fin 2) R) :
      Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![0, -1], ![1, x]] := by
  ext i j
  rw [sl2_mul_apply]
  fin_cases i
  · fin_cases j
    · simp [longWeylSL2, unipotentSL2]
    · simp [longWeylSL2, unipotentSL2]
  · fin_cases j
    · simp [longWeylSL2, unipotentSL2]
    · simp [longWeylSL2, unipotentSL2]

end AlgebraicSubgroups

/-! ### Maximal Compact Subgroup `SL(2, 𝒪[K])` -/

section IntegralSubgroup
variable {K : Type*} [Field K] [ValuativeRel K]

variable (K) in
/-- The maximal compact subgroup $\mathrm{SL}_2(\mathcal{O}_K) \le \mathrm{SL}_2(K)$ consisting of
unit-determinant $2 \times 2$ matrices whose entries lie in the valuation ring $\mathcal{O}_K$. -/
def integralSL2Subgroup : Subgroup (Matrix.SpecialLinearGroup (Fin 2) K) where
  carrier := {g : Matrix.SpecialLinearGroup (Fin 2) K | ∀ i j : Fin 2, g.1 i j ∈ 𝒪[K]}
  one_mem' := by
    intro i j
    fin_cases i
    · fin_cases j
      · exact one_mem 𝒪[K]
      · exact zero_mem 𝒪[K]
    · fin_cases j
      · exact zero_mem 𝒪[K]
      · exact one_mem 𝒪[K]
  mul_mem' := by
    intro g h hg hh i j
    rw [sl2_mul_apply]
    exact add_mem (mul_mem (hg i 0) (hh 0 j)) (mul_mem (hg i 1) (hh 1 j))
  inv_mem' := by
    intro g hg i j
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl]
    fin_cases i
    · fin_cases j
      · exact hg 1 1
      · exact neg_mem (hg 0 1)
    · fin_cases j
      · exact neg_mem (hg 1 0)
      · exact hg 0 0

/-- Membership in `integralSL2Subgroup K` means every matrix entry lies in $\mathcal{O}_K$. -/
theorem mem_integralSL2Subgroup_iff {g : Matrix.SpecialLinearGroup (Fin 2) K} :
    g ∈ integralSL2Subgroup K ↔ ∀ i j : Fin 2, g.1 i j ∈ 𝒪[K] :=
  Iff.rfl

/-- The long Weyl element $w_0 = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ belongs to
$\mathrm{SL}_2(\mathcal{O}_K)$. -/
@[simp]
theorem longWeylSL2_mem_integralSL2Subgroup :
    (longWeylSL2 : Matrix.SpecialLinearGroup (Fin 2) K) ∈ integralSL2Subgroup K := by
  intro i j
  fin_cases i
  · fin_cases j
    · exact zero_mem 𝒪[K]
    · exact neg_mem (one_mem 𝒪[K])
  · fin_cases j
    · exact one_mem 𝒪[K]
    · exact zero_mem 𝒪[K]

/-- A unipotent matrix $n(x)$ lies in $\mathrm{SL}_2(\mathcal{O}_K)$ iff $x \in \mathcal{O}_K$. -/
@[simp]
theorem unipotentSL2_mem_integralSL2Subgroup_iff {x : K} :
    unipotentSL2 x ∈ integralSL2Subgroup K ↔ x ∈ 𝒪[K] := by
  refine ⟨fun h ↦ h 0 1, fun hx i j ↦ ?_⟩
  fin_cases i
  · fin_cases j
    · exact one_mem 𝒪[K]
    · exact hx
  · fin_cases j
    · exact zero_mem 𝒪[K]
    · exact one_mem 𝒪[K]

/-- A split torus matrix $a(t)$ lies in $\mathrm{SL}_2(\mathcal{O}_K)$ iff both
$t \in \mathcal{O}_K$ and $t^{-1} \in \mathcal{O}_K$. -/
@[simp]
theorem torusSL2_mem_integralSL2Subgroup_iff {t : Kˣ} :
    torusSL2 t ∈ integralSL2Subgroup K ↔ (t : K) ∈ 𝒪[K] ∧ ((t⁻¹ : Kˣ) : K) ∈ 𝒪[K] := by
  refine ⟨fun h ↦ ⟨h 0 0, h 1 1⟩, fun ⟨ht, hti⟩ i j ↦ ?_⟩
  fin_cases i
  · fin_cases j
    · exact ht
    · exact zero_mem 𝒪[K]
  · fin_cases j
    · exact zero_mem 𝒪[K]
    · exact hti

end IntegralSubgroup

/-! ### Ultrametric Bottom-Row Norm, Valuation Exponent, and Nonarchimedean Iwasawa Decomposition -/

section FieldBottomRow
variable {K : Type*} [Field K]

private lemma bottomRow_not_both_zero (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    g.1 1 0 ≠ 0 ∨ g.1 1 1 ≠ 0 := by
  by_contra! h
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one g
  rw [h.1, h.2, mul_zero, mul_zero, sub_self] at hdet
  exact zero_ne_one hdet

end FieldBottomRow

section IwasawaAndBruhat
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The ultrametric bottom-row Iwasawa norm
$\|g\|_{\mathrm{bot}} = \max(|g_{1, 0}|_K, |g_{1, 1}|_K) \in \mathbb{Q}_{\ge 0}$ of
$g \in \mathrm{SL}_2(K)$. -/
noncomputable def bottomRowNorm (g : Matrix.SpecialLinearGroup (Fin 2) K) : ℚ≥0 :=
  max (TauCeti.normalizedAbsoluteValue K (g.1 1 0)) (TauCeti.normalizedAbsoluteValue K (g.1 1 1))

/-- The integer Iwasawa valuation exponent $e_K(g) \in \mathbb{Z}$ of $g \in \mathrm{SL}_2(K)$,
satisfying $\|g\|_{\mathrm{bot}} = q^{e_K(g)}$ where $q = |\kappa_K|$. -/
noncomputable def iwasawaValuationExp (g : Matrix.SpecialLinearGroup (Fin 2) K) : ℤ :=
  WithZero.log
    (max (TauCeti.normalizedValuationWithZero K (g.1 1 0))⁻¹
      (TauCeti.normalizedValuationWithZero K (g.1 1 1))⁻¹)

private lemma residueCard_nnrat_gt_one : (1 : ℚ≥0) < Nat.card 𝓀[K] := by
  exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])

private lemma residueCard_nnrat_ne_zero : (Nat.card 𝓀[K] : ℚ≥0) ≠ 0 :=
  Nat.cast_ne_zero.mpr Nat.card_pos.ne'

private lemma toNNRat_inv_normalizedValuationWithZero (x : K) :
    WithZeroMulInt.toNNRat (residueCard_nnrat_ne_zero (K := K))
      (TauCeti.normalizedValuationWithZero K x)⁻¹ = TauCeti.normalizedAbsoluteValue K x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hcoe := TauCeti.normalizedValuationWithZero_coe (Units.mk0 x hx)
    rw [Units.val_mk0] at hcoe
    rw [hcoe, ← WithZero.coe_inv, WithZeroMulInt.toNNRat_coe, toAdd_inv,
      TauCeti.normalizedAbsoluteValue_apply_ne_zero x hx]

/-- For every $g \in \mathrm{SL}_2(K)$, the bottom-row norm $\|g\|_{\mathrm{bot}}$ is strictly
positive because $\det g = 1$ prevents the bottom row from vanishing. -/
theorem bottomRowNorm_pos (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    0 < bottomRowNorm g := by
  rcases bottomRow_not_both_zero g with hc | hd
  · exact lt_max_of_lt_left ((TauCeti.normalizedAbsoluteValue K).pos hc)
  · exact lt_max_of_lt_right ((TauCeti.normalizedAbsoluteValue K).pos hd)

/-- At the identity matrix $I_2 \in \mathrm{SL}_2(K)$, $\|I_2\|_{\mathrm{bot}} = 1$. -/
@[simp]
theorem bottomRowNorm_one :
    bottomRowNorm (1 : Matrix.SpecialLinearGroup (Fin 2) K) = 1 := by
  simp [bottomRowNorm]

/-- Exact discrete valuation power law $\|g\|_{\mathrm{bot}} = q^{e_K(g)}$ for every
$g \in \mathrm{SL}_2(K)$. -/
theorem bottomRowNorm_eq_residueCard_zpow (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    bottomRowNorm g = (Nat.card 𝓀[K] : ℚ≥0) ^ iwasawaValuationExp g := by
  let m : ℤᵐ⁰ :=
    max (TauCeti.normalizedValuationWithZero K (g.1 1 0))⁻¹
      (TauCeti.normalizedValuationWithZero K (g.1 1 1))⁻¹
  have hm_ne : m ≠ 0 := by
    rcases bottomRow_not_both_zero g with hc | hd
    · intro hm0
      have hle : (TauCeti.normalizedValuationWithZero K (g.1 1 0))⁻¹ ≤ 0 :=
        hm0 ▸ le_max_left _ _
      exact inv_ne_zero ((TauCeti.normalizedValuationWithZero_eq_zero_iff _).not.mpr hc)
        (le_antisymm hle zero_le)
    · intro hm0
      have hle : (TauCeti.normalizedValuationWithZero K (g.1 1 1))⁻¹ ≤ 0 :=
        hm0 ▸ le_max_right _ _
      exact inv_ne_zero ((TauCeti.normalizedValuationWithZero_eq_zero_iff _).not.mpr hd)
        (le_antisymm hle zero_le)
  have hmono := (WithZeroMulInt.toNNRat_strictMono (residueCard_nnrat_gt_one (K := K))).monotone
  have hmap : WithZeroMulInt.toNNRat (residueCard_nnrat_ne_zero (K := K)) m = bottomRowNorm g := by
    rw [hmono.map_max, toNNRat_inv_normalizedValuationWithZero,
      toNNRat_inv_normalizedValuationWithZero]
    rfl
  rw [← hmap, WithZeroMulInt.toNNRat_apply_of_ne_zero _ hm_ne]
  rfl

private lemma bottomRowNorm_mul_le_of_mem_integralSL2Subgroup
    (g : Matrix.SpecialLinearGroup (Fin 2) K) {k : Matrix.SpecialLinearGroup (Fin 2) K}
    (hk : k ∈ integralSL2Subgroup K) :
    bottomRowNorm (g * k) ≤ bottomRowNorm g := by
  have hentry (j : Fin 2) :
      TauCeti.normalizedAbsoluteValue K ((g * k).1 1 j) ≤ bottomRowNorm g := by
    rw [sl2_mul_apply]
    refine (TauCeti.isNonarchimedean_normalizedAbsoluteValue _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      have hk0 : TauCeti.normalizedAbsoluteValue K (k.1 0 j) ≤ 1 :=
        (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one _).mp (hk 0 j)
      exact (mul_le_of_le_one_right (by positivity) hk0).trans (le_max_left _ _)
    · rw [map_mul]
      have hk1 : TauCeti.normalizedAbsoluteValue K (k.1 1 j) ≤ 1 :=
        (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one _).mp (hk 1 j)
      exact (mul_le_of_le_one_right (by positivity) hk1).trans (le_max_right _ _)
  exact max_le (hentry 0) (hentry 1)

/-- Right $\mathrm{SL}_2(\mathcal{O}_K)$-invariance of the bottom-row Iwasawa norm:
$\|g k\|_{\mathrm{bot}} = \|g\|_{\mathrm{bot}}$ for all $k \in \mathrm{SL}_2(\mathcal{O}_K)$. -/
theorem bottomRowNorm_mul_mem_integralSL2Subgroup (g : Matrix.SpecialLinearGroup (Fin 2) K)
    {k : Matrix.SpecialLinearGroup (Fin 2) K} (hk : k ∈ integralSL2Subgroup K) :
    bottomRowNorm (g * k) = bottomRowNorm g := by
  refine le_antisymm (bottomRowNorm_mul_le_of_mem_integralSL2Subgroup g hk) ?_
  simpa [mul_inv_cancel_right] using
    bottomRowNorm_mul_le_of_mem_integralSL2Subgroup (g * k) ((integralSL2Subgroup K).inv_mem hk)

/-- Every $k \in \mathrm{SL}_2(\mathcal{O}_K)$ has bottom-row norm $\|k\|_{\mathrm{bot}} = 1$. -/
theorem bottomRowNorm_eq_one_of_mem_integralSL2Subgroup {k : Matrix.SpecialLinearGroup (Fin 2) K}
    (hk : k ∈ integralSL2Subgroup K) :
    bottomRowNorm k = 1 := by
  simpa using bottomRowNorm_mul_mem_integralSL2Subgroup 1 hk

/-- Left unipotent invariance $\|n(u)\,g\|_{\mathrm{bot}} = \|g\|_{\mathrm{bot}}$. -/
@[simp]
theorem bottomRowNorm_unipotentSL2_mul (u : K) (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    bottomRowNorm (unipotentSL2 u * g) = bottomRowNorm g := by
  have h0 : (unipotentSL2 u * g).1 1 0 = g.1 1 0 := by
    rw [sl2_mul_apply]
    simp [unipotentSL2]
  have h1 : (unipotentSL2 u * g).1 1 1 = g.1 1 1 := by
    rw [sl2_mul_apply]
    simp [unipotentSL2]
  simp [bottomRowNorm, h0, h1]

/-- Left split-torus scaling law
$\|a(t)\,g\|_{\mathrm{bot}} = |t|_K^{-1}\,\|g\|_{\mathrm{bot}}$. -/
@[simp]
theorem bottomRowNorm_torusSL2_mul (t : Kˣ) (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    bottomRowNorm (torusSL2 t * g) =
      (TauCeti.normalizedAbsoluteValue K (t : K))⁻¹ * bottomRowNorm g := by
  have h0 : (torusSL2 t * g).1 1 0 = ((t⁻¹ : Kˣ) : K) * g.1 1 0 := by
    rw [sl2_mul_apply]
    simp [torusSL2]
  have h1 : (torusSL2 t * g).1 1 1 = ((t⁻¹ : Kˣ) : K) * g.1 1 1 := by
    rw [sl2_mul_apply]
    simp [torusSL2]
  rw [bottomRowNorm, h0, h1, map_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀,
    ← mul_max_of_nonneg _ _ (by positivity)]
  rfl

private lemma iwasawaValuationExp_eq_of_bottomRowNorm_eq {g : Matrix.SpecialLinearGroup (Fin 2) K}
    {m : ℤ} (h : bottomRowNorm g = (Nat.card 𝓀[K] : ℚ≥0) ^ m) :
    iwasawaValuationExp g = m := by
  have hq1 : (Nat.card 𝓀[K] : ℚ≥0) ≠ 1 := (residueCard_nnrat_gt_one (K := K)).ne'
  have hqpos : (0 : ℚ≥0) < Nat.card 𝓀[K] := zero_lt_one.trans (residueCard_nnrat_gt_one (K := K))
  rw [bottomRowNorm_eq_residueCard_zpow] at h
  exact (zpow_right_inj₀ hqpos hq1).mp h

/-- At $I_2 \in \mathrm{SL}_2(K)$, the Iwasawa valuation exponent vanishes: $e_K(I_2) = 0$. -/
@[simp]
theorem iwasawaValuationExp_one :
    iwasawaValuationExp (1 : Matrix.SpecialLinearGroup (Fin 2) K) = 0 :=
  iwasawaValuationExp_eq_of_bottomRowNorm_eq (by simp)

/-- Right $\mathrm{SL}_2(\mathcal{O}_K)$-invariance of the Iwasawa valuation exponent:
$e_K(g k) = e_K(g)$ for all $k \in \mathrm{SL}_2(\mathcal{O}_K)$. -/
theorem iwasawaValuationExp_mul_mem_integralSL2Subgroup (g : Matrix.SpecialLinearGroup (Fin 2) K)
    {k : Matrix.SpecialLinearGroup (Fin 2) K} (hk : k ∈ integralSL2Subgroup K) :
    iwasawaValuationExp (g * k) = iwasawaValuationExp g :=
  iwasawaValuationExp_eq_of_bottomRowNorm_eq
    ((bottomRowNorm_mul_mem_integralSL2Subgroup g hk).trans (bottomRowNorm_eq_residueCard_zpow g))

/-- Left unipotent invariance $e_K(n(u)\,g) = e_K(g)$. -/
@[simp]
theorem iwasawaValuationExp_unipotentSL2_mul (u : K) (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    iwasawaValuationExp (unipotentSL2 u * g) = iwasawaValuationExp g :=
  iwasawaValuationExp_eq_of_bottomRowNorm_eq
    ((bottomRowNorm_unipotentSL2_mul u g).trans (bottomRowNorm_eq_residueCard_zpow g))

/-- Left split-torus additivity $e_K(a(t)\,g) = v_K(t) + e_K(g)$. -/
@[simp]
theorem iwasawaValuationExp_torusSL2_mul (t : Kˣ) (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    iwasawaValuationExp (torusSL2 t * g) =
      (TauCeti.normalizedValuation K t).toAdd + iwasawaValuationExp g := by
  refine iwasawaValuationExp_eq_of_bottomRowNorm_eq ?_
  rw [bottomRowNorm_torusSL2_mul, TauCeti.normalizedAbsoluteValue_coe, zpow_neg, inv_inv,
    bottomRowNorm_eq_residueCard_zpow, ← zpow_add₀ (residueCard_nnrat_ne_zero (K := K))]

/-- **Constructive Nonarchimedean Iwasawa Decomposition of $\mathrm{SL}_2(K)$.** Every
$g \in \mathrm{SL}_2(K)$ factors as $g = n(u)\,a(t)\,k$ with $u \in K$, $t \in K^\times$, and
$k \in \mathrm{SL}_2(\mathcal{O}_K)$. -/
theorem exists_iwasawa_sl2 (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    ∃ (u : K) (t : Kˣ) (k : Matrix.SpecialLinearGroup (Fin 2) K),
      k ∈ integralSL2Subgroup K ∧ g = unipotentSL2 u * torusSL2 t * k := by
  have hdet := Matrix.SpecialLinearGroup.fin_two_mul_sub_mul_eq_one g
  by_cases hle :
      TauCeti.normalizedAbsoluteValue K (g.1 1 0) ≤ TauCeti.normalizedAbsoluteValue K (g.1 1 1)
  · have hd_pos : 0 < TauCeti.normalizedAbsoluteValue K (g.1 1 1) := by
      have hp := bottomRowNorm_pos g
      rwa [bottomRowNorm, max_eq_right hle] at hp
    have hd : g.1 1 1 ≠ 0 := (TauCeti.normalizedAbsoluteValue K).ne_zero_iff.mp hd_pos.ne'
    let t : Kˣ := (Units.mk0 (g.1 1 1) hd)⁻¹
    let u : K := g.1 0 1 * (g.1 1 1)⁻¹
    let k : Matrix.SpecialLinearGroup (Fin 2) K :=
      ⟨Matrix.of ![![1, 0], ![g.1 1 0 * (g.1 1 1)⁻¹, 1]], by simp [Matrix.det_fin_two]⟩
    refine ⟨u, t, k, ?_, ?_⟩
    · intro i j
      fin_cases i
      · fin_cases j
        · exact one_mem 𝒪[K]
        · exact zero_mem 𝒪[K]
      · fin_cases j
        · change g.1 1 0 * (g.1 1 1)⁻¹ ∈ 𝒪[K]
          rw [TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one, map_mul, map_inv₀]
          exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq
            (mul_inv_cancel₀ hd_pos.ne')
        · exact one_mem 𝒪[K]
    · apply sl2_ext
      · rw [sl2_mul_apply, sl2_mul_apply, sl2_mul_apply]
        simp only [unipotentSL2, torusSL2, k, t, u, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv, mul_zero,
          add_zero, one_mul, mul_one]
        field_simp [hd]
        linear_combination hdet
      · rw [sl2_mul_apply, sl2_mul_apply, sl2_mul_apply]
        simp [unipotentSL2, torusSL2, k, t, u]
        field_simp [hd]
      · rw [sl2_mul_apply, sl2_mul_apply, sl2_mul_apply]
        simp [unipotentSL2, torusSL2, k, t]
        field_simp [hd]
      · rw [sl2_mul_apply, sl2_mul_apply, sl2_mul_apply]
        simp [unipotentSL2, torusSL2, k, t]
  · have hlt :
        TauCeti.normalizedAbsoluteValue K (g.1 1 1) <
          TauCeti.normalizedAbsoluteValue K (g.1 1 0) :=
      lt_of_not_ge hle
    have hc_pos : 0 < TauCeti.normalizedAbsoluteValue K (g.1 1 0) :=
      lt_of_le_of_lt (by positivity) hlt
    have hc : g.1 1 0 ≠ 0 := (TauCeti.normalizedAbsoluteValue K).ne_zero_iff.mp hc_pos.ne'
    let t : Kˣ := (Units.mk0 (g.1 1 0) hc)⁻¹
    let u : K := g.1 0 0 * (g.1 1 0)⁻¹
    let k : Matrix.SpecialLinearGroup (Fin 2) K :=
      ⟨Matrix.of ![![0, -1], ![1, g.1 1 1 * (g.1 1 0)⁻¹]], by simp [Matrix.det_fin_two]⟩
    refine ⟨u, t, k, ?_, ?_⟩
    · intro i j
      fin_cases i
      · fin_cases j
        · exact zero_mem 𝒪[K]
        · exact neg_mem (one_mem 𝒪[K])
      · fin_cases j
        · exact one_mem 𝒪[K]
        · change g.1 1 1 * (g.1 1 0)⁻¹ ∈ 𝒪[K]
          rw [TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one, map_mul, map_inv₀]
          exact (mul_le_mul_of_nonneg_right hlt.le (by positivity)).trans_eq
            (mul_inv_cancel₀ hc_pos.ne')
    · apply sl2_ext
      · rw [sl2_mul_apply, sl2_mul_apply, sl2_mul_apply]
        simp [unipotentSL2, torusSL2, k, t, u]
        field_simp [hc]
      · rw [sl2_mul_apply, sl2_mul_apply, sl2_mul_apply]
        simp only [unipotentSL2, torusSL2, k, t, u, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv, mul_zero,
          add_zero, one_mul]
        field_simp [hc]
        linear_combination -hdet
      · rw [sl2_mul_apply, sl2_mul_apply, sl2_mul_apply]
        simp [unipotentSL2, torusSL2, k, t]
      · rw [sl2_mul_apply, sl2_mul_apply, sl2_mul_apply]
        simp [unipotentSL2, torusSL2, k, t]
        field_simp [hc]

/-- Uniqueness of the Iwasawa torus modulus: whenever $g = n(u)\,a(t)\,k$ with
$k \in \mathrm{SL}_2(\mathcal{O}_K)$, one has $\|g\|_{\mathrm{bot}} = |t|_K^{-1}$. -/
theorem bottomRowNorm_of_iwasawa_eq {g : Matrix.SpecialLinearGroup (Fin 2) K} {u : K} {t : Kˣ}
    {k : Matrix.SpecialLinearGroup (Fin 2) K} (hk : k ∈ integralSL2Subgroup K)
    (hg : g = unipotentSL2 u * torusSL2 t * k) :
    bottomRowNorm g = (TauCeti.normalizedAbsoluteValue K (t : K))⁻¹ := by
  rw [hg, bottomRowNorm_mul_mem_integralSL2Subgroup _ hk, bottomRowNorm_unipotentSL2_mul,
    ← mul_one (torusSL2 t), bottomRowNorm_torusSL2_mul, bottomRowNorm_one, mul_one]

/-- Uniqueness of the Iwasawa torus valuation: whenever $g = n(u)\,a(t)\,k$ with
$k \in \mathrm{SL}_2(\mathcal{O}_K)$, one has $e_K(g) = v_K(t)$. -/
theorem iwasawaValuationExp_of_iwasawa_eq {g : Matrix.SpecialLinearGroup (Fin 2) K} {u : K}
    {t : Kˣ} {k : Matrix.SpecialLinearGroup (Fin 2) K} (hk : k ∈ integralSL2Subgroup K)
    (hg : g = unipotentSL2 u * torusSL2 t * k) :
    iwasawaValuationExp g = (TauCeti.normalizedValuation K t).toAdd := by
  rw [hg, iwasawaValuationExp_mul_mem_integralSL2Subgroup _ hk,
    iwasawaValuationExp_unipotentSL2_mul, ← mul_one (torusSL2 t), iwasawaValuationExp_torusSL2_mul,
    iwasawaValuationExp_one, add_zero]

/-! ### Satake-Twisted Spherical Section and Big-Bruhat-Cell Shell Stratification -/

/-- The unramified Satake-twisted spherical principal-series section
$f_{\alpha, s}(g) = \alpha^{e_K(g)} \|g\|_{\mathrm{bot}}^{-(s + 1)}$ on $\mathrm{SL}_2(K)$. -/
noncomputable def sphericalSection (α s : ℂ) (g : Matrix.SpecialLinearGroup (Fin 2) K) : ℂ :=
  α ^ iwasawaValuationExp g * (((bottomRowNorm g : ℚ≥0) : ℝ) : ℂ) ^ (-(s + 1))

variable (K) in
/-- The local rank-one Gindikin–Karpelevich factor
$c_K(\alpha, s) = (1 - \alpha q^{-(s + 1)}) / (1 - \alpha q^{-s}) \in \mathbb{C}$. -/
noncomputable def gindikinKarpelevichFactor (α s : ℂ) : ℂ :=
  (1 - α * (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1))) / (1 - α * (Nat.card 𝓀[K] : ℂ) ^ (-s))

/-- At untwisted Satake parameter $\alpha = 1$,
$f_{1, s}(g) = \|g\|_{\mathrm{bot}}^{-(s + 1)}$. -/
@[simp]
theorem sphericalSection_one_alpha (s : ℂ) (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    sphericalSection 1 s g = (((bottomRowNorm g : ℚ≥0) : ℝ) : ℂ) ^ (-(s + 1)) := by
  simp [sphericalSection]

/-- Normalization $f_{\alpha, s}(I_2) = 1$ at the identity of $\mathrm{SL}_2(K)$. -/
@[simp]
theorem sphericalSection_one (α s : ℂ) :
    sphericalSection α s (1 : Matrix.SpecialLinearGroup (Fin 2) K) = 1 := by
  simp [sphericalSection]

/-- Right $\mathrm{SL}_2(\mathcal{O}_K)$-invariance of `sphericalSection`. -/
theorem sphericalSection_mul_mem_integralSL2Subgroup (α s : ℂ)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) {k : Matrix.SpecialLinearGroup (Fin 2) K}
    (hk : k ∈ integralSL2Subgroup K) :
    sphericalSection α s (g * k) = sphericalSection α s g := by
  simp only [sphericalSection, iwasawaValuationExp_mul_mem_integralSL2Subgroup g hk,
    bottomRowNorm_mul_mem_integralSL2Subgroup g hk]

/-- Left unipotent invariance $f_{\alpha, s}(n(u)\,g) = f_{\alpha, s}(g)$. -/
@[simp]
theorem sphericalSection_unipotentSL2_mul (α s : ℂ) (u : K)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    sphericalSection α s (unipotentSL2 u * g) = sphericalSection α s g := by
  simp [sphericalSection]

/-- Explicit evaluation of `sphericalSection` on an Iwasawa-factored element
$n(u)\,a(t)\,k$ ($k \in \mathrm{SL}_2(\mathcal{O}_K)$):
$f_{\alpha, s}(n(u)\,a(t)\,k) = \alpha^{v_K(t)} |t|_K^{s + 1}$. -/
theorem sphericalSection_iwasawa (α s : ℂ) (u : K) (t : Kˣ)
    {k : Matrix.SpecialLinearGroup (Fin 2) K} (hk : k ∈ integralSL2Subgroup K) :
    sphericalSection α s (unipotentSL2 u * torusSL2 t * k) =
      α ^ (TauCeti.normalizedValuation K t).toAdd *
        (((TauCeti.normalizedAbsoluteValue K (t : K) : ℚ≥0) : ℝ) : ℂ) ^ (s + 1) := by
  have ht_nonneg : (0 : ℝ) ≤ (TauCeti.normalizedAbsoluteValue K (t : K) : ℚ≥0) := by positivity
  rw [sphericalSection, iwasawaValuationExp_of_iwasawa_eq hk rfl,
    bottomRowNorm_of_iwasawa_eq hk rfl, NNRat.cast_inv, Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg ht_nonneg, ← Complex.cpow_neg, neg_neg]

/-- Left split-torus transformation law for `sphericalSection` when $\alpha \ne 0$:
$f_{\alpha, s}(a(t)\,g) = \alpha^{v_K(t)} |t|_K^{s + 1} f_{\alpha, s}(g)$. -/
theorem sphericalSection_torusSL2_mul {α : ℂ} (hα : α ≠ 0) (s : ℂ) (t : Kˣ)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    sphericalSection α s (torusSL2 t * g) =
      α ^ (TauCeti.normalizedValuation K t).toAdd *
        (((TauCeti.normalizedAbsoluteValue K (t : K) : ℚ≥0) : ℝ) : ℂ) ^ (s + 1) *
        sphericalSection α s g := by
  have ht_nonneg : (0 : ℝ) ≤ (TauCeti.normalizedAbsoluteValue K (t : K) : ℚ≥0) := by positivity
  have hg_nonneg : (0 : ℝ) ≤ (bottomRowNorm g : ℚ≥0) := by positivity
  rw [sphericalSection, iwasawaValuationExp_torusSL2_mul, zpow_add₀ hα,
    bottomRowNorm_torusSL2_mul, NNRat.cast_mul, NNRat.cast_inv, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr ht_nonneg) hg_nonneg,
    Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg ht_nonneg, ← Complex.cpow_neg, neg_neg,
    sphericalSection]
  ring

/-- **Uniqueness of the Spherical Principal-Series Vector on $\mathrm{SL}_2(K)$.** Any function
$F : \mathrm{SL}_2(K) \to \mathbb{C}$ normalized by $F(I_2) = 1$, left-invariant under $N(K)$,
transforming by $\alpha^{v_K(t)} |t|_K^{s + 1}$ under left $A(K)$-translations, and right-invariant
under $\mathrm{SL}_2(\mathcal{O}_K)$ equals `sphericalSection α s` everywhere on $\mathrm{SL}_2(K)$.
-/
theorem eq_sphericalSection_of_iwasawa_invariance (α s : ℂ)
    (F : Matrix.SpecialLinearGroup (Fin 2) K → ℂ)
    (h1 : F 1 = 1)
    (hn : ∀ (u : K) (g : Matrix.SpecialLinearGroup (Fin 2) K), F (unipotentSL2 u * g) = F g)
    (ha : ∀ (t : Kˣ) (g : Matrix.SpecialLinearGroup (Fin 2) K),
      F (torusSL2 t * g) =
        α ^ (TauCeti.normalizedValuation K t).toAdd *
          (((TauCeti.normalizedAbsoluteValue K (t : K) : ℚ≥0) : ℝ) : ℂ) ^ (s + 1) * F g)
    (hk : ∀ (g k : Matrix.SpecialLinearGroup (Fin 2) K),
      k ∈ integralSL2Subgroup K → F (g * k) = F g)
    (g : Matrix.SpecialLinearGroup (Fin 2) K) :
    F g = sphericalSection α s g := by
  obtain ⟨u, t, k, hk_mem, rfl⟩ := exists_iwasawa_sl2 g
  rw [hk _ k hk_mem, hn u (torusSL2 t), ← mul_one (torusSL2 t), ha t 1, mul_one, h1, mul_one,
    sphericalSection_iwasawa α s u t hk_mem]

private lemma bottomRowNorm_longWeylSL2_mul_unipotentSL2 (x : K) :
    bottomRowNorm (longWeylSL2 * unipotentSL2 x) = max 1 (TauCeti.normalizedAbsoluteValue K x) := by
  have h10 : (longWeylSL2 * unipotentSL2 x).1 1 0 = 1 := by
    rw [sl2_mul_apply]
    simp [longWeylSL2, unipotentSL2]
  have h11 : (longWeylSL2 * unipotentSL2 x).1 1 1 = x := by
    rw [sl2_mul_apply]
    simp [longWeylSL2, unipotentSL2]
  rw [bottomRowNorm, h10, h11, map_one]

/-- On the integral valuation ball $x \in B_K(0) = \mathcal{O}_K$,
$\|w_0 n(x)\|_{\mathrm{bot}} = 1$. -/
theorem bottomRowNorm_longWeylSL2_mul_unipotentSL2_of_mem_valuationBall_zero {x : K}
    (hx : x ∈ TauCeti.valuationBall K 0) :
    bottomRowNorm (longWeylSL2 * unipotentSL2 x) = 1 := by
  rw [TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le, neg_zero, zpow_zero] at hx
  rw [bottomRowNorm_longWeylSL2_mul_unipotentSL2, max_eq_left hx]

/-- On the integral valuation ball $x \in B_K(0) = \mathcal{O}_K$,
$f_{\alpha, s}(w_0 n(x)) = 1$. -/
theorem sphericalSection_longWeylSL2_mul_unipotentSL2_of_mem_valuationBall_zero (α s : ℂ) {x : K}
    (hx : x ∈ TauCeti.valuationBall K 0) :
    sphericalSection α s (longWeylSL2 * unipotentSL2 x) = 1 := by
  have hnorm := bottomRowNorm_longWeylSL2_mul_unipotentSL2_of_mem_valuationBall_zero hx
  have hexp : iwasawaValuationExp (longWeylSL2 * unipotentSL2 x) = 0 :=
    iwasawaValuationExp_eq_of_bottomRowNorm_eq (by simpa using hnorm)
  simp [sphericalSection, hnorm, hexp]

/-- On a valuation sphere $x \in S_K(-k)$ ($k \in \mathbb{N}$),
$\|w_0 n(x)\|_{\mathrm{bot}} = q^k$. -/
theorem bottomRowNorm_longWeylSL2_mul_unipotentSL2_of_mem_valuationSphere_neg {k : ℕ}
    {x : K} (hx : x ∈ TauCeti.valuationSphere K (-(k : ℤ))) :
    bottomRowNorm (longWeylSL2 * unipotentSL2 x) = (Nat.card 𝓀[K] : ℚ≥0) ^ k := by
  rw [TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq, neg_neg, zpow_natCast] at hx
  have hge1 : (1 : ℚ≥0) ≤ (Nat.card 𝓀[K] : ℚ≥0) ^ k :=
    one_le_pow₀ (residueCard_nnrat_gt_one (K := K)).le
  rw [bottomRowNorm_longWeylSL2_mul_unipotentSL2, hx, max_eq_right hge1]

/-- On an exterior valuation sphere $x \in S_K(-k)$ with $1 \le k$,
$1 < \|w_0 n(x)\|_{\mathrm{bot}}$. -/
theorem one_lt_bottomRowNorm_longWeylSL2_mul_unipotentSL2_of_mem_valuationSphere_neg {k : ℕ}
    (hk : 1 ≤ k) {x : K} (hx : x ∈ TauCeti.valuationSphere K (-(k : ℤ))) :
    1 < bottomRowNorm (longWeylSL2 * unipotentSL2 x) := by
  rw [bottomRowNorm_longWeylSL2_mul_unipotentSL2_of_mem_valuationSphere_neg hx]
  exact one_lt_pow₀ (residueCard_nnrat_gt_one (K := K)) (Nat.ne_of_gt hk)

private lemma natCast_pow_cpow (n k : ℕ) (w : ℂ) :
    (((n : ℝ) ^ k : ℝ) : ℂ) ^ w = ((n : ℂ) ^ w) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity), ih, Complex.ofReal_natCast,
      pow_succ]

/-- On a valuation sphere $x \in S_K(-k)$ ($k \in \mathbb{N}$),
$f_{\alpha, s}(w_0 n(x)) = (\alpha q^{-(s + 1)})^k$. -/
theorem sphericalSection_longWeylSL2_mul_unipotentSL2_of_mem_valuationSphere_neg (α s : ℂ)
    {k : ℕ} {x : K} (hx : x ∈ TauCeti.valuationSphere K (-(k : ℤ))) :
    sphericalSection α s (longWeylSL2 * unipotentSL2 x) =
      (α * (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1))) ^ k := by
  have hnorm := bottomRowNorm_longWeylSL2_mul_unipotentSL2_of_mem_valuationSphere_neg hx
  have hexp : iwasawaValuationExp (longWeylSL2 * unipotentSL2 x) = (k : ℤ) :=
    iwasawaValuationExp_eq_of_bottomRowNorm_eq (by simpa [zpow_natCast] using hnorm)
  rw [sphericalSection, hexp, zpow_natCast, hnorm, NNRat.cast_pow, NNRat.cast_natCast,
    natCast_pow_cpow, mul_pow]

/-- For $\mathrm{Re}(s) > 0$, the untwisted Gindikin–Karpelevich factor equals the ratio of local
Euler factors $\zeta_K(s) / \zeta_K(s + 1)$. -/
theorem gindikinKarpelevichFactor_one_eq_div_localEulerFactor {s : ℂ} (hs : 0 < s.re) :
    gindikinKarpelevichFactor K 1 s =
      TauCeti.localEulerFactor K s / TauCeti.localEulerFactor K (s + 1) := by
  have hs1 : 0 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith
  have h0 : 1 - (Nat.card 𝓀[K] : ℂ) ^ (-s) ≠ 0 := by
    intro hzero
    exact TauCeti.localEulerFactor_ne_zero K hs
      (by rw [TauCeti.localEulerFactor_def, hzero, inv_zero])
  have h1 : 1 - (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1)) ≠ 0 := by
    intro hzero
    exact TauCeti.localEulerFactor_ne_zero K hs1
      (by rw [TauCeti.localEulerFactor_def, hzero, inv_zero])
  rw [gindikinKarpelevichFactor, one_mul, one_mul, TauCeti.localEulerFactor_def,
    TauCeti.localEulerFactor_def]
  field_simp [h0, h1]

variable (K) in
private def bruhatShell : ℕ → Set K
  | 0 => TauCeti.valuationBall K 0
  | n + 1 => TauCeti.valuationSphere K (-((n + 1 : ℕ) : ℤ))

private lemma iUnion_bruhatShell : (⋃ m : ℕ, bruhatShell K m) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  by_cases hx : TauCeti.normalizedAbsoluteValue K x ≤ 1
  · refine ⟨0, ?_⟩
    simpa [bruhatShell, TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le] using hx
  · have hx_gt : 1 < TauCeti.normalizedAbsoluteValue K x := lt_of_not_ge hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx_gt
    let v : ℤ := (TauCeti.normalizedValuation K (Units.mk0 x hx0)).toAdd
    have hv_abs : TauCeti.normalizedAbsoluteValue K x = (Nat.card 𝓀[K] : ℚ≥0) ^ (-v) :=
      TauCeti.normalizedAbsoluteValue_apply_ne_zero x hx0
    have hv_pos : 0 < -v := by
      rw [hv_abs, ← zpow_zero (Nat.card 𝓀[K] : ℚ≥0)] at hx_gt
      exact (zpow_lt_zpow_iff_right₀ (residueCard_nnrat_gt_one (K := K))).mp hx_gt
    let n : ℕ := (-v - 1).toNat
    have hn_eq : ((n + 1 : ℕ) : ℤ) = -v := by omega
    refine ⟨n + 1, ?_⟩
    rw [bruhatShell, TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq, neg_neg, hn_eq,
      hv_abs]

private lemma norm_gt_one_of_mem_succ_bruhatShell {n : ℕ} {x : K}
    (hx : x ∈ bruhatShell K (n + 1)) :
    1 < TauCeti.normalizedAbsoluteValue K x := by
  rw [bruhatShell, TauCeti.mem_valuationSphere_iff_normalizedAbsoluteValue_eq, neg_neg,
    zpow_natCast] at hx
  rw [hx]
  exact one_lt_pow₀ (residueCard_nnrat_gt_one (K := K)) (Nat.succ_ne_zero n)

private lemma pairwiseDisjoint_bruhatShell :
    Pairwise (Function.onFun Disjoint (bruhatShell K)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  intro x hxi hxj
  cases i with
  | zero =>
    cases j with
    | zero => exact hij rfl
    | succ n =>
      have hle : TauCeti.normalizedAbsoluteValue K x ≤ 1 := by
        simpa [bruhatShell, TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le] using hxi
      exact (not_lt_of_ge hle (norm_gt_one_of_mem_succ_bruhatShell hxj)).elim
  | succ m =>
    cases j with
    | zero =>
      have hle : TauCeti.normalizedAbsoluteValue K x ≤ 1 := by
        simpa [bruhatShell, TauCeti.mem_valuationBall_iff_normalizedAbsoluteValue_le] using hxj
      exact (not_lt_of_ge hle (norm_gt_one_of_mem_succ_bruhatShell hxi)).elim
    | succ n =>
      rw [bruhatShell, TauCeti.mem_valuationSphere_iff] at hxi hxj
      exact hij (by
        have heq := WithZero.exp_injective (hxi.symm.trans hxj)
        omega)

end IwasawaAndBruhat

/-! ### Bochner Haar Gindikin–Karpelevich Integral and Boundary Divergence -/

section GindikinKarpelevichIntegral
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [MeasurableSpace K] [BorelSpace K]

private lemma measurableSet_valuationBall_int (n : ℤ) :
    MeasurableSet (TauCeti.valuationBall K n) := by
  obtain ⟨ϖ, hϖ⟩ := TauCeti.normalizedValuation_surjective (K := K) (.ofAdd 1)
  rw [TauCeti.valuationBall_eq_smul_integer hϖ n]
  exact (Valuation.isOpen_integer.smul₀ (ϖ ^ n : Kˣ).ne_zero).measurableSet

private lemma measurableSet_valuationSphere_int (n : ℤ) :
    MeasurableSet (TauCeti.valuationSphere K n) := by
  rw [TauCeti.valuationSphere_eq_sdiff]
  exact (measurableSet_valuationBall_int n).diff (measurableSet_valuationBall_int (n + 1))

private lemma measurableSet_bruhatShell (m : ℕ) : MeasurableSet (bruhatShell K m) := by
  cases m with
  | zero => exact measurableSet_valuationBall_int 0
  | succ n => exact measurableSet_valuationSphere_int (-((n + 1 : ℕ) : ℤ))

private lemma localAddHaar_bruhatShell_ne_top (m : ℕ) :
    TauCeti.localAddHaar K (bruhatShell K m) ≠ ∞ := by
  have hq0 : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hq_top : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  cases m with
  | zero =>
    rw [bruhatShell, TauCeti.localAddHaar_valuationBall, neg_zero, zpow_zero]
    exact ENNReal.one_ne_top
  | succ n =>
    rw [bruhatShell, TauCeti.localAddHaar_valuationSphere]
    exact ENNReal.mul_ne_top (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top).ne
      (ENNReal.zpow_ne_top hq0 hq_top _)

private lemma localAddHaar_real_valuationSphere_neg_nat (k : ℕ) :
    (TauCeti.localAddHaar K).real (TauCeti.valuationSphere K (-(k : ℤ))) =
      (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * (Nat.card 𝓀[K] : ℝ) ^ k := by
  have hinv_le : (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹ ≤ 1 :=
    ENNReal.inv_le_one.mpr (by exact_mod_cast Nat.card_pos)
  rw [Measure.real, TauCeti.localAddHaar_valuationSphere, neg_neg, zpow_natCast,
    ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hinv_le ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast]

private lemma integrableOn_sphericalSection_bruhatShell (α s : ℂ) (m : ℕ) :
    IntegrableOn (fun x : K ↦ sphericalSection α s (longWeylSL2 * unipotentSL2 x))
      (bruhatShell K m) (TauCeti.localAddHaar K) := by
  cases m with
  | zero =>
    refine (integrableOn_const (C := (1 : ℂ))
      (hs := localAddHaar_bruhatShell_ne_top 0)).congr_fun ?_ (measurableSet_bruhatShell 0)
    intro x hx
    exact (sphericalSection_longWeylSL2_mul_unipotentSL2_of_mem_valuationBall_zero α s hx).symm
  | succ n =>
    refine (integrableOn_const (C := (α * (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1))) ^ (n + 1))
      (hs := localAddHaar_bruhatShell_ne_top (n + 1))).congr_fun ?_
      (measurableSet_bruhatShell (n + 1))
    intro x hx
    exact (sphericalSection_longWeylSL2_mul_unipotentSL2_of_mem_valuationSphere_neg α s hx).symm

private lemma setIntegral_norm_sphericalSection_succ (α s : ℂ) (n : ℕ) :
    ∫ x in bruhatShell K (n + 1),
      ‖sphericalSection α s (longWeylSL2 * unipotentSL2 x)‖ ∂(TauCeti.localAddHaar K) =
      (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
        (‖α‖ * (Nat.card 𝓀[K] : ℝ) ^ (-s.re)) ^ (n + 1) := by
  have hq_pos : (0 : ℝ) < Nat.card 𝓀[K] := Nat.cast_pos.mpr Nat.card_pos
  have hcongr : EqOn (fun x : K ↦ ‖sphericalSection α s (longWeylSL2 * unipotentSL2 x)‖)
      (fun _ : K ↦ ‖(α * (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1))) ^ (n + 1)‖)
      (bruhatShell K (n + 1)) := by
    intro x hx
    dsimp only
    rw [sphericalSection_longWeylSL2_mul_unipotentSL2_of_mem_valuationSphere_neg α s hx]
  rw [setIntegral_congr_fun (measurableSet_bruhatShell (n + 1)) hcongr, setIntegral_const,
    bruhatShell, localAddHaar_real_valuationSphere_neg_nat (n + 1), smul_eq_mul, norm_pow,
    norm_mul, Complex.norm_natCast_cpow_of_pos Nat.card_pos, Complex.neg_re, Complex.add_re,
    Complex.one_re, mul_assoc]
  congr 1
  rw [← mul_pow]
  congr 1
  rw [show -(s.re + 1) = -s.re - 1 by ring, Real.rpow_sub hq_pos, Real.rpow_one]
  field_simp [hq_pos.ne']

private lemma setIntegral_sphericalSection_zero (α s : ℂ) :
    ∫ x in bruhatShell K 0,
      sphericalSection α s (longWeylSL2 * unipotentSL2 x) ∂(TauCeti.localAddHaar K) = 1 := by
  have hcongr : EqOn (fun x : K ↦ sphericalSection α s (longWeylSL2 * unipotentSL2 x))
      (fun _ : K ↦ (1 : ℂ)) (bruhatShell K 0) := by
    intro x hx
    exact sphericalSection_longWeylSL2_mul_unipotentSL2_of_mem_valuationBall_zero α s hx
  rw [setIntegral_congr_fun (measurableSet_bruhatShell 0) hcongr, setIntegral_const,
    Measure.real, bruhatShell, TauCeti.localAddHaar_valuationBall, neg_zero, zpow_zero,
    ENNReal.toReal_one, one_smul]

private lemma setIntegral_sphericalSection_succ (α s : ℂ) (n : ℕ) :
    ∫ x in bruhatShell K (n + 1),
      sphericalSection α s (longWeylSL2 * unipotentSL2 x) ∂(TauCeti.localAddHaar K) =
      (1 - (Nat.card 𝓀[K] : ℂ)⁻¹) *
        (α * (Nat.card 𝓀[K] : ℂ) ^ (-s)) ^ (n + 1) := by
  have hq_ne : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hcongr : EqOn (fun x : K ↦ sphericalSection α s (longWeylSL2 * unipotentSL2 x))
      (fun _ : K ↦ (α * (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1))) ^ (n + 1))
      (bruhatShell K (n + 1)) := by
    intro x hx
    exact sphericalSection_longWeylSL2_mul_unipotentSL2_of_mem_valuationSphere_neg α s hx
  rw [setIntegral_congr_fun (measurableSet_bruhatShell (n + 1)) hcongr, setIntegral_const,
    bruhatShell, localAddHaar_real_valuationSphere_neg_nat (n + 1), ← Complex.coe_smul]
  push_cast
  rw [smul_eq_mul, mul_assoc]
  congr 1
  rw [← mul_pow]
  congr 1
  rw [show -(s + 1) = -s + (-1 : ℂ) by ring, Complex.cpow_add _ _ hq_ne, Complex.cpow_neg_one]
  field_simp [hq_ne]

/-- **Bochner Integrability of the Satake-Twisted Rank-One Intertwining Integrand.** Whenever
$\|\alpha\|\,q^{-\mathrm{Re}(s)} < 1$, the map $x \mapsto f_{\alpha, s}(w_0 n(x))$ is Bochner
integrable on $K$ with respect to `TauCeti.localAddHaar K`. -/
theorem integrable_sphericalSection_longWeylSL2_mul_unipotentSL2 {α s : ℂ}
    (hαs : ‖α‖ * (Nat.card 𝓀[K] : ℝ) ^ (-s.re) < 1) :
    Integrable (fun x : K ↦ sphericalSection α s (longWeylSL2 * unipotentSL2 x))
      (TauCeti.localAddHaar K) := by
  rw [← integrableOn_univ, ← iUnion_bruhatShell (K := K)]
  refine integrableOn_iUnion_of_summable_integral_norm
    (integrableOn_sphericalSection_bruhatShell α s) ?_
  rw [← summable_nat_add_iff 1]
  simp_rw [setIntegral_norm_sphericalSection_succ α s, pow_succ']
  have hnonneg : 0 ≤ ‖α‖ * (Nat.card 𝓀[K] : ℝ) ^ (-s.re) := by positivity
  exact ((summable_geometric_of_lt_one hnonneg hαs).mul_left _).mul_left _

/-- **Nonarchimedean Rank-One Gindikin–Karpelevich Formula (Satake-Twisted Form).** Whenever
$\|\alpha\|\,q^{-\mathrm{Re}(s)} < 1$, the Bochner Haar integral of $f_{\alpha, s}(w_0 n(x))$ over
$(K, \mu_K)$ evaluates to $(1 - \alpha q^{-(s + 1)}) / (1 - \alpha q^{-s})$. -/
theorem integral_sphericalSection_longWeylSL2_mul_unipotentSL2 {α s : ℂ}
    (hαs : ‖α‖ * (Nat.card 𝓀[K] : ℝ) ^ (-s.re) < 1) :
    ∫ x : K, sphericalSection α s (longWeylSL2 * unipotentSL2 x) ∂(TauCeti.localAddHaar K) =
      (1 - α * (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1))) / (1 - α * (Nat.card 𝓀[K] : ℂ) ^ (-s)) := by
  have hint := integrable_sphericalSection_longWeylSL2_mul_unipotentSL2 (K := K) hαs
  have hsum_int :
      HasSum (fun m : ℕ ↦ ∫ x in bruhatShell K m,
          sphericalSection α s (longWeylSL2 * unipotentSL2 x) ∂(TauCeti.localAddHaar K))
        (∫ x : K, sphericalSection α s (longWeylSL2 * unipotentSL2 x)
          ∂(TauCeti.localAddHaar K)) := by
    have h := hasSum_integral_iUnion (measurableSet_bruhatShell (K := K))
      (pairwiseDisjoint_bruhatShell (K := K))
      (iUnion_bruhatShell (K := K) ▸ integrableOn_univ.mpr hint)
    rwa [iUnion_bruhatShell, setIntegral_univ] at h
  have hq_ne : (Nat.card 𝓀[K] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let r : ℂ := α * (Nat.card 𝓀[K] : ℂ) ^ (-s)
  have hr_norm : ‖r‖ < 1 := by
    simpa [r, norm_mul, Complex.norm_natCast_cpow_of_pos Nat.card_pos, Complex.neg_re] using hαs
  have hr_sub : 1 - r ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ lt_irrefl (1 : ℝ) (by simp [← h] at hr_norm)
  have htail :
      HasSum (fun n : ℕ ↦ ∫ x in bruhatShell K (n + 1),
          sphericalSection α s (longWeylSL2 * unipotentSL2 x) ∂(TauCeti.localAddHaar K))
        ((1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (r * (1 - r)⁻¹)) := by
    simp_rw [setIntegral_sphericalSection_succ α s]
    change HasSum (fun n : ℕ ↦ (1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * r ^ (n + 1)) _
    simp_rw [pow_succ']
    exact ((hasSum_geometric_of_norm_lt_one hr_norm).mul_left r).mul_left
      (1 - (Nat.card 𝓀[K] : ℂ)⁻¹)
  have hsum_closed :
      HasSum (fun m : ℕ ↦ ∫ x in bruhatShell K m,
          sphericalSection α s (longWeylSL2 * unipotentSL2 x) ∂(TauCeti.localAddHaar K))
        (1 + (1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (r * (1 - r)⁻¹)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [Finset.sum_range_one, setIntegral_sphericalSection_zero α s, add_sub_cancel_left]
      using htail
  rw [hsum_int.unique hsum_closed]
  have hq_step : α * (Nat.card 𝓀[K] : ℂ) ^ (-(s + 1)) = (Nat.card 𝓀[K] : ℂ)⁻¹ * r := by
    rw [show -(s + 1) = -s + (-1 : ℂ) by ring, Complex.cpow_add _ _ hq_ne, Complex.cpow_neg_one]
    dsimp only [r]
    ring
  rw [hq_step]
  change 1 + (1 - (Nat.card 𝓀[K] : ℂ)⁻¹) * (r * (1 - r)⁻¹) =
    (1 - (Nat.card 𝓀[K] : ℂ)⁻¹ * r) / (1 - r)
  field_simp [hr_sub, hq_ne]
  ring

/-- Untwisted ($\alpha = 1$) Bochner integrability of $x \mapsto f_{1, s}(w_0 n(x))$ on
$(K, \mu_K)$ throughout the right half-plane $\mathrm{Re}(s) > 0$. -/
theorem integrable_sphericalSection_one_longWeylSL2_mul_unipotentSL2 {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun x : K ↦ sphericalSection 1 s (longWeylSL2 * unipotentSL2 x))
      (TauCeti.localAddHaar K) := by
  refine integrable_sphericalSection_longWeylSL2_mul_unipotentSL2 ?_
  rw [norm_one, one_mul]
  exact Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])) (neg_lt_zero.mpr hs)

/-- **Untwisted Nonarchimedean Gindikin–Karpelevich Euler-Factor Ratio Formula.** For
$\mathrm{Re}(s) > 0$, $\int_K f_{1, s}(w_0 n(x))\,d\mu_K(x) = \zeta_K(s) / \zeta_K(s + 1)$. -/
theorem integral_sphericalSection_one_longWeylSL2_mul_unipotentSL2 {s : ℂ} (hs : 0 < s.re) :
    ∫ x : K, sphericalSection 1 s (longWeylSL2 * unipotentSL2 x) ∂(TauCeti.localAddHaar K) =
      TauCeti.localEulerFactor K s / TauCeti.localEulerFactor K (s + 1) := by
  have hr : ‖(1 : ℂ)‖ * (Nat.card 𝓀[K] : ℝ) ^ (-s.re) < 1 := by
    rw [norm_one, one_mul]
    exact Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])) (neg_lt_zero.mpr hs)
  rw [integral_sphericalSection_longWeylSL2_mul_unipotentSL2 hr,
    ← gindikinKarpelevichFactor_one_eq_div_localEulerFactor (K := K) hs, gindikinKarpelevichFactor]

/-- Direct bottom-row norm formulation of the rank-one Gindikin–Karpelevich integral: for
$\mathrm{Re}(s) > 0$,
$\int_K \|w_0 n(x)\|_{\mathrm{bot}}^{-(s + 1)}\,d\mu_K(x) = \zeta_K(s) / \zeta_K(s + 1)$. -/
theorem integral_bottomRowNorm_cpow_longWeylSL2_mul_unipotentSL2 {s : ℂ} (hs : 0 < s.re) :
    ∫ x : K, (((bottomRowNorm (longWeylSL2 * unipotentSL2 x) : ℚ≥0) : ℝ) : ℂ) ^ (-(s + 1))
      ∂(TauCeti.localAddHaar K) =
      TauCeti.localEulerFactor K s / TauCeti.localEulerFactor K (s + 1) := by
  simpa only [sphericalSection_one_alpha] using
    integral_sphericalSection_one_longWeylSL2_mul_unipotentSL2 (K := K) hs

/-- **Sharpness of the $\mathrm{Re}(s) > 0$ Convergence Half-Plane.** Whenever
$\mathrm{Re}(s) \le 0$, the untwisted intertwining integrand $x \mapsto f_{1, s}(w_0 n(x))$ is not
Bochner integrable with respect to `TauCeti.localAddHaar K`. -/
theorem not_integrable_sphericalSection_of_re_nonpos {s : ℂ} (hs : s.re ≤ 0) :
    ¬ Integrable (fun x : K ↦ sphericalSection 1 s (longWeylSL2 * unipotentSL2 x))
      (TauCeti.localAddHaar K) := by
  intro hint
  let V : ℕ → Set K := fun n ↦ bruhatShell K (n + 1)
  have hV_meas (n : ℕ) : MeasurableSet (V n) := measurableSet_bruhatShell (n + 1)
  have hV_disj : Pairwise (Function.onFun Disjoint V) :=
    fun _ _ hmn ↦ pairwiseDisjoint_bruhatShell (Nat.succ_ne_succ_iff.mpr hmn)
  have hlt : ∫⁻ x in ⋃ n : ℕ, V n,
      ‖sphericalSection 1 s (longWeylSL2 * unipotentSL2 x)‖ₑ ∂(TauCeti.localAddHaar K) < ∞ :=
    hint.integrableOn.2
  rw [lintegral_iUnion hV_meas hV_disj] at hlt
  have hq1 : (1 : ℝ) < Nat.card 𝓀[K] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[K])
  have hq_pos : (0 : ℝ) < Nat.card 𝓀[K] := zero_lt_one.trans hq1
  have hc_pos : 0 < 1 - (Nat.card 𝓀[K] : ℝ)⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ hq1)
  have hshell_ge (n : ℕ) :
      ENNReal.ofReal (1 - (Nat.card 𝓀[K] : ℝ)⁻¹) ≤
        ∫⁻ x in V n,
          ‖sphericalSection 1 s (longWeylSL2 * unipotentSL2 x)‖ₑ ∂(TauCeti.localAddHaar K) := by
    have hnorm_eq :
        ∫⁻ x in V n,
            ‖sphericalSection 1 s (longWeylSL2 * unipotentSL2 x)‖ₑ ∂(TauCeti.localAddHaar K) =
          ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) *
            ((Nat.card 𝓀[K] : ℝ) ^ (-s.re)) ^ (n + 1)) := by
      have hcongr : ∀ x ∈ V n,
          ‖sphericalSection 1 s (longWeylSL2 * unipotentSL2 x)‖ₑ =
            ENNReal.ofReal (((Nat.card 𝓀[K] : ℝ) ^ (-(s.re + 1))) ^ (n + 1)) := by
        intro x hx
        rw [← ofReal_norm,
          sphericalSection_longWeylSL2_mul_unipotentSL2_of_mem_valuationSphere_neg 1 s hx,
          one_mul, norm_pow, Complex.norm_natCast_cpow_of_pos Nat.card_pos, Complex.neg_re,
          Complex.add_re, Complex.one_re]
      rw [setLIntegral_congr_fun (hV_meas n) hcongr, setLIntegral_const]
      dsimp only [V]
      rw [bruhatShell, TauCeti.localAddHaar_valuationSphere, neg_neg, zpow_natCast]
      have hvol :
          (1 - (Nat.card 𝓀[K] : ℝ≥0∞)⁻¹) * (Nat.card 𝓀[K] : ℝ≥0∞) ^ (n + 1) =
            ENNReal.ofReal ((1 - (Nat.card 𝓀[K] : ℝ)⁻¹) * (Nat.card 𝓀[K] : ℝ) ^ (n + 1)) := by
        rw [ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_sub _ (by positivity),
          ENNReal.ofReal_one, ENNReal.ofReal_inv_of_pos hq_pos, ENNReal.ofReal_pow hq_pos.le,
          ENNReal.ofReal_natCast]
      rw [hvol, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_comm, mul_assoc]
      congr 1
      rw [← mul_pow]
      congr 1
      rw [show -(s.re + 1) = -s.re - 1 by ring, Real.rpow_sub hq_pos, Real.rpow_one]
      field_simp [hq_pos.ne']
    rw [hnorm_eq]
    have hpow_ge : 1 ≤ ((Nat.card 𝓀[K] : ℝ) ^ (-s.re)) ^ (n + 1) :=
      one_le_pow₀ (Real.one_le_rpow hq1.le (neg_nonneg.mpr hs))
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hc_pos.le hpow_ge)
  have htop :
      (∑' _ : ℕ, ENNReal.ofReal (1 - (Nat.card 𝓀[K] : ℝ)⁻¹)) ≤
        ∑' n : ℕ, ∫⁻ x in V n,
          ‖sphericalSection 1 s (longWeylSL2 * unipotentSL2 x)‖ₑ ∂(TauCeti.localAddHaar K) :=
    tsum_le_tsum hshell_ge
  rw [ENNReal.tsum_const_eq_top_of_ne_zero (ENNReal.ofReal_pos.mpr hc_pos).ne', top_le_iff] at htop
  exact hlt.ne htop

/-- Divergence of the untwisted rank-one Gindikin–Karpelevich integral on $(K, \mu_K)$ at the
boundary point $s = 0, \alpha = 1$. -/
theorem not_integrable_sphericalSection_zero :
    ¬ Integrable (fun x : K ↦ sphericalSection 1 0 (longWeylSL2 * unipotentSL2 x))
      (TauCeti.localAddHaar K) :=
  not_integrable_sphericalSection_of_re_nonpos (by simp)

end GindikinKarpelevichIntegral

/-! ### Concrete Evaluations on `SL(2, ℚ_[p])` and `SL(2, (ZMod p)⸨X⸩)` -/

section ConcreteLocalFields
variable (p : ℕ) [Fact p.Prime]

/-- Satake-twisted Gindikin–Karpelevich Haar integral on $\mathrm{SL}_2(\mathbb{Q}_p)$ for any
prime $p$ and $\|\alpha\|\,p^{-\mathrm{Re}(s)} < 1$. -/
theorem integral_sphericalSection_padic [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] {α s : ℂ}
    (hαs : ‖α‖ * (p : ℝ) ^ (-s.re) < 1) :
    ∫ x : ℚ_[p], sphericalSection α s (longWeylSL2 * unipotentSL2 x)
      ∂(TauCeti.localAddHaar ℚ_[p]) =
      (1 - α * (p : ℂ) ^ (-(s + 1))) / (1 - α * (p : ℂ) ^ (-s)) := by
  have hcard : Nat.card 𝓀[ℚ_[p]] = p := _root_.Padic.natCard_residueField p
  have hαs' : ‖α‖ * (Nat.card 𝓀[ℚ_[p]] : ℝ) ^ (-s.re) < 1 := by rwa [hcard]
  rw [integral_sphericalSection_longWeylSL2_mul_unipotentSL2 hαs', hcard]

/-- Untwisted Gindikin–Karpelevich Haar integral on $\mathrm{SL}_2(\mathbb{Q}_p)$ for
$\mathrm{Re}(s) > 0$. -/
theorem integral_sphericalSection_one_padic [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] {s : ℂ}
    (hs : 0 < s.re) :
    ∫ x : ℚ_[p], sphericalSection 1 s (longWeylSL2 * unipotentSL2 x)
      ∂(TauCeti.localAddHaar ℚ_[p]) =
      (1 - (p : ℂ) ^ (-(s + 1))) / (1 - (p : ℂ) ^ (-s)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hαs : ‖(1 : ℂ)‖ * (p : ℝ) ^ (-s.re) < 1 := by
    rw [norm_one, one_mul]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hs)
  simpa using integral_sphericalSection_padic p hαs

/-- Boundary sharpness on $\mathrm{SL}_2(\mathbb{Q}_p)$: at $s = 0, \alpha = 1$, the intertwining
integrand is not Bochner integrable with respect to `TauCeti.localAddHaar ℚ_[p]`. -/
theorem not_integrable_sphericalSection_padic_zero [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] :
    ¬ Integrable (fun x : ℚ_[p] ↦ sphericalSection 1 0 (longWeylSL2 * unipotentSL2 x))
      (TauCeti.localAddHaar ℚ_[p]) :=
  not_integrable_sphericalSection_zero

/-- Satake-twisted Gindikin–Karpelevich Haar integral on
$\mathrm{SL}_2((\mathbb{Z}/p\mathbb{Z})(\!(X)\!))$ for any prime $p$ and
$\|\alpha\|\,p^{-\mathrm{Re}(s)} < 1$. -/
theorem integral_sphericalSection_laurentSeries_zmod [MeasurableSpace ((ZMod p)⸨X⸩)]
    [BorelSpace ((ZMod p)⸨X⸩)] {α s : ℂ} (hαs : ‖α‖ * (p : ℝ) ^ (-s.re) < 1) :
    ∫ x : (ZMod p)⸨X⸩, sphericalSection α s (longWeylSL2 * unipotentSL2 x)
      ∂(TauCeti.localAddHaar ((ZMod p)⸨X⸩)) =
      (1 - α * (p : ℂ) ^ (-(s + 1))) / (1 - α * (p : ℂ) ^ (-s)) := by
  have hcard : Nat.card 𝓀[(ZMod p)⸨X⸩] = p := by
    rw [TauCeti.LaurentSeries.natCard_residueField, Nat.card_zmod]
  have hαs' : ‖α‖ * (Nat.card 𝓀[(ZMod p)⸨X⸩] : ℝ) ^ (-s.re) < 1 := by rwa [hcard]
  rw [integral_sphericalSection_longWeylSL2_mul_unipotentSL2 hαs', hcard]

/-- Untwisted Gindikin–Karpelevich Haar integral on
$\mathrm{SL}_2((\mathbb{Z}/p\mathbb{Z})(\!(X)\!))$ for $\mathrm{Re}(s) > 0$. -/
theorem integral_sphericalSection_one_laurentSeries_zmod [MeasurableSpace ((ZMod p)⸨X⸩)]
    [BorelSpace ((ZMod p)⸨X⸩)] {s : ℂ} (hs : 0 < s.re) :
    ∫ x : (ZMod p)⸨X⸩, sphericalSection 1 s (longWeylSL2 * unipotentSL2 x)
      ∂(TauCeti.localAddHaar ((ZMod p)⸨X⸩)) =
      (1 - (p : ℂ) ^ (-(s + 1))) / (1 - (p : ℂ) ^ (-s)) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hαs : ‖(1 : ℂ)‖ * (p : ℝ) ^ (-s.re) < 1 := by
    rw [norm_one, one_mul]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_lt_zero.mpr hs)
  simpa using integral_sphericalSection_laurentSeries_zmod p hαs

/-- Joint non-vacuity and sharpness witness on $\mathrm{SL}_2(\mathbb{Q}_2)$ and
$\mathrm{SL}_2((\mathbb{Z}/2\mathbb{Z})(\!(X)\!))$: exhibits a concrete non-integral Bruhat element,
Bochner integrability at $s = 1, \alpha = 1$ with exact value
$(1 - 2^{-2}) / (1 - 2^{-1}) = 3 / 2$ in both characteristic $0$ and characteristic $2$, and
boundary divergence at $s = 0, \alpha = 1$. -/
theorem exists_padic_gindikinKarpelevich_witness :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
    have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
    let _ : MeasurableSpace ((ZMod 2)⸨X⸩) := borel ((ZMod 2)⸨X⸩)
    have _ : BorelSpace ((ZMod 2)⸨X⸩) := ⟨rfl⟩
    (∃ g : Matrix.SpecialLinearGroup (Fin 2) ℚ_[2],
      g ∉ integralSL2Subgroup ℚ_[2] ∧ 1 < bottomRowNorm g) ∧
    Integrable (fun x : ℚ_[2] ↦ sphericalSection 1 1 (longWeylSL2 * unipotentSL2 x))
      (TauCeti.localAddHaar ℚ_[2]) ∧
    ∫ x : ℚ_[2], sphericalSection 1 1 (longWeylSL2 * unipotentSL2 x)
      ∂(TauCeti.localAddHaar ℚ_[2]) = (3 : ℂ) / 2 ∧
    ∫ x : (ZMod 2)⸨X⸩, sphericalSection 1 1 (longWeylSL2 * unipotentSL2 x)
      ∂(TauCeti.localAddHaar ((ZMod 2)⸨X⸩)) = (3 : ℂ) / 2 ∧
    ¬ Integrable (fun x : ℚ_[2] ↦ sphericalSection 1 0 (longWeylSL2 * unipotentSL2 x))
      (TauCeti.localAddHaar ℚ_[2]) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
  have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  let _ : MeasurableSpace ((ZMod 2)⸨X⸩) := borel ((ZMod 2)⸨X⸩)
  have _ : BorelSpace ((ZMod 2)⸨X⸩) := ⟨rfl⟩
  have hval_eval : ((1 : ℂ) - (2 : ℂ) ^ (-((1 : ℂ) + 1))) / ((1 : ℂ) - (2 : ℂ) ^ (-(1 : ℂ))) =
      (3 : ℂ) / 2 := by
    rw [show -((1 : ℂ) + 1) = (-2 : ℤ) by norm_num, Complex.cpow_intCast,
      Complex.cpow_neg_one]
    norm_num
  have h2_abs : TauCeti.normalizedAbsoluteValue ℚ_[2] ((2 : ℚ_[2])⁻¹) = 2 := by
    have h2_irr := TauCeti.Padic.irreducible_natCast_self (p := 2)
    have h2_val := TauCeti.normalizedAbsoluteValue_irreducible (K := ℚ_[2]) h2_irr
    rw [_root_.Padic.natCard_residueField 2] at h2_val
    rw [map_inv₀]
    simpa using congrArg Inv.inv h2_val
  refine ⟨?_, integrable_sphericalSection_one_longWeylSL2_mul_unipotentSL2 (by simp), ?_, ?_,
    not_integrable_sphericalSection_padic_zero 2⟩
  · refine ⟨longWeylSL2 * unipotentSL2 ((2 : ℚ_[2])⁻¹), ?_, ?_⟩
    · intro hmem
      have h11 := (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one _).mp (hmem 1 1)
      have hentry : (longWeylSL2 * unipotentSL2 ((2 : ℚ_[2])⁻¹)).1 1 1 = (2 : ℚ_[2])⁻¹ := by
        rw [sl2_mul_apply]
        simp [longWeylSL2, unipotentSL2]
      rw [hentry, h2_abs] at h11
      norm_num at h11
    · rw [bottomRowNorm_longWeylSL2_mul_unipotentSL2, h2_abs]
      norm_num
  · rw [integral_sphericalSection_one_padic 2 (by simp : (0 : ℝ) < (1 : ℂ).re)]
    push_cast
    exact hval_eval
  · rw [integral_sphericalSection_one_laurentSeries_zmod 2 (by simp : (0 : ℝ) < (1 : ℂ).re)]
    push_cast
    exact hval_eval

end ConcreteLocalFields

end AutomorphicForm.GindikinKarpelevich.Nonarchimedean

end

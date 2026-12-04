module

public import PaperLib.RepresentationTheory.PadicGroups.CasselmanBasisProjector

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Casselman–Shalika Unramified Whittaker–Satake Formula and Weyl Normalization

Normalization, Weyl invariance, analytic continuation across root walls, and explicit higher-rank
specializations of the spherical Whittaker function of $\mathrm{GL}_n$, completing the algebraic
proof of the theorem of W. Casselman and J. Shalika (1980, *Compos. Math.* 41, 207–231, Thm. 5.4)
on top of the Iwahori basis and intertwining operator framework of W. Casselman (1980,
*Compos. Math.* 40, 387–406).

Starting from the Weyl-denominator alternant summation proved in
`PaperLib.RepresentationTheory.PadicGroups.CasselmanBasisProjector`, this module establishes:

1. **Identity evaluation and Steinberg reducibility locus**: `casselmanWeylSum α 0 = 1` for every
   regular Satake tuple $\alpha$, identifying the identity Whittaker value $W_0(1)$ with the
   Gindikin–Karpelevich numerator product $\prod_{i < j} (1 - q^{-1} \alpha_i \alpha_j^{-1})$ and
   characterizing its nonvanishing by `IsSteinbergFreeSatake`.
2. **Normalized Casselman–Shalika formula for all Satake tuples**: the Laurent Schur character
   evaluation `satakeSchurPolyEval`, the dominant-coweight normalized spherical Whittaker function
   `normalizedSphericalWhittakerDom` and lattice extension `normalizedSphericalWhittakerCoweight`,
   the bridge to `(TauCeti.rationalWeylFDRep K n l).character (TauCeti.diagGL α)`, the regular
   quotient identity $W_0(a_\lambda) / W_0(1) = \delta_B^{1/2}(a_\lambda) s_\lambda(\alpha)$, and
   the division-free cleared-denominator identity valid for all regular and degenerate Satake
   $n$-tuples.
3. **Symmetry, central character twist, complex wall-crossing limits, and $\alpha = 1$ dimension
   formula**: exact $S_n$-invariance of $W_0^{\mathrm{norm}}$ contrasted with rank-$2$ Weyl
   asymmetry of $W_0(1)$, the central determinant-shift law, convergence of the regular
   Casselman–Shalika ratio along nets in $(\mathbb{C}^\times)^n$ approaching singular root walls,
   and evaluation at $\alpha = 1$ via `TauCeti.weylDimension`.
4. **Closed higher-rank evaluations**: explicit formulas for all symmetric powers $(k, 0)$ in rank
   $n = 2$ and for the standard representation $(1, 0, 0)$ in rank $n = 3$ across all regular and
   degenerate Satake parameters.

## Main declarations

* **Identity evaluation and Steinberg vanishing**:
  `RepresentationTheory.PadicGroups.zeroDominantWeight`,
  `RepresentationTheory.PadicGroups.casselmanWeylSum_zero`,
  `RepresentationTheory.PadicGroups.unnormalizedWhittakerReg`,
  `RepresentationTheory.PadicGroups.unnormalizedWhittakerReg_zero`,
  `RepresentationTheory.PadicGroups.sphericalGKNumerProd_ne_zero_iff`,
  `RepresentationTheory.PadicGroups.steinbergVanishingRankTwo`,
  `RepresentationTheory.PadicGroups.steinbergVanishingRankThree`,
  `RepresentationTheory.PadicGroups.steinberg_vanishing_witness_rankTwo`,
  `RepresentationTheory.PadicGroups.steinberg_vanishing_witness_rankThree`.
* **Normalized spherical Whittaker function and Casselman–Shalika Theorem 5.4**:
  `RepresentationTheory.PadicGroups.satakeSchurPolyEval`,
  `RepresentationTheory.PadicGroups.satakeSchurPolyEval_eq_char_rationalWeylFDRep`,
  `RepresentationTheory.PadicGroups.normalizedSphericalWhittakerDom`,
  `RepresentationTheory.PadicGroups.normalizedSphericalWhittakerCoweight`,
  `RepresentationTheory.PadicGroups.unnormalizedSphericalWhittakerDom`,
  `RepresentationTheory.PadicGroups.casselmanShalika_unnormalized_regular`,
  `RepresentationTheory.PadicGroups.casselmanShalika_normalized_regular`,
  `RepresentationTheory.PadicGroups.clearedDenom_casselmanShalika_all_satake`.
* **Weyl symmetry, central equivariance, complex limits, and $\alpha = 1$ specialization**:
  `RepresentationTheory.PadicGroups.normalizedSphericalWhittakerDom_weylAct`,
  `RepresentationTheory.PadicGroups.exists_not_weylSymmetric_unnormalized_identity`,
  `RepresentationTheory.PadicGroups.normalizedSphericalWhittakerDom_shift`,
  `RepresentationTheory.PadicGroups.tendsto_casselmanShalika_ratio_to_normalized`,
  `RepresentationTheory.PadicGroups.normalizedSphericalWhittakerDom_one_satake`,
  `RepresentationTheory.PadicGroups.prod_weylDenomFactor_eq_zero_of_not_isRegularSatake`.
* **Higher-rank closed formulas ($n = 2$ and $n = 3$)**:
  `RepresentationTheory.PadicGroups.symPowerWeightTwo`,
  `RepresentationTheory.PadicGroups.normalizedSphericalWhittakerDom_symPowerWeightTwo`,
  `RepresentationTheory.PadicGroups.stdWeightThree`,
  `RepresentationTheory.PadicGroups.normalizedSphericalWhittakerDom_stdWeightThree`.
-/

@[expose] public section

namespace RepresentationTheory.PadicGroups

open Finset MvPolynomial

universe u

/-! ## Section 1: Identity Evaluation $W_0(1)$ and Steinberg Reducibility Hyperplanes -/

section IdentityAndSteinberg

/-- The zero dominant weight $0 \in X^+(T_n)$ representing the identity torus coset $a_0 = 1$. -/
def zeroDominantWeight (n : ℕ) : TauCeti.DominantWeight n :=
  ⟨0, fun _ _ _ => le_rfl⟩

@[scoped simp]
theorem zeroDominantWeight_coe (n : ℕ) :
    (zeroDominantWeight n).1 = (0 : Fin n → ℤ) :=
  rfl

@[scoped simp]
theorem detShift_zeroDominantWeight (n : ℕ) :
    (zeroDominantWeight n).detShift = 0 := by
  cases n with
  | zero => exact TauCeti.DominantWeight.detShift_eq_zero_of_isEmpty _
  | succ m =>
    rw [TauCeti.DominantWeight.detShift_succ]
    rfl

@[scoped simp]
theorem detShiftShape_zeroDominantWeight (n : ℕ) :
    (zeroDominantWeight n).detShiftShape = ⊥ := by
  rw [← le_bot_iff]
  intro c hc
  rw [YoungDiagram.mem_iff_lt_rowLen] at hc
  by_cases hlt : c.1 < n
  · have hrow := TauCeti.DominantWeight.rowLen_detShiftShape (zeroDominantWeight n) ⟨c.1, hlt⟩
    simp only [zeroDominantWeight_coe, Pi.zero_apply, detShift_zeroDominantWeight, sub_self,
      Int.toNat_zero] at hrow
    exact (Nat.not_lt_zero c.2 (hrow ▸ hc)).elim
  · have hge : n ≤ c.1 := Nat.le_of_not_lt hlt
    have hrow :=
      TauCeti.DominantWeight.rowLen_detShiftShape_eq_zero_of_le (zeroDominantWeight n) hge
    exact (Nat.not_lt_zero c.2 (hrow ▸ hc)).elim

section Field

variable {K : Type*} [Field K]

/-- **Weyl symmetrization at the zero coweight**: for every rank $n \ge 0$ and every regular Satake
tuple $\alpha : \mathrm{Fin}\,n \to K^\times$, the Casselman–Shalika rational Weyl sum at
$\lambda = 0$ collapses identically to $1$. -/
theorem casselmanWeylSum_zero {n : ℕ} {α : Fin n → Kˣ} (hreg : IsRegularSatake α) :
    casselmanWeylSum α (0 : Fin n → ℤ) = 1 := by
  rw [casselmanWeylSum_eq_div hreg, TauCeti.glWeylNum_zero,
    div_self ((TauCeti.glWeylDenom_ne_zero_iff n α).mpr hreg)]

/-- Unnormalized regular spherical Whittaker sum $W_0^{\mathrm{reg}}(a_\lambda)$ defined as
$\delta_B^{1/2}(a_\lambda)\,\bigl(\prod_{i < j} (1 - q^{-1}\alpha_i\alpha_j^{-1})\bigr)\,
\mathrm{casselmanWeylSum}\,\alpha\,\lambda$. -/
def unnormalizedWhittakerReg {n : ℕ} (qSqrt : Kˣ) (lam : Fin n → ℤ) (α : Fin n → Kˣ) : K :=
  torusHalfModulus qSqrt lam *
    sphericalGKNumerProd ((qSqrt ^ (-2 : ℤ) : Kˣ) : K) α *
    casselmanWeylSum α lam

theorem unnormalizedWhittakerReg_def {n : ℕ} (qSqrt : Kˣ) (lam : Fin n → ℤ)
    (α : Fin n → Kˣ) :
    unnormalizedWhittakerReg qSqrt lam α =
      torusHalfModulus qSqrt lam *
        sphericalGKNumerProd ((qSqrt ^ (-2 : ℤ) : Kˣ) : K) α *
        casselmanWeylSum α lam :=
  rfl

/-- `unnormalizedWhittakerReg` agrees with the linear Whittaker functional evaluated on
Casselman's Iwahori-fixed `sphericalVector`. -/
theorem unnormalizedWhittakerReg_eq_casselmanWhittakerLinear {n : ℕ} (qSqrt : Kˣ)
    (lam : Fin n → ℤ) (α : Fin n → Kˣ) :
    unnormalizedWhittakerReg qSqrt lam α =
      casselmanWhittakerLinear qSqrt α lam
        (sphericalVector ((qSqrt ^ (-2 : ℤ) : Kˣ) : K) α) :=
  (casselmanWhittakerLinear_sphericalVector qSqrt α lam).symm

/-- **Identity evaluation of $W_0$**: for every regular Satake $n$-tuple $\alpha$, evaluating
`unnormalizedWhittakerReg` at the identity coweight $\lambda = 0$ yields the Gindikin–Karpelevich
numerator product $\prod_{0 \le i < j < n} (1 - q^{-1} \alpha_i \alpha_j^{-1})$. -/
theorem unnormalizedWhittakerReg_zero {n : ℕ} (qSqrt : Kˣ) {α : Fin n → Kˣ}
    (hreg : IsRegularSatake α) :
    unnormalizedWhittakerReg qSqrt (0 : Fin n → ℤ) α =
      sphericalGKNumerProd ((qSqrt ^ (-2 : ℤ) : Kˣ) : K) α := by
  rw [unnormalizedWhittakerReg_def, torusHalfModulus_zero, one_mul,
    casselmanWeylSum_zero hreg, mul_one]

/-- Division-free Weyl cocycle transformation of `unnormalizedWhittakerReg` under $v \in S_n$. -/
theorem unnormalizedWhittakerReg_weylAct_mul_eq {n : ℕ} (qSqrt : Kˣ) (lam : Fin n → ℤ)
    (α : Fin n → Kˣ) (v : Equiv.Perm (Fin n)) :
    unnormalizedWhittakerReg qSqrt lam (weylAct v α) *
        (∏ p ∈ weylInversionSet v,
          gkNumerFactor ((qSqrt ^ (-2 : ℤ) : Kˣ) : K) (α p.1) (α p.2)) =
      unnormalizedWhittakerReg qSqrt lam α *
        (∏ p ∈ weylInversionSet v,
          gkNumerFactor ((qSqrt ^ (-2 : ℤ) : Kˣ) : K) (α p.2) (α p.1)) := by
  set qInv : K := ((qSqrt ^ (-2 : ℤ) : Kˣ) : K)
  have hprod := sphericalGKNumerProd_weylAct_mul_eq qInv α v
  rw [unnormalizedWhittakerReg_def, unnormalizedWhittakerReg_def, casselmanWeylSum_weylAct]
  calc
    torusHalfModulus qSqrt lam * sphericalGKNumerProd qInv (weylAct v α) *
        casselmanWeylSum α lam *
        (∏ p ∈ weylInversionSet v, gkNumerFactor qInv (α p.1) (α p.2))
      = torusHalfModulus qSqrt lam * casselmanWeylSum α lam *
          (sphericalGKNumerProd qInv (weylAct v α) *
            (∏ p ∈ weylInversionSet v, gkNumerFactor qInv (α p.1) (α p.2))) := by ring
    _ = torusHalfModulus qSqrt lam * casselmanWeylSum α lam *
          (sphericalGKNumerProd qInv α *
            (∏ p ∈ weylInversionSet v, gkNumerFactor qInv (α p.2) (α p.1))) := by rw [hprod]
    _ = torusHalfModulus qSqrt lam * sphericalGKNumerProd qInv α * casselmanWeylSum α lam *
          (∏ p ∈ weylInversionSet v, gkNumerFactor qInv (α p.2) (α p.1)) := by ring

/-- **Exact Steinberg-hyperplane nonvanishing criterion**: for $q \in K^\times$ and
$\alpha : \mathrm{Fin}\,n \to K^\times$, the unnormalized identity factor
$\prod_{i < j} (1 - q^{-1} \alpha_i \alpha_j^{-1})$ is nonzero if and only if
`IsSteinbergFreeSatake q α` holds ($\alpha_i \ne q \alpha_j$ for all $i < j$). -/
theorem sphericalGKNumerProd_ne_zero_iff {n : ℕ} (q : Kˣ) (α : Fin n → Kˣ) :
    sphericalGKNumerProd ((q⁻¹ : Kˣ) : K) α ≠ 0 ↔ IsSteinbergFreeSatake q α := by
  rw [sphericalGKNumerProd_def, Finset.prod_ne_zero_iff, isSteinbergFreeSatake_def]
  refine ⟨fun h i j hij => ?_, fun h p hp => ?_⟩
  · exact (gkNumerFactor_inv_ne_zero_iff q (α i) (α j)).mp (h (i, j) (mem_posRootSet.mpr hij))
  · rw [mem_posRootSet] at hp
    exact (gkNumerFactor_inv_ne_zero_iff q (α p.1) (α p.2)).mpr (h p.1 p.2 hp)

/-- Steinberg-hyperplane nonvanishing criterion expressed in terms of $q^{1/2} = \mathrm{qSqrt}$
($q = \mathrm{qSqrt}^2$, $q^{-1} = \mathrm{qSqrt}^{-2}$). -/
theorem sphericalGKNumerProd_qSqrt_ne_zero_iff {n : ℕ} (qSqrt : Kˣ) (α : Fin n → Kˣ) :
    sphericalGKNumerProd ((qSqrt ^ (-2 : ℤ) : Kˣ) : K) α ≠ 0 ↔
      IsSteinbergFreeSatake (qSqrt ^ 2) α := by
  have hq : ((qSqrt ^ (-2 : ℤ) : Kˣ) : K) = (((qSqrt ^ 2)⁻¹ : Kˣ) : K) := rfl
  rw [hq]
  exact sphericalGKNumerProd_ne_zero_iff (qSqrt ^ 2) α

/-- On a regular Satake tuple $\alpha$, the identity value `unnormalizedWhittakerReg qSqrt 0 α` is
nonzero iff $\alpha$ avoids every Steinberg hyperplane $\alpha_i = \mathrm{qSqrt}^2 \alpha_j$
($i < j$). -/
theorem unnormalizedWhittakerReg_zero_ne_zero_iff {n : ℕ} (qSqrt : Kˣ) {α : Fin n → Kˣ}
    (hreg : IsRegularSatake α) :
    unnormalizedWhittakerReg qSqrt (0 : Fin n → ℤ) α ≠ 0 ↔
      IsSteinbergFreeSatake (qSqrt ^ 2) α := by
  rw [unnormalizedWhittakerReg_zero qSqrt hreg]
  exact sphericalGKNumerProd_qSqrt_ne_zero_iff qSqrt α

end Field

/-- Reference half-modulus base $q^{1/2} = 2 \in \mathbb{Q}^\times$ (so $q = 4$ and $q^{-1} = 1/4$)
for concrete Steinberg vanishing witnesses. -/
def qSqrtRatTwo : ℚˣ :=
  ⟨2, 2⁻¹, by norm_num, by norm_num⟩

@[scoped simp]
theorem val_qSqrtRatTwo : (qSqrtRatTwo : ℚ) = 2 :=
  rfl

/-- Concrete rank-$2$ regular Satake tuple $(12, 3)$ over $\mathbb{Q}$ lying on the Steinberg
reducibility line $\alpha_0 = 4 \alpha_1$ for $q = 2^2 = 4$. -/
def steinbergVanishingRankTwo : Fin 2 → ℚˣ :=
  ![⟨12, 12⁻¹, by norm_num, by norm_num⟩, ⟨3, 3⁻¹, by norm_num, by norm_num⟩]

/-- Concrete rank-$3$ regular Satake tuple $(12, 3, 5)$ over $\mathbb{Q}$ lying on the Steinberg
reducibility hyperplane $\alpha_0 = 4 \alpha_1$ for $q = 2^2 = 4$. -/
def steinbergVanishingRankThree : Fin 3 → ℚˣ :=
  ![⟨12, 12⁻¹, by norm_num, by norm_num⟩,
    ⟨3, 3⁻¹, by norm_num, by norm_num⟩,
    ⟨5, 5⁻¹, by norm_num, by norm_num⟩]

/-- **Rank-$2$ Steinberg vanishing witness**: `steinbergVanishingRankTwo` is regular, yet its
unnormalized spherical Whittaker value at the identity vanishes (`W_0(1) = 0`). -/
theorem steinberg_vanishing_witness_rankTwo :
    IsRegularSatake steinbergVanishingRankTwo ∧
      unnormalizedWhittakerReg qSqrtRatTwo (0 : Fin 2 → ℤ) steinbergVanishingRankTwo = 0 := by
  have hreg : IsRegularSatake steinbergVanishingRankTwo := by
    intro i j hij
    have hval : (steinbergVanishingRankTwo i : ℚ) = (steinbergVanishingRankTwo j : ℚ) :=
      congrArg Units.val hij
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ =>
      dsimp [steinbergVanishingRankTwo] at hval
      norm_num at hval
    | ⟨1, _⟩, ⟨0, _⟩ =>
      dsimp [steinbergVanishingRankTwo] at hval
      norm_num at hval
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
  refine ⟨hreg, ?_⟩
  by_contra hne
  have hsf := (unnormalizedWhittakerReg_zero_ne_zero_iff qSqrtRatTwo hreg).mp hne
  have h01 := hsf 0 1 (by decide)
  dsimp [steinbergVanishingRankTwo, qSqrtRatTwo] at h01
  norm_num at h01

/-- **Rank-$3$ Steinberg vanishing witness**: `steinbergVanishingRankThree` is regular, yet its
unnormalized spherical Whittaker value at the identity vanishes (`W_0(1) = 0`). -/
theorem steinberg_vanishing_witness_rankThree :
    IsRegularSatake steinbergVanishingRankThree ∧
      unnormalizedWhittakerReg qSqrtRatTwo (0 : Fin 3 → ℤ) steinbergVanishingRankThree = 0 := by
  have hreg : IsRegularSatake steinbergVanishingRankThree := by
    intro i j hij
    have hval : (steinbergVanishingRankThree i : ℚ) = (steinbergVanishingRankThree j : ℚ) :=
      congrArg Units.val hij
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨1, _⟩ =>
      dsimp [steinbergVanishingRankThree] at hval
      norm_num at hval
    | ⟨0, _⟩, ⟨2, _⟩ =>
      dsimp [steinbergVanishingRankThree] at hval
      norm_num at hval
    | ⟨1, _⟩, ⟨0, _⟩ =>
      dsimp [steinbergVanishingRankThree] at hval
      norm_num at hval
    | ⟨1, _⟩, ⟨1, _⟩ => rfl
    | ⟨1, _⟩, ⟨2, _⟩ =>
      dsimp [steinbergVanishingRankThree] at hval
      norm_num at hval
    | ⟨2, _⟩, ⟨0, _⟩ =>
      dsimp [steinbergVanishingRankThree] at hval
      norm_num at hval
    | ⟨2, _⟩, ⟨1, _⟩ =>
      dsimp [steinbergVanishingRankThree] at hval
      norm_num at hval
    | ⟨2, _⟩, ⟨2, _⟩ => rfl
  refine ⟨hreg, ?_⟩
  by_contra hne
  have hsf := (unnormalizedWhittakerReg_zero_ne_zero_iff qSqrtRatTwo hreg).mp hne
  have h01 := hsf 0 1 (by decide)
  dsimp [steinbergVanishingRankThree, qSqrtRatTwo] at h01
  norm_num at h01

end IdentityAndSteinberg

/-! ## Section 2: Casselman–Shalika Theorem 5.4 and Normalized Spherical Whittaker Function -/

section CasselmanShalikaMain

section CommRing

variable {K : Type u} [CommRing K]

/-- Laurent Schur polynomial evaluation $s_\lambda(\alpha) = (\prod_i \alpha_i)^{\lambda_{n-1}}
s_{\mu(\lambda)}(\alpha_0, \dots, \alpha_{n-1})$ for a dominant weight
$l : \mathrm{TauCeti.DominantWeight}\,n$ and an arbitrary (regular or degenerate) Satake $n$-tuple
$\alpha : \mathrm{Fin}\,n \to K^\times$. -/
noncomputable def satakeSchurPolyEval (n : ℕ) (l : TauCeti.DominantWeight n)
    (α : Fin n → Kˣ) : K :=
  (((∏ i : Fin n, α i) ^ l.detShift : Kˣ) : K) *
    MvPolynomial.eval (fun i => (α i : K)) (TauCeti.diagramSchurPoly n K l.detShiftShape)

theorem satakeSchurPolyEval_def (n : ℕ) (l : TauCeti.DominantWeight n) (α : Fin n → Kˣ) :
    satakeSchurPolyEval n l α =
      (((∏ i : Fin n, α i) ^ l.detShift : Kˣ) : K) *
        MvPolynomial.eval (fun i => (α i : K)) (TauCeti.diagramSchurPoly n K l.detShiftShape) :=
  rfl

/-- At the zero dominant weight, `satakeSchurPolyEval` evaluates to $1$ for every Satake tuple. -/
@[scoped simp]
theorem satakeSchurPolyEval_zeroDominantWeight (n : ℕ) (α : Fin n → Kˣ) :
    satakeSchurPolyEval n (zeroDominantWeight n) α = 1 := by
  rw [satakeSchurPolyEval_def, detShift_zeroDominantWeight, zpow_zero, Units.val_one, one_mul,
    detShiftShape_zeroDominantWeight, TauCeti.diagramSchurPoly_bot, map_one]

private theorem glWeylDenom_eq_eval_staircase (n : ℕ) (t : Fin n → Kˣ) :
    TauCeti.glWeylDenom n t =
      MvPolynomial.eval (fun i => (t i : K))
        (TauCeti.alternant (Fin n) K (fun j => n - 1 - (j : ℕ))) := by
  rw [TauCeti.alternant_def, RingHom.map_det, TauCeti.glWeylDenom_def, ← Matrix.det_transpose]
  congr 1
  ext i j
  change ((t i ^ TauCeti.glRho n j : Kˣ) : K) =
    MvPolynomial.eval (fun a => (t a : K))
      ((X i : MvPolynomial (Fin n) K) ^ (n - 1 - (j : ℕ)))
  rw [map_pow, eval_X, TauCeti.glRho_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]

/-- **Division-free Laurent Schur bialternant identity**: for every dominant weight $l$ and every
Satake $n$-tuple $\alpha : \mathrm{Fin}\,n \to K^\times$ over any commutative ring $K$,
`satakeSchurPolyEval n l α * glWeylDenom n α = glWeylNum n l.1 α`. -/
theorem satakeSchurPolyEval_mul_glWeylDenom {n : ℕ} (l : TauCeti.DominantWeight n)
    (α : Fin n → Kˣ) :
    satakeSchurPolyEval n l α * TauCeti.glWeylDenom n α = TauCeti.glWeylNum n l.1 α := by
  rw [satakeSchurPolyEval_def, glWeylDenom_eq_eval_staircase, mul_assoc, ← map_mul,
    TauCeti.diagramSchurPoly_mul_alternant n l.detShiftShape l.colLen_zero_detShiftShape_le,
    TauCeti.alternant_def, RingHom.map_det, ← Matrix.det_transpose]
  have hprod : (((∏ j : Fin n, α j) ^ l.detShift : Kˣ) : K) =
      ∏ j : Fin n, ((α j ^ l.detShift : Kˣ) : K) := by
    rw [← Units.coe_prod, ← Finset.prod_zpow]
  rw [hprod, ← Matrix.det_mul_row, TauCeti.glWeylNum_def]
  congr 1
  ext i j
  change ((α j ^ l.detShift : Kˣ) : K) * MvPolynomial.eval (fun a => (α a : K))
      ((X j : MvPolynomial (Fin n) K) ^ l.detShiftShape.betaNumber n i) =
    ((α j ^ (l.1 i + TauCeti.glRho n i) : Kˣ) : K)
  have hexp : l.detShift + (l.detShiftShape.betaNumber n i : ℤ) =
      l.1 i + TauCeti.glRho n i := by
    rw [YoungDiagram.betaNumber_def, Nat.cast_add, ← TauCeti.glRho_eq_natCast]
    have hsh := TauCeti.DominantWeight.natCast_rowLen_detShiftShape_add_detShift l i
    omega
  rw [map_pow, eval_X, ← hexp, zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val]

/-- Normalized spherical Whittaker function $W_0^{\mathrm{norm}}(a_\lambda) =
\delta_B^{1/2}(a_\lambda) \, s_\lambda(\alpha)$ on a dominant coweight
$l : \mathrm{TauCeti.DominantWeight}\,n$, valid across all regular and degenerate Satake
$n$-tuples $\alpha : \mathrm{Fin}\,n \to K^\times$. -/
noncomputable def normalizedSphericalWhittakerDom {n : ℕ} (qSqrt : Kˣ)
    (l : TauCeti.DominantWeight n) (α : Fin n → Kˣ) : K :=
  torusHalfModulus qSqrt l.1 * satakeSchurPolyEval n l α

theorem normalizedSphericalWhittakerDom_def {n : ℕ} (qSqrt : Kˣ)
    (l : TauCeti.DominantWeight n) (α : Fin n → Kˣ) :
    normalizedSphericalWhittakerDom qSqrt l α =
      torusHalfModulus qSqrt l.1 * satakeSchurPolyEval n l α :=
  rfl

/-- At the identity coweight `zeroDominantWeight n`, `normalizedSphericalWhittakerDom` equals $1$
for every Satake $n$-tuple $\alpha$. -/
@[scoped simp]
theorem normalizedSphericalWhittakerDom_zeroDominantWeight {n : ℕ} (qSqrt : Kˣ)
    (α : Fin n → Kˣ) :
    normalizedSphericalWhittakerDom qSqrt (zeroDominantWeight n) α = 1 := by
  rw [normalizedSphericalWhittakerDom_def, zeroDominantWeight_coe, torusHalfModulus_zero,
    satakeSchurPolyEval_zeroDominantWeight, mul_one]

/-- Full-lattice spherical Whittaker function on arbitrary coweights
$\lambda : \mathrm{Fin}\,n \to \mathbb{Z}$, supported on the dominant chamber `Antitone lam` and
vanishing outside it by left $N(\mathcal{O}_v)$-conductoral invariance. -/
noncomputable def normalizedSphericalWhittakerCoweight {n : ℕ} (qSqrt : Kˣ) (lam : Fin n → ℤ)
    (α : Fin n → Kˣ) : K :=
  @dite K (Antitone lam) (Classical.propDecidable (Antitone lam))
    (fun hdom => normalizedSphericalWhittakerDom qSqrt ⟨lam, hdom⟩ α) (fun _ => 0)

theorem normalizedSphericalWhittakerCoweight_of_antitone {n : ℕ} (qSqrt : Kˣ)
    {lam : Fin n → ℤ} (hdom : Antitone lam) (α : Fin n → Kˣ) :
    normalizedSphericalWhittakerCoweight qSqrt lam α =
      normalizedSphericalWhittakerDom qSqrt ⟨lam, hdom⟩ α := by
  classical
  simp [normalizedSphericalWhittakerCoweight, hdom]

@[scoped simp]
theorem normalizedSphericalWhittakerCoweight_coe {n : ℕ} (qSqrt : Kˣ)
    (l : TauCeti.DominantWeight n) (α : Fin n → Kˣ) :
    normalizedSphericalWhittakerCoweight qSqrt l.1 α =
      normalizedSphericalWhittakerDom qSqrt l α :=
  normalizedSphericalWhittakerCoweight_of_antitone qSqrt l.2 α

/-- Outside the dominant coweight cone (`¬ Antitone lam`), the spherical Whittaker function
vanishes identically for every Satake parameter tuple $\alpha$. -/
theorem normalizedSphericalWhittakerCoweight_eq_zero_of_not_antitone {n : ℕ} (qSqrt : Kˣ)
    {lam : Fin n → ℤ} (hndom : ¬ Antitone lam) (α : Fin n → Kˣ) :
    normalizedSphericalWhittakerCoweight qSqrt lam α = 0 := by
  classical
  simp [normalizedSphericalWhittakerCoweight, hndom]

end CommRing

/-- Concrete rank-$2$ non-dominant coweight $(0, 1)$. -/
def nonDominantCoweightTwo : Fin 2 → ℤ :=
  ![0, 1]

/-- Concrete rank-$3$ non-dominant coweight $(0, 1, 0)$. -/
def nonDominantCoweightThree : Fin 3 → ℤ :=
  ![0, 1, 0]

/-- Conductoral vanishing witnesses in ranks $2$ and $3$: `normalizedSphericalWhittakerCoweight`
vanishes on `nonDominantCoweightTwo` and `nonDominantCoweightThree` for all Satake parameters. -/
theorem conductoral_vanishing_witnesses {K : Type u} [CommRing K] (qSqrt : Kˣ)
    (α₂ : Fin 2 → Kˣ) (α₃ : Fin 3 → Kˣ) :
    normalizedSphericalWhittakerCoweight qSqrt nonDominantCoweightTwo α₂ = 0 ∧
      normalizedSphericalWhittakerCoweight qSqrt nonDominantCoweightThree α₃ = 0 := by
  refine ⟨normalizedSphericalWhittakerCoweight_eq_zero_of_not_antitone qSqrt ?_ α₂,
    normalizedSphericalWhittakerCoweight_eq_zero_of_not_antitone qSqrt ?_ α₃⟩
  · intro hant
    have hle : nonDominantCoweightTwo 1 ≤ nonDominantCoweightTwo 0 := hant (by decide)
    dsimp [nonDominantCoweightTwo] at hle
    omega
  · intro hant
    have hle : nonDominantCoweightThree 1 ≤ nonDominantCoweightThree 0 := hant (by decide)
    dsimp [nonDominantCoweightThree] at hle
    omega

section CharZeroBridge

/-- **Dual-group character bridge**: over any field $K$ of characteristic zero,
`satakeSchurPolyEval n l α` equals the character of the irreducible rational representation
`TauCeti.rationalWeylFDRep K n l` of $\mathrm{GL}_n(K)$ evaluated on the Satake diagonal matrix
`TauCeti.diagGL α`. -/
theorem satakeSchurPolyEval_eq_char_rationalWeylFDRep (n : ℕ) {K : Type u} [Field K] [CharZero K]
    (l : TauCeti.DominantWeight n) (α : Fin n → Kˣ) :
    satakeSchurPolyEval n l α =
      (TauCeti.rationalWeylFDRep K n l).character (TauCeti.diagGL α) :=
  (TauCeti.char_rationalWeylFDRep_diagonal_eq_eval_diagramSchurPoly K n l α).symm

/-- Over a characteristic-zero field $K$, `normalizedSphericalWhittakerDom` equals
$\delta_B^{1/2}(a_l) \cdot \chi_{V_l}(\mathrm{diag}(\alpha))$. -/
theorem normalizedSphericalWhittakerDom_eq_char_rationalWeylFDRep {n : ℕ} {K : Type u}
    [Field K] [CharZero K] (qSqrt : Kˣ) (l : TauCeti.DominantWeight n) (α : Fin n → Kˣ) :
    normalizedSphericalWhittakerDom qSqrt l α =
      torusHalfModulus qSqrt l.1 *
        (TauCeti.rationalWeylFDRep K n l).character (TauCeti.diagGL α) := by
  rw [normalizedSphericalWhittakerDom_def, satakeSchurPolyEval_eq_char_rationalWeylFDRep]

end CharZeroBridge

section FieldMain

variable {K : Type u} [Field K]

/-- Unnormalized spherical Whittaker function $W_0(a_\lambda)$, given by
$\delta_B^{1/2}(a_\lambda)\,\bigl(\prod_{i < j} (1 - q^{-1}\alpha_i\alpha_j^{-1})\bigr)\,
s_\lambda(\alpha)$, defined smoothly across all regular and degenerate Satake $n$-tuples. -/
noncomputable def unnormalizedSphericalWhittakerDom {n : ℕ} (qSqrt : Kˣ)
    (l : TauCeti.DominantWeight n) (α : Fin n → Kˣ) : K :=
  torusHalfModulus qSqrt l.1 *
    sphericalGKNumerProd ((qSqrt ^ (-2 : ℤ) : Kˣ) : K) α *
    satakeSchurPolyEval n l α

theorem unnormalizedSphericalWhittakerDom_def {n : ℕ} (qSqrt : Kˣ)
    (l : TauCeti.DominantWeight n) (α : Fin n → Kˣ) :
    unnormalizedSphericalWhittakerDom qSqrt l α =
      torusHalfModulus qSqrt l.1 *
        sphericalGKNumerProd ((qSqrt ^ (-2 : ℤ) : Kˣ) : K) α *
        satakeSchurPolyEval n l α :=
  rfl

/-- Factorization $W_0(a_\lambda) = W_0(1) \cdot W_0^{\mathrm{norm}}(a_\lambda)$ valid for every
Satake $n$-tuple $\alpha : \mathrm{Fin}\,n \to K^\times$. -/
theorem unnormalizedSphericalWhittakerDom_eq_mul_normalized {n : ℕ} (qSqrt : Kˣ)
    (l : TauCeti.DominantWeight n) (α : Fin n → Kˣ) :
    unnormalizedSphericalWhittakerDom qSqrt l α =
      sphericalGKNumerProd ((qSqrt ^ (-2 : ℤ) : Kˣ) : K) α *
        normalizedSphericalWhittakerDom qSqrt l α := by
  rw [unnormalizedSphericalWhittakerDom_def, normalizedSphericalWhittakerDom_def]
  ring

/-- For every regular Satake $n$-tuple $\alpha$ and dominant weight $l$, the Weyl-symmetrized
rational sum `casselmanWeylSum α l.1` equals the Laurent Schur polynomial evaluation
`satakeSchurPolyEval n l α`. -/
theorem casselmanWeylSum_eq_satakeSchurPolyEval {n : ℕ} {α : Fin n → Kˣ}
    (hreg : IsRegularSatake α) (l : TauCeti.DominantWeight n) :
    casselmanWeylSum α l.1 = satakeSchurPolyEval n l α := by
  have hden_ne : TauCeti.glWeylDenom n α ≠ 0 := (TauCeti.glWeylDenom_ne_zero_iff n α).mpr hreg
  apply mul_right_cancel₀ hden_ne
  rw [casselmanWeylSum_mul_glWeylDenom hreg, satakeSchurPolyEval_mul_glWeylDenom]

/-- **Casselman–Shalika Unnormalized Formula on Regular Satake Parameters**: for every regular
Satake $n$-tuple $\alpha : \mathrm{Fin}\,n \to K^\times$ and dominant coweight
$l : \mathrm{TauCeti.DominantWeight}\,n$, the Weyl-symmetrized Casselman expansion
`unnormalizedWhittakerReg qSqrt l.1 α` equals `unnormalizedSphericalWhittakerDom qSqrt l α`. -/
theorem casselmanShalika_unnormalized_regular {n : ℕ} (qSqrt : Kˣ)
    (l : TauCeti.DominantWeight n) {α : Fin n → Kˣ} (hreg : IsRegularSatake α) :
    unnormalizedWhittakerReg qSqrt l.1 α = unnormalizedSphericalWhittakerDom qSqrt l α := by
  rw [unnormalizedWhittakerReg_def, unnormalizedSphericalWhittakerDom_def,
    casselmanWeylSum_eq_satakeSchurPolyEval hreg]

/-- **Casselman–Shalika Normalized Formula on Regular Steinberg-Free Parameters**: for every
regular Satake $n$-tuple $\alpha$ avoiding the Steinberg hyperplanes
`IsSteinbergFreeSatake (qSqrt ^ 2) α`, normalizing `unnormalizedWhittakerReg qSqrt l.1 α` by its
identity value `unnormalizedWhittakerReg qSqrt 0 α` yields
`normalizedSphericalWhittakerDom qSqrt l α` ($= \delta_B^{1/2}(a_l) \, s_l(\alpha)$). -/
theorem casselmanShalika_normalized_regular {n : ℕ} (qSqrt : Kˣ)
    (l : TauCeti.DominantWeight n) {α : Fin n → Kˣ} (hreg : IsRegularSatake α)
    (hsf : IsSteinbergFreeSatake (qSqrt ^ 2) α) :
    unnormalizedWhittakerReg qSqrt l.1 α / unnormalizedWhittakerReg qSqrt (0 : Fin n → ℤ) α =
      normalizedSphericalWhittakerDom qSqrt l α := by
  have hzero_ne : sphericalGKNumerProd ((qSqrt ^ (-2 : ℤ) : Kˣ) : K) α ≠ 0 :=
    (sphericalGKNumerProd_qSqrt_ne_zero_iff qSqrt α).mpr hsf
  rw [casselmanShalika_unnormalized_regular qSqrt l hreg,
    unnormalizedWhittakerReg_zero qSqrt hreg,
    unnormalizedSphericalWhittakerDom_eq_mul_normalized,
    mul_div_cancel_left₀ _ hzero_ne]

/-- **Cleared-Denominator All-Satake Casselman–Shalika Identity**: for *all* Satake $n$-tuples
$\alpha : \mathrm{Fin}\,n \to K^\times$ (both regular and degenerate, with zero nonvanishing
hypotheses), multiplying the unnormalized and normalized spherical Whittaker functions by the Weyl
denominator `TauCeti.glWeylDenom n α` clears denominators into exact Laurent identities. -/
theorem clearedDenom_casselmanShalika_all_satake {n : ℕ} (qSqrt : Kˣ)
    (l : TauCeti.DominantWeight n) (α : Fin n → Kˣ) :
    unnormalizedSphericalWhittakerDom qSqrt l α * TauCeti.glWeylDenom n α =
        torusHalfModulus qSqrt l.1 *
          sphericalGKNumerProd ((qSqrt ^ (-2 : ℤ) : Kˣ) : K) α *
          TauCeti.glWeylNum n l.1 α ∧
      normalizedSphericalWhittakerDom qSqrt l α * TauCeti.glWeylDenom n α =
        torusHalfModulus qSqrt l.1 * TauCeti.glWeylNum n l.1 α := by
  refine ⟨?_, ?_⟩
  · rw [unnormalizedSphericalWhittakerDom_def, mul_assoc, satakeSchurPolyEval_mul_glWeylDenom]
  · rw [normalizedSphericalWhittakerDom_def, mul_assoc, satakeSchurPolyEval_mul_glWeylDenom]

end FieldMain

end CasselmanShalikaMain

/-! ## Section 3: Weyl Symmetry, Central Twist, Complex Wall-Crossing, and $\alpha = 1$ Limit -/

section SymmetryContinuityAndOne

section SymmetryAndShift

variable {K : Type u} [CommRing K]

/-- `satakeSchurPolyEval` is invariant under every permutation $w \in S_n$ for all (regular or
degenerate) Satake $n$-tuples $\alpha : \mathrm{Fin}\,n \to K^\times$. -/
theorem satakeSchurPolyEval_weylAct {n : ℕ} (w : Equiv.Perm (Fin n))
    (l : TauCeti.DominantWeight n) (α : Fin n → Kˣ) :
    satakeSchurPolyEval n l (weylAct w α) = satakeSchurPolyEval n l α := by
  rw [satakeSchurPolyEval_def, satakeSchurPolyEval_def, prod_weylAct]
  congr 1
  have hcomp : (fun i : Fin n => ((weylAct w α i : Kˣ) : K)) =
      (fun i : Fin n => (α i : K)) ∘ ⇑w.symm :=
    rfl
  rw [hcomp, ← MvPolynomial.eval_rename,
    TauCeti.isSymmetric_diagramSchurPoly n K l.detShiftShape w.symm]

/-- **Exact $S_n$-Weyl invariance of $W_0^{\mathrm{norm}}$**: for every $w \in S_n$, dominant
coweight $l$, and Satake $n$-tuple $\alpha : \mathrm{Fin}\,n \to K^\times$ (regular or degenerate),
$W_0^{\mathrm{norm}}$ is invariant under `weylAct w α`. -/
@[scoped simp]
theorem normalizedSphericalWhittakerDom_weylAct {n : ℕ} (qSqrt : Kˣ) (w : Equiv.Perm (Fin n))
    (l : TauCeti.DominantWeight n) (α : Fin n → Kˣ) :
    normalizedSphericalWhittakerDom qSqrt l (weylAct w α) =
      normalizedSphericalWhittakerDom qSqrt l α := by
  rw [normalizedSphericalWhittakerDom_def, normalizedSphericalWhittakerDom_def,
    satakeSchurPolyEval_weylAct]

/-- Weyl invariance of the conductoral extension `normalizedSphericalWhittakerCoweight` on the
entire coweight lattice $\mathrm{Fin}\,n \to \mathbb{Z}$. -/
@[scoped simp]
theorem normalizedSphericalWhittakerCoweight_weylAct {n : ℕ} (qSqrt : Kˣ)
    (w : Equiv.Perm (Fin n)) (lam : Fin n → ℤ) (α : Fin n → Kˣ) :
    normalizedSphericalWhittakerCoweight qSqrt lam (weylAct w α) =
      normalizedSphericalWhittakerCoweight qSqrt lam α := by
  by_cases hdom : Antitone lam
  · rw [normalizedSphericalWhittakerCoweight_of_antitone qSqrt hdom,
      normalizedSphericalWhittakerCoweight_of_antitone qSqrt hdom,
      normalizedSphericalWhittakerDom_weylAct]
  · rw [normalizedSphericalWhittakerCoweight_eq_zero_of_not_antitone qSqrt hdom,
      normalizedSphericalWhittakerCoweight_eq_zero_of_not_antitone qSqrt hdom]

/-- Determinant-shift equivariance of `satakeSchurPolyEval` over any commutative ring $K$. -/
theorem satakeSchurPolyEval_shift {n : ℕ} (l : TauCeti.DominantWeight n) (m : ℤ)
    (α : Fin n → Kˣ) :
    satakeSchurPolyEval n (l.shift m) α =
      (((∏ i : Fin n, α i) ^ m : Kˣ) : K) * satakeSchurPolyEval n l α := by
  rw [satakeSchurPolyEval_def, satakeSchurPolyEval_def,
    TauCeti.DominantWeight.detShiftShape_shift]
  cases n with
  | zero => simp
  | succ k =>
    rw [TauCeti.DominantWeight.detShift_shift, add_comm l.detShift m, zpow_add,
      Units.val_mul, mul_assoc]

/-- **Central Character / Determinant-Shift Law for $W_0^{\mathrm{norm}}$**: shifting a dominant
coweight $l$ by a uniform integer $m \in \mathbb{Z}$ multiplies `normalizedSphericalWhittakerDom`
by the central Satake character $(\prod_{i=0}^{n-1} \alpha_i)^m$. -/
theorem normalizedSphericalWhittakerDom_shift {n : ℕ} (qSqrt : Kˣ)
    (l : TauCeti.DominantWeight n) (m : ℤ) (α : Fin n → Kˣ) :
    normalizedSphericalWhittakerDom qSqrt (l.shift m) α =
      (((∏ i : Fin n, α i) ^ m : Kˣ) : K) * normalizedSphericalWhittakerDom qSqrt l α := by
  have hb : torusHalfModulus qSqrt (l.shift m).1 = torusHalfModulus qSqrt l.1 :=
    torusHalfModulus_const_shift qSqrt l.1 m
  rw [normalizedSphericalWhittakerDom_def, normalizedSphericalWhittakerDom_def, hb,
    satakeSchurPolyEval_shift]
  ring

end SymmetryAndShift

/-- **Sharpness of normalization for Weyl symmetry**: in rank $n = 2$ over $\mathbb{Q}$, the
unnormalized identity factor `sphericalGKNumerProd` ($W_0(1)$) is *not* $S_2$-symmetric even on
regular Steinberg-free Satake tuples. -/
theorem exists_not_weylSymmetric_unnormalized_identity :
    ∃ (q : ℚˣ) (α : Fin 2 → ℚˣ) (w : Equiv.Perm (Fin 2)),
      IsRegularSatake α ∧
        IsSteinbergFreeSatake q α ∧
        sphericalGKNumerProd ((q⁻¹ : ℚˣ) : ℚ) (weylAct w α) ≠
          sphericalGKNumerProd ((q⁻¹ : ℚˣ) : ℚ) α := by
  refine ⟨qParamRat, regularSatakeRankTwo, Equiv.swap 0 1,
    isRegular_and_steinbergFree_regularSatakeRankTwo.1,
    isRegular_and_steinbergFree_regularSatakeRankTwo.2, ?_⟩
  have hpos : posRootSet 2 = {(0, 1)} := by decide
  rw [sphericalGKNumerProd_def, sphericalGKNumerProd_def, hpos,
    Finset.prod_singleton, Finset.prod_singleton, gkNumerFactor_def, gkNumerFactor_def]
  simp only [weylAct_apply, Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Units.val_inv_eq_inv_val, val_qParamRat, val_regularSatakeRankTwo_zero,
    val_regularSatakeRankTwo_one]
  norm_num

section ComplexContinuity

private theorem tendsto_prod_finset {ι α : Type*} {F : Filter ι} (s : Finset α)
    {f : α → ι → ℂ} {g : α → ℂ}
    (hf : ∀ x ∈ s, Filter.Tendsto (f x) F (nhds (g x))) :
    Filter.Tendsto (fun a => ∏ x ∈ s, f x a) F (nhds (∏ x ∈ s, g x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert x s hx ih =>
    simp_rw [Finset.prod_insert hx]
    exact (hf x (mem_insert_self x s)).mul
      (ih fun y hy => hf y (mem_insert_of_mem hy))

/-- Complex continuity of `normalizedSphericalWhittakerDom` along any converging net of Satake
parameters $\gamma_a \to \alpha_0$ in $(\mathbb{C}^\times)^n$. -/
theorem tendsto_normalizedSphericalWhittakerDom {ι : Type*} {n : ℕ} (qSqrt : ℂˣ)
    (l : TauCeti.DominantWeight n) {F : Filter ι} {γ : ι → Fin n → ℂˣ} {α₀ : Fin n → ℂˣ}
    (hγ : ∀ i, Filter.Tendsto (fun a => (γ a i : ℂ)) F (nhds (α₀ i : ℂ))) :
    Filter.Tendsto (fun a => normalizedSphericalWhittakerDom qSqrt l (γ a)) F
      (nhds (normalizedSphericalWhittakerDom qSqrt l α₀)) := by
  simp_rw [normalizedSphericalWhittakerDom_eq_char_rationalWeylFDRep]
  exact (TauCeti.tendsto_char_rationalWeylFDRep_diagGL l hγ).const_mul
    (torusHalfModulus qSqrt l.1)

/-- **Degenerate Limit Theorem over $\mathbb{C}$**: for *any* (possibly degenerate or root-wall)
Satake $n$-tuple $\alpha_0 : \mathrm{Fin}\,n \to \mathbb{C}^\times$ and any net $\gamma_a \to
\alpha_0$ that is eventually regular and Steinberg-free, the regular Casselman–Shalika quotient
$W_0^{\mathrm{reg}}(a_l, \gamma_a) / W_0^{\mathrm{reg}}(1, \gamma_a)$ converges to
`normalizedSphericalWhittakerDom qSqrt l α₀`. -/
theorem tendsto_casselmanShalika_ratio_to_normalized {ι : Type*} {n : ℕ} (qSqrt : ℂˣ)
    (l : TauCeti.DominantWeight n) {F : Filter ι} {γ : ι → Fin n → ℂˣ} {α₀ : Fin n → ℂˣ}
    (hγ : ∀ i, Filter.Tendsto (fun a => (γ a i : ℂ)) F (nhds (α₀ i : ℂ)))
    (hreg : ∀ᶠ a in F, IsRegularSatake (γ a))
    (hsf : ∀ᶠ a in F, IsSteinbergFreeSatake (qSqrt ^ 2) (γ a)) :
    Filter.Tendsto
      (fun a =>
        unnormalizedWhittakerReg qSqrt l.1 (γ a) /
          unnormalizedWhittakerReg qSqrt (0 : Fin n → ℤ) (γ a))
      F (nhds (normalizedSphericalWhittakerDom qSqrt l α₀)) := by
  refine (tendsto_normalizedSphericalWhittakerDom qSqrt l hγ).congr' ?_
  filter_upwards [hreg, hsf] with a ha_reg ha_sf
  exact (casselmanShalika_normalized_regular qSqrt l ha_reg ha_sf).symm

/-- Continuity of the unnormalized regular Whittaker expansion across singular root walls (even on
Steinberg hyperplanes where $W_0(1) = 0$). -/
theorem tendsto_unnormalizedWhittakerReg_to_unnormalized {ι : Type*} {n : ℕ} (qSqrt : ℂˣ)
    (l : TauCeti.DominantWeight n) {F : Filter ι} {γ : ι → Fin n → ℂˣ} {α₀ : Fin n → ℂˣ}
    (hγ : ∀ i, Filter.Tendsto (fun a => (γ a i : ℂ)) F (nhds (α₀ i : ℂ)))
    (hreg : ∀ᶠ a in F, IsRegularSatake (γ a)) :
    Filter.Tendsto (fun a => unnormalizedWhittakerReg qSqrt l.1 (γ a)) F
      (nhds (unnormalizedSphericalWhittakerDom qSqrt l α₀)) := by
  set qInv : ℂ := ((qSqrt ^ (-2 : ℤ) : ℂˣ) : ℂ)
  have hgk_tendsto : Filter.Tendsto (fun a => sphericalGKNumerProd qInv (γ a)) F
      (nhds (sphericalGKNumerProd qInv α₀)) := by
    simp_rw [sphericalGKNumerProd_def]
    refine tendsto_prod_finset (posRootSet n) fun p _ => ?_
    simp_rw [gkNumerFactor_def]
    have h1 := hγ p.1
    have h2 := (hγ p.2).inv₀ (α₀ p.2).ne_zero
    exact tendsto_const_nhds.sub ((tendsto_const_nhds.mul h1).mul h2)
  have hprod := hgk_tendsto.mul (tendsto_normalizedSphericalWhittakerDom qSqrt l hγ)
  rw [← unnormalizedSphericalWhittakerDom_eq_mul_normalized] at hprod
  refine hprod.congr' ?_
  filter_upwards [hreg] with a ha_reg
  rw [casselmanShalika_unnormalized_regular qSqrt l ha_reg,
    unnormalizedSphericalWhittakerDom_eq_mul_normalized]

end ComplexContinuity

section OneSatake

/-- At the trivial Satake tuple $\alpha = 1$, `sphericalGKNumerProd qInv 1` equals
$(1 - q^{-1})^{n(n - 1)/2}$. -/
theorem sphericalGKNumerProd_one_satake {K : Type*} [Field K] (n : ℕ) (qInv : K) :
    sphericalGKNumerProd qInv (1 : Fin n → Kˣ) = (1 - qInv) ^ (n * (n - 1) / 2) := by
  rw [sphericalGKNumerProd_def]
  have hconst : ∀ p ∈ posRootSet n,
      gkNumerFactor qInv ((1 : Fin n → Kˣ) p.1) ((1 : Fin n → Kˣ) p.2) = 1 - qInv := by
    intro p _
    simp [gkNumerFactor_def]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const, card_posRootSet]

/-- At the trivial Satake tuple $\alpha = 1$, `satakeSchurPolyEval n l 1` equals the Weyl
dimension `(TauCeti.weylDimension l : K)` over any commutative ring $K$. -/
theorem satakeSchurPolyEval_one_satake {K : Type u} [CommRing K] {n : ℕ}
    (l : TauCeti.DominantWeight n) :
    satakeSchurPolyEval n l (1 : Fin n → Kˣ) = (TauCeti.weylDimension l : K) := by
  have hcard : Nat.card (TauCeti.BoundedSSYT n l.detShiftShape) = TauCeti.weylDimension l := by
    apply Nat.cast_inj (R := ℚ) |>.mp
    have hchar := TauCeti.char_rationalWeylFDRep_diagGL_one (K := ℚ) l
    rw [TauCeti.char_rationalWeylFDRep_diagonal_eq_eval_diagramSchurPoly] at hchar
    have hone_q : (∏ i : Fin n, (1 : Fin n → ℚˣ) i) = 1 := Finset.prod_const_one
    have hfun_q : (fun i : Fin n => (((1 : Fin n → ℚˣ) i : ℚˣ) : ℚ)) = fun _ => (1 : ℚ) := by
      ext i
      simp
    rw [hone_q, one_zpow, Units.val_one, one_mul, hfun_q,
      TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT] at hchar
    exact hchar
  rw [satakeSchurPolyEval_def]
  have hone : (∏ i : Fin n, (1 : Fin n → Kˣ) i) = 1 := Finset.prod_const_one
  have hfun : (fun i : Fin n => (((1 : Fin n → Kˣ) i : Kˣ) : K)) = fun _ => (1 : K) := by
    ext i
    simp
  rw [hone, one_zpow, Units.val_one, one_mul, hfun,
    TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT, hcard]

/-- **Maximally Degenerate Specialization at $\alpha = 1$**: at the trivial Satake tuple
`1 : Fin n → Kˣ`, the normalized spherical Whittaker function evaluates to
$\delta_B^{1/2}(a_l) \cdot \mathrm{weylDimension}(l)$, while the unnormalized spherical Whittaker
function acquires the Euler factor $(1 - q^{-1})^{n(n - 1)/2}$. -/
theorem normalizedSphericalWhittakerDom_one_satake {K : Type u} [Field K] {n : ℕ} (qSqrt : Kˣ)
    (l : TauCeti.DominantWeight n) :
    normalizedSphericalWhittakerDom qSqrt l (1 : Fin n → Kˣ) =
        torusHalfModulus qSqrt l.1 * (TauCeti.weylDimension l : K) ∧
      unnormalizedSphericalWhittakerDom qSqrt l (1 : Fin n → Kˣ) =
        torusHalfModulus qSqrt l.1 *
          (1 - ((qSqrt ^ (-2 : ℤ) : Kˣ) : K)) ^ (n * (n - 1) / 2) *
          (TauCeti.weylDimension l : K) := by
  refine ⟨?_, ?_⟩
  · rw [normalizedSphericalWhittakerDom_def, satakeSchurPolyEval_one_satake]
  · rw [unnormalizedSphericalWhittakerDom_def, sphericalGKNumerProd_one_satake,
      satakeSchurPolyEval_one_satake]

/-- **Root-wall pole sharpness**: whenever a Satake $n$-tuple $\alpha$ is non-regular
(`¬ IsRegularSatake α`, in particular at $\alpha = 1$ for every $n \ge 2$), the root-denominator
product of *every* individual summand `casselmanWeylTerm α lam w` vanishes, whereas
`normalizedSphericalWhittakerDom qSqrt l 1` is nonzero over every characteristic-zero field. -/
theorem prod_weylDenomFactor_eq_zero_of_not_isRegularSatake {K : Type u} [Field K] {n : ℕ}
    {α : Fin n → Kˣ} (hnot : ¬ IsRegularSatake α) (w : Equiv.Perm (Fin n)) :
    (∏ p ∈ posRootSet n, weylDenomFactor (α (w p.2)) (α (w p.1))) = 0 := by
  rw [Finset.prod_eq_zero_iff]
  rw [isRegularSatake_def, Function.Injective] at hnot
  push Not at hnot
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot
  let a : Fin n := w.symm i
  let b : Fin n := w.symm j
  have hab_ne : a ≠ b := fun h => hij_ne (w.symm.injective h)
  have hab_val : α (w a) = α (w b) := by
    simp only [a, b, Equiv.apply_symm_apply]
    exact hij_eq
  rcases lt_trichotomy a b with hlt | heq | hgt
  · refine ⟨(a, b), mem_posRootSet.mpr hlt, ?_⟩
    rw [← hab_val, weylDenomFactor_def, mul_inv_cancel₀ (α (w a)).ne_zero, sub_self]
  · exact absurd heq hab_ne
  · refine ⟨(b, a), mem_posRootSet.mpr hgt, ?_⟩
    rw [hab_val, weylDenomFactor_def, mul_inv_cancel₀ (α (w b)).ne_zero, sub_self]

/-- Nonvanishing of `normalizedSphericalWhittakerDom qSqrt l 1` over any field of characteristic
zero, witnessing removable cancellation of all root-wall poles at $\alpha = 1$. -/
theorem normalizedSphericalWhittakerDom_one_ne_zero {K : Type u} [Field K] [CharZero K] {n : ℕ}
    (qSqrt : Kˣ) (l : TauCeti.DominantWeight n) :
    normalizedSphericalWhittakerDom qSqrt l (1 : Fin n → Kˣ) ≠ 0 := by
  rw [(normalizedSphericalWhittakerDom_one_satake qSqrt l).1]
  exact mul_ne_zero (torusHalfModulus_ne_zero qSqrt l.1)
    (Nat.cast_ne_zero.mpr (TauCeti.weylDimension_pos l).ne')

end OneSatake

end SymmetryContinuityAndOne

/-! ## Section 4: Explicit Higher-Rank Closed Evaluations ($n = 2$ and $n = 3$) -/

section HigherRankEvaluations

/-- Dominant weight $(k, 0)$ of the $k$-th symmetric power representation $\mathrm{Sym}^k$ of
$\mathrm{GL}_2$. -/
def symPowerWeightTwo (k : ℕ) : TauCeti.DominantWeight 2 :=
  ⟨![(k : ℤ), 0], fun i j hij => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact le_rfl
    | ⟨0, _⟩, ⟨1, _⟩ => exact Nat.cast_nonneg k
    | ⟨1, _⟩, ⟨0, _⟩ => exact absurd (Fin.le_def.mp hij) (by norm_num)
    | ⟨1, _⟩, ⟨1, _⟩ => exact le_rfl⟩

@[scoped simp]
theorem symPowerWeightTwo_zero (k : ℕ) : (symPowerWeightTwo k).1 0 = (k : ℤ) :=
  rfl

@[scoped simp]
theorem symPowerWeightTwo_one (k : ℕ) : (symPowerWeightTwo k).1 1 = 0 :=
  rfl

private theorem prod_sub_fin_two_poly {R : Type*} [CommRing R] (a : Fin 2 → R) :
    (∏ i : Fin 2, ∏ j ∈ Ioi i, (a i - a j)) = a 0 - a 1 := by
  have h0 : Ioi (0 : Fin 2) = {1} := by decide
  have h1 : Ioi (1 : Fin 2) = ∅ := by decide
  rw [Fin.prod_univ_two, h0, h1, Finset.prod_singleton, Finset.prod_empty, mul_one]

private theorem geom_sum_two_mul_sub {R : Type*} [CommRing R] (x y : R) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), x ^ j * y ^ (k - j)) * (x - y) =
      x ^ (k + 1) - y ^ (k + 1) := by
  induction k with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsplit : (∑ x_1 ∈ Finset.range (m + 1), x ^ x_1 * y ^ (m + 1 - x_1)) =
        (∑ j ∈ Finset.range (m + 1), x ^ j * y ^ (m - j)) * y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < m + 1 := Finset.mem_range.mp hj
      have hsub : m + 1 - j = (m - j) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hsplit, Nat.sub_self, pow_zero, mul_one, add_mul, mul_assoc, mul_comm y (x - y),
      ← mul_assoc, ih]
    ring

/-- The two-variable Schur polynomial of `symPowerWeightTwo k` is the complete homogeneous
polynomial $\sum_{j=0}^k X_0^j X_1^{k - j}$. -/
theorem diagramSchurPoly_symPowerWeightTwo {K : Type u} [CommRing K] (k : ℕ) :
    TauCeti.diagramSchurPoly 2 K (symPowerWeightTwo k).detShiftShape =
      ∑ j ∈ Finset.range (k + 1),
        (X 0 : MvPolynomial (Fin 2) K) ^ j * (X 1 : MvPolynomial (Fin 2) K) ^ (k - j) := by
  have hz : TauCeti.diagramSchurPoly 2 ℤ (symPowerWeightTwo k).detShiftShape =
      ∑ j ∈ Finset.range (k + 1),
        (X 0 : MvPolynomial (Fin 2) ℤ) ^ j * (X 1 : MvPolynomial (Fin 2) ℤ) ^ (k - j) := by
    refine TauCeti.bialternantQuotient_unique ?_
    rw [TauCeti.diagramSchurPoly_mul_alternant 2 (symPowerWeightTwo k).detShiftShape
        (symPowerWeightTwo k).colLen_zero_detShiftShape_le,
      TauCeti.alternant_staircase_eq_prod_sub,
      prod_sub_fin_two_poly (fun i : Fin 2 => (X i : MvPolynomial (Fin 2) ℤ)),
      geom_sum_two_mul_sub, TauCeti.alternant_def, Matrix.det_fin_two]
    have hdet : (symPowerWeightTwo k).detShift = 0 := by
      rw [TauCeti.DominantWeight.detShift_succ]
      rfl
    have hb0 : (symPowerWeightTwo k).detShiftShape.betaNumber 2 ((0 : Fin 2) : ℕ) = k + 1 := by
      rw [YoungDiagram.betaNumber_def, TauCeti.DominantWeight.rowLen_detShiftShape, hdet]
      simp [symPowerWeightTwo]
    have hb1 : (symPowerWeightTwo k).detShiftShape.betaNumber 2 ((1 : Fin 2) : ℕ) = 0 := by
      rw [YoungDiagram.betaNumber_def, TauCeti.DominantWeight.rowLen_detShiftShape, hdet]
      simp [symPowerWeightTwo]
    simp only [Matrix.of_apply, hb0, hb1, pow_zero]
    ring
  have hmap := congrArg (MvPolynomial.map (Int.castRingHom K)) hz
  rw [TauCeti.map_diagramSchurPoly] at hmap
  rw [hmap, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- **Closed Rank-$2$ Symmetric-Power Formula**: for every $k \in \mathbb{N}$ and *every* (regular
or degenerate) Satake pair $\alpha : \mathrm{Fin}\,2 \to K^\times$,
$W_0^{\mathrm{norm}}(a_{(k, 0)}, \alpha)$ equals
$(q^{1/2})^{-k} \sum_{j=0}^k \alpha_0^j \alpha_1^{k-j}$. -/
theorem normalizedSphericalWhittakerDom_symPowerWeightTwo {K : Type u} [CommRing K]
    (qSqrt : Kˣ) (k : ℕ) (α : Fin 2 → Kˣ) :
    normalizedSphericalWhittakerDom qSqrt (symPowerWeightTwo k) α =
      ((qSqrt ^ (-(k : ℤ)) : Kˣ) : K) *
        ∑ j ∈ Finset.range (k + 1), (α 0 : K) ^ j * (α 1 : K) ^ (k - j) := by
  have hb : torusHalfModulus qSqrt (symPowerWeightTwo k).1 =
      ((qSqrt ^ (-(k : ℤ)) : Kˣ) : K) := by
    rw [torusHalfModulus_def, Fin.prod_univ_two, symPowerWeightTwo_zero, symPowerWeightTwo_one]
    simp
  have hdet : (symPowerWeightTwo k).detShift = 0 := by
    rw [TauCeti.DominantWeight.detShift_succ]
    rfl
  rw [normalizedSphericalWhittakerDom_def, hb, satakeSchurPolyEval_def, hdet, zpow_zero,
    Units.val_one, one_mul, diagramSchurPoly_symPowerWeightTwo, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- Dominant weight $(1, 0, 0)$ of the standard $3$-dimensional representation of
$\mathrm{GL}_3$. -/
def stdWeightThree : TauCeti.DominantWeight 3 :=
  ⟨![1, 0, 0], fun i j hij => by
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => exact le_rfl
    | ⟨0, _⟩, ⟨1, _⟩ => norm_num
    | ⟨0, _⟩, ⟨2, _⟩ => norm_num
    | ⟨1, _⟩, ⟨0, _⟩ => exact absurd (Fin.le_def.mp hij) (by norm_num)
    | ⟨1, _⟩, ⟨1, _⟩ => exact le_rfl
    | ⟨1, _⟩, ⟨2, _⟩ => exact le_rfl
    | ⟨2, _⟩, ⟨0, _⟩ => exact absurd (Fin.le_def.mp hij) (by norm_num)
    | ⟨2, _⟩, ⟨1, _⟩ => exact absurd (Fin.le_def.mp hij) (by norm_num)
    | ⟨2, _⟩, ⟨2, _⟩ => exact le_rfl⟩

private theorem prod_sub_fin_three_poly {R : Type*} [CommRing R] (a : Fin 3 → R) :
    (∏ i : Fin 3, ∏ j ∈ Ioi i, (a i - a j)) =
      (a 0 - a 1) * (a 0 - a 2) * (a 1 - a 2) := by
  have h0 : Ioi (0 : Fin 3) = {1, 2} := by decide
  have h1 : Ioi (1 : Fin 3) = {2} := by decide
  have h2 : Ioi (2 : Fin 3) = ∅ := by decide
  have h12 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  rw [Fin.prod_univ_three, h0, h1, h2, Finset.prod_insert h12, Finset.prod_singleton,
    Finset.prod_singleton, Finset.prod_empty, mul_one, mul_assoc]

/-- The three-variable Schur polynomial of `stdWeightThree` is $X_0 + X_1 + X_2$. -/
theorem diagramSchurPoly_stdWeightThree {K : Type u} [CommRing K] :
    TauCeti.diagramSchurPoly 3 K stdWeightThree.detShiftShape =
      (X 0 : MvPolynomial (Fin 3) K) + X 1 + X 2 := by
  have hz : TauCeti.diagramSchurPoly 3 ℤ stdWeightThree.detShiftShape =
      (X 0 : MvPolynomial (Fin 3) ℤ) + X 1 + X 2 := by
    refine TauCeti.bialternantQuotient_unique ?_
    rw [TauCeti.diagramSchurPoly_mul_alternant 3 stdWeightThree.detShiftShape
        stdWeightThree.colLen_zero_detShiftShape_le,
      TauCeti.alternant_staircase_eq_prod_sub,
      prod_sub_fin_three_poly (fun i : Fin 3 => (X i : MvPolynomial (Fin 3) ℤ)),
      TauCeti.alternant_def, Matrix.det_fin_three]
    have hdet : stdWeightThree.detShift = 0 := by
      rw [TauCeti.DominantWeight.detShift_succ]
      rfl
    have hb0 : stdWeightThree.detShiftShape.betaNumber 3 ((0 : Fin 3) : ℕ) = 3 := by
      rw [YoungDiagram.betaNumber_def, TauCeti.DominantWeight.rowLen_detShiftShape, hdet]
      simp [stdWeightThree]
    have hb1 : stdWeightThree.detShiftShape.betaNumber 3 ((1 : Fin 3) : ℕ) = 1 := by
      rw [YoungDiagram.betaNumber_def, TauCeti.DominantWeight.rowLen_detShiftShape, hdet]
      simp [stdWeightThree]
    have hb2 : stdWeightThree.detShiftShape.betaNumber 3 ((2 : Fin 3) : ℕ) = 0 := by
      rw [YoungDiagram.betaNumber_def, TauCeti.DominantWeight.rowLen_detShiftShape, hdet]
      simp [stdWeightThree]
    simp only [Matrix.of_apply, hb0, hb1, hb2, pow_one, pow_zero]
    ring
  have hmap := congrArg (MvPolynomial.map (Int.castRingHom K)) hz
  rw [TauCeti.map_diagramSchurPoly] at hmap
  simpa using hmap

/-- **Closed Rank-$3$ Standard-Weight Formula**: for *every* (regular or degenerate) Satake triple
$\alpha : \mathrm{Fin}\,3 \to K^\times$, `normalizedSphericalWhittakerDom` at the standard weight
$(1, 0, 0)$ evaluates to $\delta_B^{1/2}(a_{(1,0,0)}) \cdot (\alpha_0 + \alpha_1 + \alpha_2) =
(q^{1/2})^{-2} (\alpha_0 + \alpha_1 + \alpha_2)$. -/
theorem normalizedSphericalWhittakerDom_stdWeightThree {K : Type u} [CommRing K]
    (qSqrt : Kˣ) (α : Fin 3 → Kˣ) :
    normalizedSphericalWhittakerDom qSqrt stdWeightThree α =
        torusHalfModulus qSqrt stdWeightThree.1 *
          ((α 0 : K) + (α 1 : K) + (α 2 : K)) ∧
      torusHalfModulus qSqrt stdWeightThree.1 = ((qSqrt ^ (-2 : ℤ) : Kˣ) : K) := by
  have hdet : stdWeightThree.detShift = 0 := by
    rw [TauCeti.DominantWeight.detShift_succ]
    rfl
  have hschur : satakeSchurPolyEval 3 stdWeightThree α =
      (α 0 : K) + (α 1 : K) + (α 2 : K) := by
    rw [satakeSchurPolyEval_def, hdet, zpow_zero, Units.val_one, one_mul,
      diagramSchurPoly_stdWeightThree, map_add, map_add, eval_X, eval_X, eval_X]
  have hb : torusHalfModulus qSqrt stdWeightThree.1 = ((qSqrt ^ (-2 : ℤ) : Kˣ) : K) := by
    rw [torusHalfModulus_def, Fin.prod_univ_three]
    have h0 : stdWeightThree.1 0 = 1 := rfl
    have h1 : stdWeightThree.1 1 = 0 := rfl
    have h2 : stdWeightThree.1 2 = 0 := rfl
    rw [h0, h1, h2]
    norm_num
  exact ⟨by rw [normalizedSphericalWhittakerDom_def, hschur], hb⟩

end HigherRankEvaluations

end RepresentationTheory.PadicGroups

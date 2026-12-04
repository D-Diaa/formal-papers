module

public import PaperLib.Combinatorics.SymmetricFunction.DoubleGrothendieck.Basic
public import PaperLib.Combinatorics.SymmetricFunction.DoubleGrothendieck.Demazure

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Left $\beta$-Demazure Operators on Localized Grothendieck Algebras

Adjacent secondary-variable swap automorphisms and left $\beta$-Demazure operators on the
localized Grothendieck coefficient algebras and polynomial rings over an arbitrary commutative
ring $R$:

* **Adjacent variable-swap automorphisms**: involutive ring automorphisms `swapTSingleEquiv`,
  `swapTCoeffEquiv`, and `swapYCoeffEquiv` on $\mathcal{A}_R$ and $\mathcal{B}_R$, together with
  their coefficientwise extensions `swapTSinglePolyEquiv`, `swapTPolyEquiv`, and `swapYPolyEquiv`
  to $\mathcal{A}_R[x]$ and $\mathcal{B}_R[x]$, and compatibility with canonical inclusions,
  symmetries, and $\beta = 0$ specializations.
* **Left $\beta$-Demazure operators**: unique linear operators `leftDemazureSingle` ($\varpi_i$ on
  $\mathcal{A}_R$), `leftDemazureT` ($\varpi_i$ on $\mathcal{B}_R$), and `leftDemazureY`
  ($\varphi_i$ on $\mathcal{B}_R$), together with their coefficientwise extensions
  `leftDemazureSinglePoly`, `leftDemazureTPoly`, and `leftDemazureYPoly` on $x$-polynomials,
  invariance of outputs under simple reflections, $\beta = 0$ specializations, cleared-denominator
  Leibniz laws, invariant-factor linearity, commutation with right $\beta$-Demazure operators
  $\pi_j$ and $\pi_w$, and evaluation on formal group differences $x_a \ominus_\beta t_i$.

## Main declarations

* `PaperLib.Combinatorics.DoubleGrothendieck.swapTSingleEquiv`,
  `PaperLib.Combinatorics.DoubleGrothendieck.swapTSinglePolyEquiv`,
  `PaperLib.Combinatorics.DoubleGrothendieck.swapTCoeffEquiv`,
  `PaperLib.Combinatorics.DoubleGrothendieck.swapTPolyEquiv`,
  `PaperLib.Combinatorics.DoubleGrothendieck.swapYCoeffEquiv`,
  `PaperLib.Combinatorics.DoubleGrothendieck.swapYPolyEquiv`.
* `PaperLib.Combinatorics.DoubleGrothendieck.leftDemazureSingle`,
  `PaperLib.Combinatorics.DoubleGrothendieck.leftDemazureSinglePoly`,
  `PaperLib.Combinatorics.DoubleGrothendieck.leftDemazureT`,
  `PaperLib.Combinatorics.DoubleGrothendieck.leftDemazureTPoly`,
  `PaperLib.Combinatorics.DoubleGrothendieck.leftDemazureY`,
  `PaperLib.Combinatorics.DoubleGrothendieck.leftDemazureYPoly`.
* `PaperLib.Combinatorics.DoubleGrothendieck.mul_leftDemazureSingle`,
  `PaperLib.Combinatorics.DoubleGrothendieck.mul_leftDemazureSinglePoly`,
  `PaperLib.Combinatorics.DoubleGrothendieck.mul_leftDemazureT`,
  `PaperLib.Combinatorics.DoubleGrothendieck.mul_leftDemazureTPoly`,
  `PaperLib.Combinatorics.DoubleGrothendieck.mul_leftDemazureY`,
  `PaperLib.Combinatorics.DoubleGrothendieck.mul_leftDemazureYPoly`.
* `PaperLib.Combinatorics.DoubleGrothendieck.mul_leftDemazureSinglePoly_mul`,
  `PaperLib.Combinatorics.DoubleGrothendieck.mul_leftDemazureTPoly_mul`,
  `PaperLib.Combinatorics.DoubleGrothendieck.mul_leftDemazureTPoly_C_mul`,
  `PaperLib.Combinatorics.DoubleGrothendieck.mul_leftDemazureYPoly_mul`,
  `PaperLib.Combinatorics.DoubleGrothendieck.leftDemazureSinglePoly_mul_of_swap_eq`,
  `PaperLib.Combinatorics.DoubleGrothendieck.leftDemazureTPoly_mul_of_swap_eq`,
  `PaperLib.Combinatorics.DoubleGrothendieck.leftDemazureTPoly_inrSinglePolyHom_mul`,
  `PaperLib.Combinatorics.DoubleGrothendieck.leftDemazureYPoly_mul_of_swap_eq`,
  `PaperLib.Combinatorics.DoubleGrothendieck.leftDemazureYPoly_mul_inlSinglePolyHom`.
* `PaperLib.Combinatorics.DoubleGrothendieck.betaDemazure_leftDemazureSinglePoly`,
  `PaperLib.Combinatorics.DoubleGrothendieck.betaDemazurePerm_leftDemazureSinglePoly`,
  `PaperLib.Combinatorics.DoubleGrothendieck.betaDemazure_leftDemazureTPoly`,
  `PaperLib.Combinatorics.DoubleGrothendieck.betaDemazure_leftDemazureYPoly`,
  `PaperLib.Combinatorics.DoubleGrothendieck.leftDemazureSinglePoly_xSubTSingle_self`,
  `PaperLib.Combinatorics.DoubleGrothendieck.leftDemazureSinglePoly_xSubTSingle_mul_of_swap_eq`.

## References

* M. Demazure, *Désingularisation des variétés de Schubert généralisées*, Ann. Sci. Éc. Norm.
  Supér. (4) **7** (1974), no. 1, 53–88, DOI: `10.24033/asens.1261`.
* W. Fulton and A. Lascoux, *A Pieri formula in the Grothendieck ring of a flag bundle*, Duke
  Math. J. **76** (1994), no. 3, 711–729, DOI: `10.1215/s0012-7094-94-07627-8`.
* A. Björner and F. Brenti, *Combinatorics of Coxeter Groups*, Springer, 2005,
  DOI: `10.1007/3-540-27596-7`.
* A. S. Buch, A. Kresch, M. Shimozono, H. Tamvakis, and A. Yong, *Stable Grothendieck
  polynomials and K-theoretic factor sequences*, Math. Ann. **340** (2007), no. 2, 359–382,
  DOI: `10.1007/s00208-007-0155-6`.
* D. Anderson and W. Fulton, *Equivariant Cohomology in Algebraic Geometry*, Cambridge University
  Press, 2023, DOI: `10.1017/9781009349994`.
-/

public section

namespace PaperLib.Combinatorics.DoubleGrothendieck

open Combinatorics.DoubleSchubert

/-! ### Section 1: Adjacent variable-swap automorphisms on localized and polynomial rings -/

section SwapAutomorphisms

section SubmonoidInvariance

variable (R : Type*) [CommRing R]

/-- Swapping $t_i \leftrightarrow t_{i+1}$ preserves `grothSingleSubmonoid R`. -/
theorem map_grothSingleSubmonoid_swap (i : ℕ) :
    (grothSingleSubmonoid R).map
      (MvPolynomial.renameEquiv (Polynomial R) (Equiv.swap i (i + 1))).toRingEquiv.toMonoidHom =
      grothSingleSubmonoid R := by
  refine le_antisymm
    (Submonoid.map_le_iff_le_comap.mpr (grothSingleSubmonoid_le_iff.mpr fun j ↦ ?_))
    (grothSingleSubmonoid_le_iff.mpr fun j ↦ ?_)
  · simpa [Submonoid.mem_comap, map_add, map_mul] using
      one_add_beta_mul_X_mem_grothSingleSubmonoid (R := R) (Equiv.swap i (i + 1) j)
  · exact ⟨1 + MvPolynomial.C Polynomial.X * MvPolynomial.X (Equiv.swap i (i + 1) j),
      one_add_beta_mul_X_mem_grothSingleSubmonoid (Equiv.swap i (i + 1) j),
      by simp [map_add, map_mul]⟩

/-- Swapping $t_i \leftrightarrow t_{i+1}$ while fixing $y_k$ preserves `grothDoubleSubmonoid R`. -/
theorem map_grothDoubleSubmonoid_swapT (i : ℕ) :
    (grothDoubleSubmonoid R).map
      (MvPolynomial.renameEquiv (Polynomial R)
        (Equiv.swap (Sum.inl i) (Sum.inl (i + 1)))).toRingEquiv.toMonoidHom =
      grothDoubleSubmonoid R := by
  have hinr (k : ℕ) : Equiv.swap (Sum.inl i) (Sum.inl (i + 1)) (Sum.inr k) = Sum.inr k :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  refine le_antisymm
    (Submonoid.map_le_iff_le_comap.mpr (grothDoubleSubmonoid_le_iff.mpr ⟨fun j ↦ ?_, fun k ↦ ?_⟩))
    (grothDoubleSubmonoid_le_iff.mpr ⟨fun j ↦ ?_, fun k ↦ ?_⟩)
  · simpa [Submonoid.mem_comap, map_add, map_mul, Sum.inl_injective.swap_apply] using
      one_add_beta_mul_X_inl_mem_grothDoubleSubmonoid (R := R) (Equiv.swap i (i + 1) j)
  · simpa [Submonoid.mem_comap, map_add, map_mul, hinr] using
      one_add_beta_mul_X_inr_mem_grothDoubleSubmonoid (R := R) k
  · exact ⟨1 + MvPolynomial.C Polynomial.X * MvPolynomial.X (Sum.inl (Equiv.swap i (i + 1) j)),
      one_add_beta_mul_X_inl_mem_grothDoubleSubmonoid (Equiv.swap i (i + 1) j),
      by simp [map_add, map_mul, Sum.inl_injective.swap_apply]⟩
  · exact ⟨1 + MvPolynomial.C Polynomial.X * MvPolynomial.X (Sum.inr k),
      one_add_beta_mul_X_inr_mem_grothDoubleSubmonoid k, by simp [map_add, map_mul, hinr]⟩

/-- Swapping $y_i \leftrightarrow y_{i+1}$ while fixing $t_k$ preserves `grothDoubleSubmonoid R`. -/
theorem map_grothDoubleSubmonoid_swapY (i : ℕ) :
    (grothDoubleSubmonoid R).map
      (MvPolynomial.renameEquiv (Polynomial R)
        (Equiv.swap (Sum.inr i) (Sum.inr (i + 1)))).toRingEquiv.toMonoidHom =
      grothDoubleSubmonoid R := by
  have hinl (j : ℕ) : Equiv.swap (Sum.inr i) (Sum.inr (i + 1)) (Sum.inl j) = Sum.inl j :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  refine le_antisymm
    (Submonoid.map_le_iff_le_comap.mpr (grothDoubleSubmonoid_le_iff.mpr ⟨fun j ↦ ?_, fun k ↦ ?_⟩))
    (grothDoubleSubmonoid_le_iff.mpr ⟨fun j ↦ ?_, fun k ↦ ?_⟩)
  · simpa [Submonoid.mem_comap, map_add, map_mul, hinl] using
      one_add_beta_mul_X_inl_mem_grothDoubleSubmonoid (R := R) j
  · simpa [Submonoid.mem_comap, map_add, map_mul, Sum.inr_injective.swap_apply] using
      one_add_beta_mul_X_inr_mem_grothDoubleSubmonoid (R := R) (Equiv.swap i (i + 1) k)
  · exact ⟨1 + MvPolynomial.C Polynomial.X * MvPolynomial.X (Sum.inl j),
      one_add_beta_mul_X_inl_mem_grothDoubleSubmonoid j, by simp [map_add, map_mul, hinl]⟩
  · exact ⟨1 + MvPolynomial.C Polynomial.X * MvPolynomial.X (Sum.inr (Equiv.swap i (i + 1) k)),
      one_add_beta_mul_X_inr_mem_grothDoubleSubmonoid (Equiv.swap i (i + 1) k),
      by simp [map_add, map_mul, Sum.inr_injective.swap_apply]⟩

/-- Involutive adjacent swap automorphism $s_i^t : \mathcal{A}_R \simeq_{+\ast} \mathcal{A}_R$
exchanging $t_i \leftrightarrow t_{i+1}$ and fixing $\beta$ and $t_k$ ($k \neq i, i + 1$). -/
@[expose] noncomputable def swapTSingleEquiv (i : ℕ) :
    DoubleGrothSingleCoeff R ≃+* DoubleGrothSingleCoeff R :=
  IsLocalization.ringEquivOfRingEquiv (DoubleGrothSingleCoeff R) (DoubleGrothSingleCoeff R)
    (MvPolynomial.renameEquiv (Polynomial R) (Equiv.swap i (i + 1))).toRingEquiv
    (map_grothSingleSubmonoid_swap R i)
lemma swapTSingleEquiv_def (i : ℕ) :
    swapTSingleEquiv R i =
      IsLocalization.ringEquivOfRingEquiv (DoubleGrothSingleCoeff R) (DoubleGrothSingleCoeff R)
        (MvPolynomial.renameEquiv (Polynomial R) (Equiv.swap i (i + 1))).toRingEquiv
        (map_grothSingleSubmonoid_swap R i) := rfl
/-- Coefficientwise adjacent $t$-swap automorphism
$s_i^t : \mathcal{A}_R[x] \simeq_{+\ast} \mathcal{A}_R[x]$. -/
@[expose] noncomputable def swapTSinglePolyEquiv (i : ℕ) :
    DoubleGrothSinglePoly R ≃+* DoubleGrothSinglePoly R :=
  MvPolynomial.mapEquiv ℕ (swapTSingleEquiv R i)
lemma swapTSinglePolyEquiv_def (i : ℕ) :
    swapTSinglePolyEquiv R i = MvPolynomial.mapEquiv ℕ (swapTSingleEquiv R i) := rfl
/-- Involutive adjacent $t$-swap automorphism $s_i^t : \mathcal{B}_R \simeq_{+\ast} \mathcal{B}_R$
exchanging $t_i \leftrightarrow t_{i+1}$ and fixing $\beta$ and all $y_k$. -/
@[expose] noncomputable def swapTCoeffEquiv (i : ℕ) : DoubleGrothCoeff R ≃+* DoubleGrothCoeff R :=
  IsLocalization.ringEquivOfRingEquiv (DoubleGrothCoeff R) (DoubleGrothCoeff R)
    (MvPolynomial.renameEquiv (Polynomial R)
      (Equiv.swap (Sum.inl i) (Sum.inl (i + 1)))).toRingEquiv (map_grothDoubleSubmonoid_swapT R i)
lemma swapTCoeffEquiv_def (i : ℕ) :
    swapTCoeffEquiv R i =
      IsLocalization.ringEquivOfRingEquiv (DoubleGrothCoeff R) (DoubleGrothCoeff R)
        (MvPolynomial.renameEquiv (Polynomial R)
          (Equiv.swap (Sum.inl i) (Sum.inl (i + 1)))).toRingEquiv
        (map_grothDoubleSubmonoid_swapT R i) := rfl
/-- Coefficientwise adjacent $t$-swap automorphism
$s_i^t : \mathcal{B}_R[x] \simeq_{+\ast} \mathcal{B}_R[x]$. -/
@[expose] noncomputable def swapTPolyEquiv (i : ℕ) : DoubleGrothPoly R ≃+* DoubleGrothPoly R :=
  MvPolynomial.mapEquiv ℕ (swapTCoeffEquiv R i)
lemma swapTPolyEquiv_def (i : ℕ) :
    swapTPolyEquiv R i = MvPolynomial.mapEquiv ℕ (swapTCoeffEquiv R i) := rfl
/-- Involutive adjacent $y$-swap automorphism $s_i^y : \mathcal{B}_R \simeq_{+\ast} \mathcal{B}_R$
exchanging $y_i \leftrightarrow y_{i+1}$ and fixing $\beta$ and all $t_k$. -/
@[expose] noncomputable def swapYCoeffEquiv (i : ℕ) : DoubleGrothCoeff R ≃+* DoubleGrothCoeff R :=
  IsLocalization.ringEquivOfRingEquiv (DoubleGrothCoeff R) (DoubleGrothCoeff R)
    (MvPolynomial.renameEquiv (Polynomial R)
      (Equiv.swap (Sum.inr i) (Sum.inr (i + 1)))).toRingEquiv (map_grothDoubleSubmonoid_swapY R i)
lemma swapYCoeffEquiv_def (i : ℕ) :
    swapYCoeffEquiv R i =
      IsLocalization.ringEquivOfRingEquiv (DoubleGrothCoeff R) (DoubleGrothCoeff R)
        (MvPolynomial.renameEquiv (Polynomial R)
          (Equiv.swap (Sum.inr i) (Sum.inr (i + 1)))).toRingEquiv
        (map_grothDoubleSubmonoid_swapY R i) := rfl
/-- Coefficientwise adjacent $y$-swap automorphism
$s_i^y : \mathcal{B}_R[x] \simeq_{+\ast} \mathcal{B}_R[x]$. -/
@[expose] noncomputable def swapYPolyEquiv (i : ℕ) : DoubleGrothPoly R ≃+* DoubleGrothPoly R :=
  MvPolynomial.mapEquiv ℕ (swapYCoeffEquiv R i)
lemma swapYPolyEquiv_def (i : ℕ) :
    swapYPolyEquiv R i = MvPolynomial.mapEquiv ℕ (swapYCoeffEquiv R i) := rfl
end SubmonoidInvariance
section SwapSimpAndCompat

variable {R : Type*} [CommRing R]

private lemma algebraMap_R_grothSingle_eq (r : R) :
    algebraMap R (DoubleGrothSingleCoeff R) r =
      algebraMap (GrothSinglePreCoeff R) (DoubleGrothSingleCoeff R)
        (MvPolynomial.C (Polynomial.C r)) := rfl
private lemma algebraMap_R_grothDouble_eq (r : R) :
    algebraMap R (DoubleGrothCoeff R) r =
      algebraMap (GrothDoublePreCoeff R) (DoubleGrothCoeff R)
        (MvPolynomial.C (Polynomial.C r)) := rfl

/-! #### `swapTSingleEquiv` and `swapTSinglePolyEquiv` -/

@[simp, grind =] theorem swapTSingleEquiv_algebraMap_pre (i : ℕ) (p : GrothSinglePreCoeff R) :
    swapTSingleEquiv R i (algebraMap (GrothSinglePreCoeff R) (DoubleGrothSingleCoeff R) p) =
      algebraMap (GrothSinglePreCoeff R) (DoubleGrothSingleCoeff R)
        (MvPolynomial.rename (Equiv.swap i (i + 1)) p) := by
  rw [swapTSingleEquiv_def, IsLocalization.ringEquivOfRingEquiv_eq]; rfl
@[simp, grind =] theorem swapTSingleEquiv_algebraMap_R (i : ℕ) (r : R) :
    swapTSingleEquiv R i (algebraMap R (DoubleGrothSingleCoeff R) r) =
      algebraMap R (DoubleGrothSingleCoeff R) r := by
  rw [algebraMap_R_grothSingle_eq, swapTSingleEquiv_algebraMap_pre, MvPolynomial.rename_C]
@[simp, grind =] theorem swapTSingleEquiv_betaSingle (i : ℕ) :
    swapTSingleEquiv R i (betaSingle R) = betaSingle R := by
  rw [betaSingle_def, swapTSingleEquiv_algebraMap_pre, MvPolynomial.rename_C]
/-- Action of `swapTSingleEquiv R i` on any secondary variable `tSingle R j`. -/
theorem swapTSingleEquiv_tSingle (i j : ℕ) :
    swapTSingleEquiv R i (tSingle R j) = tSingle R (Equiv.swap i (i + 1) j) := by
  rw [tSingle_def, tSingle_def, swapTSingleEquiv_algebraMap_pre, MvPolynomial.rename_X]
@[simp, grind =] theorem swapTSingleEquiv_tSingle_self (i : ℕ) :
    swapTSingleEquiv R i (tSingle R i) = tSingle R (i + 1) := by
  rw [swapTSingleEquiv_tSingle, Equiv.swap_apply_left]
@[simp, grind =] theorem swapTSingleEquiv_tSingle_succ (i : ℕ) :
    swapTSingleEquiv R i (tSingle R (i + 1)) = tSingle R i := by
  rw [swapTSingleEquiv_tSingle, Equiv.swap_apply_right]
/-- `swapTSingleEquiv R i` fixes `tSingle R k` for $k \notin \{i, i + 1\}$. -/
theorem swapTSingleEquiv_tSingle_of_ne {i k : ℕ} (hki : k ≠ i) (hk1 : k ≠ i + 1) :
    swapTSingleEquiv R i (tSingle R k) = tSingle R k := by
  rw [swapTSingleEquiv_tSingle, Equiv.swap_apply_of_ne_of_ne hki hk1]
@[simp, grind =] theorem swapTSingleEquiv_tSubTSingle (i a b : ℕ) :
    swapTSingleEquiv R i (tSubTSingle R a b) =
      tSubTSingle R (Equiv.swap i (i + 1) a) (Equiv.swap i (i + 1) b) := by
  rw [tSubTSingle_def, tSubTSingle_def]
  simpa [swapTSingleEquiv_tSingle] using
    map_fglSub (swapTSingleEquiv R i).toRingHom (betaSingle R) (tSingle R a) (tSingle R b)
      (isUnit_one_add_beta_mul_tSingle R b)

/-- `swapTSingleEquiv R i` is an involution on `DoubleGrothSingleCoeff R`. -/
theorem swapTSingleEquiv_involutive (i : ℕ) : Function.Involutive (swapTSingleEquiv R i) := fun c ↦
  DFunLike.congr_fun (doubleGrothSingleCoeff_ringHom_ext
    (f := (swapTSingleEquiv R i).toRingHom.comp (swapTSingleEquiv R i).toRingHom) (g := .id _)
    (by simp) (by simp) (fun j ↦ by simp [swapTSingleEquiv_tSingle])) c
@[simp, grind =] theorem swapTSingleEquiv_apply_apply (i : ℕ) (c : DoubleGrothSingleCoeff R) :
    swapTSingleEquiv R i (swapTSingleEquiv R i c) = c := swapTSingleEquiv_involutive i c
@[simp, grind =] theorem swapTSingleEquiv_symm (i : ℕ) :
    (swapTSingleEquiv R i).symm = swapTSingleEquiv R i :=
  RingEquiv.ext fun c ↦ (swapTSingleEquiv R i).symm_apply_eq.mpr (by simp)
/-- Pointwise evaluation of `swapTSinglePolyEquiv` as `MvPolynomial.map`. -/
theorem swapTSinglePolyEquiv_apply (i : ℕ) (f : DoubleGrothSinglePoly R) :
    swapTSinglePolyEquiv R i f = MvPolynomial.map (swapTSingleEquiv R i) f := rfl
@[simp, grind =] theorem coeff_swapTSinglePolyEquiv (i : ℕ) (f : DoubleGrothSinglePoly R)
    (m : ℕ →₀ ℕ) : (swapTSinglePolyEquiv R i f).coeff m = swapTSingleEquiv R i (f.coeff m) :=
  MvPolynomial.coeff_map _ _ _
@[simp, grind =] theorem swapTSinglePolyEquiv_C (i : ℕ) (c : DoubleGrothSingleCoeff R) :
    swapTSinglePolyEquiv R i (MvPolynomial.C c) = MvPolynomial.C (swapTSingleEquiv R i c) :=
  MvPolynomial.map_C _ _
@[simp, grind =] theorem swapTSinglePolyEquiv_X (i a : ℕ) :
    swapTSinglePolyEquiv R i (MvPolynomial.X a) = MvPolynomial.X a := MvPolynomial.map_X _ _
/-- `swapTSinglePolyEquiv` fixes scalars from `R`. -/
@[grind =] theorem swapTSinglePolyEquiv_algebraMap_R (i : ℕ) (r : R) :
    swapTSinglePolyEquiv R i (algebraMap R (DoubleGrothSinglePoly R) r) =
      algebraMap R (DoubleGrothSinglePoly R) r := by
  rw [MvPolynomial.algebraMap_apply, swapTSinglePolyEquiv_C, swapTSingleEquiv_algebraMap_R,
    ← MvPolynomial.algebraMap_apply]
@[simp, grind =] theorem swapTSinglePolyEquiv_betaSinglePoly (i : ℕ) :
    swapTSinglePolyEquiv R i (betaSinglePoly R) = betaSinglePoly R := by simp [betaSinglePoly_def]
@[simp, grind =] theorem swapTSinglePolyEquiv_xSinglePoly (i a : ℕ) :
    swapTSinglePolyEquiv R i (xSinglePoly R a) = xSinglePoly R a := by simp [xSinglePoly_def]
/-- Action of `swapTSinglePolyEquiv R i` on `tSinglePoly R j`. -/
theorem swapTSinglePolyEquiv_tSinglePoly (i j : ℕ) :
    swapTSinglePolyEquiv R i (tSinglePoly R j) = tSinglePoly R (Equiv.swap i (i + 1) j) := by
  simp [tSinglePoly_def, swapTSingleEquiv_tSingle]
@[simp, grind =] theorem swapTSinglePolyEquiv_tSinglePoly_self (i : ℕ) :
    swapTSinglePolyEquiv R i (tSinglePoly R i) = tSinglePoly R (i + 1) := by
  rw [swapTSinglePolyEquiv_tSinglePoly, Equiv.swap_apply_left]
@[simp, grind =] theorem swapTSinglePolyEquiv_tSinglePoly_succ (i : ℕ) :
    swapTSinglePolyEquiv R i (tSinglePoly R (i + 1)) = tSinglePoly R i := by
  rw [swapTSinglePolyEquiv_tSinglePoly, Equiv.swap_apply_right]
/-- `swapTSinglePolyEquiv R i` fixes `tSinglePoly R k` for $k \notin \{i, i + 1\}$. -/
theorem swapTSinglePolyEquiv_tSinglePoly_of_ne {i k : ℕ} (hki : k ≠ i) (hk1 : k ≠ i + 1) :
    swapTSinglePolyEquiv R i (tSinglePoly R k) = tSinglePoly R k := by
  rw [swapTSinglePolyEquiv_tSinglePoly, Equiv.swap_apply_of_ne_of_ne hki hk1]
/-- Action of `swapTSinglePolyEquiv R i` on `xSubTSingle R a j`. -/
theorem swapTSinglePolyEquiv_xSubTSingle (i a j : ℕ) :
    swapTSinglePolyEquiv R i (xSubTSingle R a j) = xSubTSingle R a (Equiv.swap i (i + 1) j) := by
  rw [xSubTSingle_def, xSubTSingle_def]
  simpa [swapTSinglePolyEquiv_tSinglePoly] using
    map_fglSub (swapTSinglePolyEquiv R i).toRingHom (betaSinglePoly R) (xSinglePoly R a)
      (tSinglePoly R j) (isUnit_one_add_beta_mul_tSinglePoly R j)
@[simp, grind =] theorem swapTSinglePolyEquiv_xSubTSingle_self (i a : ℕ) :
    swapTSinglePolyEquiv R i (xSubTSingle R a i) = xSubTSingle R a (i + 1) := by
  rw [swapTSinglePolyEquiv_xSubTSingle, Equiv.swap_apply_left]
@[simp, grind =] theorem swapTSinglePolyEquiv_xSubTSingle_succ (i a : ℕ) :
    swapTSinglePolyEquiv R i (xSubTSingle R a (i + 1)) = xSubTSingle R a i := by
  rw [swapTSinglePolyEquiv_xSubTSingle, Equiv.swap_apply_right]
/-- `swapTSinglePolyEquiv R i` fixes `xSubTSingle R a k` for $k \notin \{i, i + 1\}$. -/
theorem swapTSinglePolyEquiv_xSubTSingle_of_ne {i k : ℕ} (a : ℕ) (hki : k ≠ i) (hk1 : k ≠ i + 1) :
    swapTSinglePolyEquiv R i (xSubTSingle R a k) = xSubTSingle R a k := by
  rw [swapTSinglePolyEquiv_xSubTSingle, Equiv.swap_apply_of_ne_of_ne hki hk1]
@[simp, grind =] theorem swapTSinglePolyEquiv_apply_apply (i : ℕ) (f : DoubleGrothSinglePoly R) :
    swapTSinglePolyEquiv R i (swapTSinglePolyEquiv R i f) = f := by ext m; simp
@[simp, grind =] theorem swapTSinglePolyEquiv_symm (i : ℕ) :
    (swapTSinglePolyEquiv R i).symm = swapTSinglePolyEquiv R i := by
  rw [swapTSinglePolyEquiv_def, MvPolynomial.mapEquiv_symm, swapTSingleEquiv_symm]

/-! #### `swapTCoeffEquiv` and `swapTPolyEquiv` -/

@[simp, grind =] theorem swapTCoeffEquiv_algebraMap_pre (i : ℕ) (p : GrothDoublePreCoeff R) :
    swapTCoeffEquiv R i (algebraMap (GrothDoublePreCoeff R) (DoubleGrothCoeff R) p) =
      algebraMap (GrothDoublePreCoeff R) (DoubleGrothCoeff R)
        (MvPolynomial.rename (Equiv.swap (Sum.inl i) (Sum.inl (i + 1))) p) := by
  rw [swapTCoeffEquiv_def, IsLocalization.ringEquivOfRingEquiv_eq]; rfl
@[simp, grind =] theorem swapTCoeffEquiv_algebraMap_R (i : ℕ) (r : R) :
    swapTCoeffEquiv R i (algebraMap R (DoubleGrothCoeff R) r) =
      algebraMap R (DoubleGrothCoeff R) r := by
  rw [algebraMap_R_grothDouble_eq, swapTCoeffEquiv_algebraMap_pre, MvPolynomial.rename_C]
@[simp, grind =] theorem swapTCoeffEquiv_betaCoeff (i : ℕ) :
    swapTCoeffEquiv R i (betaCoeff R) = betaCoeff R := by
  rw [betaCoeff_def, swapTCoeffEquiv_algebraMap_pre, MvPolynomial.rename_C]
/-- Action of `swapTCoeffEquiv R i` on `tCoeff R j`. -/
theorem swapTCoeffEquiv_tCoeff (i j : ℕ) :
    swapTCoeffEquiv R i (tCoeff R j) = tCoeff R (Equiv.swap i (i + 1) j) := by
  rw [tCoeff_def, tCoeff_def, swapTCoeffEquiv_algebraMap_pre, MvPolynomial.rename_X,
    Sum.inl_injective.swap_apply]
@[simp, grind =] theorem swapTCoeffEquiv_tCoeff_self (i : ℕ) :
    swapTCoeffEquiv R i (tCoeff R i) = tCoeff R (i + 1) := by
  rw [swapTCoeffEquiv_tCoeff, Equiv.swap_apply_left]
@[simp, grind =] theorem swapTCoeffEquiv_tCoeff_succ (i : ℕ) :
    swapTCoeffEquiv R i (tCoeff R (i + 1)) = tCoeff R i := by
  rw [swapTCoeffEquiv_tCoeff, Equiv.swap_apply_right]
/-- `swapTCoeffEquiv R i` fixes `tCoeff R k` for $k \notin \{i, i + 1\}$. -/
theorem swapTCoeffEquiv_tCoeff_of_ne {i k : ℕ} (hki : k ≠ i) (hk1 : k ≠ i + 1) :
    swapTCoeffEquiv R i (tCoeff R k) = tCoeff R k := by
  rw [swapTCoeffEquiv_tCoeff, Equiv.swap_apply_of_ne_of_ne hki hk1]
@[simp, grind =] theorem swapTCoeffEquiv_yCoeff (i k : ℕ) :
    swapTCoeffEquiv R i (yCoeff R k) = yCoeff R k := by
  rw [yCoeff_def, swapTCoeffEquiv_algebraMap_pre, MvPolynomial.rename_X,
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
/-- Action of `swapTCoeffEquiv R i` on `tSubY R j k`. -/
theorem swapTCoeffEquiv_tSubY (i j k : ℕ) :
    swapTCoeffEquiv R i (tSubY R j k) = tSubY R (Equiv.swap i (i + 1) j) k := by
  rw [tSubY_def, tSubY_def]
  simpa [swapTCoeffEquiv_tCoeff] using
    map_fglSub (swapTCoeffEquiv R i).toRingHom (betaCoeff R) (tCoeff R j) (yCoeff R k)
      (isUnit_one_add_beta_mul_yCoeff R k)
@[simp, grind =] theorem swapTCoeffEquiv_tSubY_self (i k : ℕ) :
    swapTCoeffEquiv R i (tSubY R i k) = tSubY R (i + 1) k := by
  rw [swapTCoeffEquiv_tSubY, Equiv.swap_apply_left]
@[simp, grind =] theorem swapTCoeffEquiv_tSubY_succ (i k : ℕ) :
    swapTCoeffEquiv R i (tSubY R (i + 1) k) = tSubY R i k := by
  rw [swapTCoeffEquiv_tSubY, Equiv.swap_apply_right]
/-- `swapTCoeffEquiv R i` is an involution on `DoubleGrothCoeff R`. -/
theorem swapTCoeffEquiv_involutive (i : ℕ) : Function.Involutive (swapTCoeffEquiv R i) := fun c ↦
  DFunLike.congr_fun (doubleGrothCoeff_ringHom_ext
    (f := (swapTCoeffEquiv R i).toRingHom.comp (swapTCoeffEquiv R i).toRingHom) (g := .id _)
    (by simp) (by simp) (fun j ↦ by simp [swapTCoeffEquiv_tCoeff]) (by simp)) c
@[simp, grind =] theorem swapTCoeffEquiv_apply_apply (i : ℕ) (c : DoubleGrothCoeff R) :
    swapTCoeffEquiv R i (swapTCoeffEquiv R i c) = c := swapTCoeffEquiv_involutive i c
@[simp, grind =] theorem swapTCoeffEquiv_symm (i : ℕ) :
    (swapTCoeffEquiv R i).symm = swapTCoeffEquiv R i :=
  RingEquiv.ext fun c ↦ (swapTCoeffEquiv R i).symm_apply_eq.mpr (by simp)
/-- Pointwise evaluation of `swapTPolyEquiv` as `MvPolynomial.map`. -/
theorem swapTPolyEquiv_apply (i : ℕ) (f : DoubleGrothPoly R) :
    swapTPolyEquiv R i f = MvPolynomial.map (swapTCoeffEquiv R i) f := rfl
@[simp, grind =] theorem coeff_swapTPolyEquiv (i : ℕ) (f : DoubleGrothPoly R) (m : ℕ →₀ ℕ) :
    (swapTPolyEquiv R i f).coeff m = swapTCoeffEquiv R i (f.coeff m) := MvPolynomial.coeff_map _ _ _
@[simp, grind =] theorem swapTPolyEquiv_C (i : ℕ) (c : DoubleGrothCoeff R) :
    swapTPolyEquiv R i (MvPolynomial.C c) = MvPolynomial.C (swapTCoeffEquiv R i c) :=
  MvPolynomial.map_C _ _
@[simp, grind =] theorem swapTPolyEquiv_X (i a : ℕ) :
    swapTPolyEquiv R i (MvPolynomial.X a) = MvPolynomial.X a := MvPolynomial.map_X _ _
/-- `swapTPolyEquiv` fixes scalars from `R`. -/
@[grind =] theorem swapTPolyEquiv_algebraMap_R (i : ℕ) (r : R) :
    swapTPolyEquiv R i (algebraMap R (DoubleGrothPoly R) r) =
      algebraMap R (DoubleGrothPoly R) r := by
  rw [MvPolynomial.algebraMap_apply, swapTPolyEquiv_C, swapTCoeffEquiv_algebraMap_R,
    ← MvPolynomial.algebraMap_apply]
@[simp, grind =] theorem swapTPolyEquiv_betaGrothPoly (i : ℕ) :
    swapTPolyEquiv R i (betaGrothPoly R) = betaGrothPoly R := by simp [betaGrothPoly_def]
@[simp, grind =] theorem swapTPolyEquiv_xGrothPoly (i a : ℕ) :
    swapTPolyEquiv R i (xGrothPoly R a) = xGrothPoly R a := by simp [xGrothPoly_def]
/-- Action of `swapTPolyEquiv R i` on `tGrothPoly R j`. -/
theorem swapTPolyEquiv_tGrothPoly (i j : ℕ) :
    swapTPolyEquiv R i (tGrothPoly R j) = tGrothPoly R (Equiv.swap i (i + 1) j) := by
  simp [tGrothPoly_def, swapTCoeffEquiv_tCoeff]
@[simp, grind =] theorem swapTPolyEquiv_tGrothPoly_self (i : ℕ) :
    swapTPolyEquiv R i (tGrothPoly R i) = tGrothPoly R (i + 1) := by
  rw [swapTPolyEquiv_tGrothPoly, Equiv.swap_apply_left]
@[simp, grind =] theorem swapTPolyEquiv_tGrothPoly_succ (i : ℕ) :
    swapTPolyEquiv R i (tGrothPoly R (i + 1)) = tGrothPoly R i := by
  rw [swapTPolyEquiv_tGrothPoly, Equiv.swap_apply_right]
/-- `swapTPolyEquiv R i` fixes `tGrothPoly R k` for $k \notin \{i, i + 1\}$. -/
theorem swapTPolyEquiv_tGrothPoly_of_ne {i k : ℕ} (hki : k ≠ i) (hk1 : k ≠ i + 1) :
    swapTPolyEquiv R i (tGrothPoly R k) = tGrothPoly R k := by
  rw [swapTPolyEquiv_tGrothPoly, Equiv.swap_apply_of_ne_of_ne hki hk1]
@[simp, grind =] theorem swapTPolyEquiv_yGrothPoly (i k : ℕ) :
    swapTPolyEquiv R i (yGrothPoly R k) = yGrothPoly R k := by simp [yGrothPoly_def]
/-- Action of `swapTPolyEquiv R i` on `xSubTGroth R a j`. -/
theorem swapTPolyEquiv_xSubTGroth (i a j : ℕ) :
    swapTPolyEquiv R i (xSubTGroth R a j) = xSubTGroth R a (Equiv.swap i (i + 1) j) := by
  rw [xSubTGroth_def, xSubTGroth_def]
  simpa [swapTPolyEquiv_tGrothPoly] using
    map_fglSub (swapTPolyEquiv R i).toRingHom (betaGrothPoly R) (xGrothPoly R a) (tGrothPoly R j)
      (isUnit_one_add_beta_mul_tGrothPoly R j)
@[simp, grind =] theorem swapTPolyEquiv_xSubTGroth_self (i a : ℕ) :
    swapTPolyEquiv R i (xSubTGroth R a i) = xSubTGroth R a (i + 1) := by
  rw [swapTPolyEquiv_xSubTGroth, Equiv.swap_apply_left]
@[simp, grind =] theorem swapTPolyEquiv_xSubTGroth_succ (i a : ℕ) :
    swapTPolyEquiv R i (xSubTGroth R a (i + 1)) = xSubTGroth R a i := by
  rw [swapTPolyEquiv_xSubTGroth, Equiv.swap_apply_right]
@[simp, grind =] theorem swapTPolyEquiv_xSubYGroth (i a k : ℕ) :
    swapTPolyEquiv R i (xSubYGroth R a k) = xSubYGroth R a k := by
  rw [xSubYGroth_def]
  simpa using map_fglSub (swapTPolyEquiv R i).toRingHom (betaGrothPoly R) (xGrothPoly R a)
    (yGrothPoly R k) (isUnit_one_add_beta_mul_yGrothPoly R k)
@[simp, grind =] theorem swapTPolyEquiv_apply_apply (i : ℕ) (f : DoubleGrothPoly R) :
    swapTPolyEquiv R i (swapTPolyEquiv R i f) = f := by ext m; simp
@[simp, grind =] theorem swapTPolyEquiv_symm (i : ℕ) :
    (swapTPolyEquiv R i).symm = swapTPolyEquiv R i := by
  rw [swapTPolyEquiv_def, MvPolynomial.mapEquiv_symm, swapTCoeffEquiv_symm]

/-! #### `swapYCoeffEquiv` and `swapYPolyEquiv` -/

@[simp, grind =] theorem swapYCoeffEquiv_algebraMap_pre (i : ℕ) (p : GrothDoublePreCoeff R) :
    swapYCoeffEquiv R i (algebraMap (GrothDoublePreCoeff R) (DoubleGrothCoeff R) p) =
      algebraMap (GrothDoublePreCoeff R) (DoubleGrothCoeff R)
        (MvPolynomial.rename (Equiv.swap (Sum.inr i) (Sum.inr (i + 1))) p) := by
  rw [swapYCoeffEquiv_def, IsLocalization.ringEquivOfRingEquiv_eq]; rfl
@[simp, grind =] theorem swapYCoeffEquiv_algebraMap_R (i : ℕ) (r : R) :
    swapYCoeffEquiv R i (algebraMap R (DoubleGrothCoeff R) r) =
      algebraMap R (DoubleGrothCoeff R) r := by
  rw [algebraMap_R_grothDouble_eq, swapYCoeffEquiv_algebraMap_pre, MvPolynomial.rename_C]
@[simp, grind =] theorem swapYCoeffEquiv_betaCoeff (i : ℕ) :
    swapYCoeffEquiv R i (betaCoeff R) = betaCoeff R := by
  rw [betaCoeff_def, swapYCoeffEquiv_algebraMap_pre, MvPolynomial.rename_C]
@[simp, grind =] theorem swapYCoeffEquiv_tCoeff (i j : ℕ) :
    swapYCoeffEquiv R i (tCoeff R j) = tCoeff R j := by
  rw [tCoeff_def, swapYCoeffEquiv_algebraMap_pre, MvPolynomial.rename_X,
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
/-- Action of `swapYCoeffEquiv R i` on `yCoeff R k`. -/
theorem swapYCoeffEquiv_yCoeff (i k : ℕ) :
    swapYCoeffEquiv R i (yCoeff R k) = yCoeff R (Equiv.swap i (i + 1) k) := by
  rw [yCoeff_def, yCoeff_def, swapYCoeffEquiv_algebraMap_pre, MvPolynomial.rename_X,
    Sum.inr_injective.swap_apply]
@[simp, grind =] theorem swapYCoeffEquiv_yCoeff_self (i : ℕ) :
    swapYCoeffEquiv R i (yCoeff R i) = yCoeff R (i + 1) := by
  rw [swapYCoeffEquiv_yCoeff, Equiv.swap_apply_left]
@[simp, grind =] theorem swapYCoeffEquiv_yCoeff_succ (i : ℕ) :
    swapYCoeffEquiv R i (yCoeff R (i + 1)) = yCoeff R i := by
  rw [swapYCoeffEquiv_yCoeff, Equiv.swap_apply_right]
/-- `swapYCoeffEquiv R i` fixes `yCoeff R k` for $k \notin \{i, i + 1\}$. -/
theorem swapYCoeffEquiv_yCoeff_of_ne {i k : ℕ} (hki : k ≠ i) (hk1 : k ≠ i + 1) :
    swapYCoeffEquiv R i (yCoeff R k) = yCoeff R k := by
  rw [swapYCoeffEquiv_yCoeff, Equiv.swap_apply_of_ne_of_ne hki hk1]
/-- Action of `swapYCoeffEquiv R i` on `tSubY R j k`. -/
theorem swapYCoeffEquiv_tSubY (i j k : ℕ) :
    swapYCoeffEquiv R i (tSubY R j k) = tSubY R j (Equiv.swap i (i + 1) k) := by
  rw [tSubY_def, tSubY_def]
  simpa [swapYCoeffEquiv_yCoeff] using
    map_fglSub (swapYCoeffEquiv R i).toRingHom (betaCoeff R) (tCoeff R j) (yCoeff R k)
      (isUnit_one_add_beta_mul_yCoeff R k)
@[simp, grind =] theorem swapYCoeffEquiv_tSubY_self (i j : ℕ) :
    swapYCoeffEquiv R i (tSubY R j i) = tSubY R j (i + 1) := by
  rw [swapYCoeffEquiv_tSubY, Equiv.swap_apply_left]
@[simp, grind =] theorem swapYCoeffEquiv_tSubY_succ (i j : ℕ) :
    swapYCoeffEquiv R i (tSubY R j (i + 1)) = tSubY R j i := by
  rw [swapYCoeffEquiv_tSubY, Equiv.swap_apply_right]
/-- `swapYCoeffEquiv R i` is an involution on `DoubleGrothCoeff R`. -/
theorem swapYCoeffEquiv_involutive (i : ℕ) : Function.Involutive (swapYCoeffEquiv R i) := fun c ↦
  DFunLike.congr_fun (doubleGrothCoeff_ringHom_ext
    (f := (swapYCoeffEquiv R i).toRingHom.comp (swapYCoeffEquiv R i).toRingHom) (g := .id _)
    (by simp) (by simp) (by simp) (fun k ↦ by simp [swapYCoeffEquiv_yCoeff])) c
@[simp, grind =] theorem swapYCoeffEquiv_apply_apply (i : ℕ) (c : DoubleGrothCoeff R) :
    swapYCoeffEquiv R i (swapYCoeffEquiv R i c) = c := swapYCoeffEquiv_involutive i c
@[simp, grind =] theorem swapYCoeffEquiv_symm (i : ℕ) :
    (swapYCoeffEquiv R i).symm = swapYCoeffEquiv R i :=
  RingEquiv.ext fun c ↦ (swapYCoeffEquiv R i).symm_apply_eq.mpr (by simp)
/-- Pointwise evaluation of `swapYPolyEquiv` as `MvPolynomial.map`. -/
theorem swapYPolyEquiv_apply (i : ℕ) (f : DoubleGrothPoly R) :
    swapYPolyEquiv R i f = MvPolynomial.map (swapYCoeffEquiv R i) f := rfl
@[simp, grind =] theorem coeff_swapYPolyEquiv (i : ℕ) (f : DoubleGrothPoly R) (m : ℕ →₀ ℕ) :
    (swapYPolyEquiv R i f).coeff m = swapYCoeffEquiv R i (f.coeff m) := MvPolynomial.coeff_map _ _ _
@[simp, grind =] theorem swapYPolyEquiv_C (i : ℕ) (c : DoubleGrothCoeff R) :
    swapYPolyEquiv R i (MvPolynomial.C c) = MvPolynomial.C (swapYCoeffEquiv R i c) :=
  MvPolynomial.map_C _ _
@[simp, grind =] theorem swapYPolyEquiv_X (i a : ℕ) :
    swapYPolyEquiv R i (MvPolynomial.X a) = MvPolynomial.X a := MvPolynomial.map_X _ _
/-- `swapYPolyEquiv` fixes scalars from `R`. -/
@[grind =] theorem swapYPolyEquiv_algebraMap_R (i : ℕ) (r : R) :
    swapYPolyEquiv R i (algebraMap R (DoubleGrothPoly R) r) =
      algebraMap R (DoubleGrothPoly R) r := by
  rw [MvPolynomial.algebraMap_apply, swapYPolyEquiv_C, swapYCoeffEquiv_algebraMap_R,
    ← MvPolynomial.algebraMap_apply]
@[simp, grind =] theorem swapYPolyEquiv_betaGrothPoly (i : ℕ) :
    swapYPolyEquiv R i (betaGrothPoly R) = betaGrothPoly R := by simp [betaGrothPoly_def]
@[simp, grind =] theorem swapYPolyEquiv_xGrothPoly (i a : ℕ) :
    swapYPolyEquiv R i (xGrothPoly R a) = xGrothPoly R a := by simp [xGrothPoly_def]
@[simp, grind =] theorem swapYPolyEquiv_tGrothPoly (i j : ℕ) :
    swapYPolyEquiv R i (tGrothPoly R j) = tGrothPoly R j := by simp [tGrothPoly_def]
/-- Action of `swapYPolyEquiv R i` on `yGrothPoly R k`. -/
theorem swapYPolyEquiv_yGrothPoly (i k : ℕ) :
    swapYPolyEquiv R i (yGrothPoly R k) = yGrothPoly R (Equiv.swap i (i + 1) k) := by
  simp [yGrothPoly_def, swapYCoeffEquiv_yCoeff]
@[simp, grind =] theorem swapYPolyEquiv_yGrothPoly_self (i : ℕ) :
    swapYPolyEquiv R i (yGrothPoly R i) = yGrothPoly R (i + 1) := by
  rw [swapYPolyEquiv_yGrothPoly, Equiv.swap_apply_left]
@[simp, grind =] theorem swapYPolyEquiv_yGrothPoly_succ (i : ℕ) :
    swapYPolyEquiv R i (yGrothPoly R (i + 1)) = yGrothPoly R i := by
  rw [swapYPolyEquiv_yGrothPoly, Equiv.swap_apply_right]
/-- `swapYPolyEquiv R i` fixes `yGrothPoly R k` for $k \notin \{i, i + 1\}$. -/
theorem swapYPolyEquiv_yGrothPoly_of_ne {i k : ℕ} (hki : k ≠ i) (hk1 : k ≠ i + 1) :
    swapYPolyEquiv R i (yGrothPoly R k) = yGrothPoly R k := by
  rw [swapYPolyEquiv_yGrothPoly, Equiv.swap_apply_of_ne_of_ne hki hk1]
@[simp, grind =] theorem swapYPolyEquiv_xSubTGroth (i a j : ℕ) :
    swapYPolyEquiv R i (xSubTGroth R a j) = xSubTGroth R a j := by
  rw [xSubTGroth_def]
  simpa using map_fglSub (swapYPolyEquiv R i).toRingHom (betaGrothPoly R) (xGrothPoly R a)
    (tGrothPoly R j) (isUnit_one_add_beta_mul_tGrothPoly R j)
/-- Action of `swapYPolyEquiv R i` on `xSubYGroth R a k`. -/
theorem swapYPolyEquiv_xSubYGroth (i a k : ℕ) :
    swapYPolyEquiv R i (xSubYGroth R a k) = xSubYGroth R a (Equiv.swap i (i + 1) k) := by
  rw [xSubYGroth_def, xSubYGroth_def]
  simpa [swapYPolyEquiv_yGrothPoly] using
    map_fglSub (swapYPolyEquiv R i).toRingHom (betaGrothPoly R) (xGrothPoly R a) (yGrothPoly R k)
      (isUnit_one_add_beta_mul_yGrothPoly R k)
@[simp, grind =] theorem swapYPolyEquiv_xSubYGroth_self (i a : ℕ) :
    swapYPolyEquiv R i (xSubYGroth R a i) = xSubYGroth R a (i + 1) := by
  rw [swapYPolyEquiv_xSubYGroth, Equiv.swap_apply_left]
@[simp, grind =] theorem swapYPolyEquiv_xSubYGroth_succ (i a : ℕ) :
    swapYPolyEquiv R i (xSubYGroth R a (i + 1)) = xSubYGroth R a i := by
  rw [swapYPolyEquiv_xSubYGroth, Equiv.swap_apply_right]
@[simp, grind =] theorem swapYPolyEquiv_apply_apply (i : ℕ) (f : DoubleGrothPoly R) :
    swapYPolyEquiv R i (swapYPolyEquiv R i f) = f := by ext m; simp
@[simp, grind =] theorem swapYPolyEquiv_symm (i : ℕ) :
    (swapYPolyEquiv R i).symm = swapYPolyEquiv R i := by
  rw [swapYPolyEquiv_def, MvPolynomial.mapEquiv_symm, swapYCoeffEquiv_symm]

/-! #### Compatibilities with `inlSingleHom`, `inrSingleHom`, `swapTYEquiv`, and $\beta = 0$ -/

@[simp, grind =] theorem swapTCoeffEquiv_inlSingleHom (i : ℕ) (c : DoubleGrothSingleCoeff R) :
    swapTCoeffEquiv R i (inlSingleHom R c) = inlSingleHom R (swapTSingleEquiv R i c) :=
  DFunLike.congr_fun (doubleGrothSingleCoeff_ringHom_ext
    (f := (swapTCoeffEquiv R i).toRingHom.comp (inlSingleHom R))
    (g := (inlSingleHom R).comp (swapTSingleEquiv R i).toRingHom)
    (by simp) (by simp) (fun j ↦ by simp [swapTCoeffEquiv_tCoeff, swapTSingleEquiv_tSingle])) c
@[simp, grind =] theorem swapTPolyEquiv_inlSinglePolyHom (i : ℕ) (f : DoubleGrothSinglePoly R) :
    swapTPolyEquiv R i (inlSinglePolyHom R f) = inlSinglePolyHom R (swapTSinglePolyEquiv R i f) :=
  by ext m; simp [inlSinglePolyHom_def, MvPolynomial.coeff_map]
@[simp, grind =] theorem swapTCoeffEquiv_inrSingleHom (i : ℕ) (c : DoubleGrothSingleCoeff R) :
    swapTCoeffEquiv R i (inrSingleHom R c) = inrSingleHom R c :=
  DFunLike.congr_fun (doubleGrothSingleCoeff_ringHom_ext
    (f := (swapTCoeffEquiv R i).toRingHom.comp (inrSingleHom R)) (g := inrSingleHom R)
    (by simp) (by simp) (by simp)) c
@[simp, grind =] theorem swapTPolyEquiv_inrSinglePolyHom (i : ℕ) (f : DoubleGrothSinglePoly R) :
    swapTPolyEquiv R i (inrSinglePolyHom R f) = inrSinglePolyHom R f := by
  ext m; simp [inrSinglePolyHom_def, MvPolynomial.coeff_map]
@[simp, grind =] theorem swapYCoeffEquiv_inrSingleHom (i : ℕ) (c : DoubleGrothSingleCoeff R) :
    swapYCoeffEquiv R i (inrSingleHom R c) = inrSingleHom R (swapTSingleEquiv R i c) :=
  DFunLike.congr_fun (doubleGrothSingleCoeff_ringHom_ext
    (f := (swapYCoeffEquiv R i).toRingHom.comp (inrSingleHom R))
    (g := (inrSingleHom R).comp (swapTSingleEquiv R i).toRingHom)
    (by simp) (by simp) (fun j ↦ by simp [swapYCoeffEquiv_yCoeff, swapTSingleEquiv_tSingle])) c
@[simp, grind =] theorem swapYPolyEquiv_inrSinglePolyHom (i : ℕ) (f : DoubleGrothSinglePoly R) :
    swapYPolyEquiv R i (inrSinglePolyHom R f) = inrSinglePolyHom R (swapTSinglePolyEquiv R i f) :=
  by ext m; simp [inrSinglePolyHom_def, MvPolynomial.coeff_map]
@[simp, grind =] theorem swapYCoeffEquiv_inlSingleHom (i : ℕ) (c : DoubleGrothSingleCoeff R) :
    swapYCoeffEquiv R i (inlSingleHom R c) = inlSingleHom R c :=
  DFunLike.congr_fun (doubleGrothSingleCoeff_ringHom_ext
    (f := (swapYCoeffEquiv R i).toRingHom.comp (inlSingleHom R)) (g := inlSingleHom R)
    (by simp) (by simp) (by simp)) c
@[simp, grind =] theorem swapYPolyEquiv_inlSinglePolyHom (i : ℕ) (f : DoubleGrothSinglePoly R) :
    swapYPolyEquiv R i (inlSinglePolyHom R f) = inlSinglePolyHom R f := by
  ext m; simp [inlSinglePolyHom_def, MvPolynomial.coeff_map]
@[simp, grind =] theorem swapTYEquiv_swapTCoeffEquiv (i : ℕ) (c : DoubleGrothCoeff R) :
    swapTYEquiv R (swapTCoeffEquiv R i c) = swapYCoeffEquiv R i (swapTYEquiv R c) :=
  DFunLike.congr_fun (doubleGrothCoeff_ringHom_ext
    (f := (swapTYEquiv R).toRingHom.comp (swapTCoeffEquiv R i).toRingHom)
    (g := (swapYCoeffEquiv R i).toRingHom.comp (swapTYEquiv R).toRingHom)
    (by simp) (by simp) (fun j ↦ by simp [swapTCoeffEquiv_tCoeff, swapYCoeffEquiv_yCoeff])
    (by simp)) c
@[simp, grind =] theorem swapTYEquiv_swapYCoeffEquiv (i : ℕ) (c : DoubleGrothCoeff R) :
    swapTYEquiv R (swapYCoeffEquiv R i c) = swapTCoeffEquiv R i (swapTYEquiv R c) :=
  DFunLike.congr_fun (doubleGrothCoeff_ringHom_ext
    (f := (swapTYEquiv R).toRingHom.comp (swapYCoeffEquiv R i).toRingHom)
    (g := (swapTCoeffEquiv R i).toRingHom.comp (swapTYEquiv R).toRingHom)
    (by simp) (by simp) (by simp)
    (fun k ↦ by simp [swapTCoeffEquiv_tCoeff, swapYCoeffEquiv_yCoeff])) c
/-- $s_i^t$ and $s_j^y$ commute on $\mathcal{B}_R$ for all $i, j \in \mathbb{N}$. -/
theorem swapTCoeffEquiv_swapYCoeffEquiv (i j : ℕ) (c : DoubleGrothCoeff R) :
    swapTCoeffEquiv R i (swapYCoeffEquiv R j c) = swapYCoeffEquiv R j (swapTCoeffEquiv R i c) :=
  DFunLike.congr_fun (doubleGrothCoeff_ringHom_ext
    (f := (swapTCoeffEquiv R i).toRingHom.comp (swapYCoeffEquiv R j).toRingHom)
    (g := (swapYCoeffEquiv R j).toRingHom.comp (swapTCoeffEquiv R i).toRingHom)
    (by simp) (by simp) (fun k ↦ by simp [swapTCoeffEquiv_tCoeff])
    (fun k ↦ by simp [swapYCoeffEquiv_yCoeff])) c
@[simp, grind =] theorem betaZeroSingleHom_swapTSingleEquiv (i : ℕ) (c : DoubleGrothSingleCoeff R) :
    betaZeroSingleHom R (swapTSingleEquiv R i c) =
      MvPolynomial.rename (Equiv.swap i (i + 1)) (betaZeroSingleHom R c) :=
  DFunLike.congr_fun (doubleGrothSingleCoeff_ringHom_ext
    (f := (betaZeroSingleHom R).comp (swapTSingleEquiv R i).toRingHom)
    (g := (MvPolynomial.rename (R := R) (Equiv.swap i (i + 1))).toRingHom.comp
      (betaZeroSingleHom R))
    (by simp) (by simp) (fun j ↦ by simp [swapTSingleEquiv_tSingle])) c
@[simp, grind =] theorem betaZeroCoeffHom_swapTCoeffEquiv (i : ℕ) (c : DoubleGrothCoeff R) :
    betaZeroCoeffHom R (swapTCoeffEquiv R i c) =
      MvPolynomial.rename (Equiv.swap i (i + 1)) (betaZeroCoeffHom R c) :=
  DFunLike.congr_fun (doubleGrothCoeff_ringHom_ext
    (f := (betaZeroCoeffHom R).comp (swapTCoeffEquiv R i).toRingHom)
    (g := (MvPolynomial.rename (R := MvPolynomial ℕ R) (Equiv.swap i (i + 1))).toRingHom.comp
      (betaZeroCoeffHom R))
    (by simp) (by simp) (fun j ↦ by simp [swapTCoeffEquiv_tCoeff]) (by simp)) c
@[simp, grind =] theorem betaZeroCoeffHom_swapYCoeffEquiv (i : ℕ) (c : DoubleGrothCoeff R) :
    betaZeroCoeffHom R (swapYCoeffEquiv R i c) =
      MvPolynomial.map (MvPolynomial.rename (R := R) (Equiv.swap i (i + 1))).toRingHom
        (betaZeroCoeffHom R c) :=
  DFunLike.congr_fun (doubleGrothCoeff_ringHom_ext
    (f := (betaZeroCoeffHom R).comp (swapYCoeffEquiv R i).toRingHom)
    (g := (MvPolynomial.map (MvPolynomial.rename (R := R) (Equiv.swap i (i + 1))).toRingHom).comp
      (betaZeroCoeffHom R))
    (by simp) (by simp) (fun j ↦ by simp [xPoly_def])
    (fun k ↦ by simp [swapYCoeffEquiv_yCoeff, yPoly_def])) c
end SwapSimpAndCompat
end SwapAutomorphisms

/-! ### Section 2: Left $\beta$-Demazure operators $\varpi_i$ and $\varphi_i$ -/

section LeftDemazure

section GenericHelpers

private lemma rename_swap_involutive {ι C : Type*} [CommSemiring C] [DecidableEq ι] (a b : ι) :
    Function.Involutive (MvPolynomial.rename (R := C) (Equiv.swap a b)).toRingHom := fun p ↦ by
  change MvPolynomial.rename (Equiv.swap a b) (MvPolynomial.rename (Equiv.swap a b) p) = p
  rw [MvPolynomial.rename_rename, show (Equiv.swap a b : ι → ι) ∘ Equiv.swap a b = id from
    funext (Equiv.swap_apply_self a b), MvPolynomial.rename_id_apply]

private lemma existsUnique_localized_demazure {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
    (M : Submonoid A) [IsLocalization M S] (σ₀ : A →+* A) (hσ₀ : Function.Involutive σ₀)
    (σ : S ≃+* S) (hσ : ∀ p : A, σ (algebraMap A S p) = algebraMap A S (σ₀ p))
    (hM : ∀ m ∈ M, σ₀ m ∈ M) (δ β u : S) (hreg : IsRegular δ) (hβ : σ β = β)
    (hdvd : ∀ p : A, ∃ q : A, δ * algebraMap A S q = algebraMap A S (p - σ₀ p)) (f : S) :
    ∃! g : S, δ * g = -((1 + β * u) * f - (1 + β * σ u) * σ f) := by
  set h := (1 + β * u) * f
  have hσh : σ h = (1 + β * σ u) * σ f := by simp [h, hβ]
  obtain ⟨⟨p, m⟩, hsurj⟩ := IsLocalization.surj M h; dsimp only at hsurj
  have hσ_surj : σ h * algebraMap A S (σ₀ m.1) = algebraMap A S (σ₀ p) := by
    simpa only [map_mul, hσ] using congrArg σ hsurj
  have hd_unit : IsUnit (algebraMap A S m.1 * algebraMap A S (σ₀ m.1)) :=
    (IsLocalization.map_units S m).mul (IsLocalization.map_units S ⟨σ₀ m.1, hM m.1 m.2⟩)
  obtain ⟨q, hq⟩ := hdvd (p * σ₀ m.1)
  have hqP : δ * algebraMap A S q = algebraMap A S (p * σ₀ m.1 - σ₀ p * m.1) := by
    rw [hq]; congr 1; simp only [map_mul, hσ₀ m.1]
  have hg₀ : δ * -(algebraMap A S q * ↑hd_unit.unit⁻¹) = -(h - (1 + β * σ u) * σ f) :=
    hd_unit.isRegular.right <| by
      dsimp only
      calc δ * -(algebraMap A S q * ↑hd_unit.unit⁻¹) *
              (algebraMap A S m.1 * algebraMap A S (σ₀ m.1))
          = -(δ * algebraMap A S q) *
              (↑hd_unit.unit⁻¹ * (algebraMap A S m.1 * algebraMap A S (σ₀ m.1))) := by ring
        _ = -algebraMap A S (p * σ₀ m.1 - σ₀ p * m.1) := by rw [hqP, hd_unit.val_inv_mul, mul_one]
        _ = -((h * algebraMap A S m.1) * algebraMap A S (σ₀ m.1) -
              (σ h * algebraMap A S (σ₀ m.1)) * algebraMap A S m.1) := by rw [hsurj, hσ_surj]; simp
        _ = -(h - (1 + β * σ u) * σ f) *
              (algebraMap A S m.1 * algebraMap A S (σ₀ m.1)) := by rw [hσh]; ring
  exact ⟨-(algebraMap A S q * ↑hd_unit.unit⁻¹), hg₀,
    fun g' hg' ↦ hreg.left (by dsimp only at hg' ⊢; rw [hg', hg₀])⟩

private lemma demazure_choose_add {S : Type*} [CommRing S] (σ : S ≃+* S)
    {δ β u u' f₁ f₂ g₁ g₂ g₁₂ : S}
    (h₁₂ : δ * g₁₂ = -((1 + β * u) * (f₁ + f₂) - (1 + β * u') * σ (f₁ + f₂)))
    (h₁ : δ * g₁ = -((1 + β * u) * f₁ - (1 + β * u') * σ f₁))
    (h₂ : δ * g₂ = -((1 + β * u) * f₂ - (1 + β * u') * σ f₂)) (hreg : IsRegular δ) :
    g₁₂ = g₁ + g₂ :=
  hreg.left <| by dsimp only; linear_combination h₁₂ - h₁ - h₂ + (1 + β * u') * map_add σ f₁ f₂
private lemma demazure_choose_smul {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (σ : S ≃+* S) (hR : ∀ r : R, σ (algebraMap R S r) = algebraMap R S r) (r : R)
    {δ β u u' f g gr : S} (hr : δ * gr = -((1 + β * u) * (r • f) - (1 + β * u') * σ (r • f)))
    (hf : δ * g = -((1 + β * u) * f - (1 + β * u') * σ f)) (hreg : IsRegular δ) : gr = r • g :=
  hreg.left <| by
    dsimp only
    have hσ : σ (r • f) = algebraMap R S r * σ f := by rw [Algebra.smul_def, map_mul, hR]
    linear_combination hr - algebraMap R S r * hf - (1 + β * u) * Algebra.smul_def r f +
      (1 + β * u') * hσ - δ * Algebra.smul_def r g
private lemma swap_demazure_eq_self {S : Type*} [CommRing S] (σ : S ≃+* S)
    (hinv : Function.Involutive σ) {u u' β f g : S} (hu : σ u = u') (hβ : σ β = β)
    (hreg : IsRegular (u - u'))
    (hmul : (u - u') * g = -((1 + β * u) * f - (1 + β * u') * σ f)) : σ g = g := by
  have hu' : σ u' = u := by rw [← hu, hinv]
  apply hreg.left; dsimp only
  have hap := congrArg σ hmul
  rw [map_mul, map_sub, hu, hu', map_neg, map_sub, map_mul, map_mul, map_add, map_add, map_one,
    map_mul, map_mul, hβ, hu, hu', hinv f] at hap
  linear_combination -hap - hmul
private lemma mul_demazure_mul_identity {P : Type*} [CommRing P] (σ : P ≃+* P)
    {δ c₀ c₁ f g dfg dg : P} (hfg : δ * dfg = -(c₀ * (f * g) - c₁ * σ (f * g)))
    (hg : δ * dg = -(c₀ * g - c₁ * σ g)) : δ * dfg = δ * (σ f * dg) - c₀ * (f - σ f) * g := by
  rw [hfg, map_mul, show δ * (σ f * dg) = σ f * (δ * dg) by ring, hg]; ring
private lemma demazure_mul_of_swap_eq {P : Type*} [CommRing P] (σ : P ≃+* P)
    {δ c₀ f g dfg dg : P} (hreg : IsRegular δ)
    (hmul : δ * dfg = δ * (σ f * dg) - c₀ * (f - σ f) * g) (hf : σ f = f) : dfg = f * dg :=
  hreg.left <| by dsimp only; rw [hf, sub_self, mul_zero, zero_mul, sub_zero] at hmul; exact hmul
private noncomputable def mapCoeffLinearMap {R S₁ S₂ : Type*} [CommRing R] [CommRing S₁]
    [CommRing S₂] [Algebra R S₁] [Algebra R S₂] (D : S₁ →ₗ[R] S₂) :
    MvPolynomial ℕ S₁ →ₗ[R] MvPolynomial ℕ S₂ :=
  (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap D ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
private lemma coeff_mapCoeffLinearMap {R S₁ S₂ : Type*} [CommRing R] [CommRing S₁] [CommRing S₂]
    [Algebra R S₁] [Algebra R S₂] (D : S₁ →ₗ[R] S₂) (f : MvPolynomial ℕ S₁) (m : ℕ →₀ ℕ) :
    (mapCoeffLinearMap D f).coeff m = D (f.coeff m) := by simp [mapCoeffLinearMap]
private lemma mapCoeffLinearMap_C {R S₁ S₂ : Type*} [CommRing R] [CommRing S₁] [CommRing S₂]
    [Algebra R S₁] [Algebra R S₂] (D : S₁ →ₗ[R] S₂) (c : S₁) :
    mapCoeffLinearMap D (MvPolynomial.C c) = MvPolynomial.C (D c) := by
  ext m; classical
  rw [coeff_mapCoeffLinearMap, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs; exacts [rfl, map_zero D]
private lemma X_mul_mapCoeffLinearMap {R S₁ S₂ : Type*} [CommRing R] [CommRing S₁] [CommRing S₂]
    [Algebra R S₁] [Algebra R S₂] (D : S₁ →ₗ[R] S₂) (i : ℕ) (p : MvPolynomial ℕ S₁) :
    MvPolynomial.X i * mapCoeffLinearMap D p = mapCoeffLinearMap D (MvPolynomial.X i * p) := by
  ext m; simp only [mul_comm (MvPolynomial.X i), coeff_mapCoeffLinearMap]; classical
  rw [MvPolynomial.coeff_mul_X', MvPolynomial.coeff_mul_X']
  split_ifs; exacts [rfl, (map_zero D).symm]
private lemma C_mul_mapCoeffLinearMap {R S₁ S₂ : Type*} [CommRing R] [CommRing S₁] [CommRing S₂]
    [Algebra R S₁] [Algebra R S₂] (D : S₁ →ₗ[R] S₂) {c₁ : S₁} {c₂ : S₂}
    (hc : ∀ x : S₁, D (c₁ * x) = c₂ * D x) (p : MvPolynomial ℕ S₁) :
    MvPolynomial.C c₂ * mapCoeffLinearMap D p = mapCoeffLinearMap D (MvPolynomial.C c₁ * p) := by
  ext m; simp only [MvPolynomial.coeff_C_mul, coeff_mapCoeffLinearMap, hc]
private lemma rename_mapCoeffLinearMap {R S₁ S₂ : Type*} [CommRing R] [CommRing S₁] [CommRing S₂]
    [Algebra R S₁] [Algebra R S₂] (D : S₁ →ₗ[R] S₂) (e : Equiv.Perm ℕ) (p : MvPolynomial ℕ S₁) :
    MvPolynomial.rename e (mapCoeffLinearMap D p) =
      mapCoeffLinearMap D (MvPolynomial.rename e p) := by
  ext m
  have hm : (m.mapDomain e.symm).mapDomain e = m := by
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  rw [← hm, MvPolynomial.coeff_rename_mapDomain e e.injective, coeff_mapCoeffLinearMap,
    coeff_mapCoeffLinearMap, MvPolynomial.coeff_rename_mapDomain e e.injective]
private lemma betaDemazure_mapCoeffLinearMap {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (D : S →ₗ[R] S) (β : S) (hD : ∀ c : S, D (β * c) = β * D c) (j : ℕ) (f : MvPolynomial ℕ S) :
    betaDemazure S β j (mapCoeffLinearMap D f) = mapCoeffLinearMap D (betaDemazure S β j f) := by
  rw [betaDemazure_eq_iff]
  have hm := congrArg (mapCoeffLinearMap D) (mul_betaDemazure β j f)
  rw [sub_mul, map_sub, ← X_mul_mapCoeffLinearMap, ← X_mul_mapCoeffLinearMap, ← sub_mul] at hm
  rw [hm, map_sub]; congr 1
  · rw [add_mul, one_mul, map_add, mul_assoc, ← C_mul_mapCoeffLinearMap D hD,
      ← X_mul_mapCoeffLinearMap, ← mul_assoc, add_mul, one_mul]
  · rw [permAlgHom_simpleReflection, permAlgHom_simpleReflection, rename_mapCoeffLinearMap,
      add_mul, one_mul, map_add, mul_assoc, ← C_mul_mapCoeffLinearMap D hD,
      ← X_mul_mapCoeffLinearMap, ← mul_assoc, add_mul, one_mul]
private lemma betaDemazurePerm_mapCoeffLinearMap {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (D : S →ₗ[R] S) (β : S) (hD : ∀ c : S, D (β * c) = β * D c) (w : SymmInf)
    (f : MvPolynomial ℕ S) :
    betaDemazurePerm S β w (mapCoeffLinearMap D f) =
      mapCoeffLinearMap D (betaDemazurePerm S β w f) := by
  obtain ⟨L, hp, hl⟩ := exists_reduced_word w
  rw [betaDemazurePerm_eq_prod_of_reduced β hp hl]; clear hp hl
  induction L generalizing f with
  | nil => simp
  | cons j L ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [ih, betaDemazure_mapCoeffLinearMap D β hD]
end GenericHelpers
section OperatorsAndCalculus
section Definitions

variable (R : Type*) [CommRing R]

/-- Existence and uniqueness of $\varpi_i(f) \in \mathcal{A}_R$ satisfying
$(t_i - t_{i+1}) \varpi_i(f) = -((1 + \beta t_i) f - (1 + \beta t_{i+1}) s_i^t(f))$. -/
theorem existsUnique_leftDemazureSingle (i : ℕ) (f : DoubleGrothSingleCoeff R) :
    ∃! g : DoubleGrothSingleCoeff R,
      (tSingle R i - tSingle R (i + 1)) * g =
        -((1 + betaSingle R * tSingle R i) * f -
          (1 + betaSingle R * tSingle R (i + 1)) * swapTSingleEquiv R i f) := by
  simpa only [swapTSingleEquiv_tSingle_self] using
    existsUnique_localized_demazure (grothSingleSubmonoid R)
      (MvPolynomial.rename (R := Polynomial R) (Equiv.swap i (i + 1))).toRingHom
      (rename_swap_involutive i (i + 1)) (swapTSingleEquiv R i) (swapTSingleEquiv_algebraMap_pre i)
      (fun m hm ↦ by rw [← map_grothSingleSubmonoid_swap R i]; exact ⟨m, hm, rfl⟩)
      (tSingle R i - tSingle R (i + 1)) (betaSingle R) (tSingle R i)
      (isRegular_tSingle_sub (by omega)) (swapTSingleEquiv_betaSingle i)
      (fun p ↦ ⟨adjNatDivDiff (Polynomial R) i p, by
        rw [tSingle_def, tSingle_def, ← map_sub, ← map_mul, mul_adjNatDivDiff]; rfl⟩) f

/-- The left $\beta$-Demazure operator $\varpi_i : \mathcal{A}_R \to_R \mathcal{A}_R$ uniquely
characterized by $(t_i - t_{i+1}) \varpi_i(f) = -((1 + \beta t_i) f - (1 + \beta t_{i+1})
s_i^t(f))$. -/
@[expose] noncomputable def leftDemazureSingle (i : ℕ) :
    DoubleGrothSingleCoeff R →ₗ[R] DoubleGrothSingleCoeff R where
  toFun f := (existsUnique_leftDemazureSingle R i f).exists.choose
  map_add' f₁ f₂ := by
    exact demazure_choose_add (swapTSingleEquiv R i)
      (existsUnique_leftDemazureSingle R i (f₁ + f₂)).exists.choose_spec
      (existsUnique_leftDemazureSingle R i f₁).exists.choose_spec
      (existsUnique_leftDemazureSingle R i f₂).exists.choose_spec (isRegular_tSingle_sub (by omega))
  map_smul' r f := by
    exact demazure_choose_smul (swapTSingleEquiv R i) (swapTSingleEquiv_algebraMap_R i) r
      (existsUnique_leftDemazureSingle R i (r • f)).exists.choose_spec
      (existsUnique_leftDemazureSingle R i f).exists.choose_spec (isRegular_tSingle_sub (by omega))
lemma leftDemazureSingle_def (i : ℕ) :
    leftDemazureSingle R i =
      ⟨⟨fun f ↦ (existsUnique_leftDemazureSingle R i f).exists.choose,
        (leftDemazureSingle R i).map_add'⟩, (leftDemazureSingle R i).map_smul'⟩ := rfl
/-- Coefficientwise left $\beta$-Demazure operator
$\varpi_i : \mathcal{A}_R[x] \to_R \mathcal{A}_R[x]$. -/
@[expose] noncomputable def leftDemazureSinglePoly (i : ℕ) :
    DoubleGrothSinglePoly R →ₗ[R] DoubleGrothSinglePoly R :=
  (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap (leftDemazureSingle R i) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
lemma leftDemazureSinglePoly_def (i : ℕ) :
    leftDemazureSinglePoly R i =
      (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap ∘ₗ
        Finsupp.mapRange.linearMap (leftDemazureSingle R i) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap := rfl
/-- Existence and uniqueness of $\varpi_i(f) \in \mathcal{B}_R$ satisfying
$(t_i - t_{i+1}) \varpi_i(f) = -((1 + \beta t_i) f - (1 + \beta t_{i+1}) s_i^t(f))$. -/
theorem existsUnique_leftDemazureT (i : ℕ) (f : DoubleGrothCoeff R) :
    ∃! g : DoubleGrothCoeff R,
      (tCoeff R i - tCoeff R (i + 1)) * g =
        -((1 + betaCoeff R * tCoeff R i) * f -
          (1 + betaCoeff R * tCoeff R (i + 1)) * swapTCoeffEquiv R i f) := by
  classical
  have hne : (Sum.inl i : ℕ ⊕ ℕ) ≠ Sum.inl (i + 1) := Sum.inl_injective.ne (by omega)
  simpa only [swapTCoeffEquiv_tCoeff_self] using
    existsUnique_localized_demazure (grothDoubleSubmonoid R)
      (MvPolynomial.rename (R := Polynomial R)
        (Equiv.swap (Sum.inl i) (Sum.inl (i + 1)))).toRingHom
      (rename_swap_involutive _ _) (swapTCoeffEquiv R i) (swapTCoeffEquiv_algebraMap_pre i)
      (fun m hm ↦ by rw [← map_grothDoubleSubmonoid_swapT R i]; exact ⟨m, hm, rfl⟩)
      (tCoeff R i - tCoeff R (i + 1)) (betaCoeff R) (tCoeff R i)
      (isRegular_tCoeff_sub (by omega)) (swapTCoeffEquiv_betaCoeff i)
      (fun p ↦ ⟨MvPolynomial.swapDividedDiff hne p, by
        rw [tCoeff_def, tCoeff_def, ← map_sub, ← map_mul, MvPolynomial.mul_swapDividedDiff]
        rfl⟩) f
/-- The primary left $\beta$-Demazure operator $\varpi_i : \mathcal{B}_R \to_R \mathcal{B}_R$
acting on $t_i, t_{i+1}$. -/
@[expose] noncomputable def leftDemazureT (i : ℕ) :
    DoubleGrothCoeff R →ₗ[R] DoubleGrothCoeff R where
  toFun f := (existsUnique_leftDemazureT R i f).exists.choose
  map_add' f₁ f₂ := by
    exact demazure_choose_add (swapTCoeffEquiv R i)
      (existsUnique_leftDemazureT R i (f₁ + f₂)).exists.choose_spec
      (existsUnique_leftDemazureT R i f₁).exists.choose_spec
      (existsUnique_leftDemazureT R i f₂).exists.choose_spec (isRegular_tCoeff_sub (by omega))
  map_smul' r f := by
    exact demazure_choose_smul (swapTCoeffEquiv R i) (swapTCoeffEquiv_algebraMap_R i) r
      (existsUnique_leftDemazureT R i (r • f)).exists.choose_spec
      (existsUnique_leftDemazureT R i f).exists.choose_spec (isRegular_tCoeff_sub (by omega))
lemma leftDemazureT_def (i : ℕ) :
    leftDemazureT R i =
      ⟨⟨fun f ↦ (existsUnique_leftDemazureT R i f).exists.choose,
        (leftDemazureT R i).map_add'⟩, (leftDemazureT R i).map_smul'⟩ := rfl
/-- Coefficientwise primary left $\beta$-Demazure operator
$\varpi_i : \mathcal{B}_R[x] \to_R \mathcal{B}_R[x]$. -/
@[expose] noncomputable def leftDemazureTPoly (i : ℕ) :
    DoubleGrothPoly R →ₗ[R] DoubleGrothPoly R :=
  (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap (leftDemazureT R i) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
lemma leftDemazureTPoly_def (i : ℕ) :
    leftDemazureTPoly R i =
      (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap ∘ₗ
        Finsupp.mapRange.linearMap (leftDemazureT R i) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap := rfl
/-- Existence and uniqueness of $\varphi_i(f) \in \mathcal{B}_R$ satisfying
$(y_i - y_{i+1}) \varphi_i(f) = -((1 + \beta y_i) f - (1 + \beta y_{i+1}) s_i^y(f))$. -/
theorem existsUnique_leftDemazureY (i : ℕ) (f : DoubleGrothCoeff R) :
    ∃! g : DoubleGrothCoeff R,
      (yCoeff R i - yCoeff R (i + 1)) * g =
        -((1 + betaCoeff R * yCoeff R i) * f -
          (1 + betaCoeff R * yCoeff R (i + 1)) * swapYCoeffEquiv R i f) := by
  classical
  have hne : (Sum.inr i : ℕ ⊕ ℕ) ≠ Sum.inr (i + 1) := Sum.inr_injective.ne (by omega)
  simpa only [swapYCoeffEquiv_yCoeff_self] using
    existsUnique_localized_demazure (grothDoubleSubmonoid R)
      (MvPolynomial.rename (R := Polynomial R)
        (Equiv.swap (Sum.inr i) (Sum.inr (i + 1)))).toRingHom
      (rename_swap_involutive _ _) (swapYCoeffEquiv R i) (swapYCoeffEquiv_algebraMap_pre i)
      (fun m hm ↦ by rw [← map_grothDoubleSubmonoid_swapY R i]; exact ⟨m, hm, rfl⟩)
      (yCoeff R i - yCoeff R (i + 1)) (betaCoeff R) (yCoeff R i)
      (isRegular_yCoeff_sub (by omega)) (swapYCoeffEquiv_betaCoeff i)
      (fun p ↦ ⟨MvPolynomial.swapDividedDiff hne p, by
        rw [yCoeff_def, yCoeff_def, ← map_sub, ← map_mul, MvPolynomial.mul_swapDividedDiff]
        rfl⟩) f
/-- The secondary left $\beta$-Demazure operator $\varphi_i : \mathcal{B}_R \to_R \mathcal{B}_R$
acting on $y_i, y_{i+1}$. -/
@[expose] noncomputable def leftDemazureY (i : ℕ) :
    DoubleGrothCoeff R →ₗ[R] DoubleGrothCoeff R where
  toFun f := (existsUnique_leftDemazureY R i f).exists.choose
  map_add' f₁ f₂ := by
    exact demazure_choose_add (swapYCoeffEquiv R i)
      (existsUnique_leftDemazureY R i (f₁ + f₂)).exists.choose_spec
      (existsUnique_leftDemazureY R i f₁).exists.choose_spec
      (existsUnique_leftDemazureY R i f₂).exists.choose_spec (isRegular_yCoeff_sub (by omega))
  map_smul' r f := by
    exact demazure_choose_smul (swapYCoeffEquiv R i) (swapYCoeffEquiv_algebraMap_R i) r
      (existsUnique_leftDemazureY R i (r • f)).exists.choose_spec
      (existsUnique_leftDemazureY R i f).exists.choose_spec (isRegular_yCoeff_sub (by omega))
lemma leftDemazureY_def (i : ℕ) :
    leftDemazureY R i =
      ⟨⟨fun f ↦ (existsUnique_leftDemazureY R i f).exists.choose,
        (leftDemazureY R i).map_add'⟩, (leftDemazureY R i).map_smul'⟩ := rfl

/-- Coefficientwise secondary left $\beta$-Demazure operator
$\varphi_i : \mathcal{B}_R[x] \to_R \mathcal{B}_R[x]$. -/
@[expose] noncomputable def leftDemazureYPoly (i : ℕ) :
    DoubleGrothPoly R →ₗ[R] DoubleGrothPoly R :=
  (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap (leftDemazureY R i) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap
lemma leftDemazureYPoly_def (i : ℕ) :
    leftDemazureYPoly R i =
      (AddMonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap ∘ₗ
        Finsupp.mapRange.linearMap (leftDemazureY R i) ∘ₗ
        (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap := rfl

end Definitions

section Calculus

variable {R : Type*} [CommRing R]

/-! #### Cleared-denominator equations, uniqueness, coefficients, and basic evaluations -/

/-- Cleared-denominator identity
$(t_i - t_{i+1}) \varpi_i(f) = -((1 + \beta t_i) f - (1 + \beta t_{i+1}) s_i^t(f))$ in
$\mathcal{A}_R$. -/
theorem mul_leftDemazureSingle (i : ℕ) (f : DoubleGrothSingleCoeff R) :
    (tSingle R i - tSingle R (i + 1)) * leftDemazureSingle R i f =
      -((1 + betaSingle R * tSingle R i) * f -
        (1 + betaSingle R * tSingle R (i + 1)) * swapTSingleEquiv R i f) :=
  (existsUnique_leftDemazureSingle R i f).exists.choose_spec
theorem leftDemazureSingle_eq_iff (i : ℕ) {f g : DoubleGrothSingleCoeff R} :
    leftDemazureSingle R i f = g ↔
      (tSingle R i - tSingle R (i + 1)) * g =
        -((1 + betaSingle R * tSingle R i) * f -
          (1 + betaSingle R * tSingle R (i + 1)) * swapTSingleEquiv R i f) :=
  ⟨fun h ↦ h ▸ mul_leftDemazureSingle i f,
    fun h ↦ (existsUnique_leftDemazureSingle R i f).unique (mul_leftDemazureSingle i f) h⟩
@[simp, grind =] theorem coeff_leftDemazureSinglePoly (i : ℕ) (f : DoubleGrothSinglePoly R)
    (m : ℕ →₀ ℕ) : (leftDemazureSinglePoly R i f).coeff m = leftDemazureSingle R i (f.coeff m) :=
  coeff_mapCoeffLinearMap (leftDemazureSingle R i) f m
@[simp, grind =] theorem leftDemazureSinglePoly_C (i : ℕ) (c : DoubleGrothSingleCoeff R) :
    leftDemazureSinglePoly R i (MvPolynomial.C c) = MvPolynomial.C (leftDemazureSingle R i c) :=
  mapCoeffLinearMap_C (leftDemazureSingle R i) c
/-- Cleared-denominator identity for `leftDemazureSinglePoly` on $\mathcal{A}_R[x]$. -/
theorem mul_leftDemazureSinglePoly (i : ℕ) (f : DoubleGrothSinglePoly R) :
    MvPolynomial.C (tSingle R i - tSingle R (i + 1)) * leftDemazureSinglePoly R i f =
      -(MvPolynomial.C (1 + betaSingle R * tSingle R i) * f -
        MvPolynomial.C (1 + betaSingle R * tSingle R (i + 1)) * swapTSinglePolyEquiv R i f) := by
  ext m; simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_neg, MvPolynomial.coeff_sub,
    coeff_leftDemazureSinglePoly, coeff_swapTSinglePolyEquiv, mul_leftDemazureSingle]
theorem leftDemazureSinglePoly_eq_iff (i : ℕ) {f g : DoubleGrothSinglePoly R} :
    leftDemazureSinglePoly R i f = g ↔
      MvPolynomial.C (tSingle R i - tSingle R (i + 1)) * g =
        -(MvPolynomial.C (1 + betaSingle R * tSingle R i) * f -
          MvPolynomial.C (1 + betaSingle R * tSingle R (i + 1)) * swapTSinglePolyEquiv R i f) := by
  refine ⟨fun h ↦ h ▸ mul_leftDemazureSinglePoly i f, fun h ↦ ?_⟩
  ext m; rw [coeff_leftDemazureSinglePoly, leftDemazureSingle_eq_iff]
  simpa only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_neg, MvPolynomial.coeff_sub,
    coeff_swapTSinglePolyEquiv] using congrArg (fun p ↦ p.coeff m) h
@[simp, grind =] theorem leftDemazureSingle_one (i : ℕ) :
    leftDemazureSingle R i 1 = -betaSingle R := by rw [leftDemazureSingle_eq_iff, map_one]; ring
@[simp, grind =] theorem leftDemazureSingle_tSingle_succ (i : ℕ) :
    leftDemazureSingle R i (tSingle R (i + 1)) = 1 := by
  rw [leftDemazureSingle_eq_iff, swapTSingleEquiv_tSingle_succ]; ring
/-- Action of $\varpi_i$ on $t_i$: $\varpi_i(t_i) = -1 - \beta(t_i + t_{i+1})$. -/
theorem leftDemazureSingle_tSingle_self (i : ℕ) :
    leftDemazureSingle R i (tSingle R i) = -1 - betaSingle R * (tSingle R i + tSingle R (i + 1)) :=
  by rw [leftDemazureSingle_eq_iff, swapTSingleEquiv_tSingle_self]; ring
/-- Cleared-denominator identity
$(t_i - t_{i+1}) \varpi_i(f) = -((1 + \beta t_i) f - (1 + \beta t_{i+1}) s_i^t(f))$ in
$\mathcal{B}_R$. -/
theorem mul_leftDemazureT (i : ℕ) (f : DoubleGrothCoeff R) :
    (tCoeff R i - tCoeff R (i + 1)) * leftDemazureT R i f =
      -((1 + betaCoeff R * tCoeff R i) * f -
        (1 + betaCoeff R * tCoeff R (i + 1)) * swapTCoeffEquiv R i f) :=
  (existsUnique_leftDemazureT R i f).exists.choose_spec
theorem leftDemazureT_eq_iff (i : ℕ) {f g : DoubleGrothCoeff R} :
    leftDemazureT R i f = g ↔
      (tCoeff R i - tCoeff R (i + 1)) * g =
        -((1 + betaCoeff R * tCoeff R i) * f -
          (1 + betaCoeff R * tCoeff R (i + 1)) * swapTCoeffEquiv R i f) :=
  ⟨fun h ↦ h ▸ mul_leftDemazureT i f,
    fun h ↦ (existsUnique_leftDemazureT R i f).unique (mul_leftDemazureT i f) h⟩
@[simp, grind =] theorem coeff_leftDemazureTPoly (i : ℕ) (f : DoubleGrothPoly R) (m : ℕ →₀ ℕ) :
    (leftDemazureTPoly R i f).coeff m = leftDemazureT R i (f.coeff m) :=
  coeff_mapCoeffLinearMap (leftDemazureT R i) f m
@[simp, grind =] theorem leftDemazureTPoly_C (i : ℕ) (c : DoubleGrothCoeff R) :
    leftDemazureTPoly R i (MvPolynomial.C c) = MvPolynomial.C (leftDemazureT R i c) :=
  mapCoeffLinearMap_C (leftDemazureT R i) c
/-- Cleared-denominator identity for `leftDemazureTPoly` on $\mathcal{B}_R[x]$. -/
theorem mul_leftDemazureTPoly (i : ℕ) (f : DoubleGrothPoly R) :
    MvPolynomial.C (tCoeff R i - tCoeff R (i + 1)) * leftDemazureTPoly R i f =
      -(MvPolynomial.C (1 + betaCoeff R * tCoeff R i) * f -
        MvPolynomial.C (1 + betaCoeff R * tCoeff R (i + 1)) * swapTPolyEquiv R i f) := by
  ext m; simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_neg, MvPolynomial.coeff_sub,
    coeff_leftDemazureTPoly, coeff_swapTPolyEquiv, mul_leftDemazureT]
theorem leftDemazureTPoly_eq_iff (i : ℕ) {f g : DoubleGrothPoly R} :
    leftDemazureTPoly R i f = g ↔
      MvPolynomial.C (tCoeff R i - tCoeff R (i + 1)) * g =
        -(MvPolynomial.C (1 + betaCoeff R * tCoeff R i) * f -
          MvPolynomial.C (1 + betaCoeff R * tCoeff R (i + 1)) * swapTPolyEquiv R i f) := by
  refine ⟨fun h ↦ h ▸ mul_leftDemazureTPoly i f, fun h ↦ ?_⟩
  ext m; rw [coeff_leftDemazureTPoly, leftDemazureT_eq_iff]
  simpa only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_neg, MvPolynomial.coeff_sub,
    coeff_swapTPolyEquiv] using congrArg (fun p ↦ p.coeff m) h
@[simp, grind =] theorem leftDemazureT_one (i : ℕ) : leftDemazureT R i 1 = -betaCoeff R := by
  rw [leftDemazureT_eq_iff, map_one]; ring
/-- Cleared-denominator identity
$(y_i - y_{i+1}) \varphi_i(f) = -((1 + \beta y_i) f - (1 + \beta y_{i+1}) s_i^y(f))$ in
$\mathcal{B}_R$. -/
theorem mul_leftDemazureY (i : ℕ) (f : DoubleGrothCoeff R) :
    (yCoeff R i - yCoeff R (i + 1)) * leftDemazureY R i f =
      -((1 + betaCoeff R * yCoeff R i) * f -
        (1 + betaCoeff R * yCoeff R (i + 1)) * swapYCoeffEquiv R i f) :=
  (existsUnique_leftDemazureY R i f).exists.choose_spec
theorem leftDemazureY_eq_iff (i : ℕ) {f g : DoubleGrothCoeff R} :
    leftDemazureY R i f = g ↔
      (yCoeff R i - yCoeff R (i + 1)) * g =
        -((1 + betaCoeff R * yCoeff R i) * f -
          (1 + betaCoeff R * yCoeff R (i + 1)) * swapYCoeffEquiv R i f) :=
  ⟨fun h ↦ h ▸ mul_leftDemazureY i f,
    fun h ↦ (existsUnique_leftDemazureY R i f).unique (mul_leftDemazureY i f) h⟩
@[simp, grind =] theorem coeff_leftDemazureYPoly (i : ℕ) (f : DoubleGrothPoly R) (m : ℕ →₀ ℕ) :
    (leftDemazureYPoly R i f).coeff m = leftDemazureY R i (f.coeff m) :=
  coeff_mapCoeffLinearMap (leftDemazureY R i) f m
@[simp, grind =] theorem leftDemazureYPoly_C (i : ℕ) (c : DoubleGrothCoeff R) :
    leftDemazureYPoly R i (MvPolynomial.C c) = MvPolynomial.C (leftDemazureY R i c) :=
  mapCoeffLinearMap_C (leftDemazureY R i) c
/-- Cleared-denominator identity for `leftDemazureYPoly` on $\mathcal{B}_R[x]$. -/
theorem mul_leftDemazureYPoly (i : ℕ) (f : DoubleGrothPoly R) :
    MvPolynomial.C (yCoeff R i - yCoeff R (i + 1)) * leftDemazureYPoly R i f =
      -(MvPolynomial.C (1 + betaCoeff R * yCoeff R i) * f -
        MvPolynomial.C (1 + betaCoeff R * yCoeff R (i + 1)) * swapYPolyEquiv R i f) := by
  ext m; simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_neg, MvPolynomial.coeff_sub,
    coeff_leftDemazureYPoly, coeff_swapYPolyEquiv, mul_leftDemazureY]
theorem leftDemazureYPoly_eq_iff (i : ℕ) {f g : DoubleGrothPoly R} :
    leftDemazureYPoly R i f = g ↔
      MvPolynomial.C (yCoeff R i - yCoeff R (i + 1)) * g =
        -(MvPolynomial.C (1 + betaCoeff R * yCoeff R i) * f -
          MvPolynomial.C (1 + betaCoeff R * yCoeff R (i + 1)) * swapYPolyEquiv R i f) := by
  refine ⟨fun h ↦ h ▸ mul_leftDemazureYPoly i f, fun h ↦ ?_⟩
  ext m; rw [coeff_leftDemazureYPoly, leftDemazureY_eq_iff]
  simpa only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_neg, MvPolynomial.coeff_sub,
    coeff_swapYPolyEquiv] using congrArg (fun p ↦ p.coeff m) h
@[simp, grind =] theorem leftDemazureY_one (i : ℕ) : leftDemazureY R i 1 = -betaCoeff R := by
  rw [leftDemazureY_eq_iff, map_one]; ring

/-! #### Swap invariance of outputs -/

/-- Every output $\varpi_i(f) \in \mathcal{A}_R$ is $s_i^t$-invariant. -/
@[simp, grind =] theorem swapTSingleEquiv_leftDemazureSingle (i : ℕ)
    (f : DoubleGrothSingleCoeff R) :
    swapTSingleEquiv R i (leftDemazureSingle R i f) = leftDemazureSingle R i f :=
  swap_demazure_eq_self (swapTSingleEquiv R i) (swapTSingleEquiv_involutive i)
    (swapTSingleEquiv_tSingle_self i) (swapTSingleEquiv_betaSingle i)
    (isRegular_tSingle_sub (by omega)) (mul_leftDemazureSingle i f)
@[simp, grind =] theorem swapTSinglePolyEquiv_leftDemazureSinglePoly (i : ℕ)
    (f : DoubleGrothSinglePoly R) :
    swapTSinglePolyEquiv R i (leftDemazureSinglePoly R i f) = leftDemazureSinglePoly R i f := by
  ext m; simp

/-- Every output $\varpi_i(f) \in \mathcal{B}_R$ is $s_i^t$-invariant. -/
@[simp, grind =] theorem swapTCoeffEquiv_leftDemazureT (i : ℕ) (f : DoubleGrothCoeff R) :
    swapTCoeffEquiv R i (leftDemazureT R i f) = leftDemazureT R i f :=
  swap_demazure_eq_self (swapTCoeffEquiv R i) (swapTCoeffEquiv_involutive i)
    (swapTCoeffEquiv_tCoeff_self i) (swapTCoeffEquiv_betaCoeff i)
    (isRegular_tCoeff_sub (by omega)) (mul_leftDemazureT i f)
@[simp, grind =] theorem swapTPolyEquiv_leftDemazureTPoly (i : ℕ) (f : DoubleGrothPoly R) :
    swapTPolyEquiv R i (leftDemazureTPoly R i f) = leftDemazureTPoly R i f := by ext m; simp

/-- Every output $\varphi_i(f) \in \mathcal{B}_R$ is $s_i^y$-invariant. -/
@[simp, grind =] theorem swapYCoeffEquiv_leftDemazureY (i : ℕ) (f : DoubleGrothCoeff R) :
    swapYCoeffEquiv R i (leftDemazureY R i f) = leftDemazureY R i f :=
  swap_demazure_eq_self (swapYCoeffEquiv R i) (swapYCoeffEquiv_involutive i)
    (swapYCoeffEquiv_yCoeff_self i) (swapYCoeffEquiv_betaCoeff i)
    (isRegular_yCoeff_sub (by omega)) (mul_leftDemazureY i f)
@[simp, grind =] theorem swapYPolyEquiv_leftDemazureYPoly (i : ℕ) (f : DoubleGrothPoly R) :
    swapYPolyEquiv R i (leftDemazureYPoly R i f) = leftDemazureYPoly R i f := by ext m; simp

/-! #### Compatibility with inclusions, `swapTYEquiv`, and $\beta = 0$ specializations -/

/-- $\iota_t \circ \varpi_i = \varpi_i \circ \iota_t$ from $\mathcal{A}_R$ to $\mathcal{B}_R$. -/
@[simp, grind =] theorem inlSingleHom_leftDemazureSingle (i : ℕ) (f : DoubleGrothSingleCoeff R) :
    inlSingleHom R (leftDemazureSingle R i f) = leftDemazureT R i (inlSingleHom R f) := by
  symm; rw [leftDemazureT_eq_iff]
  simpa only [map_mul, map_sub, map_neg, map_add, map_one, inlSingleHom_tSingle,
    inlSingleHom_betaSingle, swapTCoeffEquiv_inlSingleHom] using
    congrArg (inlSingleHom R) (mul_leftDemazureSingle i f)
/-- $\iota_t \circ \varpi_i = \varpi_i \circ \iota_t$ from $\mathcal{A}_R[x]$ to
$\mathcal{B}_R[x]$. -/
@[simp, grind =] theorem inlSinglePolyHom_leftDemazureSinglePoly (i : ℕ)
    (f : DoubleGrothSinglePoly R) :
    inlSinglePolyHom R (leftDemazureSinglePoly R i f) =
      leftDemazureTPoly R i (inlSinglePolyHom R f) := by
  ext m; simp [inlSinglePolyHom_def, MvPolynomial.coeff_map]
/-- $\iota_y \circ \varpi_i = \varphi_i \circ \iota_y$ from $\mathcal{A}_R$ to $\mathcal{B}_R$. -/
@[simp, grind =] theorem inrSingleHom_leftDemazureSingle (i : ℕ) (f : DoubleGrothSingleCoeff R) :
    inrSingleHom R (leftDemazureSingle R i f) = leftDemazureY R i (inrSingleHom R f) := by
  symm; rw [leftDemazureY_eq_iff]
  simpa only [map_mul, map_sub, map_neg, map_add, map_one, inrSingleHom_tSingle,
    inrSingleHom_betaSingle, swapYCoeffEquiv_inrSingleHom] using
    congrArg (inrSingleHom R) (mul_leftDemazureSingle i f)
/-- $\iota_y \circ \varpi_i = \varphi_i \circ \iota_y$ from $\mathcal{A}_R[x]$ to
$\mathcal{B}_R[x]$. -/
@[simp, grind =] theorem inrSinglePolyHom_leftDemazureSinglePoly (i : ℕ)
    (f : DoubleGrothSinglePoly R) :
    inrSinglePolyHom R (leftDemazureSinglePoly R i f) =
      leftDemazureYPoly R i (inrSinglePolyHom R f) := by
  ext m; simp [inrSinglePolyHom_def, MvPolynomial.coeff_map]
/-- $\tau_{t, y} \circ \varpi_i = \varphi_i \circ \tau_{t, y}$ on $\mathcal{B}_R$. -/
@[simp, grind =] theorem swapTYEquiv_leftDemazureT (i : ℕ) (f : DoubleGrothCoeff R) :
    swapTYEquiv R (leftDemazureT R i f) = leftDemazureY R i (swapTYEquiv R f) := by
  symm; rw [leftDemazureY_eq_iff]
  simpa only [map_mul, map_sub, map_neg, map_add, map_one, swapTYEquiv_tCoeff,
    swapTYEquiv_betaCoeff, swapTYEquiv_swapTCoeffEquiv] using
    congrArg (swapTYEquiv R) (mul_leftDemazureT i f)
/-- $\tau_{t, y} \circ \varphi_i = \varpi_i \circ \tau_{t, y}$ on $\mathcal{B}_R$. -/
@[simp, grind =] theorem swapTYEquiv_leftDemazureY (i : ℕ) (f : DoubleGrothCoeff R) :
    swapTYEquiv R (leftDemazureY R i f) = leftDemazureT R i (swapTYEquiv R f) := by
  symm; rw [leftDemazureT_eq_iff]
  simpa only [map_mul, map_sub, map_neg, map_add, map_one, swapTYEquiv_yCoeff,
    swapTYEquiv_betaCoeff, swapTYEquiv_swapYCoeffEquiv] using
    congrArg (swapTYEquiv R) (mul_leftDemazureY i f)

/-- At $\beta = 0$, $\varpi_i$ on $\mathcal{A}_R$ specializes to $-\partial^{s_i, t}$. -/
@[simp, grind =] theorem betaZeroSingleHom_leftDemazureSingle (i : ℕ)
    (f : DoubleGrothSingleCoeff R) :
    betaZeroSingleHom R (leftDemazureSingle R i f) = -adjNatDivDiff R i (betaZeroSingleHom R f) :=
  MvPolynomial.isLeftRegular_X_sub_X (show i ≠ i + 1 by omega) <| by
    dsimp only
    have hm := congrArg (betaZeroSingleHom R) (mul_leftDemazureSingle i f)
    simp only [map_mul, map_sub, map_neg, map_add, map_one, betaZeroSingleHom_tSingle,
      betaZeroSingleHom_betaSingle, zero_mul, add_zero, one_mul,
      betaZeroSingleHom_swapTSingleEquiv] at hm
    rw [hm, mul_neg, mul_adjNatDivDiff]
/-- At $\beta = 0$, $\varpi_i$ on $\mathcal{B}_R$ specializes to $-\partial^{s_i, t}$ on the outer
variables of `DoublePoly R`. -/
@[simp, grind =] theorem betaZeroCoeffHom_leftDemazureT (i : ℕ) (f : DoubleGrothCoeff R) :
    betaZeroCoeffHom R (leftDemazureT R i f) =
      -adjNatDivDiff (MvPolynomial ℕ R) i (betaZeroCoeffHom R f) :=
  MvPolynomial.isLeftRegular_X_sub_X (show i ≠ i + 1 by omega) <| by
    dsimp only
    have hm := congrArg (betaZeroCoeffHom R) (mul_leftDemazureT i f)
    simp only [map_mul, map_sub, map_neg, map_add, map_one, betaZeroCoeffHom_tCoeff, xPoly_def,
      betaZeroCoeffHom_betaCoeff, zero_mul, add_zero, one_mul,
      betaZeroCoeffHom_swapTCoeffEquiv] at hm
    rw [hm, mul_neg, mul_adjNatDivDiff]
/-- At $\beta = 0$, $\varphi_i$ on $\mathcal{B}_R$ acts on each $x$-monomial coefficient of
`DoublePoly R` as $-\partial^{s_i, y}$. -/
theorem coeff_betaZeroCoeffHom_leftDemazureY (i : ℕ) (f : DoubleGrothCoeff R) (m : ℕ →₀ ℕ) :
    (betaZeroCoeffHom R (leftDemazureY R i f)).coeff m =
      -adjNatDivDiff R i ((betaZeroCoeffHom R f).coeff m) :=
  MvPolynomial.isLeftRegular_X_sub_X (show i ≠ i + 1 by omega) <| by
    dsimp only
    have hm : ((yPoly i - yPoly (i + 1)) * betaZeroCoeffHom R (leftDemazureY R i f)).coeff m =
        (-(betaZeroCoeffHom R f -
          MvPolynomial.map (MvPolynomial.rename (R := R) (Equiv.swap i (i + 1))).toRingHom
            (betaZeroCoeffHom R f))).coeff m := by
      simpa only [map_mul, map_sub, map_neg, map_add, map_one, betaZeroCoeffHom_yCoeff,
        betaZeroCoeffHom_betaCoeff, zero_mul, add_zero, one_mul,
        betaZeroCoeffHom_swapYCoeffEquiv] using
        congrArg (fun p : DoublePoly R ↦ p.coeff m)
          (congrArg (betaZeroCoeffHom R) (mul_leftDemazureY i f))
    simp only [yPoly_def, sub_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_neg, MvPolynomial.coeff_map] at hm
    rw [← sub_mul] at hm; rw [hm, mul_neg, mul_adjNatDivDiff]; rfl
/-- At $\beta = 0$, $\varphi_i$ on $\mathcal{B}_R$ specializes to coefficientwise
$-\partial^{s_i, y}$ on `DoublePoly R`. -/
@[simp, grind =] theorem betaZeroCoeffHom_leftDemazureY (i : ℕ) (f : DoubleGrothCoeff R) :
    betaZeroCoeffHom R (leftDemazureY R i f) =
      AddMonoidAlgebra.ofCoeff
        (Finsupp.mapRange (-adjNatDivDiff R i) (map_zero _)
          (AddMonoidAlgebra.coeff (betaZeroCoeffHom R f))) := by
  ext m; rw [coeff_betaZeroCoeffHom_leftDemazureY]; rfl

/-! #### Cleared-denominator Leibniz laws and invariant-factor linearity -/

/-- Cleared-denominator Leibniz law for $\varpi_i$ on $\mathcal{A}_R$. -/
theorem mul_leftDemazureSingle_mul (i : ℕ) (f g : DoubleGrothSingleCoeff R) :
    (tSingle R i - tSingle R (i + 1)) * leftDemazureSingle R i (f * g) =
      (tSingle R i - tSingle R (i + 1)) * (swapTSingleEquiv R i f * leftDemazureSingle R i g) -
        (1 + betaSingle R * tSingle R i) * (f - swapTSingleEquiv R i f) * g :=
  mul_demazure_mul_identity (swapTSingleEquiv R i) (mul_leftDemazureSingle i (f * g))
    (mul_leftDemazureSingle i g)
/-- Cleared-denominator Leibniz law for $\varpi_i$ on $\mathcal{A}_R[x]$. -/
theorem mul_leftDemazureSinglePoly_mul (i : ℕ) (f g : DoubleGrothSinglePoly R) :
    MvPolynomial.C (tSingle R i - tSingle R (i + 1)) * leftDemazureSinglePoly R i (f * g) =
      MvPolynomial.C (tSingle R i - tSingle R (i + 1)) *
          (swapTSinglePolyEquiv R i f * leftDemazureSinglePoly R i g) -
        MvPolynomial.C (1 + betaSingle R * tSingle R i) * (f - swapTSinglePolyEquiv R i f) * g :=
  mul_demazure_mul_identity (swapTSinglePolyEquiv R i) (mul_leftDemazureSinglePoly i (f * g))
    (mul_leftDemazureSinglePoly i g)
/-- Cleared-denominator Leibniz law for $\varpi_i$ on $\mathcal{B}_R$. -/
theorem mul_leftDemazureT_mul (i : ℕ) (f g : DoubleGrothCoeff R) :
    (tCoeff R i - tCoeff R (i + 1)) * leftDemazureT R i (f * g) =
      (tCoeff R i - tCoeff R (i + 1)) * (swapTCoeffEquiv R i f * leftDemazureT R i g) -
        (1 + betaCoeff R * tCoeff R i) * (f - swapTCoeffEquiv R i f) * g :=
  mul_demazure_mul_identity (swapTCoeffEquiv R i) (mul_leftDemazureT i (f * g))
    (mul_leftDemazureT i g)
/-- Cleared-denominator Leibniz law for $\varpi_i$ on $\mathcal{B}_R[x]$. -/
theorem mul_leftDemazureTPoly_mul (i : ℕ) (f g : DoubleGrothPoly R) :
    MvPolynomial.C (tCoeff R i - tCoeff R (i + 1)) * leftDemazureTPoly R i (f * g) =
      MvPolynomial.C (tCoeff R i - tCoeff R (i + 1)) *
          (swapTPolyEquiv R i f * leftDemazureTPoly R i g) -
        MvPolynomial.C (1 + betaCoeff R * tCoeff R i) * (f - swapTPolyEquiv R i f) * g :=
  mul_demazure_mul_identity (swapTPolyEquiv R i) (mul_leftDemazureTPoly i (f * g))
    (mul_leftDemazureTPoly i g)
/-- Scalar-factor specialization of `mul_leftDemazureTPoly_mul` for `MvPolynomial.C c * g`. -/
theorem mul_leftDemazureTPoly_C_mul (i : ℕ) (c : DoubleGrothCoeff R) (g : DoubleGrothPoly R) :
    MvPolynomial.C (tCoeff R i - tCoeff R (i + 1)) *
        leftDemazureTPoly R i (MvPolynomial.C c * g) =
      MvPolynomial.C ((tCoeff R i - tCoeff R (i + 1)) * swapTCoeffEquiv R i c) *
          leftDemazureTPoly R i g -
        MvPolynomial.C ((1 + betaCoeff R * tCoeff R i) * (c - swapTCoeffEquiv R i c)) * g := by
  rw [mul_leftDemazureTPoly_mul, swapTPolyEquiv_C, ← map_sub MvPolynomial.C, ← mul_assoc,
    ← map_mul MvPolynomial.C, ← map_mul MvPolynomial.C]
/-- Cleared-denominator Leibniz law for $\varphi_i$ on $\mathcal{B}_R$. -/
theorem mul_leftDemazureY_mul (i : ℕ) (f g : DoubleGrothCoeff R) :
    (yCoeff R i - yCoeff R (i + 1)) * leftDemazureY R i (f * g) =
      (yCoeff R i - yCoeff R (i + 1)) * (swapYCoeffEquiv R i f * leftDemazureY R i g) -
        (1 + betaCoeff R * yCoeff R i) * (f - swapYCoeffEquiv R i f) * g :=
  mul_demazure_mul_identity (swapYCoeffEquiv R i) (mul_leftDemazureY i (f * g))
    (mul_leftDemazureY i g)
/-- Cleared-denominator Leibniz law for $\varphi_i$ on $\mathcal{B}_R[x]$. -/
theorem mul_leftDemazureYPoly_mul (i : ℕ) (f g : DoubleGrothPoly R) :
    MvPolynomial.C (yCoeff R i - yCoeff R (i + 1)) * leftDemazureYPoly R i (f * g) =
      MvPolynomial.C (yCoeff R i - yCoeff R (i + 1)) *
          (swapYPolyEquiv R i f * leftDemazureYPoly R i g) -
        MvPolynomial.C (1 + betaCoeff R * yCoeff R i) * (f - swapYPolyEquiv R i f) * g :=
  mul_demazure_mul_identity (swapYPolyEquiv R i) (mul_leftDemazureYPoly i (f * g))
    (mul_leftDemazureYPoly i g)

/-- On $s_i^t$-invariant elements of $\mathcal{A}_R$, $\varpi_i(f) = -\beta f$. -/
theorem leftDemazureSingle_of_swap_eq {i : ℕ} {f : DoubleGrothSingleCoeff R}
    (hf : swapTSingleEquiv R i f = f) : leftDemazureSingle R i f = -betaSingle R * f := by
  rw [leftDemazureSingle_eq_iff, hf]; ring
/-- $s_i^t$-invariant factors pull out of `leftDemazureSingle` on $\mathcal{A}_R$. -/
theorem leftDemazureSingle_mul_of_swap_eq {i : ℕ} {f : DoubleGrothSingleCoeff R}
    (hf : swapTSingleEquiv R i f = f) (g : DoubleGrothSingleCoeff R) :
    leftDemazureSingle R i (f * g) = f * leftDemazureSingle R i g :=
  demazure_mul_of_swap_eq (swapTSingleEquiv R i) (isRegular_tSingle_sub (by omega))
    (mul_leftDemazureSingle_mul i f g) hf
/-- On $s_i^t$-invariant polynomials in $\mathcal{A}_R[x]$, $\varpi_i(f) = -\beta f$. -/
theorem leftDemazureSinglePoly_of_swap_eq {i : ℕ} {f : DoubleGrothSinglePoly R}
    (hf : swapTSinglePolyEquiv R i f = f) :
    leftDemazureSinglePoly R i f = -MvPolynomial.C (betaSingle R) * f := by
  rw [leftDemazureSinglePoly_eq_iff, hf, map_add, map_add, map_one, map_mul, map_mul, map_sub]; ring
/-- $s_i^t$-invariant factors pull out on the left of `leftDemazureSinglePoly`. -/
theorem leftDemazureSinglePoly_mul_of_swap_eq {i : ℕ} {f : DoubleGrothSinglePoly R}
    (hf : swapTSinglePolyEquiv R i f = f) (g : DoubleGrothSinglePoly R) :
    leftDemazureSinglePoly R i (f * g) = f * leftDemazureSinglePoly R i g :=
  demazure_mul_of_swap_eq (swapTSinglePolyEquiv R i)
    (by simpa only [tSinglePoly_def, map_sub] using
      isRegular_tSinglePoly_sub (R := R) (i := i) (j := i + 1) (by omega))
    (mul_leftDemazureSinglePoly_mul i f g) hf
/-- $s_i^t$-invariant factors pull out on the right of `leftDemazureSinglePoly`. -/
theorem leftDemazureSinglePoly_mul_of_swap_eq_right {i : ℕ} (f : DoubleGrothSinglePoly R)
    {g : DoubleGrothSinglePoly R} (hg : swapTSinglePolyEquiv R i g = g) :
    leftDemazureSinglePoly R i (f * g) = leftDemazureSinglePoly R i f * g := by
  rw [mul_comm f g, leftDemazureSinglePoly_mul_of_swap_eq hg, mul_comm]

/-- On $s_i^t$-invariant elements of $\mathcal{B}_R$, $\varpi_i(f) = -\beta f$. -/
theorem leftDemazureT_of_swap_eq {i : ℕ} {f : DoubleGrothCoeff R}
    (hf : swapTCoeffEquiv R i f = f) : leftDemazureT R i f = -betaCoeff R * f := by
  rw [leftDemazureT_eq_iff, hf]; ring
/-- $s_i^t$-invariant factors pull out of `leftDemazureT` on $\mathcal{B}_R$. -/
theorem leftDemazureT_mul_of_swap_eq {i : ℕ} {f : DoubleGrothCoeff R}
    (hf : swapTCoeffEquiv R i f = f) (g : DoubleGrothCoeff R) :
    leftDemazureT R i (f * g) = f * leftDemazureT R i g :=
  demazure_mul_of_swap_eq (swapTCoeffEquiv R i) (isRegular_tCoeff_sub (by omega))
    (mul_leftDemazureT_mul i f g) hf
/-- On $s_i^t$-invariant polynomials in $\mathcal{B}_R[x]$, $\varpi_i(f) = -\beta f$. -/
theorem leftDemazureTPoly_of_swap_eq {i : ℕ} {f : DoubleGrothPoly R}
    (hf : swapTPolyEquiv R i f = f) :
    leftDemazureTPoly R i f = -MvPolynomial.C (betaCoeff R) * f := by
  rw [leftDemazureTPoly_eq_iff, hf, map_add, map_add, map_one, map_mul, map_mul, map_sub]; ring
/-- $s_i^t$-invariant factors pull out on the left of `leftDemazureTPoly`. -/
theorem leftDemazureTPoly_mul_of_swap_eq {i : ℕ} {f : DoubleGrothPoly R}
    (hf : swapTPolyEquiv R i f = f) (g : DoubleGrothPoly R) :
    leftDemazureTPoly R i (f * g) = f * leftDemazureTPoly R i g :=
  demazure_mul_of_swap_eq (swapTPolyEquiv R i)
    (by simpa only [tGrothPoly_def, map_sub] using
      isRegular_tGrothPoly_sub (R := R) (i := i) (j := i + 1) (by omega))
    (mul_leftDemazureTPoly_mul i f g) hf
/-- $s_i^t$-invariant factors pull out on the right of `leftDemazureTPoly`. -/
theorem leftDemazureTPoly_mul_of_swap_eq_right {i : ℕ} (f : DoubleGrothPoly R)
    {g : DoubleGrothPoly R} (hg : swapTPolyEquiv R i g = g) :
    leftDemazureTPoly R i (f * g) = leftDemazureTPoly R i f * g := by
  rw [mul_comm f g, leftDemazureTPoly_mul_of_swap_eq hg, mul_comm]
/-- Polynomials in $x$ and $y$ (`inrSinglePolyHom R f`) pull out of `leftDemazureTPoly`. -/
@[simp, grind =] theorem leftDemazureTPoly_inrSinglePolyHom_mul (i : ℕ)
    (f : DoubleGrothSinglePoly R) (g : DoubleGrothPoly R) :
    leftDemazureTPoly R i (inrSinglePolyHom R f * g) =
      inrSinglePolyHom R f * leftDemazureTPoly R i g :=
  leftDemazureTPoly_mul_of_swap_eq (swapTPolyEquiv_inrSinglePolyHom i f) g

/-- On $s_i^y$-invariant elements of $\mathcal{B}_R$, $\varphi_i(f) = -\beta f$. -/
theorem leftDemazureY_of_swap_eq {i : ℕ} {f : DoubleGrothCoeff R}
    (hf : swapYCoeffEquiv R i f = f) : leftDemazureY R i f = -betaCoeff R * f := by
  rw [leftDemazureY_eq_iff, hf]; ring
/-- $s_i^y$-invariant factors pull out of `leftDemazureY` on $\mathcal{B}_R$. -/
theorem leftDemazureY_mul_of_swap_eq {i : ℕ} {f : DoubleGrothCoeff R}
    (hf : swapYCoeffEquiv R i f = f) (g : DoubleGrothCoeff R) :
    leftDemazureY R i (f * g) = f * leftDemazureY R i g :=
  demazure_mul_of_swap_eq (swapYCoeffEquiv R i) (isRegular_yCoeff_sub (by omega))
    (mul_leftDemazureY_mul i f g) hf
/-- On $s_i^y$-invariant polynomials in $\mathcal{B}_R[x]$, $\varphi_i(f) = -\beta f$. -/
theorem leftDemazureYPoly_of_swap_eq {i : ℕ} {f : DoubleGrothPoly R}
    (hf : swapYPolyEquiv R i f = f) :
    leftDemazureYPoly R i f = -MvPolynomial.C (betaCoeff R) * f := by
  rw [leftDemazureYPoly_eq_iff, hf, map_add, map_add, map_one, map_mul, map_mul, map_sub]; ring
/-- $s_i^y$-invariant factors pull out on the left of `leftDemazureYPoly`. -/
theorem leftDemazureYPoly_mul_of_swap_eq {i : ℕ} {f : DoubleGrothPoly R}
    (hf : swapYPolyEquiv R i f = f) (g : DoubleGrothPoly R) :
    leftDemazureYPoly R i (f * g) = f * leftDemazureYPoly R i g :=
  demazure_mul_of_swap_eq (swapYPolyEquiv R i)
    (by simpa only [yGrothPoly_def, map_sub] using
      isRegular_yGrothPoly_sub (R := R) (i := i) (j := i + 1) (by omega))
    (mul_leftDemazureYPoly_mul i f g) hf
/-- $s_i^y$-invariant factors pull out on the right of `leftDemazureYPoly`. -/
theorem leftDemazureYPoly_mul_of_swap_eq_right {i : ℕ} (f : DoubleGrothPoly R)
    {g : DoubleGrothPoly R} (hg : swapYPolyEquiv R i g = g) :
    leftDemazureYPoly R i (f * g) = leftDemazureYPoly R i f * g := by
  rw [mul_comm f g, leftDemazureYPoly_mul_of_swap_eq hg, mul_comm]
/-- Polynomials in $x$ and $t$ (`inlSinglePolyHom R g`) pull out on the right of
`leftDemazureYPoly`. -/
@[simp, grind =] theorem leftDemazureYPoly_mul_inlSinglePolyHom (i : ℕ) (f : DoubleGrothPoly R)
    (g : DoubleGrothSinglePoly R) :
    leftDemazureYPoly R i (f * inlSinglePolyHom R g) =
      leftDemazureYPoly R i f * inlSinglePolyHom R g :=
  leftDemazureYPoly_mul_of_swap_eq_right f (swapYPolyEquiv_inlSinglePolyHom i g)

/-! #### Commutation with right $\beta$-Demazure operators and formal-group evaluation -/

/-- Right $\beta$-Demazure operators $\pi_j$ commute with $\varpi_i$ on $\mathcal{A}_R[x]$. -/
theorem betaDemazure_leftDemazureSinglePoly (i j : ℕ) (f : DoubleGrothSinglePoly R) :
    betaDemazure (DoubleGrothSingleCoeff R) (betaSingle R) j (leftDemazureSinglePoly R i f) =
      leftDemazureSinglePoly R i (betaDemazure (DoubleGrothSingleCoeff R) (betaSingle R) j f) :=
  betaDemazure_mapCoeffLinearMap (leftDemazureSingle R i) (betaSingle R)
    (leftDemazureSingle_mul_of_swap_eq (swapTSingleEquiv_betaSingle i)) j f
/-- Permutation $\beta$-Demazure operators $\pi_w$ commute with $\varpi_i$ on $\mathcal{A}_R[x]$. -/
theorem betaDemazurePerm_leftDemazureSinglePoly (i : ℕ) (w : SymmInf)
    (f : DoubleGrothSinglePoly R) :
    betaDemazurePerm (DoubleGrothSingleCoeff R) (betaSingle R) w (leftDemazureSinglePoly R i f) =
      leftDemazureSinglePoly R i (betaDemazurePerm (DoubleGrothSingleCoeff R) (betaSingle R) w f) :=
  betaDemazurePerm_mapCoeffLinearMap (leftDemazureSingle R i) (betaSingle R)
    (leftDemazureSingle_mul_of_swap_eq (swapTSingleEquiv_betaSingle i)) w f
/-- Right $\beta$-Demazure operators $\pi_j$ commute with $\varpi_i$ on $\mathcal{B}_R[x]$. -/
theorem betaDemazure_leftDemazureTPoly (i j : ℕ) (f : DoubleGrothPoly R) :
    betaDemazure (DoubleGrothCoeff R) (betaCoeff R) j (leftDemazureTPoly R i f) =
      leftDemazureTPoly R i (betaDemazure (DoubleGrothCoeff R) (betaCoeff R) j f) :=
  betaDemazure_mapCoeffLinearMap (leftDemazureT R i) (betaCoeff R)
    (leftDemazureT_mul_of_swap_eq (swapTCoeffEquiv_betaCoeff i)) j f
/-- Permutation $\beta$-Demazure operators $\pi_w$ commute with $\varpi_i$ on $\mathcal{B}_R[x]$. -/
theorem betaDemazurePerm_leftDemazureTPoly (i : ℕ) (w : SymmInf) (f : DoubleGrothPoly R) :
    betaDemazurePerm (DoubleGrothCoeff R) (betaCoeff R) w (leftDemazureTPoly R i f) =
      leftDemazureTPoly R i (betaDemazurePerm (DoubleGrothCoeff R) (betaCoeff R) w f) :=
  betaDemazurePerm_mapCoeffLinearMap (leftDemazureT R i) (betaCoeff R)
    (leftDemazureT_mul_of_swap_eq (swapTCoeffEquiv_betaCoeff i)) w f
/-- Right $\beta$-Demazure operators $\pi_j$ commute with $\varphi_i$ on $\mathcal{B}_R[x]$. -/
theorem betaDemazure_leftDemazureYPoly (i j : ℕ) (f : DoubleGrothPoly R) :
    betaDemazure (DoubleGrothCoeff R) (betaCoeff R) j (leftDemazureYPoly R i f) =
      leftDemazureYPoly R i (betaDemazure (DoubleGrothCoeff R) (betaCoeff R) j f) :=
  betaDemazure_mapCoeffLinearMap (leftDemazureY R i) (betaCoeff R)
    (leftDemazureY_mul_of_swap_eq (swapYCoeffEquiv_betaCoeff i)) j f
/-- Permutation $\beta$-Demazure operators $\pi_w$ commute with $\varphi_i$ on
$\mathcal{B}_R[x]$. -/
theorem betaDemazurePerm_leftDemazureYPoly (i : ℕ) (w : SymmInf) (f : DoubleGrothPoly R) :
    betaDemazurePerm (DoubleGrothCoeff R) (betaCoeff R) w (leftDemazureYPoly R i f) =
      leftDemazureYPoly R i (betaDemazurePerm (DoubleGrothCoeff R) (betaCoeff R) w f) :=
  betaDemazurePerm_mapCoeffLinearMap (leftDemazureY R i) (betaCoeff R)
    (leftDemazureY_mul_of_swap_eq (swapYCoeffEquiv_betaCoeff i)) w f

/-- Evaluation of $\varpi_i$ on $x_a \ominus_\beta t_i$: $\varpi_i(x_a \ominus_\beta t_i) = 1$. -/
@[simp, grind =] theorem leftDemazureSinglePoly_xSubTSingle_self (i a : ℕ) :
    leftDemazureSinglePoly R i (xSubTSingle R a i) = 1 := by
  rw [leftDemazureSinglePoly_eq_iff, swapTSinglePolyEquiv_xSubTSingle_self]
  have h (j : ℕ) : MvPolynomial.C (1 + betaSingle R * tSingle R j) * xSubTSingle R a j =
      xSinglePoly R a - tSinglePoly R j := by
    simpa only [map_add, map_one, map_mul, ← betaSinglePoly_def, ← tSinglePoly_def] using
      one_add_mul_xSubTSingle (R := R) a j
  rw [h i, h (i + 1), tSinglePoly_def, tSinglePoly_def, map_sub]; ring

/-- For any $s_i^t$-invariant polynomial $g \in \mathcal{A}_R[x]$,
$\varpi_i((x_a \ominus_\beta t_i) g) = g$. -/
theorem leftDemazureSinglePoly_xSubTSingle_mul_of_swap_eq (i a : ℕ) {g : DoubleGrothSinglePoly R}
    (hg : swapTSinglePolyEquiv R i g = g) :
    leftDemazureSinglePoly R i (xSubTSingle R a i * g) = g := by
  rw [leftDemazureSinglePoly_mul_of_swap_eq_right _ hg, leftDemazureSinglePoly_xSubTSingle_self,
    one_mul]

/-! #### Nontriviality witnesses -/

/-- Over any nontrivial ring $R$, `swapTSingleEquiv R i` moves `tSingle R i`. -/
theorem swapTSingleEquiv_tSingle_self_ne [Nontrivial R] (i : ℕ) :
    swapTSingleEquiv R i (tSingle R i) ≠ tSingle R i := by
  rw [swapTSingleEquiv_tSingle_self]; exact sub_ne_zero.mp (tSingle_sub_ne_zero (by omega))
/-- Over any nontrivial ring $R$, `leftDemazureSinglePoly R i` acts nontrivially on
`xSubTSingle R a i`. -/
theorem leftDemazureSinglePoly_xSubTSingle_self_ne_zero [Nontrivial R] (i a : ℕ) :
    leftDemazureSinglePoly R i (xSubTSingle R a i) ≠ 0 := by
  rw [leftDemazureSinglePoly_xSubTSingle_self]; exact one_ne_zero
/-- Over any nontrivial ring $R$, `leftDemazureSingle R 0` acts nontrivially on `tSingle R 0`. -/
theorem leftDemazureSingle_tSingle_zero_ne_zero [Nontrivial R] :
    leftDemazureSingle R 0 (tSingle R 0) ≠ 0 := by
  intro h
  have hz := congrArg (MvPolynomial.eval (fun _ ↦ (0 : R)) ∘ betaZeroSingleHom R)
    ((leftDemazureSingle_tSingle_self (R := R) 0).symm.trans h)
  simp only [Function.comp_apply, map_zero, map_sub, map_neg, map_one, map_mul, map_add,
    betaZeroSingleHom_betaSingle, zero_mul, sub_zero] at hz
  exact one_ne_zero (neg_eq_zero.mp hz)
end Calculus
end OperatorsAndCalculus
end LeftDemazure
end PaperLib.Combinatorics.DoubleGrothendieck

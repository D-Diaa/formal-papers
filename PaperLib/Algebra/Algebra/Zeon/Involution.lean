module

public import PaperLib.Algebra.Algebra.Zeon.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Involutive Zeon Algebras, Neumann Inverses, and Roots

This module extends `PaperLib.ZeonAlgebra R ι` with the canonical coefficientwise involution
(`Star` / `StarRing`) induced by a star operation on the base ring `R`, together with its
fixed-point real zeon subalgebra
$\mathfrak{Z}_\iota(\mathbb{C}) = \{u \in \mathcal{Z}_\iota(\mathbb{C}) \mid \overline{u} = u\}$,
the scalar-part invertibility characterization and explicit Neumann series inverse formula, and
recursive $k$-th root extraction over $\mathbb{C}$.

## Main definitions

- `PaperLib.ZeonAlgebra.instStar`, `PaperLib.ZeonAlgebra.instStarRing`,
  `PaperLib.ZeonAlgebra.instStarModule`: coefficientwise involution
  $\overline{\sum_I u_I \zeta_I} = \sum_I \overline{u_I} \zeta_I$ fixing all basis blades.
- `PaperLib.ZeonAlgebra.realSubring`, `PaperLib.ZeonAlgebra.complexRealSubalgebra`: fixed-point
  real subring and $\mathbb{R}$-subalgebra $\{u \in \mathcal{Z}_\iota(R) \mid \overline{u} = u\}$.
- `PaperLib.ZeonAlgebra.neumannInv`: explicit finite Neumann-series inverse over a field using
  `PaperLib.ZeonAlgebra.nilpotencyIndex`.
- `PaperLib.ZeonAlgebra.finSuccEmbed`, `PaperLib.ZeonAlgebra.finPredSubset`,
  `PaperLib.ZeonAlgebra.finSuccSplitFst`, `PaperLib.ZeonAlgebra.finSuccSplitSnd`: recursive
  splitting $\mathcal{Z}_{\mathrm{Fin}\,(n+1)}(R) \cong
  \mathcal{Z}_{\mathrm{Fin}\,n}(R) + \zeta_n \mathcal{Z}_{\mathrm{Fin}\,n}(R)$.
- `PaperLib.ZeonAlgebra.recRoot`: recursive $k$-th root extraction on
  `PaperLib.ZeonAlgebra ℂ (Fin n)`.

## Main results

- `PaperLib.ZeonAlgebra.isSelfAdjoint_iff_coeff`: coordinatewise characterization of self-adjoint
  zeon elements.
- `PaperLib.ZeonAlgebra.isUnit_iff_scalarPart_isUnit`,
  `PaperLib.ZeonAlgebra.isUnit_iff_scalarPart_ne_zero`,
  `PaperLib.ZeonAlgebra.mul_neumannInv_eq_one`, `PaperLib.ZeonAlgebra.neumannInv_mul_eq_one`:
  invertibility characterization and exactness of the finite Neumann inverse.
- `PaperLib.ZeonAlgebra.finSuccEmbed_split_add_gen_mul`,
  `PaperLib.ZeonAlgebra.eq_and_eq_of_finSuccEmbed_add_gen_mul`: existence and uniqueness of the
  inductive dimension splitting.
- `PaperLib.ZeonAlgebra.pow_recRoot_eq`, `PaperLib.ZeonAlgebra.scalarPart_recRoot`,
  `PaperLib.ZeonAlgebra.exists_pow_eq`,
  `PaperLib.ZeonAlgebra.existsUnique_pow_eq_with_scalarPart`,
  `PaperLib.ZeonAlgebra.ncard_pow_eq`: existence, recursive formula, scalar-part uniqueness, and
  exact $k$-fold root count for $k$-th roots of invertible complex zeons.

## References

- G. S. Staples, *Clifford Algebras and Zeons*, World Scientific, 2019. DOI: 10.1142/11340.
- R. Schott and G. S. Staples, *Operator Calculus on Graphs*, Imperial College Press, 2012.
  DOI: 10.1142/p843.
- L. M. Dollar and G. S. Staples, *Zeon Roots*, Advances in Applied Clifford Algebras 27 (2017),
  1133–1145. DOI: 10.1007/s00006-016-0732-4.
- P. Feinsilver, *Zeon algebra, Fock space, and Markov chains*, Communications on Stochastic
  Analysis 2 (2008). DOI: 10.31390/cosa.2.2.06.
-/

public noncomputable section

namespace PaperLib

open Finset

namespace ZeonAlgebra

section Star

variable {R ι : Type*} [CommSemiring R] [StarRing R]

/-- Coefficientwise involution on `ZeonAlgebra R ι`, fixing all basis blades $\zeta_I$. -/
instance instStar : Star (ZeonAlgebra R ι) where
  star z := ⟨z.toFinsupp.mapRange star (star_zero R)⟩

@[simp, grind =]
theorem coeff_star (z : ZeonAlgebra R ι) (I : Finset ι) :
    (star z).coeff I = star (z.coeff I) := by
  rw [coeff_def, coeff_def]
  rfl

@[simp]
theorem star_blade (I : Finset ι) : star (blade R I) = blade R I := by
  classical
  ext J
  rw [coeff_star, coeff_blade]
  split_ifs <;> simp

@[simp]
theorem star_gen (i : ι) : star (gen R i) = gen R i := by
  rw [gen_def]
  exact star_blade {i}

/-- Involutive semiring structure on `ZeonAlgebra R ι` induced by `[StarRing R]`. -/
instance instStarRing : StarRing (ZeonAlgebra R ι) where
  star_involutive z := by
    ext I
    simp
  star_mul z w := by
    classical
    ext K
    simp only [coeff_star, coeff_mul, star_sum, star_mul']
    refine Finset.sum_nbij (fun I ↦ K \ I) ?_ ?_ ?_ ?_
    · intro I _
      exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro I₁ hI₁ I₂ hI₂ hEq
      have h₁ := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_coe.mp hI₁))
      have h₂ := Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_coe.mp hI₂))
      dsimp only at hEq
      rw [← h₁, ← h₂, hEq]
    · intro J hJ
      refine ⟨K \ J, Finset.mem_coe.mpr (Finset.mem_powerset.mpr Finset.sdiff_subset), ?_⟩
      exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_coe.mp hJ))
    · intro I hI
      rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp (Finset.mem_coe.mp hI)), mul_comm]
  star_add z w := by
    ext I
    simp

/-- `StarModule R (ZeonAlgebra R ι)` compatibility for the coefficientwise involution. -/
instance instStarModule : StarModule R (ZeonAlgebra R ι) where
  star_smul r z := by
    ext I
    simp

@[simp]
theorem scalarPart_star (z : ZeonAlgebra R ι) :
    scalarPart R (star z) = star (scalarPart R z) := by
  rw [scalarPart_def, scalarPart_def, coeff_star]

@[simp]
theorem gradeProj_star (k : ℕ) (z : ZeonAlgebra R ι) :
    gradeProj R k (star z) = star (gradeProj R k z) := by
  ext I
  rw [coeff_gradeProj, coeff_star, coeff_star, coeff_gradeProj]
  split_ifs <;> simp

theorem isSelfAdjoint_iff_coeff {z : ZeonAlgebra R ι} :
    IsSelfAdjoint z ↔ ∀ I : Finset ι, star (z.coeff I) = z.coeff I := by
  rw [IsSelfAdjoint, ZeonAlgebra.ext_iff]
  simp

end Star

section StarRing

variable {R ι : Type*} [CommRing R] [StarRing R]

@[simp]
theorem dualPart_star (z : ZeonAlgebra R ι) :
    (star z).dualPart = star z.dualPart := by
  ext I
  classical
  by_cases hI : I = ∅
  · subst hI
    simp [coeff_dualPart_empty]
  · have hne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hI
    rw [coeff_dualPart_of_nonempty _ hne, coeff_star, coeff_star,
      coeff_dualPart_of_nonempty _ hne]

/-- The real subring of star-fixed elements $\{u \in \mathcal{Z}_\iota(R) \mid \overline{u} = u\}$.
-/
def realSubring (R' : Type*) (ι' : Type*) [CommRing R'] [StarRing R'] :
    Subring (ZeonAlgebra R' ι') where
  carrier := {z : ZeonAlgebra R' ι' | star z = z}
  mul_mem' {a b} ha hb := by
    change star (a * b) = a * b
    rw [star_mul, mul_comm]
    change star a = a at ha
    change star b = b at hb
    rw [ha, hb]
  one_mem' := star_one _
  add_mem' {a b} ha hb := by
    change star (a + b) = a + b
    change star a = a at ha
    change star b = b at hb
    rw [star_add, ha, hb]
  zero_mem' := star_zero _
  neg_mem' {a} ha := by
    change star (-a) = -a
    change star a = a at ha
    rw [star_neg, ha]

theorem realSubring_def (z : ZeonAlgebra R ι) :
    z ∈ realSubring R ι ↔ star z = z := by rfl

@[simp, grind =]
theorem mem_realSubring_iff {z : ZeonAlgebra R ι} :
    z ∈ realSubring R ι ↔ star z = z := by rfl

/-- Real zeon subalgebra $\mathfrak{Z}_\iota(\mathbb{C}) = \{u \in \mathcal{Z}_\iota(\mathbb{C})
\mid \overline{u} = u\} \subseteq \mathcal{Z}_\iota(\mathbb{C})$ as an `ℝ`-subalgebra. -/
def complexRealSubalgebra (ι' : Type*) : Subalgebra ℝ (ZeonAlgebra ℂ ι') where
  carrier := {z : ZeonAlgebra ℂ ι' | star z = z}
  mul_mem' {a b} ha hb := (realSubring ℂ ι').mul_mem ha hb
  one_mem' := (realSubring ℂ ι').one_mem
  add_mem' {a b} ha hb := (realSubring ℂ ι').add_mem ha hb
  zero_mem' := (realSubring ℂ ι').zero_mem
  algebraMap_mem' r := by
    change star (algebraMap ℝ (ZeonAlgebra ℂ ι') r) = algebraMap ℝ (ZeonAlgebra ℂ ι') r
    ext I
    classical
    rw [IsScalarTower.algebraMap_apply ℝ ℂ (ZeonAlgebra ℂ ι'), coeff_star, coeff_algebraMap]
    split_ifs <;> simp

theorem complexRealSubalgebra_def {ι' : Type*} (z : ZeonAlgebra ℂ ι') :
    z ∈ complexRealSubalgebra ι' ↔ star z = z := by rfl

@[simp, grind =]
theorem mem_complexRealSubalgebra_iff {ι' : Type*} {z : ZeonAlgebra ℂ ι'} :
    z ∈ complexRealSubalgebra ι' ↔ star z = z := by rfl

end StarRing

section NeumannInverse

variable {R ι : Type*} [CommRing R]

/-- A zeon element `z : ZeonAlgebra R ι` is a unit if and only if its scalar part is a unit in `R`.
-/
theorem isUnit_iff_scalarPart_isUnit (z : ZeonAlgebra R ι) :
    IsUnit z ↔ IsUnit (scalarPart R z) := by
  constructor
  · intro hz
    exact hz.map (scalarPart R).toRingHom
  · intro hs
    have hu : IsUnit (algebraMap R (ZeonAlgebra R ι) (scalarPart R z)) :=
      hs.map (algebraMap R (ZeonAlgebra R ι))
    have hsplit : z = algebraMap R (ZeonAlgebra R ι) (scalarPart R z) + z.dualPart :=
      (scalarPart_add_dualPart z).symm
    rw [hsplit]
    exact (isNilpotent_dualPart z).isUnit_add_left_of_commute hu (Commute.all _ _)

/-- Over a field `K`, a zeon element is a unit if and only if its scalar part is nonzero. -/
theorem isUnit_iff_scalarPart_ne_zero {K : Type*} [Field K] (z : ZeonAlgebra K ι) :
    IsUnit z ↔ scalarPart K z ≠ 0 := by
  rw [isUnit_iff_scalarPart_isUnit, isUnit_iff_ne_zero]

/-- Explicit Neumann series inverse $\frac{1}{z_\varnothing} \sum_{j=0}^{\kappa(\mathfrak{D}z)-1}
(-1)^j z_\varnothing^{-j} (\mathfrak{D}z)^j$ over a field `K`. -/
def neumannInv {K : Type*} [Field K] (z : ZeonAlgebra K ι) : ZeonAlgebra K ι :=
  let c := scalarPart K z
  c⁻¹ • ∑ j ∈ Finset.range z.dualPart.nilpotencyIndex, ((-1 : K) ^ j * c⁻¹ ^ j) • z.dualPart ^ j

theorem neumannInv_def {K : Type*} [Field K] (z : ZeonAlgebra K ι) :
    neumannInv z =
      (scalarPart K z)⁻¹ •
        ∑ j ∈ Finset.range z.dualPart.nilpotencyIndex,
          ((-1 : K) ^ j * (scalarPart K z)⁻¹ ^ j) • z.dualPart ^ j := by rfl

private theorem sum_range_sub_succ_eq {M : Type*} [AddCommGroup M] (f : ℕ → M) (κ : ℕ) :
    ∑ j ∈ Finset.range κ, f j - ∑ j ∈ Finset.range κ, f (j + 1) = f 0 - f κ := by
  induction κ with
  | zero => simp
  | succ κ ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_sub_add_comm, ih]
    abel

private theorem mul_neumann_sum {K : Type*} [Field K] {c : K} (hc : c ≠ 0)
    {d : ZeonAlgebra K ι} {κ : ℕ} (hκ : d ^ κ = 0) :
    (algebraMap K (ZeonAlgebra K ι) c + d) *
        (c⁻¹ • ∑ j ∈ Finset.range κ, ((-1 : K) ^ j * c⁻¹ ^ j) • d ^ j) = 1 := by
  have h1 :
      algebraMap K (ZeonAlgebra K ι) c *
          (c⁻¹ • ∑ j ∈ Finset.range κ, ((-1 : K) ^ j * c⁻¹ ^ j) • d ^ j) =
        ∑ j ∈ Finset.range κ, ((-1 : K) ^ j * c⁻¹ ^ j) • d ^ j := by
    rw [algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have h2 :
      d * (c⁻¹ • ∑ j ∈ Finset.range κ, ((-1 : K) ^ j * c⁻¹ ^ j) • d ^ j) =
        -∑ j ∈ Finset.range κ, ((-1 : K) ^ (j + 1) * c⁻¹ ^ (j + 1)) • d ^ (j + 1) := by
    rw [mul_smul_comm, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul_comm, smul_smul, pow_succ d, mul_comm (d ^ j) d, ← neg_smul]
    congr 1
    rw [pow_succ (-1 : K), pow_succ c⁻¹]
    ring
  rw [add_mul, h1, h2, ← sub_eq_add_neg,
    sum_range_sub_succ_eq (fun j ↦ ((-1 : K) ^ j * c⁻¹ ^ j) • d ^ j) κ]
  rw [hκ, smul_zero, sub_zero, pow_zero, pow_zero, pow_zero, mul_one, one_smul]

/-- Left-right Neumann inverse identity for elements of `ZeonAlgebra K ι` with nonzero scalar
part. -/
theorem mul_neumannInv_eq_one {K : Type*} [Field K] {z : ZeonAlgebra K ι}
    (hz : scalarPart K z ≠ 0) : z * neumannInv z = 1 := by
  have hnil : z.dualPart ^ z.dualPart.nilpotencyIndex = 0 :=
    pow_nilpotencyIndex (isNilpotent_dualPart z)
  calc
    z * neumannInv z = (algebraMap K (ZeonAlgebra K ι) (scalarPart K z) + z.dualPart) *
        ((scalarPart K z)⁻¹ • ∑ j ∈ Finset.range z.dualPart.nilpotencyIndex,
          ((-1 : K) ^ j * (scalarPart K z)⁻¹ ^ j) • z.dualPart ^ j) := by
      rw [scalarPart_add_dualPart, neumannInv_def]
    _ = 1 := mul_neumann_sum hz hnil

theorem neumannInv_mul_eq_one {K : Type*} [Field K] {z : ZeonAlgebra K ι}
    (hz : scalarPart K z ≠ 0) : neumannInv z * z = 1 := by
  rw [mul_comm, mul_neumannInv_eq_one hz]

/-- Every nonzero-scalar-part element has a unique inverse equal to `neumannInv z`. -/
theorem existsUnique_mul_eq_one_iff {K : Type*} [Field K] (z : ZeonAlgebra K ι) :
    (∃ w : ZeonAlgebra K ι, z * w = 1) ↔ scalarPart K z ≠ 0 := by
  constructor
  · rintro ⟨w, hw⟩ h0
    have hs := congrArg (scalarPart K) hw
    rw [map_mul, h0, zero_mul, map_one] at hs
    exact zero_ne_one hs
  · intro hz
    exact ⟨neumannInv z, mul_neumannInv_eq_one hz⟩

theorem eq_neumannInv_of_mul_eq_one {K : Type*} [Field K] {z w : ZeonAlgebra K ι}
    (hz : scalarPart K z ≠ 0) (hw : z * w = 1) : w = neumannInv z := by
  calc
    w = (neumannInv z * z) * w := by rw [neumannInv_mul_eq_one hz, one_mul]
    _ = neumannInv z * (z * w) := by rw [mul_assoc]
    _ = neumannInv z := by rw [hw, mul_one]

theorem neumannInv_star {K : Type*} [Field K] [StarRing K] {z : ZeonAlgebra K ι}
    (hz : scalarPart K z ≠ 0) : star (neumannInv z) = neumannInv (star z) := by
  apply eq_neumannInv_of_mul_eq_one
  · rw [scalarPart_star]; exact star_ne_zero.mpr hz
  · rw [← star_mul, mul_comm, mul_neumannInv_eq_one hz, star_one]

theorem scalarPart_neumannInv {K : Type*} [Field K] {z : ZeonAlgebra K ι}
    (hz : scalarPart K z ≠ 0) : scalarPart K (neumannInv z) = (scalarPart K z)⁻¹ := by
  have hs := congrArg (scalarPart K) (mul_neumannInv_eq_one hz)
  rw [map_mul, map_one] at hs
  exact (inv_eq_of_mul_eq_one_right hs).symm

end NeumannInverse

section FinSplitRoots

/-- Canonical inclusion $\mathcal{Z}_{\mathrm{Fin}\,n}(R) \hookrightarrow
\mathcal{Z}_{\mathrm{Fin}\,(n+1)}(R)$ along `Fin.castSucc`. -/
def finSuccEmbed (R : Type*) [CommRing R] (n : ℕ) :
    ZeonAlgebra R (Fin n) →ₐ[R] ZeonAlgebra R (Fin (n + 1)) :=
  mapEmbed R Fin.castSuccEmb

@[simp]
theorem finSuccEmbed_gen {R : Type*} [CommRing R] (n : ℕ) (i : Fin n) :
    finSuccEmbed R n (gen R i) = gen R i.castSucc :=
  mapEmbed_gen Fin.castSuccEmb i

@[simp]
theorem finSuccEmbed_blade {R : Type*} [CommRing R] (n : ℕ) (I : Finset (Fin n)) :
    finSuccEmbed R n (blade R I) = blade R (I.map Fin.castSuccEmb) :=
  mapEmbed_blade Fin.castSuccEmb I

theorem finSuccEmbed_injective {R : Type*} [CommRing R] (n : ℕ) :
    Function.Injective (finSuccEmbed R n) :=
  mapEmbed_injective Fin.castSuccEmb

/-- Preimage of a subset of `Fin (n + 1)` along `Fin.castSucc`. -/
def finPredSubset {n : ℕ} (I : Finset (Fin (n + 1))) : Finset (Fin n) :=
  I.preimage Fin.castSucc (Fin.castSucc_injective n).injOn

@[simp]
theorem mem_finPredSubset {n : ℕ} (I : Finset (Fin (n + 1))) (i : Fin n) :
    i ∈ finPredSubset I ↔ i.castSucc ∈ I :=
  Finset.mem_preimage

@[simp]
theorem finPredSubset_empty (n : ℕ) : finPredSubset (∅ : Finset (Fin (n + 1))) = ∅ := by
  ext i; simp

@[simp]
theorem finPredSubset_map {n : ℕ} (J : Finset (Fin n)) :
    finPredSubset (J.map Fin.castSuccEmb) = J := by
  ext i
  simp

@[simp]
theorem finPredSubset_insert_last {n : ℕ} (J : Finset (Fin n)) :
    finPredSubset (insert (Fin.last n) (J.map Fin.castSuccEmb)) = J := by
  ext i
  simp [Fin.castSucc_ne_last]

private theorem map_finPredSubset_of_notMem {n : ℕ} {I : Finset (Fin (n + 1))}
    (h : Fin.last n ∉ I) : (finPredSubset I).map Fin.castSuccEmb = I := by
  ext x
  refine Fin.lastCases ?_ (fun y ↦ ?_) x
  · simp [h, Fin.castSucc_ne_last]
  · simp

private theorem insert_map_finPredSubset_of_mem {n : ℕ} {I : Finset (Fin (n + 1))}
    (h : Fin.last n ∈ I) : insert (Fin.last n) ((finPredSubset I).map Fin.castSuccEmb) = I := by
  ext x
  refine Fin.lastCases ?_ (fun y ↦ ?_) x
  · simp [h]
  · simp [Fin.castSucc_ne_last]

@[simp]
theorem coeff_finSuccEmbed {R : Type*} [CommRing R] {n : ℕ}
    (z : ZeonAlgebra R (Fin n)) (I : Finset (Fin (n + 1))) :
    (finSuccEmbed R n z).coeff I =
      if Fin.last n ∉ I then z.coeff (finPredSubset I) else 0 := by
  conv_lhs => rw [← sum_support_coeff_smul_blade z]
  rw [map_sum, coeff_sum]
  by_cases hlast : Fin.last n ∈ I
  · simp only [hlast, not_true_eq_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun J _ ↦ ?_
    have hmap : J.map Fin.castSuccEmb ≠ I := fun heq ↦ by
      have hmem : Fin.last n ∈ J.map Fin.castSuccEmb := heq ▸ hlast
      simp [Fin.castSucc_ne_last] at hmem
    simp [hmap]
  · simp only [hlast, not_false_eq_true, ↓reduceIte]
    have hsub := (map_finPredSubset_of_notMem hlast).symm
    by_cases hzmem : finPredSubset I ∈ z.support
    · rw [Finset.sum_eq_single (finPredSubset I)]
      · rw [map_smul, finSuccEmbed_blade, coeff_smul, ← hsub, coeff_blade_self, mul_one]
      · intro J _ hJne
        have hmap : J.map Fin.castSuccEmb ≠ I := fun heq ↦
          hJne (by rw [← finPredSubset_map J, heq])
        simp [hmap]
      · intro hnot; exact (hnot hzmem).elim
    · have hz0 : z.coeff (finPredSubset I) = 0 := by simpa using hzmem
      rw [hz0]
      refine Finset.sum_eq_zero fun J hJ ↦ ?_
      have hJne : J ≠ finPredSubset I := fun heq ↦ hzmem (heq ▸ hJ)
      have hmap : J.map Fin.castSuccEmb ≠ I := fun heq ↦
        hJne (by rw [← finPredSubset_map J, heq])
      simp [hmap]

@[simp]
theorem coeff_gen_mul_finSuccEmbed {R : Type*} [CommRing R] {n : ℕ}
    (z : ZeonAlgebra R (Fin n)) (I : Finset (Fin (n + 1))) :
    (gen R (Fin.last n) * finSuccEmbed R n z).coeff I =
      if Fin.last n ∈ I then z.coeff (finPredSubset I) else 0 := by
  conv_lhs => rw [← sum_support_coeff_smul_blade z]
  rw [map_sum, Finset.mul_sum, coeff_sum]
  have hmul_blade : ∀ J : Finset (Fin n),
      gen R (Fin.last n) * blade R (J.map Fin.castSuccEmb) =
        blade R (insert (Fin.last n) (J.map Fin.castSuccEmb)) := fun J ↦ by
    rw [← blade_singleton, blade_mul_blade_of_disjoint, Finset.singleton_union]
    simp [Fin.castSucc_ne_last]
  by_cases hlast : Fin.last n ∈ I
  · simp only [hlast, ↓reduceIte]
    have hsub := (insert_map_finPredSubset_of_mem hlast).symm
    by_cases hzmem : finPredSubset I ∈ z.support
    · rw [Finset.sum_eq_single (finPredSubset I)]
      · rw [map_smul, mul_smul_comm, finSuccEmbed_blade, hmul_blade, coeff_smul, ← hsub,
          coeff_blade_self, mul_one]
      · intro J _ hJne
        have hmap : insert (Fin.last n) (J.map Fin.castSuccEmb) ≠ I := fun heq ↦
          hJne (by rw [← finPredSubset_insert_last J, heq])
        rw [map_smul, mul_smul_comm, finSuccEmbed_blade, hmul_blade, coeff_smul]
        simp [coeff_blade, hmap]
      · intro hnot; exact (hnot hzmem).elim
    · have hz0 : z.coeff (finPredSubset I) = 0 := by simpa using hzmem
      rw [hz0]
      refine Finset.sum_eq_zero fun J hJ ↦ ?_
      have hJne : J ≠ finPredSubset I := fun heq ↦ hzmem (heq ▸ hJ)
      have hmap : insert (Fin.last n) (J.map Fin.castSuccEmb) ≠ I := fun heq ↦
        hJne (by rw [← finPredSubset_insert_last J, heq])
      rw [map_smul, mul_smul_comm, finSuccEmbed_blade, hmul_blade, coeff_smul]
      simp [coeff_blade, hmap]
  · simp only [hlast, ↓reduceIte]
    refine Finset.sum_eq_zero fun J _ ↦ ?_
    have hmap : insert (Fin.last n) (J.map Fin.castSuccEmb) ≠ I := fun heq ↦
      hlast (heq ▸ Finset.mem_insert_self _ _)
    rw [map_smul, mul_smul_comm, finSuccEmbed_blade, hmul_blade, coeff_smul]
    simp [coeff_blade, hmap]

@[simp]
theorem scalarPart_finSuccEmbed {R : Type*} [CommRing R] (n : ℕ) (z : ZeonAlgebra R (Fin n)) :
    scalarPart R (finSuccEmbed R n z) = scalarPart R z := by
  rw [scalarPart_def, coeff_finSuccEmbed]
  simp [scalarPart_def]

/-- First component $\varphi \in \mathcal{Z}_{\mathrm{Fin}\,n}(R)$ in the splitting
$w = \varphi + \zeta_n \psi$ for $w \in \mathcal{Z}_{\mathrm{Fin}\,(n+1)}(R)$. -/
def finSuccSplitFst {R : Type*} [CommRing R] {n : ℕ} (w : ZeonAlgebra R (Fin (n + 1))) :
    ZeonAlgebra R (Fin n) :=
  ∑ I ∈ w.support.filter (fun I ↦ Fin.last n ∉ I), w.coeff I • blade R (finPredSubset I)

/-- Second component $\psi \in \mathcal{Z}_{\mathrm{Fin}\,n}(R)$ in the splitting
$w = \varphi + \zeta_n \psi$ for $w \in \mathcal{Z}_{\mathrm{Fin}\,(n+1)}(R)$. -/
def finSuccSplitSnd {R : Type*} [CommRing R] {n : ℕ} (w : ZeonAlgebra R (Fin (n + 1))) :
    ZeonAlgebra R (Fin n) :=
  ∑ I ∈ w.support.filter (fun I ↦ Fin.last n ∈ I), w.coeff I • blade R (finPredSubset I)

@[simp]
theorem coeff_finSuccSplitFst {R : Type*} [CommRing R] {n : ℕ}
    (w : ZeonAlgebra R (Fin (n + 1))) (J : Finset (Fin n)) :
    (finSuccSplitFst w).coeff J = w.coeff (J.map Fin.castSuccEmb) := by
  rw [finSuccSplitFst, coeff_sum]
  by_cases hmem : J.map Fin.castSuccEmb ∈ w.support.filter (fun I ↦ Fin.last n ∉ I)
  · rw [Finset.sum_eq_single (J.map Fin.castSuccEmb)]
    · simp
    · intro I hI hIne
      simp only [Finset.mem_filter] at hI
      have hneq : finPredSubset I ≠ J := fun heq ↦
        hIne ((map_finPredSubset_of_notMem hI.2).symm.trans (congrArg _ heq))
      simp [hneq]
    · intro hnot; exact (hnot hmem).elim
  · have hlast : Fin.last n ∉ J.map Fin.castSuccEmb := by
      simp [Fin.castSucc_ne_last]
    have hcoeff0 : w.coeff (J.map Fin.castSuccEmb) = 0 := by
      by_contra hnz
      exact hmem (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hnz, hlast⟩)
    rw [hcoeff0]
    refine Finset.sum_eq_zero fun I hI ↦ ?_
    simp only [Finset.mem_filter] at hI
    have hneq : finPredSubset I ≠ J := fun heq ↦
      hmem ((map_finPredSubset_of_notMem hI.2).symm.trans (congrArg _ heq) ▸
        Finset.mem_filter.mpr hI)
    simp [hneq]

@[simp]
theorem coeff_finSuccSplitSnd {R : Type*} [CommRing R] {n : ℕ}
    (w : ZeonAlgebra R (Fin (n + 1))) (J : Finset (Fin n)) :
    (finSuccSplitSnd w).coeff J = w.coeff (insert (Fin.last n) (J.map Fin.castSuccEmb)) := by
  rw [finSuccSplitSnd, coeff_sum]
  by_cases hmem :
      insert (Fin.last n) (J.map Fin.castSuccEmb) ∈ w.support.filter (fun I ↦ Fin.last n ∈ I)
  · rw [Finset.sum_eq_single (insert (Fin.last n) (J.map Fin.castSuccEmb))]
    · simp
    · intro I hI hIne
      simp only [Finset.mem_filter] at hI
      have hneq : finPredSubset I ≠ J := fun heq ↦
        hIne ((insert_map_finPredSubset_of_mem hI.2).symm.trans
          (congrArg (fun S ↦ insert (Fin.last n) (S.map Fin.castSuccEmb)) heq))
      simp [hneq]
    · intro hnot; exact (hnot hmem).elim
  · have hcoeff0 : w.coeff (insert (Fin.last n) (J.map Fin.castSuccEmb)) = 0 := by
      by_contra hnz
      exact hmem (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hnz, Finset.mem_insert_self _ _⟩)
    rw [hcoeff0]
    refine Finset.sum_eq_zero fun I hI ↦ ?_
    simp only [Finset.mem_filter] at hI
    have hneq : finPredSubset I ≠ J := fun heq ↦
      hmem ((insert_map_finPredSubset_of_mem hI.2).symm.trans
        (congrArg (fun S ↦ insert (Fin.last n) (S.map Fin.castSuccEmb)) heq) ▸
        Finset.mem_filter.mpr hI)
    simp [hneq]

@[simp]
theorem scalarPart_finSuccSplitFst {R : Type*} [CommRing R] {n : ℕ}
    (w : ZeonAlgebra R (Fin (n + 1))) :
    scalarPart R (finSuccSplitFst w) = scalarPart R w := by
  simp [scalarPart_def]

/-- Decomposition $w = \varphi + \zeta_n \psi$ of $w \in \mathcal{Z}_{\mathrm{Fin}\,(n+1)}(R)$
into $\varphi, \psi \in \mathcal{Z}_{\mathrm{Fin}\,n}(R)$. -/
theorem finSuccEmbed_split_add_gen_mul {R : Type*} [CommRing R] {n : ℕ}
    (w : ZeonAlgebra R (Fin (n + 1))) :
    finSuccEmbed R n (finSuccSplitFst w) +
        gen R (Fin.last n) * finSuccEmbed R n (finSuccSplitSnd w) = w := by
  ext I
  rw [coeff_add, coeff_finSuccEmbed, coeff_gen_mul_finSuccEmbed]
  by_cases hlast : Fin.last n ∈ I
  · simp only [hlast, not_true_eq_false, ↓reduceIte, zero_add, coeff_finSuccSplitSnd]
    rw [insert_map_finPredSubset_of_mem hlast]
  · simp only [hlast, not_false_eq_true, ↓reduceIte, add_zero, coeff_finSuccSplitFst]
    rw [map_finPredSubset_of_notMem hlast]

theorem eq_and_eq_of_finSuccEmbed_add_gen_mul {R : Type*} [CommRing R] {n : ℕ}
    {a b c d : ZeonAlgebra R (Fin n)}
    (h : finSuccEmbed R n a + gen R (Fin.last n) * finSuccEmbed R n b =
      finSuccEmbed R n c + gen R (Fin.last n) * finSuccEmbed R n d) :
    a = c ∧ b = d := by
  have hfst : ∀ x y : ZeonAlgebra R (Fin n),
      finSuccSplitFst (finSuccEmbed R n x + gen R (Fin.last n) * finSuccEmbed R n y) = x := by
    intro x y
    ext J
    rw [coeff_finSuccSplitFst, coeff_add, coeff_finSuccEmbed, coeff_gen_mul_finSuccEmbed]
    simp [Fin.castSucc_ne_last]
  have hsnd : ∀ x y : ZeonAlgebra R (Fin n),
      finSuccSplitSnd (finSuccEmbed R n x + gen R (Fin.last n) * finSuccEmbed R n y) = y := by
    intro x y
    ext J
    rw [coeff_finSuccSplitSnd, coeff_add, coeff_finSuccEmbed, coeff_gen_mul_finSuccEmbed]
    simp
  refine ⟨?_, ?_⟩
  · have h' := congrArg finSuccSplitFst h
    rwa [hfst, hfst] at h'
  · have h' := congrArg finSuccSplitSnd h
    rwa [hsnd, hsnd] at h'

private theorem pow_add_gen_mul_eq {R : Type*} [CommRing R] {n : ℕ}
    (u v : ZeonAlgebra R (Fin n)) : ∀ k : ℕ,
    (finSuccEmbed R n u + gen R (Fin.last n) * finSuccEmbed R n v) ^ k =
      finSuccEmbed R n (u ^ k) +
        (k : R) • (gen R (Fin.last n) * finSuccEmbed R n (u ^ (k - 1) * v))
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, pow_add_gen_mul_eq u v k, pow_succ u]
    have hsq : gen R (Fin.last n) * gen R (Fin.last n) = 0 := gen_mul_self _
    have hcross :
        (k : R) • (gen R (Fin.last n) * finSuccEmbed R n (u ^ (k - 1) * v)) *
          (gen R (Fin.last n) * finSuccEmbed R n v) = 0 := by
      rw [smul_mul_assoc]
      have hmul :
          (gen R (Fin.last n) * finSuccEmbed R n (u ^ (k - 1) * v)) *
            (gen R (Fin.last n) * finSuccEmbed R n v) =
            (gen R (Fin.last n) * gen R (Fin.last n)) *
              (finSuccEmbed R n (u ^ (k - 1) * v) * finSuccEmbed R n v) := by ring
      rw [hmul, hsq, zero_mul, smul_zero]
    rw [add_mul, mul_add, mul_add, hcross, add_zero]
    have h0 : finSuccEmbed R n (u ^ k) * finSuccEmbed R n u = finSuccEmbed R n (u ^ k * u) :=
      (map_mul (finSuccEmbed R n) _ _).symm
    have hcomm : finSuccEmbed R n (u ^ k) * (gen R (Fin.last n) * finSuccEmbed R n v) =
        gen R (Fin.last n) * finSuccEmbed R n (u ^ k * v) := by
      rw [mul_left_comm, ← map_mul]
    have hassoc :
        (k : R) • (gen R (Fin.last n) * finSuccEmbed R n (u ^ (k - 1) * v)) *
          finSuccEmbed R n u =
          (k : R) • (gen R (Fin.last n) * finSuccEmbed R n (u ^ (k - 1) * v * u)) := by
      rw [smul_mul_assoc, mul_assoc, ← map_mul]
    rw [h0, hcomm, hassoc]
    rcases k with _ | k
    · simp
    · simp only [Nat.succ_sub_succ_eq_sub, tsub_zero]
      have hpow : u ^ k * v * u = u ^ (k + 1) * v := by rw [pow_succ]; ring
      rw [hpow, add_assoc]
      congr 1
      nth_rw 1 [← one_smul R (gen R (Fin.last n) * finSuccEmbed R n (u ^ (k + 1) * v))]
      rw [← add_smul]
      congr 1
      push_cast
      ring

/-- Recursive $k$-th root $w^{1/k}$ over `ZeonAlgebra ℂ (Fin n)` using the principal $k$-th
complex root at $n = 0$ and recursive formula $\varphi^{1/k} + \zeta_n \frac{1}{k}
(\varphi^{1/k})^{-(k-1)} \psi$ at $n + 1$. -/
def recRoot (k : ℕ) : ∀ {n : ℕ}, ZeonAlgebra ℂ (Fin n) → ZeonAlgebra ℂ (Fin n)
  | 0, w => algebraMap ℂ (ZeonAlgebra ℂ (Fin 0)) (scalarPart ℂ w ^ ((k : ℂ)⁻¹))
  | _ + 1, w =>
    let r := recRoot k (finSuccSplitFst w)
    let invpow := neumannInv (r ^ (k - 1))
    let coeff := ((k : ℂ)⁻¹) • (finSuccSplitSnd w * invpow)
    finSuccEmbed ℂ _ r + gen ℂ (Fin.last _) * finSuccEmbed ℂ _ coeff

@[simp]
theorem scalarPart_recRoot (k : ℕ) {n : ℕ} (w : ZeonAlgebra ℂ (Fin n)) :
    scalarPart ℂ (recRoot k w) = scalarPart ℂ w ^ ((k : ℂ)⁻¹) := by
  induction n with
  | zero =>
    simp [recRoot]
  | succ n ih =>
    simp [recRoot, ih]

theorem pow_recRoot_eq {k : ℕ} (hk : 1 ≤ k) {n : ℕ} {w : ZeonAlgebra ℂ (Fin n)}
    (hw : scalarPart ℂ w ≠ 0) : (recRoot k w) ^ k = w := by
  induction n with
  | zero =>
    rw [recRoot, ← map_pow]
    have hcp : (scalarPart ℂ w ^ ((k : ℂ)⁻¹)) ^ k = scalarPart ℂ w :=
      Complex.cpow_nat_inv_pow (scalarPart ℂ w) (by omega)
    rw [hcp]
    ext I
    have hI : I = ∅ := Subsingleton.elim I ∅
    subst hI
    simp [scalarPart_def]
  | succ n ih =>
    let phi := finSuccSplitFst w
    let psi := finSuccSplitSnd w
    have hphi : scalarPart ℂ phi ≠ 0 := by simpa [phi] using hw
    let r := recRoot k phi
    have hrpow : r ^ k = phi := ih hphi
    have hr0 : scalarPart ℂ r ≠ 0 := by
      intro h0
      have hs := congrArg (scalarPart ℂ) hrpow
      rw [map_pow, h0, zero_pow (by omega)] at hs
      exact hphi hs.symm
    have hrm1 : scalarPart ℂ (r ^ (k - 1)) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ hr0
    let coeff : ZeonAlgebra ℂ (Fin n) := ((k : ℂ)⁻¹) • (psi * neumannInv (r ^ (k - 1)))
    change (finSuccEmbed ℂ n r + gen ℂ (Fin.last n) * finSuccEmbed ℂ n coeff) ^ k = w
    rw [pow_add_gen_mul_eq r coeff k, hrpow]
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hterm : (k : ℂ) • (gen ℂ (Fin.last n) * finSuccEmbed ℂ n (r ^ (k - 1) * coeff)) =
        gen ℂ (Fin.last n) * finSuccEmbed ℂ n psi := by
      have hmul : (k : ℂ) • (r ^ (k - 1) * coeff) = psi := by
        dsimp only [coeff]
        rw [mul_smul_comm, smul_smul, mul_inv_cancel₀ hk_ne, one_smul, ← mul_assoc,
          mul_comm (r ^ (k - 1)) psi, mul_assoc, mul_neumannInv_eq_one hrm1, mul_one]
      rw [← hmul, map_smul, ← mul_smul_comm]
    rw [hterm]
    exact finSuccEmbed_split_add_gen_mul w

/-- Existence of a $k$-th root ($k \ge 1$) for any invertible element of `ZeonAlgebra ℂ (Fin n)`.
-/
theorem exists_pow_eq {k : ℕ} (hk : 1 ≤ k) {n : ℕ} {w : ZeonAlgebra ℂ (Fin n)}
    (hw : scalarPart ℂ w ≠ 0) : ∃ u : ZeonAlgebra ℂ (Fin n), IsUnit u ∧ u ^ k = w := by
  refine ⟨recRoot k w, (isUnit_iff_scalarPart_ne_zero _).mpr ?_, pow_recRoot_eq hk hw⟩
  intro h0
  have hs := congrArg (scalarPart ℂ) (pow_recRoot_eq hk hw)
  rw [map_pow, h0, zero_pow (by omega)] at hs
  exact hw hs.symm

/-- For each complex $k$-th root $c_0$ of $\mathfrak{C}w$ ($w$ invertible, $k \ge 1$), there is a
unique $k$-th root $u \in \mathcal{Z}_{\mathrm{Fin}\,n}(\mathbb{C})$ of `w` with scalar part
$c_0$. -/
theorem existsUnique_pow_eq_with_scalarPart {k : ℕ} (hk : 1 ≤ k) {n : ℕ}
    {w : ZeonAlgebra ℂ (Fin n)} (hw : scalarPart ℂ w ≠ 0)
    {c₀ : ℂ} (hc₀ : c₀ ^ k = scalarPart ℂ w) :
    ∃! u : ZeonAlgebra ℂ (Fin n), u ^ k = w ∧ scalarPart ℂ u = c₀ := by
  induction n with
  | zero =>
    refine ⟨algebraMap ℂ (ZeonAlgebra ℂ (Fin 0)) c₀, ⟨?_, by simp⟩, ?_⟩
    · rw [← map_pow, hc₀]
      ext I
      have hI : I = ∅ := Subsingleton.elim I ∅
      subst hI
      simp [scalarPart_def]
    · rintro y ⟨_, hy0⟩
      ext I
      have hI : I = ∅ := Subsingleton.elim I ∅
      subst hI
      simpa [scalarPart_def] using hy0
  | succ n ih =>
    let phi := finSuccSplitFst w
    let psi := finSuccSplitSnd w
    have hphi : scalarPart ℂ phi ≠ 0 := by simpa [phi] using hw
    have hc₀_phi : c₀ ^ k = scalarPart ℂ phi := by simpa [phi] using hc₀
    obtain ⟨u₀, ⟨hu₀_pow, hu₀_sc⟩, hu₀_uniq⟩ := ih hphi hc₀_phi
    have hc₀_ne : c₀ ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at hc₀
      exact hw hc₀.symm
    have hu₀m1 : scalarPart ℂ (u₀ ^ (k - 1)) ≠ 0 := by
      rw [map_pow, hu₀_sc]
      exact pow_ne_zero _ hc₀_ne
    let v₀ : ZeonAlgebra ℂ (Fin n) := ((k : ℂ)⁻¹) • (psi * neumannInv (u₀ ^ (k - 1)))
    let u : ZeonAlgebra ℂ (Fin (n + 1)) :=
      finSuccEmbed ℂ n u₀ + gen ℂ (Fin.last n) * finSuccEmbed ℂ n v₀
    have hgen_sc : scalarPart ℂ (gen ℂ (Fin.last n) * finSuccEmbed ℂ n v₀) = 0 := by
      rw [map_mul, scalarPart_gen, zero_mul]
    have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul_v₀ : (k : ℂ) • (u₀ ^ (k - 1) * v₀) = psi := by
      dsimp only [v₀]
      rw [mul_smul_comm, smul_smul, mul_inv_cancel₀ hk_ne, one_smul, ← mul_assoc,
        mul_comm (u₀ ^ (k - 1)) psi, mul_assoc, mul_neumannInv_eq_one hu₀m1, mul_one]
    refine ⟨u, ⟨?_, ?_⟩, ?_⟩
    · dsimp only [u]
      rw [pow_add_gen_mul_eq u₀ v₀ k, hu₀_pow]
      have hterm : (k : ℂ) • (gen ℂ (Fin.last n) * finSuccEmbed ℂ n (u₀ ^ (k - 1) * v₀)) =
          gen ℂ (Fin.last n) * finSuccEmbed ℂ n psi := by
        rw [← hmul_v₀, map_smul, ← mul_smul_comm]
      rw [hterm]
      exact finSuccEmbed_split_add_gen_mul w
    · dsimp only [u]
      rw [map_add, scalarPart_finSuccEmbed, hgen_sc, add_zero, hu₀_sc]
    · rintro y ⟨hy_pow, hy_sc⟩
      let a := finSuccSplitFst y
      let b := finSuccSplitSnd y
      have hy_split : finSuccEmbed ℂ n a + gen ℂ (Fin.last n) * finSuccEmbed ℂ n b = y :=
        finSuccEmbed_split_add_gen_mul y
      have hpow_eq : finSuccEmbed ℂ n (a ^ k) +
          gen ℂ (Fin.last n) * finSuccEmbed ℂ n ((k : ℂ) • (a ^ (k - 1) * b)) =
          finSuccEmbed ℂ n phi + gen ℂ (Fin.last n) * finSuccEmbed ℂ n psi := by
        have h1 : y ^ k = finSuccEmbed ℂ n (a ^ k) +
            (k : ℂ) • (gen ℂ (Fin.last n) * finSuccEmbed ℂ n (a ^ (k - 1) * b)) := by
          conv_lhs => rw [← hy_split, pow_add_gen_mul_eq a b k]
        rw [← mul_smul_comm, ← map_smul] at h1
        rw [← h1, hy_pow]
        exact (finSuccEmbed_split_add_gen_mul w).symm
      obtain ⟨ha_pow, hb_eq⟩ := eq_and_eq_of_finSuccEmbed_add_gen_mul hpow_eq
      have ha_sc : scalarPart ℂ a = c₀ := by simpa [a] using hy_sc
      have ha_eq : a = u₀ := hu₀_uniq a ⟨ha_pow, ha_sc⟩
      have hb_eq' : b = v₀ := by
        rw [ha_eq] at hb_eq
        have h1 : u₀ ^ (k - 1) * b = u₀ ^ (k - 1) * v₀ := by
          have hsmul := congrArg (fun x ↦ ((k : ℂ)⁻¹) • x) (hb_eq.trans hmul_v₀.symm)
          simpa [smul_smul, hk_ne] using hsmul
        calc
          b = (neumannInv (u₀ ^ (k - 1)) * u₀ ^ (k - 1)) * b := by
            rw [neumannInv_mul_eq_one hu₀m1, one_mul]
          _ = neumannInv (u₀ ^ (k - 1)) * (u₀ ^ (k - 1) * b) := by rw [mul_assoc]
          _ = neumannInv (u₀ ^ (k - 1)) * (u₀ ^ (k - 1) * v₀) := by rw [h1]
          _ = (neumannInv (u₀ ^ (k - 1)) * u₀ ^ (k - 1)) * v₀ := by rw [mul_assoc]
          _ = v₀ := by rw [neumannInv_mul_eq_one hu₀m1, one_mul]
      rw [← hy_split, ha_eq, hb_eq']

/-- Every invertible complex zeon $w \in \mathcal{Z}_{\mathrm{Fin}\,n}(\mathbb{C})$ has
precisely `k` distinct $k$-th roots for every $k \ge 1$. -/
theorem ncard_pow_eq {k : ℕ} (hk : 1 ≤ k) {n : ℕ} {w : ZeonAlgebra ℂ (Fin n)}
    (hw : scalarPart ℂ w ≠ 0) :
    {u : ZeonAlgebra ℂ (Fin n) | u ^ k = w}.ncard = k := by
  let S : Set ℂ := {c : ℂ | c ^ k = scalarPart ℂ w}
  have hS_card : S.ncard = k := by
    let p : Polynomial ℂ := Polynomial.X ^ k - Polynomial.C (scalarPart ℂ w)
    have hp0 : p ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
      omega
    have hsep : p.Separable := by
      rw [Polynomial.Separable]
      have hderiv : p.derivative = Polynomial.C (k : ℂ) * Polynomial.X ^ (k - 1) := by
        simp [p, Polynomial.derivative_X_pow]
      rw [hderiv]
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      let a : Polynomial ℂ := Polynomial.C (-(scalarPart ℂ w)⁻¹)
      let b : Polynomial ℂ := Polynomial.C ((k : ℂ)⁻¹ * (scalarPart ℂ w)⁻¹) * Polynomial.X
      refine ⟨a, b, ?_⟩
      have hX : (Polynomial.X : Polynomial ℂ) * Polynomial.X ^ (k - 1) = Polynomial.X ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel hk]
      calc
        a * p + b * (Polynomial.C (k : ℂ) * Polynomial.X ^ (k - 1)) =
            Polynomial.C (-(scalarPart ℂ w)⁻¹) *
                (Polynomial.X ^ k - Polynomial.C (scalarPart ℂ w)) +
              Polynomial.C ((k : ℂ)⁻¹ * (scalarPart ℂ w)⁻¹ * (k : ℂ)) *
                ((Polynomial.X : Polynomial ℂ) * Polynomial.X ^ (k - 1)) := by
          simp only [a, b, p, map_mul]
          ring
        _ = Polynomial.C (-(scalarPart ℂ w)⁻¹) *
                (Polynomial.X ^ k - Polynomial.C (scalarPart ℂ w)) +
              Polynomial.C ((scalarPart ℂ w)⁻¹) * Polynomial.X ^ k := by
          rw [hX, show (k : ℂ)⁻¹ * (scalarPart ℂ w)⁻¹ * (k : ℂ) = (scalarPart ℂ w)⁻¹ by
            field_simp [hk_ne, hw]]
        _ = 1 := by
          rw [mul_sub, ← map_mul, neg_mul, inv_mul_cancel₀ hw]
          simp only [map_neg, map_one]
          ring
    have hsplit : p.Splits := IsAlgClosed.splits p
    have hroots_card : p.roots.card = k := by
      rw [← hsplit.natDegree_eq_card_roots]
      exact Polynomial.natDegree_X_pow_sub_C (n := k) (scalarPart ℂ w)
    have hset : S = (p.roots.toFinset : Set ℂ) := by
      ext c
      simp [S, p, Polynomial.mem_roots hp0, sub_eq_zero]
    rw [hset, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      hroots_card]
  have hbij : Set.BijOn (scalarPart ℂ) {u : ZeonAlgebra ℂ (Fin n) | u ^ k = w} S := by
    refine ⟨?_, ?_, ?_⟩
    · rintro u hu
      change (scalarPart ℂ u) ^ k = scalarPart ℂ w
      rw [← map_pow, hu]
    · rintro u₁ hu₁ u₂ hu₂ hsc
      obtain ⟨_, _, huniq⟩ := existsUnique_pow_eq_with_scalarPart hk hw
        (hu₂ ▸ (map_pow (scalarPart ℂ) u₂ k).symm)
      have h1 := huniq u₁ ⟨hu₁, hsc⟩
      have h2 := huniq u₂ ⟨hu₂, rfl⟩
      exact h1.trans h2.symm
    · rintro c₀ hc₀
      obtain ⟨u, ⟨hu_pow, hu_sc⟩, _⟩ := existsUnique_pow_eq_with_scalarPart hk hw hc₀
      exact ⟨u, hu_pow, hu_sc⟩
  have hnc := Set.ncard_congr (fun u _ ↦ scalarPart ℂ u) (fun _ hu ↦ hbij.mapsTo hu)
    (fun _ _ hu₁ hu₂ h ↦ hbij.injOn hu₁ hu₂ h) (fun c hc ↦ ?_)
  · exact hnc.trans hS_card
  · obtain ⟨u, hu, rfl⟩ := hbij.surjOn hc
    exact ⟨u, hu, rfl⟩

end FinSplitRoots

end ZeonAlgebra

end PaperLib

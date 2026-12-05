module

public import PaperLib.NumberTheory.MultipleZeta.DoubleShuffleSeries
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import Mathlib.Algebra.Algebra.Rat

/-!
# Racinet's Double Shuffle Affine Schemes, Formal MZVs, and the Ihara Product

This module builds on `PaperLib.NumberTheory.MultipleZeta.DoubleShuffleSeries` to formalize:
1. Racinet's regularization comparison series $\phi_*$, the weight-homogeneous extended double
   shuffle ideal `edsRelIdeal`, the weight-graded formal MZV algebra
   $\mathcal{Z}^f$ (`FormalMZVAlgebra`), and its quotient $\mathcal{Z}^f / (\zeta^f(2))$
   (`FormalMZVZeroAlgebra`), both equipped with genuine Mathlib `GradedAlgebra` instances.
2. Racinet's double shuffle affine schemes $\mathsf{DM}(R)$, $\mathsf{DM}_\mu(R)$, and
   $\mathsf{DM}_0(R)$ (`IsInDM`, `DoubleShuffleSet`, `IsInDMLambda`, `DoubleShuffleLambdaSet`,
   `IsInDMZero`, `DoubleShuffleZeroSet`) together with the natural corepresentability bijections
   `dmEquivAlgHom` and `dmZeroEquivAlgHom`.
3. The Ihara automorphism $\kappa_G$ ($x \mapsto x$, $y \mapsto G^{-1} y G$), the Ihara product
   $G \circledast H = G \kappa_G(H)$, and the formal Ihara inverse `iharaInv`, with complete
   proofs of unit, associativity, inverse laws, base-change compatibility, and weight-homogeneity.

## Main definitions

- `PaperLib.MultipleZeta.corrLogSeries`, `PaperLib.MultipleZeta.corrFactor`,
  `PaperLib.MultipleZeta.phiStar`, `PaperLib.MultipleZeta.shufflePairing`,
  `PaperLib.MultipleZeta.stufflePairing`, `PaperLib.MultipleZeta.IsShuffleGrouplike`,
  `PaperLib.MultipleZeta.IsStuffleGrouplike`.
- `PaperLib.MultipleZeta.edsRelIdeal`, `PaperLib.MultipleZeta.FormalMZVAlgebra`,
  `PaperLib.MultipleZeta.zetaShuffleFormal`, `PaperLib.MultipleZeta.zetaFormal`,
  `PaperLib.MultipleZeta.formalMZVWeight`, `PaperLib.MultipleZeta.FormalMZVZeroAlgebra`,
  `PaperLib.MultipleZeta.formalMZVZeroQuot`, `PaperLib.MultipleZeta.formalMZVZeroWeight`.
- `PaperLib.MultipleZeta.IsInDM`, `PaperLib.MultipleZeta.DoubleShuffleSet`,
  `PaperLib.MultipleZeta.IsInDMLambda`, `PaperLib.MultipleZeta.DoubleShuffleLambdaSet`,
  `PaperLib.MultipleZeta.IsInDMZero`, `PaperLib.MultipleZeta.DoubleShuffleZeroSet`,
  `PaperLib.MultipleZeta.dmEquivAlgHom`, `PaperLib.MultipleZeta.dmZeroEquivAlgHom`.
- `PaperLib.MultipleZeta.kappaSeries`, `PaperLib.MultipleZeta.iharaMul`,
  `PaperLib.MultipleZeta.iharaInv`, `PaperLib.MultipleZeta.scaleSeries`.

## Main results

- `PaperLib.MultipleZeta.isHomogeneous_edsRelIdeal`,
  `PaperLib.MultipleZeta.instGradedAlgebraFormalMZVWeight`,
  `PaperLib.MultipleZeta.isHomogeneous_span_zetaFormal_two`,
  `PaperLib.MultipleZeta.instGradedAlgebraFormalMZVZeroWeight`: weight-homogeneity of
  extended double shuffle relations and graded formal MZV algebras.
- `PaperLib.MultipleZeta.edsRelIdeal_le_ker_iff_isInDM`,
  `PaperLib.MultipleZeta.dmEquivAlgHom`, `PaperLib.MultipleZeta.dmZeroEquivAlgHom`:
  corepresentability of $\mathsf{DM}$ and $\mathsf{DM}_0$ by $\mathcal{Z}^f$ and
  $\mathcal{Z}^f / (\zeta^f(2))$.
- `PaperLib.MultipleZeta.one_iharaMul`, `PaperLib.MultipleZeta.iharaMul_one`,
  `PaperLib.MultipleZeta.iharaMul_assoc`, `PaperLib.MultipleZeta.iharaMul_iharaInv_self`,
  `PaperLib.MultipleZeta.iharaInv_iharaMul_self`, `PaperLib.MultipleZeta.scaleSeries_iharaMul`:
  monoid, inverse, and weight-homogeneity laws for the Ihara product.

Subsection `\label{sec:mz_ds_scheme}`:
- Definition `\label{def:mz_ds_scheme_phi_star}` and Proposition
  `\label{prop:mz_ds_scheme_phi_star_props}`: `PaperLib.MultipleZeta.corrLogSeries`,
  `PaperLib.MultipleZeta.corrFactor`, `PaperLib.MultipleZeta.phiStar`,
  `PaperLib.MultipleZeta.shufflePairing`, `PaperLib.MultipleZeta.stufflePairing`,
  `PaperLib.MultipleZeta.IsShuffleGrouplike`, `PaperLib.MultipleZeta.IsStuffleGrouplike`.
- Definition `\label{def:mz_ds_scheme_formal_mzv}` and Theorem `\label{thm:mz_ds_scheme_corep}`:
  `PaperLib.MultipleZeta.edsRelIdeal`, `PaperLib.MultipleZeta.FormalMZVAlgebra`,
  `PaperLib.MultipleZeta.FormalMZVZeroAlgebra`, `PaperLib.MultipleZeta.formalMZVWeight`,
  `PaperLib.MultipleZeta.formalMZVZeroWeight`, `PaperLib.MultipleZeta.IsInDM`,
  `PaperLib.MultipleZeta.IsInDMLambda`, `PaperLib.MultipleZeta.IsInDMZero`,
  `PaperLib.MultipleZeta.dmEquivAlgHom`, `PaperLib.MultipleZeta.dmZeroEquivAlgHom`.
- Definition `\label{def:mz_ds_scheme_ihara}` and Theorem `\label{thm:mz_ds_scheme_ihara}`:
  `PaperLib.MultipleZeta.kappaSeries`, `PaperLib.MultipleZeta.iharaMul`,
  `PaperLib.MultipleZeta.iharaInv`, `PaperLib.MultipleZeta.scaleSeries`,
  `PaperLib.MultipleZeta.iharaMul_assoc`, `PaperLib.MultipleZeta.iharaMul_iharaInv_self`,
  `PaperLib.MultipleZeta.iharaInv_iharaMul_self`,
  `PaperLib.MultipleZeta.scaleSeries_iharaMul`.

## References

- G. Racinet, *Doubles mélanges des polylogarithmes multiples aux racines de l'unité*, Publ. Math.
  Inst. Hautes Études Sci. 95 (2002), 185–231, `doi:10.1007/s102400200004`.
- K. Ihara, M. Kaneko, and D. Zagier, *Derivation and double shuffle relations for multiple zeta
  values*, Compos. Math. 142 (2006), no. 2, 307–338, `doi:10.1112/s0010437x0500182x`.
- J. Zhao, *Multiple Zeta Functions, Multiple Polylogarithms and Their Special Values*, Series on
  Number Theory and Its Applications, World Scientific, 2015, `doi:10.1142/9634`.
- M. Lothaire, *Algebraic Combinatorics on Words*, Cambridge University Press, 2002,
  `doi:10.1017/cbo9781107326019`.
- M. Aguiar and S. Mahajan, *Monoidal Functors, Species and Hopf Algebras*, CRM Monograph Series,
  American Mathematical Society, 2010, `doi:10.1090/crmm/029`.

## Tags

multiple zeta values, double shuffle scheme, formal multiple zeta values, Ihara product
-/

public section

open MultipleZeta

namespace PaperLib.MultipleZeta

/-! ### Section 1: Regularization Comparison, Formal MZVs, and Weight Gradings -/

section RegularizationAndFormalMZV

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The logarithmic correction series
$\sum_{n \ge 2} \frac{(-1)^{n-1}}{n} (\Pi_{\mathcal{Y}}(\phi) \mid y_n) y_1^n \in
R\langle\langle \mathcal{Y}\rangle\rangle$. -/
@[expose] noncomputable def corrLogSeries (φ : DoubleShuffleSeries R) :
    WordPowerSeries ℕ+ R where
  coeff u :=
    if u = List.replicate u.length (1 : ℕ+) ∧ 2 ≤ u.length then
      ((-1 : ℚ) ^ (u.length - 1) / (u.length : ℚ)) • (projY φ).coeff [Nat.toPNat' u.length]
    else 0

lemma coeff_corrLogSeries (φ : DoubleShuffleSeries R) (u : List ℕ+) :
    (corrLogSeries φ).coeff u =
      if u = List.replicate u.length (1 : ℕ+) ∧ 2 ≤ u.length then
        ((-1 : ℚ) ^ (u.length - 1) / (u.length : ℚ)) • (projY φ).coeff [Nat.toPNat' u.length]
      else 0 := rfl

@[simp] lemma corrLogSeries_one : corrLogSeries (1 : DoubleShuffleSeries R) = 0 := by
  ext u; simp only [coeff_corrLogSeries, WordPowerSeries.coeff_zero]
  split_ifs with h
  · rw [projY_one, WordPowerSeries.coeff_one_of_ne_nil (List.cons_ne_nil _ _), smul_zero]
  · rfl

@[simp] lemma mapAlgHom_corrLogSeries {R₁ R₂ : Type*} [CommRing R₁] [Algebra ℚ R₁]
    [CommRing R₂] [Algebra ℚ R₂] (f : R₁ →ₐ[ℚ] R₂) (φ : DoubleShuffleSeries R₁) :
    WordPowerSeries.mapAlgHom f (corrLogSeries φ) =
      corrLogSeries (WordPowerSeries.mapAlgHom f φ) := by
  ext u; simp only [WordPowerSeries.coeff_mapAlgHom, coeff_corrLogSeries]
  split_ifs with h
  · rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    change f.toRingHom (algebraMap ℚ R₁ _) * f ((projY φ).coeff _) = _
    rw [RingHom.map_rat_algebraMap]; rfl
  · exact map_zero f

/-- The exponential regularization factor $\exp(\mathrm{corrLogSeries}(\phi))$. -/
@[expose] noncomputable def corrFactor (φ : DoubleShuffleSeries R) : WordPowerSeries ℕ+ R :=
  WordPowerSeries.expSeries (corrLogSeries φ)

lemma corrFactor_def (φ : DoubleShuffleSeries R) :
    corrFactor φ = WordPowerSeries.expSeries (corrLogSeries φ) := rfl

@[simp] lemma corrFactor_one : corrFactor (1 : DoubleShuffleSeries R) = 1 := by
  rw [corrFactor, corrLogSeries_one, WordPowerSeries.expSeries_zero]

@[simp] lemma mapAlgHom_corrFactor {R₁ R₂ : Type*} [CommRing R₁] [Algebra ℚ R₁]
    [CommRing R₂] [Algebra ℚ R₂] (f : R₁ →ₐ[ℚ] R₂) (φ : DoubleShuffleSeries R₁) :
    WordPowerSeries.mapAlgHom f (corrFactor φ) = corrFactor (WordPowerSeries.mapAlgHom f φ) := by
  rw [corrFactor, WordPowerSeries.mapAlgHom_expSeries, mapAlgHom_corrLogSeries, ← corrFactor]

/-- Racinet's stuffle-regularized comparison series
$\phi_* = \mathrm{corrFactor}(\phi) \cdot \Pi_{\mathcal{Y}}(\phi)$. -/
@[expose] noncomputable def phiStar (φ : DoubleShuffleSeries R) : WordPowerSeries ℕ+ R :=
  corrFactor φ * projY φ

lemma phiStar_def (φ : DoubleShuffleSeries R) :
    phiStar φ = corrFactor φ * projY φ := rfl

@[simp] lemma phiStar_one : phiStar (1 : DoubleShuffleSeries R) = 1 := by
  rw [phiStar, corrFactor_one, projY_one, one_mul]

@[simp] lemma phiStar_coeff_nil (φ : DoubleShuffleSeries R) :
    (phiStar φ).coeff [] = φ.coeff [] := by simp [phiStar, corrFactor]

@[simp] lemma mapAlgHom_phiStar {R₁ R₂ : Type*} [CommRing R₁] [Algebra ℚ R₁]
    [CommRing R₂] [Algebra ℚ R₂] (f : R₁ →ₐ[ℚ] R₂) (φ : DoubleShuffleSeries R₁) :
    WordPowerSeries.mapAlgHom f (phiStar φ) = phiStar (WordPowerSeries.mapAlgHom f φ) := by
  rw [phiStar, map_mul, mapAlgHom_corrFactor, mapAlgHom_projY, ← phiStar]

/-- Duality pairing between `DoubleShuffleSeries R` and `ShuffleAlgebra`. -/
@[expose] noncomputable def shufflePairing (φ : DoubleShuffleSeries R) : ShuffleAlgebra →ₗ[ℚ] R :=
  ShuffleAlgebra.liftLinear φ.coeff

@[simp] lemma shufflePairing_ofWord (φ : DoubleShuffleSeries R) (w : List HoffmanLetter) :
    shufflePairing φ (ShuffleAlgebra.ofWord w) = φ.coeff w :=
  ShuffleAlgebra.liftLinear_ofWord φ.coeff w

@[simp] lemma shufflePairing_one_right (φ : DoubleShuffleSeries R) :
    shufflePairing φ (1 : ShuffleAlgebra) = φ.coeff [] := shufflePairing_ofWord φ []

@[simp] lemma shufflePairing_mapAlgHom {R₁ R₂ : Type*} [CommRing R₁] [Algebra ℚ R₁]
    [CommRing R₂] [Algebra ℚ R₂] (f : R₁ →ₐ[ℚ] R₂) (φ : DoubleShuffleSeries R₁)
    (x : ShuffleAlgebra) :
    shufflePairing (WordPowerSeries.mapAlgHom f φ) x = f (shufflePairing φ x) :=
  LinearMap.congr_fun
    (ShuffleAlgebra.linearMap_ext (f := shufflePairing (WordPowerSeries.mapAlgHom f φ))
      (g := f.toLinearMap.comp (shufflePairing φ)) fun _ ↦ by simp) x

/-- Duality pairing between `WordPowerSeries ℕ+ R` and `StuffleAlgebra`. -/
@[expose] noncomputable def stufflePairing (Ψ : WordPowerSeries ℕ+ R) : StuffleAlgebra →ₗ[ℚ] R :=
  StuffleAlgebra.liftLinear Ψ.coeff

@[simp] lemma stufflePairing_ofWord (Ψ : WordPowerSeries ℕ+ R) (u : List ℕ+) :
    stufflePairing Ψ (StuffleAlgebra.ofWord u) = Ψ.coeff u :=
  StuffleAlgebra.liftLinear_ofWord Ψ.coeff u

@[simp] lemma stufflePairing_one_right (Ψ : WordPowerSeries ℕ+ R) :
    stufflePairing Ψ (1 : StuffleAlgebra) = Ψ.coeff [] := stufflePairing_ofWord Ψ []

@[simp] lemma stufflePairing_mapAlgHom {R₁ R₂ : Type*} [CommRing R₁] [Algebra ℚ R₁]
    [CommRing R₂] [Algebra ℚ R₂] (f : R₁ →ₐ[ℚ] R₂) (Ψ : WordPowerSeries ℕ+ R₁)
    (x : StuffleAlgebra) :
    stufflePairing (WordPowerSeries.mapAlgHom f Ψ) x = f (stufflePairing Ψ x) :=
  LinearMap.congr_fun
    (StuffleAlgebra.linearMap_ext (f := stufflePairing (WordPowerSeries.mapAlgHom f Ψ))
      (g := f.toLinearMap.comp (stufflePairing Ψ)) fun _ ↦ by simp) x

/-- A series $\phi \in R\langle\langle x, y\rangle\rangle$ is **shuffle-grouplike** iff
$(\phi \mid \emptyset) = 1$ and $(\phi \mid u \shuffle v) = (\phi \mid u)(\phi \mid v)$ for all
words $u, v$. -/
@[expose] def IsShuffleGrouplike (φ : DoubleShuffleSeries R) : Prop :=
  φ.coeff [] = 1 ∧
  ∀ u v : List HoffmanLetter,
    shufflePairing φ (ShuffleAlgebra.ofWord u * ShuffleAlgebra.ofWord v) = φ.coeff u * φ.coeff v

lemma isShuffleGrouplike_iff (φ : DoubleShuffleSeries R) :
    IsShuffleGrouplike φ ↔
      φ.coeff [] = 1 ∧
      ∀ u v : List HoffmanLetter,
        shufflePairing φ (ShuffleAlgebra.ofWord u * ShuffleAlgebra.ofWord v) =
          φ.coeff u * φ.coeff v := Iff.rfl

/-- A series $\Psi \in R\langle\langle \mathcal{Y}\rangle\rangle$ is **stuffle-grouplike** iff
$(\Psi \mid \emptyset) = 1$ and $(\Psi \mid u * v) = (\Psi \mid u)(\Psi \mid v)$ for all
words $u, v \in \mathcal{Y}^*$. -/
@[expose] def IsStuffleGrouplike (Ψ : WordPowerSeries ℕ+ R) : Prop :=
  Ψ.coeff [] = 1 ∧
  ∀ u v : List ℕ+,
    stufflePairing Ψ (StuffleAlgebra.ofWord u * StuffleAlgebra.ofWord v) = Ψ.coeff u * Ψ.coeff v

lemma isStuffleGrouplike_iff (Ψ : WordPowerSeries ℕ+ R) :
    IsStuffleGrouplike Ψ ↔
      Ψ.coeff [] = 1 ∧
      ∀ u v : List ℕ+,
        stufflePairing Ψ (StuffleAlgebra.ofWord u * StuffleAlgebra.ofWord v) =
          Ψ.coeff u * Ψ.coeff v := Iff.rfl

lemma isShuffleGrouplike_one : IsShuffleGrouplike (1 : DoubleShuffleSeries R) := by
  refine ⟨rfl, fun u v ↦ ?_⟩
  rw [ShuffleAlgebra.ofWord_mul_ofWord, map_list_sum]
  cases u with
  | nil => cases v with | nil => simp | cons b v => simp
  | cons a u => cases v with
    | nil => simp
    | cons b v =>
      rw [List.sum_eq_zero]
      · simp
      · intro r hr; rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
        rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
        have hlen := length_mem_listShuffle hw
        have hne : w ≠ [] := fun h ↦ by simp [h] at hlen
        simp [hne]

lemma isStuffleGrouplike_one : IsStuffleGrouplike (1 : WordPowerSeries ℕ+ R) := by
  refine ⟨rfl, fun u v ↦ ?_⟩
  rw [StuffleAlgebra.ofWord_mul_ofWord, map_list_sum]
  cases u with
  | nil => cases v with | nil => simp | cons b v => simp
  | cons a u => cases v with
    | nil => simp
    | cons b v =>
      rw [List.sum_eq_zero]
      · simp
      · intro r hr; rcases List.mem_map.mp hr with ⟨x, hx, rfl⟩
        rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
        have hwt := wordWeightY_mem_indexStuffle hw
        have hne : w ≠ [] := fun h ↦ by
          simp only [h, wordWeightY_nil, wordWeightY_cons] at hwt; have := a.pos; omega
        simp [hne]

lemma IsShuffleGrouplike.mapAlgHom {R₁ R₂ : Type*} [CommRing R₁] [Algebra ℚ R₁]
    [CommRing R₂] [Algebra ℚ R₂] (f : R₁ →ₐ[ℚ] R₂) {φ : DoubleShuffleSeries R₁}
    (hφ : IsShuffleGrouplike φ) : IsShuffleGrouplike (WordPowerSeries.mapAlgHom f φ) :=
  ⟨by simp [hφ.1], fun u v ↦ by rw [shufflePairing_mapAlgHom, hφ.2 u v, map_mul]; rfl⟩

lemma IsStuffleGrouplike.mapAlgHom {R₁ R₂ : Type*} [CommRing R₁] [Algebra ℚ R₁]
    [CommRing R₂] [Algebra ℚ R₂] (f : R₁ →ₐ[ℚ] R₂) {Ψ : WordPowerSeries ℕ+ R₁}
    (hΨ : IsStuffleGrouplike Ψ) : IsStuffleGrouplike (WordPowerSeries.mapAlgHom f Ψ) :=
  ⟨by simp [hΨ.1], fun u v ↦ by rw [stufflePairing_mapAlgHom, hΨ.2 u v, map_mul]; rfl⟩

/-- Construct a shuffle-grouplike series from `f : ShuffleAlgebra →ₐ[ℚ] R`. -/
@[expose] noncomputable def seriesOfAlgHom (f : ShuffleAlgebra →ₐ[ℚ] R) :
    DoubleShuffleSeries R where
  coeff w := f (ShuffleAlgebra.ofWord w)

@[simp] lemma coeff_seriesOfAlgHom (f : ShuffleAlgebra →ₐ[ℚ] R) (w : List HoffmanLetter) :
    (seriesOfAlgHom f).coeff w = f (ShuffleAlgebra.ofWord w) := rfl

lemma shufflePairing_seriesOfAlgHom (f : ShuffleAlgebra →ₐ[ℚ] R) (x : ShuffleAlgebra) :
    shufflePairing (seriesOfAlgHom f) x = f x :=
  LinearMap.congr_fun
    (ShuffleAlgebra.linearMap_ext (f := shufflePairing (seriesOfAlgHom f)) (g := f.toLinearMap)
      fun _ ↦ by simp) x

lemma isShuffleGrouplike_seriesOfAlgHom (f : ShuffleAlgebra →ₐ[ℚ] R) :
    IsShuffleGrouplike (seriesOfAlgHom f) :=
  ⟨by simp [ShuffleAlgebra.ofWord_nil],
   fun u v ↦ by rw [shufflePairing_seriesOfAlgHom, map_mul]; rfl⟩

/-- Construct `ShuffleAlgebra →ₐ[ℚ] R` from a shuffle-grouplike series. -/
@[expose] noncomputable def algHomOfShuffleGrouplike {φ : DoubleShuffleSeries R}
    (hφ : IsShuffleGrouplike φ) : ShuffleAlgebra →ₐ[ℚ] R :=
  AlgHom.ofLinearMap (shufflePairing φ)
    (by rw [← ShuffleAlgebra.ofWord_nil, shufflePairing_ofWord, hφ.1])
    (fun x y ↦ by
      have h : (LinearMap.mul ℚ ShuffleAlgebra).compr₂ (shufflePairing φ) =
          ((LinearMap.mul ℚ R).compl₂ (shufflePairing φ)).comp (shufflePairing φ) :=
        ShuffleAlgebra.linearMap_ext fun u ↦ ShuffleAlgebra.linearMap_ext fun v ↦ by
          change shufflePairing φ (ShuffleAlgebra.ofWord u * ShuffleAlgebra.ofWord v) = _
          simp [hφ.2 u v]
      exact LinearMap.congr_fun (LinearMap.congr_fun h x) y)

@[simp] lemma algHomOfShuffleGrouplike_apply {φ : DoubleShuffleSeries R}
    (hφ : IsShuffleGrouplike φ) (x : ShuffleAlgebra) :
    algHomOfShuffleGrouplike hφ x = shufflePairing φ x := rfl

/-- The universal shuffle-grouplike series in `DoubleShuffleSeries ShuffleAlgebra`. -/
@[expose] noncomputable def univShuffleSeries : DoubleShuffleSeries ShuffleAlgebra :=
  seriesOfAlgHom (AlgHom.id ℚ ShuffleAlgebra)

@[simp] lemma coeff_univShuffleSeries (w : List HoffmanLetter) :
    univShuffleSeries.coeff w = ShuffleAlgebra.ofWord w := rfl

lemma mapAlgHom_univShuffleSeries (f : ShuffleAlgebra →ₐ[ℚ] R) :
    WordPowerSeries.mapAlgHom f univShuffleSeries = seriesOfAlgHom f := rfl

/-- Universal stuffle-regularized coefficient `regStuffle u ∈ ShuffleAlgebra`. -/
@[expose] noncomputable def regStuffle (u : List ℕ+) : ShuffleAlgebra :=
  (phiStar univShuffleSeries).coeff u

lemma regStuffle_def (u : List ℕ+) : regStuffle u = (phiStar univShuffleSeries).coeff u := rfl

/-- Linear extension of `regStuffle` to `StuffleAlgebra →ₗ[ℚ] ShuffleAlgebra`. -/
noncomputable def regStuffleLinear : StuffleAlgebra →ₗ[ℚ] ShuffleAlgebra :=
  StuffleAlgebra.liftLinear regStuffle

@[simp] lemma regStuffleLinear_ofWord (u : List ℕ+) :
    regStuffleLinear (StuffleAlgebra.ofWord u) = regStuffle u :=
  StuffleAlgebra.liftLinear_ofWord regStuffle u

lemma phiStar_seriesOfAlgHom_coeff (f : ShuffleAlgebra →ₐ[ℚ] R) (u : List ℕ+) :
    (phiStar (seriesOfAlgHom f)).coeff u = f (regStuffle u) := by
  rw [← mapAlgHom_univShuffleSeries, ← mapAlgHom_phiStar, WordPowerSeries.coeff_mapAlgHom,
    regStuffle]

lemma stufflePairing_phiStar_seriesOfAlgHom (f : ShuffleAlgebra →ₐ[ℚ] R) (x : StuffleAlgebra) :
    stufflePairing (phiStar (seriesOfAlgHom f)) x = f (regStuffleLinear x) :=
  LinearMap.congr_fun
    (StuffleAlgebra.linearMap_ext (f := stufflePairing (phiStar (seriesOfAlgHom f)))
      (g := f.toLinearMap.comp regStuffleLinear) fun u ↦ by simp [phiStar_seriesOfAlgHom_coeff]) x

private lemma corrLogSeries_univ_mem_shuffleWeight (u : List ℕ+) :
    (corrLogSeries univShuffleSeries).coeff u ∈ ShuffleAlgebra.shuffleWeight (wordWeightY u) := by
  rw [coeff_corrLogSeries]
  split_ifs with h
  · refine (ShuffleAlgebra.shuffleWeight _).smul_mem _ ?_
    rw [coeff_projY, coeff_univShuffleSeries]
    have hwt : wordWeightY u = u.length := by conv_lhs => rw [h.1]; simp
    have hlen : (wordYToX [Nat.toPNat' u.length]).length = wordWeightY u := by
      rw [length_wordYToX, hwt]; simp only [wordWeightY_cons, wordWeightY_nil, add_zero]
      have hpos : 0 < u.length := by omega
      rw [Nat.toPNat'_coe]; simp [hpos]
    exact hlen ▸ ShuffleAlgebra.ofWord_mem_shuffleWeight _
  · exact Submodule.zero_mem _

private lemma corrLogSeries_pow_univ_mem_shuffleWeight (n : ℕ) (u : List ℕ+) :
    ((corrLogSeries univShuffleSeries) ^ n).coeff u ∈
      ShuffleAlgebra.shuffleWeight (wordWeightY u) := by
  induction n generalizing u with
  | zero =>
    rw [pow_zero, WordPowerSeries.coeff_one]
    split_ifs with hu
    · subst hu; exact SetLike.GradedOne.one_mem
    · exact Submodule.zero_mem _
  | succ n ih =>
    rw [pow_succ, WordPowerSeries.coeff_mul]
    refine (ShuffleAlgebra.shuffleWeight _).sum_mem fun i _ ↦ ?_
    have hwt : wordWeightY (u.take i) + wordWeightY (u.drop i) = wordWeightY u := by
      rw [← wordWeightY_append, List.take_append_drop]
    exact hwt ▸ SetLike.GradedMul.mul_mem (ih (u.take i))
      (corrLogSeries_univ_mem_shuffleWeight (u.drop i))

lemma regStuffle_mem_shuffleWeight (u : List ℕ+) :
    regStuffle u ∈ ShuffleAlgebra.shuffleWeight (wordWeightY u) := by
  rw [regStuffle, phiStar, WordPowerSeries.coeff_mul]
  refine (ShuffleAlgebra.shuffleWeight _).sum_mem fun i _ ↦ ?_
  have hwt : wordWeightY (u.take i) + wordWeightY (u.drop i) = wordWeightY u := by
    rw [← wordWeightY_append, List.take_append_drop]
  have h1 : (corrFactor univShuffleSeries).coeff (u.take i) ∈
      ShuffleAlgebra.shuffleWeight (wordWeightY (u.take i)) := by
    rw [corrFactor, WordPowerSeries.coeff_expSeries]
    exact (ShuffleAlgebra.shuffleWeight _).sum_mem fun n _ ↦
      (ShuffleAlgebra.shuffleWeight _).smul_mem _ (corrLogSeries_pow_univ_mem_shuffleWeight n _)
  have h2 : (projY univShuffleSeries).coeff (u.drop i) ∈
      ShuffleAlgebra.shuffleWeight (wordWeightY (u.drop i)) := by
    rw [coeff_projY, coeff_univShuffleSeries, ← length_wordYToX]
    exact ShuffleAlgebra.ofWord_mem_shuffleWeight _
  exact hwt ▸ SetLike.GradedMul.mul_mem h1 h2

/-- Universal extended double shuffle relation element for words $u, v \in \mathcal{Y}^*$. -/
noncomputable def edsRelElem (u v : List ℕ+) : ShuffleAlgebra :=
  regStuffleLinear (StuffleAlgebra.ofWord u * StuffleAlgebra.ofWord v) -
    regStuffle u * regStuffle v

lemma edsRelElem_def (u v : List ℕ+) :
    edsRelElem u v =
      regStuffleLinear (StuffleAlgebra.ofWord u * StuffleAlgebra.ofWord v) -
        regStuffle u * regStuffle v := by rfl

lemma edsRelElem_mem_shuffleWeight (u v : List ℕ+) :
    edsRelElem u v ∈ ShuffleAlgebra.shuffleWeight (wordWeightY u + wordWeightY v) := by
  rw [edsRelElem]
  refine (ShuffleAlgebra.shuffleWeight _).sub_mem ?_
    (SetLike.GradedMul.mul_mem (regStuffle_mem_shuffleWeight u) (regStuffle_mem_shuffleWeight v))
  rw [StuffleAlgebra.ofWord_mul_ofWord, map_list_sum]
  have hsum : ∀ L : List (List ℕ+), (∀ w ∈ L, wordWeightY w = wordWeightY u + wordWeightY v) →
      (L.map (fun w ↦ regStuffleLinear (StuffleAlgebra.ofWord w))).sum ∈
        ShuffleAlgebra.shuffleWeight (wordWeightY u + wordWeightY v) := by
    intro L hL; induction L with
    | nil => exact Submodule.zero_mem _
    | cons w L ih =>
      rw [List.map_cons, List.sum_cons]
      refine (ShuffleAlgebra.shuffleWeight _).add_mem ?_
        (ih fun z hz ↦ hL z (List.mem_cons_of_mem w hz))
      rw [regStuffleLinear_ofWord, ← hL w List.mem_cons_self]
      exact regStuffle_mem_shuffleWeight w
  rw [List.map_map]; exact hsum _ fun _ hw ↦ wordWeightY_mem_indexStuffle hw

/-- Generating set of the extended double shuffle ideal $\mathrm{Rel}_{\mathrm{EDS}}$. -/
noncomputable def edsRelGenerators : Set ShuffleAlgebra :=
  {ShuffleAlgebra.ofWord [.x], ShuffleAlgebra.ofWord [.y]} ∪
    { z : ShuffleAlgebra | ∃ u v : List ℕ+, edsRelElem u v = z }

lemma edsRelGenerators_def :
    edsRelGenerators =
      {ShuffleAlgebra.ofWord [.x], ShuffleAlgebra.ofWord [.y]} ∪
        { z : ShuffleAlgebra | ∃ u v : List ℕ+, edsRelElem u v = z } := by rfl

/-- The extended double shuffle ideal $\mathrm{Rel}_{\mathrm{EDS}} \subseteq
(\mathbb{Q}\langle x, y\rangle, \shuffle)$. -/
@[expose] noncomputable def edsRelIdeal : Ideal ShuffleAlgebra := Ideal.span edsRelGenerators

lemma edsRelIdeal_def : edsRelIdeal = Ideal.span edsRelGenerators := rfl

/-- `edsRelIdeal` is a weight-homogeneous ideal of `ShuffleAlgebra`. -/
theorem isHomogeneous_edsRelIdeal : edsRelIdeal.IsHomogeneous ShuffleAlgebra.shuffleWeight := by
  refine Ideal.homogeneous_span ShuffleAlgebra.shuffleWeight edsRelGenerators ?_
  rintro z ((rfl | rfl) | ⟨u, v, rfl⟩)
  · exact ⟨1, ShuffleAlgebra.ofWord_mem_shuffleWeight [.x]⟩
  · exact ⟨1, ShuffleAlgebra.ofWord_mem_shuffleWeight [.y]⟩
  · exact ⟨wordWeightY u + wordWeightY v, edsRelElem_mem_shuffleWeight u v⟩

/-- The **formal multiple zeta value algebra**
$\mathcal{Z}^f = (\mathbb{Q}\langle x, y\rangle, \shuffle) / \mathrm{Rel}_{\mathrm{EDS}}$. -/
abbrev FormalMZVAlgebra : Type := ShuffleAlgebra ⧸ edsRelIdeal

/-- Canonical quotient homomorphism $\zeta^f_{\shuffle} : \mathrm{ShuffleAlgebra} \toₐ[\mathbb{Q}]
\mathcal{Z}^f$. -/
@[expose] noncomputable def zetaShuffleFormal : ShuffleAlgebra →ₐ[ℚ] FormalMZVAlgebra :=
  Ideal.Quotient.mkₐ ℚ edsRelIdeal

/-- The formal multiple zeta value $\zeta^f(k_1, \dots, k_d) \in \mathcal{Z}^f$. -/
@[expose] noncomputable def zetaFormal (u : List ℕ+) : FormalMZVAlgebra :=
  zetaShuffleFormal (ShuffleAlgebra.ofWord (wordYToX u))

lemma zetaFormal_def (u : List ℕ+) :
    zetaFormal u = zetaShuffleFormal (ShuffleAlgebra.ofWord (wordYToX u)) := rfl

lemma zetaFormal_two_eq : zetaFormal [2] = zetaShuffleFormal (ShuffleAlgebra.ofWord [.x, .y]) := by
  rw [zetaFormal, wordYToX_cons]; rfl

/-- The weight-$n$ graded piece of `FormalMZVAlgebra`. -/
@[expose] noncomputable def formalMZVWeight (n : ℕ) : Submodule ℚ FormalMZVAlgebra :=
  TauCeti.GradedAlgebra.quotientPiece ShuffleAlgebra.shuffleWeight edsRelIdeal n

/-- Genuine weight `GradedAlgebra` instance on `FormalMZVAlgebra`. -/
noncomputable instance instGradedAlgebraFormalMZVWeight : GradedAlgebra formalMZVWeight :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece ShuffleAlgebra.shuffleWeight edsRelIdeal
    isHomogeneous_edsRelIdeal

lemma mem_formalMZVWeight_iff {n : ℕ} {x : FormalMZVAlgebra} :
    x ∈ formalMZVWeight n ↔ ∃ s ∈ ShuffleAlgebra.shuffleWeight n, zetaShuffleFormal s = x :=
  TauCeti.GradedAlgebra.mem_quotientPiece_iff ShuffleAlgebra.shuffleWeight edsRelIdeal

lemma zetaShuffleFormal_ofWord_mem_formalMZVWeight (w : List HoffmanLetter) :
    zetaShuffleFormal (ShuffleAlgebra.ofWord w) ∈ formalMZVWeight w.length :=
  mem_formalMZVWeight_iff.mpr
    ⟨ShuffleAlgebra.ofWord w, ShuffleAlgebra.ofWord_mem_shuffleWeight w, rfl⟩

lemma zetaFormal_mem_formalMZVWeight (u : List ℕ+) :
    zetaFormal u ∈ formalMZVWeight (wordWeightY u) := by
  rw [zetaFormal, ← length_wordYToX u]
  exact zetaShuffleFormal_ofWord_mem_formalMZVWeight (wordYToX u)

/-- The ideal $(\zeta^f(2)) \subseteq \mathcal{Z}^f$ is weight-homogeneous. -/
theorem isHomogeneous_span_zetaFormal_two :
    (Ideal.span ({zetaFormal [2]} : Set FormalMZVAlgebra)).IsHomogeneous formalMZVWeight :=
  Ideal.homogeneous_span formalMZVWeight {zetaFormal [2]} fun _ hx ↦ by
    rw [Set.mem_singleton_iff.mp hx]; exact ⟨2, zetaFormal_mem_formalMZVWeight [2]⟩

/-- The quotient algebra $\mathcal{Z}^f / (\zeta^f(2))$ corepresenting $\mathsf{DM}_0$. -/
abbrev FormalMZVZeroAlgebra : Type :=
  FormalMZVAlgebra ⧸ Ideal.span ({zetaFormal [2]} : Set FormalMZVAlgebra)

/-- Canonical quotient homomorphism $\mathcal{Z}^f \toₐ[\mathbb{Q}] \mathcal{Z}^f / (\zeta^f(2))$.
-/
@[expose] noncomputable def formalMZVZeroQuot : FormalMZVAlgebra →ₐ[ℚ] FormalMZVZeroAlgebra :=
  Ideal.Quotient.mkₐ ℚ (Ideal.span ({zetaFormal [2]} : Set FormalMZVAlgebra))

/-- The weight-$n$ graded piece of `FormalMZVZeroAlgebra`. -/
@[expose] noncomputable def formalMZVZeroWeight (n : ℕ) : Submodule ℚ FormalMZVZeroAlgebra :=
  TauCeti.GradedAlgebra.quotientPiece formalMZVWeight
    (Ideal.span ({zetaFormal [2]} : Set FormalMZVAlgebra)) n

/-- Genuine weight `GradedAlgebra` instance on `FormalMZVZeroAlgebra`. -/
noncomputable instance instGradedAlgebraFormalMZVZeroWeight :
    GradedAlgebra formalMZVZeroWeight :=
  TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece formalMZVWeight
    (Ideal.span ({zetaFormal [2]} : Set FormalMZVAlgebra)) isHomogeneous_span_zetaFormal_two

lemma mem_formalMZVZeroWeight_iff {n : ℕ} {x : FormalMZVZeroAlgebra} :
    x ∈ formalMZVZeroWeight n ↔ ∃ y ∈ formalMZVWeight n, formalMZVZeroQuot y = x :=
  TauCeti.GradedAlgebra.mem_quotientPiece_iff formalMZVWeight
    (Ideal.span ({zetaFormal [2]} : Set FormalMZVAlgebra))

lemma formalMZVZeroQuot_zetaFormal_two : formalMZVZeroQuot (zetaFormal [2]) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)

lemma formalMZVZeroQuot_mem_formalMZVZeroWeight {n : ℕ} {x : FormalMZVAlgebra}
    (hx : x ∈ formalMZVWeight n) :
    formalMZVZeroQuot x ∈ formalMZVZeroWeight n :=
  TauCeti.GradedAlgebra.mk_mem_quotientPiece formalMZVWeight _ hx

lemma formalMZVAlgHom_ext {f g : FormalMZVAlgebra →ₐ[ℚ] R}
    (h : ∀ w : List HoffmanLetter,
      f (zetaShuffleFormal (ShuffleAlgebra.ofWord w)) =
        g (zetaShuffleFormal (ShuffleAlgebra.ofWord w))) : f = g :=
  Ideal.Quotient.algHom_ext ℚ (ShuffleAlgebra.algHom_ext h)

lemma formalMZVZeroAlgHom_ext {f g : FormalMZVZeroAlgebra →ₐ[ℚ] R}
    (h : ∀ w : List HoffmanLetter,
      f (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w))) =
        g (formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w)))) : f = g :=
  Ideal.Quotient.algHom_ext ℚ (formalMZVAlgHom_ext h)

end RegularizationAndFormalMZV

/-! ### Section 2: Racinet's Double Shuffle Sets and Corepresentability Bijections -/

section DoubleShuffleSets

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Racinet's double shuffle membership predicate `IsInDM φ`:
$(\phi \mid x) = (\phi \mid y) = 0$, $\phi$ is shuffle-grouplike, and $\phi_*$ is
stuffle-grouplike. -/
@[expose] def IsInDM (φ : DoubleShuffleSeries R) : Prop :=
  φ.coeff [.x] = 0 ∧ φ.coeff [.y] = 0 ∧ IsShuffleGrouplike φ ∧ IsStuffleGrouplike (phiStar φ)

lemma isInDM_iff (φ : DoubleShuffleSeries R) :
    IsInDM φ ↔
      φ.coeff [.x] = 0 ∧ φ.coeff [.y] = 0 ∧
      IsShuffleGrouplike φ ∧ IsStuffleGrouplike (phiStar φ) := Iff.rfl

lemma IsInDM.coeff_nil {φ : DoubleShuffleSeries R} (h : IsInDM φ) : φ.coeff [] = 1 := h.2.2.1.1

lemma isInDM_one : IsInDM (1 : DoubleShuffleSeries R) :=
  ⟨by simp, by simp, isShuffleGrouplike_one, by rw [phiStar_one]; exact isStuffleGrouplike_one⟩

/-- Functoriality of `IsInDM` under $\mathbb{Q}$-algebra homomorphisms. -/
theorem IsInDM.mapAlgHom {R₁ R₂ : Type*} [CommRing R₁] [Algebra ℚ R₁]
    [CommRing R₂] [Algebra ℚ R₂] (f : R₁ →ₐ[ℚ] R₂) {φ : DoubleShuffleSeries R₁}
    (hφ : IsInDM φ) : IsInDM (WordPowerSeries.mapAlgHom f φ) :=
  ⟨by simp [hφ.1], by simp [hφ.2.1], hφ.2.2.1.mapAlgHom f,
   by rw [← mapAlgHom_phiStar]; exact hφ.2.2.2.mapAlgHom f⟩

variable (R) in
/-- Racinet's double shuffle set $\mathsf{DM}(R)$. -/
abbrev DoubleShuffleSet : Type _ := { φ : DoubleShuffleSeries R // IsInDM φ }

/-- Racinet's $\mu$-parameterized double shuffle predicate `IsInDMLambda μ φ`:
$\phi \in \mathsf{DM}(R)$ and $(\phi \mid x y) = \mu$. -/
@[expose] def IsInDMLambda (μ : R) (φ : DoubleShuffleSeries R) : Prop :=
  IsInDM φ ∧ φ.coeff [.x, .y] = μ

lemma isInDMLambda_iff (μ : R) (φ : DoubleShuffleSeries R) :
    IsInDMLambda μ φ ↔ IsInDM φ ∧ φ.coeff [.x, .y] = μ := Iff.rfl

/-- Functoriality of `IsInDMLambda` under $\mathbb{Q}$-algebra homomorphisms. -/
theorem IsInDMLambda.mapAlgHom {R₁ R₂ : Type*} [CommRing R₁] [Algebra ℚ R₁]
    [CommRing R₂] [Algebra ℚ R₂] (f : R₁ →ₐ[ℚ] R₂) {μ : R₁} {φ : DoubleShuffleSeries R₁}
    (hφ : IsInDMLambda μ φ) : IsInDMLambda (f μ) (WordPowerSeries.mapAlgHom f φ) :=
  ⟨hφ.1.mapAlgHom f, by simp [hφ.2]⟩

variable (R) in
/-- Racinet's $\mu$-parameterized double shuffle set $\mathsf{DM}_\mu(R)$. -/
abbrev DoubleShuffleLambdaSet (μ : R) : Type _ := { φ : DoubleShuffleSeries R // IsInDMLambda μ φ }

/-- Racinet's group-scheme predicate `IsInDMZero φ := IsInDMLambda 0 φ`. -/
@[expose] def IsInDMZero (φ : DoubleShuffleSeries R) : Prop := IsInDMLambda 0 φ

lemma isInDMZero_iff (φ : DoubleShuffleSeries R) :
    IsInDMZero φ ↔ IsInDM φ ∧ φ.coeff [.x, .y] = 0 := Iff.rfl

lemma isInDMZero_one : IsInDMZero (1 : DoubleShuffleSeries R) := ⟨isInDM_one, by simp⟩

/-- Functoriality of `IsInDMZero` under $\mathbb{Q}$-algebra homomorphisms. -/
theorem IsInDMZero.mapAlgHom {R₁ R₂ : Type*} [CommRing R₁] [Algebra ℚ R₁]
    [CommRing R₂] [Algebra ℚ R₂] (f : R₁ →ₐ[ℚ] R₂) {φ : DoubleShuffleSeries R₁}
    (hφ : IsInDMZero φ) : IsInDMZero (WordPowerSeries.mapAlgHom f φ) := by
  simpa only [IsInDMZero, map_zero] using IsInDMLambda.mapAlgHom f hφ

variable (R) in
/-- Racinet's affine group-scheme points $\mathsf{DM}_0(R)$. -/
abbrev DoubleShuffleZeroSet : Type _ := { φ : DoubleShuffleSeries R // IsInDMZero φ }

lemma edsRelIdeal_le_ker_iff_isInDM (f : ShuffleAlgebra →ₐ[ℚ] R) :
    edsRelIdeal ≤ RingHom.ker f.toRingHom ↔ IsInDM (seriesOfAlgHom f) := by
  rw [edsRelIdeal, Ideal.span_le, isInDM_iff]
  constructor
  · intro h
    refine ⟨h (Or.inl (Set.mem_insert _ _)), h (Or.inl (Set.mem_insert_of_mem _ rfl)),
      isShuffleGrouplike_seriesOfAlgHom f, ?_, fun u v ↦ ?_⟩
    · simp [ShuffleAlgebra.ofWord_nil]
    · have huv : f (edsRelElem u v) = 0 := h (Or.inr ⟨u, v, rfl⟩)
      rw [edsRelElem, map_sub, map_mul f, ← stufflePairing_phiStar_seriesOfAlgHom,
        ← phiStar_seriesOfAlgHom_coeff, ← phiStar_seriesOfAlgHom_coeff, sub_eq_zero] at huv
      exact huv
  · rintro ⟨hx, hy, -, -, hst⟩ z hz
    change f z = 0
    rcases hz with (rfl | rfl) | ⟨u, v, rfl⟩
    · exact hx
    · exact hy
    · rw [edsRelElem, map_sub, map_mul f, ← stufflePairing_phiStar_seriesOfAlgHom,
        ← phiStar_seriesOfAlgHom_coeff, ← phiStar_seriesOfAlgHom_coeff, hst u v, sub_self]

/-- The universal formal MZV generating series in `DoubleShuffleSeries FormalMZVAlgebra`. -/
@[expose] noncomputable def univFormalMZVSeries : DoubleShuffleSeries FormalMZVAlgebra :=
  seriesOfAlgHom zetaShuffleFormal

@[simp] lemma coeff_univFormalMZVSeries (w : List HoffmanLetter) :
    univFormalMZVSeries.coeff w = zetaShuffleFormal (ShuffleAlgebra.ofWord w) := rfl

lemma isInDM_univFormalMZVSeries : IsInDM univFormalMZVSeries :=
  (edsRelIdeal_le_ker_iff_isInDM zetaShuffleFormal).mp fun _ hx ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr hx

/-- The universal $\mathsf{DM}_0$ generating series in `DoubleShuffleSeries FormalMZVZeroAlgebra`.
-/
@[expose] noncomputable def univFormalMZVZeroSeries :
    DoubleShuffleSeries FormalMZVZeroAlgebra :=
  WordPowerSeries.mapAlgHom formalMZVZeroQuot univFormalMZVSeries

@[simp] lemma coeff_univFormalMZVZeroSeries (w : List HoffmanLetter) :
    univFormalMZVZeroSeries.coeff w =
      formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord w)) := rfl

lemma isInDMZero_univFormalMZVZeroSeries : IsInDMZero univFormalMZVZeroSeries :=
  ⟨isInDM_univFormalMZVSeries.mapAlgHom formalMZVZeroQuot, by
    change formalMZVZeroQuot (zetaShuffleFormal (ShuffleAlgebra.ofWord [.x, .y])) = 0
    rw [← zetaFormal_two_eq, formalMZVZeroQuot_zetaFormal_two]⟩

variable (R) in
/-- Canonical natural bijection $\mathsf{DM}(R) \simeq
\mathrm{Hom}_{\mathbb{Q}\text{-}\mathbf{Alg}}(\mathcal{Z}^f, R)$. -/
@[expose] noncomputable def dmEquivAlgHom : DoubleShuffleSet R ≃ (FormalMZVAlgebra →ₐ[ℚ] R) where
  toFun φ :=
    Ideal.Quotient.liftₐ edsRelIdeal (algHomOfShuffleGrouplike φ.2.2.2.1)
      ((edsRelIdeal_le_ker_iff_isInDM _).mpr (by
        have hEq : seriesOfAlgHom (algHomOfShuffleGrouplike φ.2.2.2.1) = φ.1 := by ext w; simp
        exact hEq.symm ▸ φ.2))
  invFun g := ⟨WordPowerSeries.mapAlgHom g univFormalMZVSeries,
    isInDM_univFormalMZVSeries.mapAlgHom g⟩
  left_inv φ := Subtype.ext (by
    ext w; change (algHomOfShuffleGrouplike φ.2.2.2.1) (ShuffleAlgebra.ofWord w) = φ.1.coeff w
    simp)
  right_inv g := formalMZVAlgHom_ext fun w ↦ by
    change shufflePairing (WordPowerSeries.mapAlgHom g univFormalMZVSeries)
        (ShuffleAlgebra.ofWord w) = g (zetaShuffleFormal (ShuffleAlgebra.ofWord w))
    simp

@[simp] lemma dmEquivAlgHom_apply_zetaShuffleFormal (φ : DoubleShuffleSet R) (x : ShuffleAlgebra) :
    dmEquivAlgHom R φ (zetaShuffleFormal x) = shufflePairing φ.1 x := rfl

@[simp] lemma dmEquivAlgHom_apply_zetaFormal (φ : DoubleShuffleSet R) (u : List ℕ+) :
    dmEquivAlgHom R φ (zetaFormal u) = φ.1.coeff (wordYToX u) := by
  rw [zetaFormal, dmEquivAlgHom_apply_zetaShuffleFormal, shufflePairing_ofWord]

@[simp] lemma dmEquivAlgHom_symm_apply_coe (g : FormalMZVAlgebra →ₐ[ℚ] R) :
    ((dmEquivAlgHom R).symm g).1 = WordPowerSeries.mapAlgHom g univFormalMZVSeries := rfl

lemma dmEquivAlgHom_symm_comp {R₁ R₂ : Type*} [CommRing R₁] [Algebra ℚ R₁]
    [CommRing R₂] [Algebra ℚ R₂] (f : R₁ →ₐ[ℚ] R₂) (g : FormalMZVAlgebra →ₐ[ℚ] R₁) :
    ((dmEquivAlgHom R₂).symm (f.comp g)).1 =
      WordPowerSeries.mapAlgHom f ((dmEquivAlgHom R₁).symm g).1 := by ext w; rfl

variable (R) in
/-- Canonical natural bijection $\mathsf{DM}_0(R) \simeq
\mathrm{Hom}_{\mathbb{Q}\text{-}\mathbf{Alg}}(\mathcal{Z}^f / (\zeta^f(2)), R)$. -/
@[expose] noncomputable def dmZeroEquivAlgHom :
    DoubleShuffleZeroSet R ≃ (FormalMZVZeroAlgebra →ₐ[ℚ] R) where
  toFun φ :=
    Ideal.Quotient.liftₐ (Ideal.span ({zetaFormal [2]} : Set FormalMZVAlgebra))
      (dmEquivAlgHom R ⟨φ.1, φ.2.1⟩) fun x hx ↦
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (show dmEquivAlgHom R ⟨φ.1, φ.2.1⟩
          (zetaFormal [2]) = 0 by rw [dmEquivAlgHom_apply_zetaFormal]; exact φ.2.2)) :
          Ideal.span _ ≤ RingHom.ker (dmEquivAlgHom R ⟨φ.1, φ.2.1⟩).toRingHom) hx
  invFun g :=
    ⟨WordPowerSeries.mapAlgHom g univFormalMZVZeroSeries,
     isInDMZero_univFormalMZVZeroSeries.mapAlgHom g⟩
  left_inv φ := Subtype.ext (by
    ext w; change dmEquivAlgHom R ⟨φ.1, φ.2.1⟩ (zetaShuffleFormal (ShuffleAlgebra.ofWord w)) = _
    simp)
  right_inv g := formalMZVZeroAlgHom_ext fun w ↦ by
    change shufflePairing (WordPowerSeries.mapAlgHom g univFormalMZVZeroSeries)
        (ShuffleAlgebra.ofWord w) = _
    simp

@[simp] lemma dmZeroEquivAlgHom_apply_quot (φ : DoubleShuffleZeroSet R) (x : FormalMZVAlgebra) :
    dmZeroEquivAlgHom R φ (formalMZVZeroQuot x) = dmEquivAlgHom R ⟨φ.1, φ.2.1⟩ x := rfl

@[simp] lemma dmZeroEquivAlgHom_symm_apply_coe (g : FormalMZVZeroAlgebra →ₐ[ℚ] R) :
    ((dmZeroEquivAlgHom R).symm g).1 = WordPowerSeries.mapAlgHom g univFormalMZVZeroSeries := rfl

lemma dmZeroEquivAlgHom_symm_comp {R₁ R₂ : Type*} [CommRing R₁] [Algebra ℚ R₁]
    [CommRing R₂] [Algebra ℚ R₂] (f : R₁ →ₐ[ℚ] R₂) (g : FormalMZVZeroAlgebra →ₐ[ℚ] R₁) :
    ((dmZeroEquivAlgHom R₂).symm (f.comp g)).1 =
      WordPowerSeries.mapAlgHom f ((dmZeroEquivAlgHom R₁).symm g).1 := by ext w; rfl

end DoubleShuffleSets

/-! ### Section 3: Ihara Automorphism $\kappa_G$, Ihara Product $\circledast$, and Homogeneity -/

section IharaProduct

variable {R : Type*} [CommRing R]

private lemma coeff_mul_singleton (F G : DoubleShuffleSeries R) (a : HoffmanLetter) :
    (F * G).coeff [a] = F.coeff [] * G.coeff [a] + F.coeff [a] * G.coeff [] := by
  change (∑ i : Fin 2, F.coeff ([a].take i.val) * G.coeff ([a].drop i.val)) = _
  rw [Fin.sum_univ_two]; rfl

/-- Finite set of all words of length `n` in `{x, y}`. -/
def wordsOfLength : ℕ → Finset (List HoffmanLetter)
  | 0 => {[]}
  | n + 1 => (wordsOfLength n).biUnion fun u ↦ {.x :: u, .y :: u}

lemma mem_wordsOfLength {n : ℕ} {u : List HoffmanLetter} :
    u ∈ wordsOfLength n ↔ u.length = n := by
  induction n generalizing u with
  | zero => simp [wordsOfLength]
  | succ n ih =>
    rw [wordsOfLength, Finset.mem_biUnion]
    refine ⟨fun ⟨v, hv, huv⟩ ↦ ?_, fun hu ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at huv
      rcases huv with rfl | rfl <;> simp [ih.mp hv]
    · rcases u with _ | ⟨a, v⟩
      · simp at hu
      · exact ⟨v, ih.mpr (by simpa using hu), by cases a <;> simp⟩

/-- Finite set of all words of length `< n` in `{x, y}`. -/
def wordsOfLengthLT (n : ℕ) : Finset (List HoffmanLetter) :=
  (Finset.range n).biUnion wordsOfLength

lemma mem_wordsOfLengthLT {n : ℕ} {u : List HoffmanLetter} :
    u ∈ wordsOfLengthLT n ↔ u.length < n := by
  rw [wordsOfLengthLT, Finset.mem_biUnion]
  simp only [Finset.mem_range, mem_wordsOfLength]
  exact ⟨fun ⟨_, hk, hu⟩ ↦ hu ▸ hk, fun hu ↦ ⟨u.length, hu, rfl⟩⟩

lemma mem_wordsOfLengthLT_succ {n : ℕ} {u : List HoffmanLetter} :
    u ∈ wordsOfLengthLT (n + 1) ↔ u.length ≤ n := by
  rw [mem_wordsOfLengthLT, Nat.lt_succ_iff]

/-- Action of the Ihara automorphism $\kappa_G$ on generators:
$\kappa_G(x) = x$ and $\kappa_G(y) = G^{-1} y G$. -/
noncomputable def kappaLetter (G : DoubleShuffleSeries R) :
    HoffmanLetter → DoubleShuffleSeries R
  | .x => WordPowerSeries.ofWord [.x]
  | .y => WordPowerSeries.invSeries G * WordPowerSeries.ofWord [.y] * G

@[simp] lemma kappaLetter_x (G : DoubleShuffleSeries R) :
    kappaLetter G .x = WordPowerSeries.ofWord [.x] := by rfl

@[simp] lemma kappaLetter_y (G : DoubleShuffleSeries R) :
    kappaLetter G .y = WordPowerSeries.invSeries G * WordPowerSeries.ofWord [.y] * G := by rfl

@[simp] lemma kappaLetter_coeff_nil (G : DoubleShuffleSeries R) (a : HoffmanLetter) :
    (kappaLetter G a).coeff [] = 0 := by cases a <;> simp [kappaLetter]

@[simp] lemma kappaLetter_one (a : HoffmanLetter) :
    kappaLetter (1 : DoubleShuffleSeries R) a = WordPowerSeries.ofWord [a] := by
  cases a <;> simp [kappaLetter]

/-- Multiplicative extension of `kappaLetter G` to words. -/
noncomputable def kappaWord (G : DoubleShuffleSeries R) (u : List HoffmanLetter) :
    DoubleShuffleSeries R := (u.map (kappaLetter G)).prod

@[simp] lemma kappaWord_nil (G : DoubleShuffleSeries R) : kappaWord G [] = 1 := by rfl

@[simp] lemma kappaWord_cons (G : DoubleShuffleSeries R) (a : HoffmanLetter)
    (u : List HoffmanLetter) :
    kappaWord G (a :: u) = kappaLetter G a * kappaWord G u := List.prod_cons

lemma kappaWord_singleton (G : DoubleShuffleSeries R) (a : HoffmanLetter) :
    kappaWord G [a] = kappaLetter G a := by simp [kappaWord]

@[simp] lemma kappaWord_append (G : DoubleShuffleSeries R) (u v : List HoffmanLetter) :
    kappaWord G (u ++ v) = kappaWord G u * kappaWord G v := by simp [kappaWord, List.prod_append]

@[simp] lemma kappaWord_one (u : List HoffmanLetter) :
    kappaWord (1 : DoubleShuffleSeries R) u = WordPowerSeries.ofWord u := by
  induction u with
  | nil => simp
  | cons a u ih => rw [kappaWord_cons, kappaLetter_one, ih, WordPowerSeries.ofWord_mul_ofWord]; rfl

private lemma kappaWord_coeff_eq_zero_of_length_lt (G : DoubleShuffleSeries R) :
    ∀ {u w : List HoffmanLetter}, w.length < u.length → (kappaWord G u).coeff w = 0
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | a :: u, w, h => by
    rw [kappaWord_cons, WordPowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i.val = 0
    · simp [hi]
    · rw [kappaWord_coeff_eq_zero_of_length_lt G
        (by rw [List.length_drop]; simp only [List.length_cons] at h; omega), mul_zero]

private lemma kappaWord_mul_sum_eq (G H₁ H₂ : DoubleShuffleSeries R) (w : List HoffmanLetter) :
    (∑ u ∈ wordsOfLengthLT (w.length + 1), (H₁ * H₂).coeff u * (kappaWord G u).coeff w) =
      ∑ p ∈ wordsOfLengthLT (w.length + 1) ×ˢ wordsOfLengthLT (w.length + 1),
        H₁.coeff p.1 * H₂.coeff p.2 * (kappaWord G p.1 * kappaWord G p.2).coeff w := by
  let S := wordsOfLengthLT (w.length + w.length + 1)
  have h1 : (∑ u ∈ wordsOfLengthLT (w.length + 1), (H₁ * H₂).coeff u * (kappaWord G u).coeff w) =
      ∑ u ∈ S, (H₁ * H₂).coeff u * (kappaWord G u).coeff w :=
    Finset.sum_subset
      (fun _ hu ↦ mem_wordsOfLengthLT_succ.mpr (by have := mem_wordsOfLengthLT_succ.mp hu; omega))
      fun _ _ hnot ↦ by
        rw [kappaWord_coeff_eq_zero_of_length_lt G
          (not_le.mp (mt mem_wordsOfLengthLT_succ.mpr hnot)), mul_zero]
  have h2 : ∀ u ∈ S, (H₁ * H₂).coeff u * (kappaWord G u).coeff w =
      ∑ p ∈ (wordsOfLengthLT (w.length + 1) ×ˢ wordsOfLengthLT (w.length + 1)).filter
          (fun p ↦ p.1 ++ p.2 = u),
        H₁.coeff p.1 * H₂.coeff p.2 * (kappaWord G p.1 * kappaWord G p.2).coeff w := fun u _ ↦ by
    by_cases hu : u.length ≤ w.length
    · rw [WordPowerSeries.coeff_mul, Finset.sum_mul]
      refine Finset.sum_bij (fun (i : Fin (u.length + 1)) _ ↦ (u.take i.val, u.drop i.val))
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨mem_wordsOfLengthLT_succ.mpr ((List.length_take_le' _ _).trans hu),
           mem_wordsOfLengthLT_succ.mpr (by rw [List.length_drop]; omega)⟩,
          List.take_append_drop _ _⟩)
        (fun i₁ _ i₂ _ h ↦ Fin.ext (by
          have ht := congrArg (List.length ∘ Prod.fst) h
          simp only [Function.comp_apply, List.length_take, Nat.min_eq_left (Fin.is_le _)] at ht
          exact ht))
        (fun p hp ↦ by
          rw [Finset.mem_filter] at hp
          exact ⟨⟨p.1.length, by rw [← hp.2, List.length_append]; omega⟩, Finset.mem_univ _,
            by ext <;> simp [← hp.2]⟩)
        (fun _ _ ↦ by simp [← kappaWord_append])
    · rw [not_le] at hu; rw [kappaWord_coeff_eq_zero_of_length_lt G hu, mul_zero]; symm
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [← kappaWord_append, (Finset.mem_filter.mp hp).2,
        kappaWord_coeff_eq_zero_of_length_lt G hu, mul_zero]
  rw [h1, Finset.sum_congr rfl h2, ← Finset.sum_biUnion]
  · refine Finset.sum_congr (by
      ext ⟨u₁, u₂⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product,
        mem_wordsOfLengthLT_succ, S]
      exact ⟨fun ⟨_, _, h, _⟩ ↦ h,
        fun ⟨ha, hb⟩ ↦ ⟨u₁ ++ u₂, by rw [List.length_append]; omega, ⟨ha, hb⟩, rfl⟩⟩)
      fun _ _ ↦ rfl
  · intro u₁ _ u₂ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hp₁ hp₂
    exact hne ((Finset.mem_filter.mp hp₁).2.symm.trans (Finset.mem_filter.mp hp₂).2)

/-- Action of the Ihara automorphism $\kappa_G$ on `DoubleShuffleSeries R`. -/
noncomputable def kappaSeries (G H : DoubleShuffleSeries R) :
    DoubleShuffleSeries R where
  coeff w := ∑ u ∈ wordsOfLengthLT (w.length + 1), H.coeff u * (kappaWord G u).coeff w

/-- Explicit finite-sum coefficient formula for `kappaSeries G H`. -/
lemma coeff_kappaSeries (G H : DoubleShuffleSeries R) (w : List HoffmanLetter) :
    (kappaSeries G H).coeff w =
      ∑ u ∈ wordsOfLengthLT (w.length + 1), H.coeff u * (kappaWord G u).coeff w := by
  unfold kappaSeries; rfl

private lemma coeff_kappaSeries_eq_sum_of_le (G H : DoubleShuffleSeries R) (w : List HoffmanLetter)
    {N : ℕ} (hN : w.length ≤ N) :
    (kappaSeries G H).coeff w =
      ∑ u ∈ wordsOfLengthLT (N + 1), H.coeff u * (kappaWord G u).coeff w :=
  Finset.sum_subset
    (fun _ hu ↦ mem_wordsOfLengthLT_succ.mpr ((mem_wordsOfLengthLT_succ.mp hu).trans hN))
    fun _ _ hnot ↦ by
      rw [kappaWord_coeff_eq_zero_of_length_lt G
        (not_le.mp (mt mem_wordsOfLengthLT_succ.mpr hnot)), mul_zero]

@[simp] lemma kappaSeries_coeff_nil (G H : DoubleShuffleSeries R) :
    (kappaSeries G H).coeff [] = H.coeff [] := by
  simp [coeff_kappaSeries, wordsOfLengthLT, wordsOfLength]

@[simp] lemma kappaSeries_one (G : DoubleShuffleSeries R) :
    kappaSeries G (1 : DoubleShuffleSeries R) = 1 := by
  ext w; rw [coeff_kappaSeries, Finset.sum_eq_single []]
  · simp
  · intro u _ hu; simp [hu]
  · exact fun h ↦ absurd (mem_wordsOfLengthLT_succ.mpr (Nat.zero_le _)) h

@[simp] lemma kappaSeries_zero (G : DoubleShuffleSeries R) :
    kappaSeries G (0 : DoubleShuffleSeries R) = 0 := by ext w; simp [coeff_kappaSeries]

@[simp] lemma kappaSeries_add (G H₁ H₂ : DoubleShuffleSeries R) :
    kappaSeries G (H₁ + H₂) = kappaSeries G H₁ + kappaSeries G H₂ := by
  ext w; simp [coeff_kappaSeries, add_mul, Finset.sum_add_distrib]

@[simp] lemma kappaSeries_mul (G H₁ H₂ : DoubleShuffleSeries R) :
    kappaSeries G (H₁ * H₂) = kappaSeries G H₁ * kappaSeries G H₂ := by
  ext w; rw [coeff_kappaSeries, kappaWord_mul_sum_eq, WordPowerSeries.coeff_mul]
  simp only [WordPowerSeries.coeff_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have htake : (w.take i.val).length ≤ w.length := List.length_take_le' _ _
  have hdrop : (w.drop i.val).length ≤ w.length := by rw [List.length_drop]; omega
  rw [coeff_kappaSeries_eq_sum_of_le G H₁ _ htake, coeff_kappaSeries_eq_sum_of_le G H₂ _ hdrop,
    Finset.sum_product, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp] lemma kappaSeries_ofWord (G : DoubleShuffleSeries R) (u : List HoffmanLetter) :
    kappaSeries G (WordPowerSeries.ofWord u) = kappaWord G u := by
  ext w; rw [coeff_kappaSeries]
  by_cases hu : u.length ≤ w.length
  · rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu; simp [hvu]
    · exact fun hnot ↦ absurd (mem_wordsOfLengthLT_succ.mpr hu) hnot
  · rw [not_le] at hu; rw [kappaWord_coeff_eq_zero_of_length_lt G hu]
    exact Finset.sum_eq_zero fun v hv ↦ by
      have hvu : v ≠ u := fun h ↦ not_le_of_gt hu (mem_wordsOfLengthLT_succ.mp (h ▸ hv))
      simp [hvu]

@[simp] lemma one_kappaSeries (H : DoubleShuffleSeries R) :
    kappaSeries (1 : DoubleShuffleSeries R) H = H := by
  ext w; rw [coeff_kappaSeries, Finset.sum_eq_single w]
  · simp
  · intro u _ huw; simp [huw.symm]
  · exact fun hnot ↦ absurd (mem_wordsOfLengthLT_succ.mpr le_rfl) hnot

private lemma mapAlgHom_kappaLetter {S R₁ R₂ : Type*} [CommSemiring S] [CommRing R₁] [Algebra S R₁]
    [CommRing R₂] [Algebra S R₂] (f : R₁ →ₐ[S] R₂) (G : DoubleShuffleSeries R₁)
    (a : HoffmanLetter) :
    WordPowerSeries.mapAlgHom f (kappaLetter G a) =
      kappaLetter (WordPowerSeries.mapAlgHom f G) a := by
  cases a with
  | x => ext u; simp only [kappaLetter, WordPowerSeries.coeff_mapAlgHom,
      WordPowerSeries.coeff_ofWord]; split_ifs <;> simp
  | y =>
    simp only [kappaLetter, map_mul, WordPowerSeries.mapAlgHom_invSeries]
    congr 2; ext u
    simp only [WordPowerSeries.coeff_mapAlgHom, WordPowerSeries.coeff_ofWord]
    split_ifs <;> simp

private lemma mapAlgHom_kappaWord {S R₁ R₂ : Type*} [CommSemiring S] [CommRing R₁] [Algebra S R₁]
    [CommRing R₂] [Algebra S R₂] (f : R₁ →ₐ[S] R₂) (G : DoubleShuffleSeries R₁)
    (u : List HoffmanLetter) :
    WordPowerSeries.mapAlgHom f (kappaWord G u) =
      kappaWord (WordPowerSeries.mapAlgHom f G) u := by
  induction u with
  | nil => simp
  | cons a u ih => simp [kappaWord_cons, map_mul, mapAlgHom_kappaLetter, ih]

@[simp] lemma mapAlgHom_kappaSeries {S R₁ R₂ : Type*} [CommSemiring S] [CommRing R₁] [Algebra S R₁]
    [CommRing R₂] [Algebra S R₂] (f : R₁ →ₐ[S] R₂) (G H : DoubleShuffleSeries R₁) :
    WordPowerSeries.mapAlgHom f (kappaSeries G H) =
      kappaSeries (WordPowerSeries.mapAlgHom f G) (WordPowerSeries.mapAlgHom f H) := by
  ext w; simp only [WordPowerSeries.coeff_mapAlgHom, coeff_kappaSeries, map_sum, map_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have h := congrArg (fun S : DoubleShuffleSeries R₂ ↦ S.coeff w) (mapAlgHom_kappaWord f G u)
  rw [WordPowerSeries.coeff_mapAlgHom] at h; rw [h]

/-- Compatibility of $\kappa_F$ with formal concatenation inverses when
$(G \mid \varnothing) = 1$. -/
theorem kappaSeries_invSeries (F : DoubleShuffleSeries R) {G : DoubleShuffleSeries R}
    (hG : G.coeff [] = 1) :
    kappaSeries F (WordPowerSeries.invSeries G) =
      WordPowerSeries.invSeries (kappaSeries F G) :=
  (WordPowerSeries.invSeries_eq_of_mul_eq_one (by simp [hG])
    (by rw [← kappaSeries_mul, WordPowerSeries.mul_invSeries_self hG, kappaSeries_one])).symm

/-- **Racinet's Ihara product** $G \circledast H = G \kappa_G(H)$ on `DoubleShuffleSeries R`. -/
noncomputable def iharaMul (G H : DoubleShuffleSeries R) : DoubleShuffleSeries R :=
  G * kappaSeries G H

lemma iharaMul_def (G H : DoubleShuffleSeries R) :
    iharaMul G H = G * kappaSeries G H := by rfl

@[simp] lemma one_iharaMul (H : DoubleShuffleSeries R) :
    iharaMul (1 : DoubleShuffleSeries R) H = H := by simp [iharaMul]

@[simp] lemma iharaMul_one (G : DoubleShuffleSeries R) :
    iharaMul G (1 : DoubleShuffleSeries R) = G := by simp [iharaMul]

@[simp] lemma iharaMul_coeff_nil (G H : DoubleShuffleSeries R) :
    (iharaMul G H).coeff [] = G.coeff [] * H.coeff [] := by simp [iharaMul]

@[simp] lemma mapAlgHom_iharaMul {S R₁ R₂ : Type*} [CommSemiring S] [CommRing R₁] [Algebra S R₁]
    [CommRing R₂] [Algebra S R₂] (f : R₁ →ₐ[S] R₂) (G H : DoubleShuffleSeries R₁) :
    WordPowerSeries.mapAlgHom f (iharaMul G H) =
      iharaMul (WordPowerSeries.mapAlgHom f G) (WordPowerSeries.mapAlgHom f H) := by
  rw [iharaMul, map_mul, mapAlgHom_kappaSeries, ← iharaMul]

private lemma kappaSeries_kappaLetter {F G : DoubleShuffleSeries R} (hF : F.coeff [] = 1)
    (hG : G.coeff [] = 1) (a : HoffmanLetter) :
    kappaSeries F (kappaLetter G a) = kappaLetter (iharaMul F G) a := by
  have hFG : (kappaSeries F G).coeff [] = 1 := by simp [hG]
  cases a with
  | x => simp [kappaLetter]
  | y =>
    simp only [kappaLetter, kappaSeries_mul, kappaSeries_invSeries F hG, kappaSeries_ofWord,
      kappaWord_singleton, iharaMul, WordPowerSeries.invSeries_mul hF hFG, mul_assoc]

private lemma kappaSeries_kappaWord {F G : DoubleShuffleSeries R} (hF : F.coeff [] = 1)
    (hG : G.coeff [] = 1) (u : List HoffmanLetter) :
    kappaSeries F (kappaWord G u) = kappaWord (iharaMul F G) u := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [kappaWord_cons, kappaSeries_mul, kappaSeries_kappaLetter hF hG a, ih, kappaWord_cons]

/-- Composition law: $\kappa_F(\kappa_G(H)) = \kappa_{F \circledast G}(H)$. -/
theorem kappaSeries_kappaSeries {F G : DoubleShuffleSeries R} (hF : F.coeff [] = 1)
    (hG : G.coeff [] = 1) (H : DoubleShuffleSeries R) :
    kappaSeries F (kappaSeries G H) = kappaSeries (iharaMul F G) H := by
  ext w; rw [coeff_kappaSeries, coeff_kappaSeries]
  have hsum : ∀ v ∈ wordsOfLengthLT (w.length + 1),
      (kappaSeries G H).coeff v * (kappaWord F v).coeff w =
        ∑ u ∈ wordsOfLengthLT (w.length + 1),
          H.coeff u * ((kappaWord G u).coeff v * (kappaWord F v).coeff w) := fun v hv ↦ by
    rw [coeff_kappaSeries_eq_sum_of_le G H v (mem_wordsOfLengthLT_succ.mp hv), Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [Finset.sum_congr rfl hsum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [← Finset.mul_sum, ← coeff_kappaSeries, kappaSeries_kappaWord hF hG u]

/-- **Associativity of the Ihara product $\circledast$** on series with constant term `1`. -/
theorem iharaMul_assoc {F G : DoubleShuffleSeries R} (hF : F.coeff [] = 1)
    (hG : G.coeff [] = 1) (H : DoubleShuffleSeries R) :
    iharaMul (iharaMul F G) H = iharaMul F (iharaMul G H) := by
  change (F * kappaSeries F G) * kappaSeries (iharaMul F G) H = _
  rw [← kappaSeries_kappaSeries hF hG H]
  simp only [iharaMul, kappaSeries_mul, mul_assoc]

private lemma kappaLetter_coeff_singleton {G : DoubleShuffleSeries R} (hG : G.coeff [] = 1)
    (a b : HoffmanLetter) :
    (kappaLetter G a).coeff [b] =
      (WordPowerSeries.ofWord [a] : DoubleShuffleSeries R).coeff [b] := by
  cases a with | x => rfl | y => simp [kappaLetter, coeff_mul_singleton, hG]

private lemma kappaWord_coeff_of_length_eq {G : DoubleShuffleSeries R} (hG : G.coeff [] = 1) :
    ∀ {u w : List HoffmanLetter}, w.length = u.length →
      (kappaWord G u).coeff w = if u = w then 1 else 0
  | [], [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: u, b :: w, h => by
    have hlen : w.length = u.length := Nat.succ.inj h
    rw [kappaWord_cons, WordPowerSeries.coeff_mul, Finset.sum_eq_single ⟨1, by simp⟩]
    · change (kappaLetter G a).coeff [b] * (kappaWord G u).coeff w = _
      rw [kappaLetter_coeff_singleton hG, kappaWord_coeff_of_length_eq hG hlen,
        WordPowerSeries.coeff_ofWord]
      by_cases hab : a = b <;> by_cases huw : u = w <;> subst_vars <;> simp_all [ne_comm]
    · intro i _ hi
      rcases i with ⟨_ | _ | k, hk⟩
      · simp
      · exact absurd rfl hi
      · have hdrop : ((b :: w).drop (k + 2)).length < u.length := by
          simp only [List.length_cons, hlen] at hk
          rw [List.length_drop, List.length_cons, hlen]; omega
        rw [kappaWord_coeff_eq_zero_of_length_lt G hdrop, mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot

private lemma coeff_kappaSeries_eq_add_sum_lt {G : DoubleShuffleSeries R} (hG : G.coeff [] = 1)
    (H : DoubleShuffleSeries R) (w : List HoffmanLetter) :
    (kappaSeries G H).coeff w =
      H.coeff w + ∑ u ∈ wordsOfLengthLT w.length, H.coeff u * (kappaWord G u).coeff w := by
  have hdisj : Disjoint (wordsOfLengthLT w.length) (wordsOfLength w.length) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      have := mem_wordsOfLengthLT.mp h1; have := mem_wordsOfLength.mp h2; omega
  have hunion : wordsOfLengthLT (w.length + 1) =
      wordsOfLengthLT w.length ∪ wordsOfLength w.length := by
    ext u
    simp only [mem_wordsOfLengthLT_succ, Finset.mem_union, mem_wordsOfLengthLT, mem_wordsOfLength]
    omega
  rw [coeff_kappaSeries, hunion, Finset.sum_union hdisj, add_comm]
  congr 1; rw [Finset.sum_eq_single w]
  · rw [kappaWord_coeff_of_length_eq hG rfl]; simp
  · intro u hu huw
    rw [kappaWord_coeff_of_length_eq hG (mem_wordsOfLength.mp hu).symm]; simp [huw]
  · exact fun hnot ↦ absurd (mem_wordsOfLength.mpr rfl) hnot

private noncomputable def kappaSeriesInvAux (G K : DoubleShuffleSeries R) : List HoffmanLetter → R
  | w =>
    K.coeff w -
      ∑ u ∈ (wordsOfLengthLT w.length).attach,
        have : u.1.length < w.length := mem_wordsOfLengthLT.mp u.2
        kappaSeriesInvAux G K u.1 * (kappaWord G u.1).coeff w
termination_by w => w.length

/-- The inverse substitution $\kappa_G^{-1}(K)$. -/
noncomputable def kappaSeriesInv (G K : DoubleShuffleSeries R) :
    DoubleShuffleSeries R where
  coeff := kappaSeriesInvAux G K

private lemma coeff_kappaSeriesInv (G K : DoubleShuffleSeries R) (w : List HoffmanLetter) :
    (kappaSeriesInv G K).coeff w =
      K.coeff w -
        ∑ u ∈ wordsOfLengthLT w.length,
          (kappaSeriesInv G K).coeff u * (kappaWord G u).coeff w := by
  change kappaSeriesInvAux G K w = _
  rw [kappaSeriesInvAux, ← Finset.sum_attach (wordsOfLengthLT w.length)]; rfl

@[simp] lemma kappaSeriesInv_coeff_nil (G K : DoubleShuffleSeries R) :
    (kappaSeriesInv G K).coeff [] = K.coeff [] := by
  rw [coeff_kappaSeriesInv]; simp [wordsOfLengthLT]

/-- Right inverse law $\kappa_G(\kappa_G^{-1}(K)) = K$ when $(G \mid \varnothing) = 1$. -/
@[simp] theorem kappaSeries_kappaSeriesInv {G : DoubleShuffleSeries R} (hG : G.coeff [] = 1)
    (K : DoubleShuffleSeries R) : kappaSeries G (kappaSeriesInv G K) = K := by
  ext w; rw [coeff_kappaSeries_eq_add_sum_lt hG, coeff_kappaSeriesInv, sub_add_cancel]

/-- Left inverse law $\kappa_G^{-1}(\kappa_G(H)) = H$ when $(G \mid \varnothing) = 1$. -/
@[simp] theorem kappaSeriesInv_kappaSeries {G : DoubleShuffleSeries R} (hG : G.coeff [] = 1)
    (H : DoubleShuffleSeries R) : kappaSeriesInv G (kappaSeries G H) = H := by
  ext w
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    subst hlen; rw [coeff_kappaSeriesInv, coeff_kappaSeries_eq_add_sum_lt hG]
    have hsum :
        ∑ u ∈ wordsOfLengthLT w.length,
          (kappaSeriesInv G (kappaSeries G H)).coeff u * (kappaWord G u).coeff w =
        ∑ u ∈ wordsOfLengthLT w.length, H.coeff u * (kappaWord G u).coeff w :=
      Finset.sum_congr rfl fun u hu ↦ by rw [ih u.length (mem_wordsOfLengthLT.mp hu) u rfl]
    rw [hsum, add_sub_cancel_right]

@[simp] lemma kappaSeriesInv_one {G : DoubleShuffleSeries R} (hG : G.coeff [] = 1) :
    kappaSeriesInv G (1 : DoubleShuffleSeries R) = 1 := by
  have h := kappaSeriesInv_kappaSeries hG 1; rwa [kappaSeries_one] at h

/-- **Ihara inverse**: $G^{\circledast -1} = \kappa_G^{-1}(G^{-1})$. -/
noncomputable def iharaInv (G : DoubleShuffleSeries R) : DoubleShuffleSeries R :=
  kappaSeriesInv G (WordPowerSeries.invSeries G)

@[simp] lemma iharaInv_coeff_nil (G : DoubleShuffleSeries R) : (iharaInv G).coeff [] = 1 := by
  rw [iharaInv, kappaSeriesInv_coeff_nil, WordPowerSeries.invSeries_coeff_nil]

/-- Right inverse law for $\circledast$: $G \circledast G^{\circledast -1} = 1$. -/
@[simp] theorem iharaMul_iharaInv_self {G : DoubleShuffleSeries R} (hG : G.coeff [] = 1) :
    iharaMul G (iharaInv G) = 1 := by
  rw [iharaMul, iharaInv, kappaSeries_kappaSeriesInv hG, WordPowerSeries.mul_invSeries_self hG]

/-- Left inverse law for $\circledast$: $G^{\circledast -1} \circledast G = 1$. -/
@[simp] theorem iharaInv_iharaMul_self {G : DoubleShuffleSeries R} (hG : G.coeff [] = 1) :
    iharaMul (iharaInv G) G = 1 := by
  have h1 : G * kappaSeries G (iharaMul (iharaInv G) G) = G := by
    have h := iharaMul_assoc hG (iharaInv_coeff_nil G) G
    rw [iharaMul_iharaInv_self hG, one_iharaMul] at h; exact h.symm
  have h2 : kappaSeries G (iharaMul (iharaInv G) G) = 1 := by
    rw [← one_mul (kappaSeries G _), ← WordPowerSeries.invSeries_mul_self hG, mul_assoc, h1,
      WordPowerSeries.invSeries_mul_self hG]
  rw [← kappaSeriesInv_kappaSeries hG (iharaMul (iharaInv G) G), h2, kappaSeriesInv_one hG]

@[simp] lemma mapAlgHom_iharaInv {S R₁ R₂ : Type*} [CommSemiring S] [CommRing R₁] [Algebra S R₁]
    [CommRing R₂] [Algebra S R₂] (f : R₁ →ₐ[S] R₂) {G : DoubleShuffleSeries R₁}
    (hG : G.coeff [] = 1) :
    WordPowerSeries.mapAlgHom f (iharaInv G) = iharaInv (WordPowerSeries.mapAlgHom f G) := by
  have hfG : (WordPowerSeries.mapAlgHom f G).coeff [] = 1 := by simp [hG]
  have hmul : iharaMul (WordPowerSeries.mapAlgHom f G) (WordPowerSeries.mapAlgHom f (iharaInv G)) =
      1 := by
    rw [← mapAlgHom_iharaMul, iharaMul_iharaInv_self hG, map_one]
  calc WordPowerSeries.mapAlgHom f (iharaInv G)
      = iharaMul 1 (WordPowerSeries.mapAlgHom f (iharaInv G)) := (one_iharaMul _).symm
    _ = iharaMul (iharaMul (iharaInv (WordPowerSeries.mapAlgHom f G))
          (WordPowerSeries.mapAlgHom f G)) (WordPowerSeries.mapAlgHom f (iharaInv G)) := by
        rw [iharaInv_iharaMul_self hfG]
    _ = iharaMul (iharaInv (WordPowerSeries.mapAlgHom f G)) 1 := by
        rw [iharaMul_assoc (iharaInv_coeff_nil _) hfG, hmul]
    _ = iharaInv (WordPowerSeries.mapAlgHom f G) := iharaMul_one _

/-- Scaling a power series by weight: $(\mathrm{scale}_t(G) \mid w) = t^{|w|} (G \mid w)$. -/
def scaleSeries (t : R) (G : DoubleShuffleSeries R) : DoubleShuffleSeries R where
  coeff w := t ^ w.length * G.coeff w

@[simp] lemma coeff_scaleSeries (t : R) (G : DoubleShuffleSeries R) (w : List HoffmanLetter) :
    (scaleSeries t G).coeff w = t ^ w.length * G.coeff w := by rfl

lemma scaleSeries_one (t : R) : scaleSeries t (1 : DoubleShuffleSeries R) = 1 := by
  ext w; simp only [coeff_scaleSeries, WordPowerSeries.coeff_one]; split_ifs with h <;> simp [h]

lemma scaleSeries_mul (t : R) (F G : DoubleShuffleSeries R) :
    scaleSeries t (F * G) = scaleSeries t F * scaleSeries t G := by
  ext w; simp only [coeff_scaleSeries, WordPowerSeries.coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow : t ^ w.length = t ^ (w.take i).length * t ^ (w.drop i).length := by
    rw [← pow_add, ← List.length_append, List.take_append_drop]
  rw [hpow]; ring

lemma scaleSeries_invSeries (t : R) {G : DoubleShuffleSeries R} (hG : G.coeff [] = 1) :
    scaleSeries t (WordPowerSeries.invSeries G) = WordPowerSeries.invSeries (scaleSeries t G) := by
  have htG : (scaleSeries t G).coeff [] = 1 := by simp [hG]
  exact (WordPowerSeries.invSeries_eq_of_mul_eq_one htG
    (by rw [← scaleSeries_mul, WordPowerSeries.mul_invSeries_self hG, scaleSeries_one])).symm

private lemma scaleSeries_kappaLetter (t : R) {G : DoubleShuffleSeries R} (hG : G.coeff [] = 1)
    (a : HoffmanLetter) :
    scaleSeries t (kappaLetter G a) = t • kappaLetter (scaleSeries t G) a := by
  have hof : ∀ c : HoffmanLetter,
      scaleSeries t (WordPowerSeries.ofWord [c] : DoubleShuffleSeries R) =
        t • WordPowerSeries.ofWord [c] := fun c ↦ by
    ext w; simp only [coeff_scaleSeries, WordPowerSeries.coeff_ofWord, WordPowerSeries.coeff_smul,
      smul_eq_mul]
    split_ifs with h
    · subst h; simp
    · simp
  cases a with
  | x => exact hof .x
  | y =>
    simp only [kappaLetter, scaleSeries_mul, scaleSeries_invSeries t hG, hof .y,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

private lemma scaleSeries_kappaWord (t : R) {G : DoubleShuffleSeries R} (hG : G.coeff [] = 1)
    (u : List HoffmanLetter) :
    scaleSeries t (kappaWord G u) = t ^ u.length • kappaWord (scaleSeries t G) u := by
  induction u with
  | nil => simp [scaleSeries_one]
  | cons a u ih =>
    rw [kappaWord_cons, scaleSeries_mul, scaleSeries_kappaLetter t hG a, ih, kappaWord_cons,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, List.length_cons, pow_succ']

/-- Weight-homogeneity of $\kappa$: $\mathrm{scale}_t(\kappa_G(H)) =
\kappa_{\mathrm{scale}_t(G)}(\mathrm{scale}_t(H))$ whenever $G(\emptyset) = 1$. -/
theorem scaleSeries_kappaSeries (t : R) {G : DoubleShuffleSeries R} (hG : G.coeff [] = 1)
    (H : DoubleShuffleSeries R) :
    scaleSeries t (kappaSeries G H) = kappaSeries (scaleSeries t G) (scaleSeries t H) := by
  ext w; simp only [coeff_scaleSeries, coeff_kappaSeries, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hkw := congrArg (fun S : DoubleShuffleSeries R ↦ S.coeff w) (scaleSeries_kappaWord t hG u)
  simp only [coeff_scaleSeries, WordPowerSeries.coeff_smul, smul_eq_mul] at hkw
  calc t ^ w.length * (H.coeff u * (kappaWord G u).coeff w)
      = H.coeff u * (t ^ w.length * (kappaWord G u).coeff w) := by ring
    _ = H.coeff u * (t ^ u.length * (kappaWord (scaleSeries t G) u).coeff w) := by rw [hkw]
    _ = t ^ u.length * H.coeff u * (kappaWord (scaleSeries t G) u).coeff w := by ring

/-- **Weight-homogeneity of the Ihara product**:
$\mathrm{scale}_t(G \circledast H) = \mathrm{scale}_t(G) \circledast \mathrm{scale}_t(H)$. -/
theorem scaleSeries_iharaMul (t : R) {G : DoubleShuffleSeries R} (hG : G.coeff [] = 1)
    (H : DoubleShuffleSeries R) :
    scaleSeries t (iharaMul G H) = iharaMul (scaleSeries t G) (scaleSeries t H) := by
  rw [iharaMul, scaleSeries_mul, scaleSeries_kappaSeries t hG H, ← iharaMul]

/-- Coefficient of $x y$ in $G \circledast H$ when $G(\emptyset)=H(\emptyset)=1$ and
$(G|x)=(H|x)=(H|y)=0$: $(G \circledast H \mid x y) = (G \mid x y) + (H \mid x y)$. -/
theorem iharaMul_coeff_x_y_of_degOne_zero {G H : DoubleShuffleSeries R}
    (hG0 : G.coeff [] = 1) (hH0 : H.coeff [] = 1)
    (hGx : G.coeff [.x] = 0) (hHx : H.coeff [.x] = 0) (hHy : H.coeff [.y] = 0) :
    (iharaMul G H).coeff [.x, .y] = G.coeff [.x, .y] + H.coeff [.x, .y] := by
  have hk_y : (kappaSeries G H).coeff [.y] = 0 := by
    rw [coeff_kappaSeries_eq_add_sum_lt hG0, hHy, zero_add]
    have hlt : wordsOfLengthLT 1 = {[]} := by
      ext u; simp only [mem_wordsOfLengthLT, Finset.mem_singleton]
      exact ⟨fun h ↦ List.eq_nil_of_length_eq_zero (by omega), fun h ↦ by simp [h]⟩
    change (∑ u ∈ wordsOfLengthLT 1, H.coeff u * (kappaWord G u).coeff [.y]) = 0
    rw [hlt]; simp
  have hk_xy : (kappaSeries G H).coeff [.x, .y] = H.coeff [.x, .y] := by
    rw [coeff_kappaSeries_eq_add_sum_lt hG0]
    have hsum0 : ∑ u ∈ wordsOfLengthLT 2, H.coeff u * (kappaWord G u).coeff [.x, .y] = 0 := by
      refine Finset.sum_eq_zero fun u hu ↦ ?_
      have hlen : u.length < 2 := mem_wordsOfLengthLT.mp hu
      rcases u with _ | ⟨a, _ | ⟨b, u⟩⟩
      · simp
      · cases a <;> simp [hHx, hHy]
      · simp at hlen
    change H.coeff [.x, .y] +
        (∑ u ∈ wordsOfLengthLT 2, H.coeff u * (kappaWord G u).coeff [.x, .y]) = _
    rw [hsum0, add_zero]
  change (∑ i : Fin 3, G.coeff ([.x, .y].take i.val) *
    (kappaSeries G H).coeff ([.x, .y].drop i.val)) = _
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, List.take_zero, List.drop_zero, Fin.val_one, List.take_succ_cons,
    List.drop_succ_cons, Fin.val_two]
  change G.coeff [] * (kappaSeries G H).coeff [.x, .y] +
      G.coeff [.x] * (kappaSeries G H).coeff [.y] +
      G.coeff [.x, .y] * (kappaSeries G H).coeff [] = _
  rw [hG0, hk_xy, hGx, hk_y, kappaSeries_coeff_nil, hH0]; ring

end IharaProduct

end PaperLib.MultipleZeta

/-
Copyright (c) 2026 The PaperLib contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.BundleDetIso
public import PaperLib.AlgebraicGeometry.DerivedCategory.PerfectComplex
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback
public import TauCeti.RingTheory.PicardGroup.Contraction

/-!
# Alternating Determinants of Finite Projective Complexes and Cohomology Comparison

Following Knudsen and Mumford (*Math. Scand.* 39 (1976), Theorems 1 and 2, pp. 28–42), for a
bounded cochain complex $P^\bullet$ of finitely generated projective modules of constant stalk
ranks $r_i$ over a commutative ring $R$, the alternating Euler characteristic and alternating
determinant Picard class are
$$\chi(r) := \sum_{i=0}^{n-1} (-1)^i r_i \in \mathbb{Z}, \qquad
  \det(P^\bullet) := \prod_{i=0}^{n-1} [\det_{r_i}(P^i)]^{(-1)^i} \in \mathrm{Pic}(R).$$
This module develops alternating projective complex determinants under standard Lean axioms:
1. **Alternating Euler characteristic & Picard determinant calculus (`eulerCharFin`,
   `complexPicDet`)**: base cases $n = 0, 1, 2, 3, 4$, bridge at $n = 2$ to `knudsenMumfordPic`,
   degree-shift (`Fin.cons` / `Fin.succ`) inversion, `Fin.append` sign laws, free triviality,
   termwise short-exact multiplicativity, and arbitrary base-change commutation.
2. **Acyclic & four-term cohomology comparison (`acyclicThreeTermDetEquiv`,
   `cohomologyComparisonDetEquiv`)**: unconditional Picard triviality and module-level $R$-linear
   trivialization for exact $3$-term complexes $0 \to P_0 \to P_1 \to P_2 \to 0$, plus Euler
   characteristic conservation, Picard cohomology invariance, and the module-level isomorphism
   $\det_{h_0 + b, b + h_1}(P_0 \to P_1) \simeq_R \det_{h_0, h_1}(H_0 \to H_1)$ when a $2$-term
   complex has constant-rank finite projective kernel $H_0$, image $B_1$, and cokernel $H_1$.
3. **Scheme-level bridge to `Perf(X)` & bundle determinants (`schemeBundleDetClass`,
   `schemeComplexDetClass`, `determinantShortExactSymmIso`)**: line-bundle class determinants of
   fixed-rank vector-bundle complexes on schemes, short-exact multiplicativity, symmetry, pullback
   naturality, flat-pullback exactness, and `K`-flat / `Perf(X)` pullback stability.
4. **Non-vacuity witnesses & torsion sharpness**: explicit $\mathbb{Z}$, $\mathbb{Z}[\sqrt{-5}]$,
   and `Perf(Spec ℤ)` witnesses, and proof that $\mathbb{Z}/2\mathbb{Z}$ is not projective in
   $0 \to \mathbb{Z} \xrightarrow{\cdot 2} \mathbb{Z} \to \mathbb{Z}/2\mathbb{Z} \to 0$.

## Main declarations

* `AlgebraicGeometry.Arakelov.eulerCharFin`, `eulerCharFin_cons`, `eulerCharFin_append`,
  `eulerCharFin_add`, `AlgebraicGeometry.Arakelov.complexPicDet`, `complexPicDet_two`,
  `complexPicDet_succ`, `complexPicDet_cons`, `complexPicDet_shortExact`,
  `mapAlgebra_complexPicDet`, `mapRingHom_complexPicDet`.
* `AlgebraicGeometry.Arakelov.picardDet_three_term_exact_eq_one`, `acyclicThreeTermDetEquiv`,
  `knudsenMumfordPic_cohomology_eq`, `cohomologyComparisonDetEquiv`,
  `cohomologyComparisonDetEquiv_tmul_ιMulti`.
* `AlgebraicGeometry.Arakelov.schemeBundleDetClass`, `schemeComplexDetClass`,
  `determinantShortExactSymmIso`, `pullback_shortExact_of_flat`,
  `mappingCone_fixedRank_derivedPerfect_pullback`.
* `AlgebraicGeometry.Arakelov.complexPicDet_zsqrtdNegFive_two_ne_one`,
  `cohomologyComparison_zsqrtdNegFive_ne_one`, `not_projective_zmod_two_quotient`,
  `int_mul_two_resolution_not_projective_cokernel`.
-/

@[expose] public section

universe u v w

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Module TensorProduct
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace AlgebraicGeometry.Arakelov

/-! ### Section 1: Alternating Euler characteristic of finite rank tuples -/

/-- The **alternating Euler characteristic**
$\chi(r) := \sum_{i=0}^{n-1} (-1)^i r_i \in \mathbb{Z}$ of a length-$n$ tuple
$r \colon \mathrm{Fin}\,n \to \mathbb{N}$ of constant stalk ranks. -/
def eulerCharFin (n : ℕ) (r : Fin n → ℕ) : ℤ :=
  ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) * (r i : ℤ)

/-- Definitional expansion of `eulerCharFin` as an alternating sum over `Fin n`. -/
theorem eulerCharFin_def (n : ℕ) (r : Fin n → ℕ) :
    eulerCharFin n r = ∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) * (r i : ℤ) := rfl

@[simp, grind =] theorem eulerCharFin_zero (r : Fin 0 → ℕ) : eulerCharFin 0 r = 0 := by
  simp [eulerCharFin]

@[simp, grind =] theorem eulerCharFin_one (r : Fin 1 → ℕ) : eulerCharFin 1 r = (r 0 : ℤ) := by
  simp [eulerCharFin]

@[simp, grind =] theorem eulerCharFin_two (r : Fin 2 → ℕ) :
    eulerCharFin 2 r = (r 0 : ℤ) - (r 1 : ℤ) := by
  rw [eulerCharFin_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul]
  ring

@[simp, grind =] theorem eulerCharFin_three (r : Fin 3 → ℕ) :
    eulerCharFin 3 r = (r 0 : ℤ) - (r 1 : ℤ) + (r 2 : ℤ) := by
  rw [eulerCharFin_def, Fin.sum_univ_three, Fin.val_zero, Fin.val_one]
  have h2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  rw [h2]
  ring

/-- For a $4$-term complex ($n = 4$), `eulerCharFin 4 r = r 0 - r 1 + r 2 - r 3`. -/
theorem eulerCharFin_four (r : Fin 4 → ℕ) :
    eulerCharFin 4 r = (r 0 : ℤ) - (r 1 : ℤ) + (r 2 : ℤ) - (r 3 : ℤ) := by
  rw [eulerCharFin_def, Fin.sum_univ_four, Fin.val_zero, Fin.val_one]
  change (1 : ℤ) * (r 0 : ℤ) + (-1 : ℤ) * (r 1 : ℤ) + (1 : ℤ) * (r 2 : ℤ) +
    (-1 : ℤ) * (r 3 : ℤ) = (r 0 : ℤ) - (r 1 : ℤ) + (r 2 : ℤ) - (r 3 : ℤ)
  ring

/-- Splitting off degree $0$ negates the Euler characteristic of the shifted tail `r ∘ Fin.succ`. -/
theorem eulerCharFin_succ (n : ℕ) (r : Fin (n + 1) → ℕ) :
    eulerCharFin (n + 1) r = (r 0 : ℤ) - eulerCharFin n (fun i ↦ r i.succ) := by
  rw [eulerCharFin_def, Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul]
  have htail : (∑ i : Fin n, (-1 : ℤ) ^ (i.succ : ℕ) * (r i.succ : ℤ)) =
      -(∑ i : Fin n, (-1 : ℤ) ^ (i : ℕ) * (r i.succ : ℤ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_mul]
  rw [htail, eulerCharFin_def, sub_eq_add_neg]

/-- **Degree-shift negation for `eulerCharFin` under `Fin.cons`.** -/
@[simp, grind =] theorem eulerCharFin_cons (n : ℕ) (r₀ : ℕ) (r : Fin n → ℕ) :
    eulerCharFin (n + 1) (Fin.cons r₀ r) = (r₀ : ℤ) - eulerCharFin n r := by
  rw [eulerCharFin_succ, Fin.cons_zero]
  rfl

@[simp, grind =] theorem eulerCharFin_snoc (n : ℕ) (r : Fin n → ℕ) (rₙ : ℕ) :
    eulerCharFin (n + 1) (Fin.snoc r rₙ) = eulerCharFin n r + (-1 : ℤ) ^ n * (rₙ : ℤ) := by
  rw [eulerCharFin_def, Fin.sum_univ_castSucc, Fin.snoc_last, Fin.val_last]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.snoc_castSucc, Fin.val_castSucc]

/-- **Concatenation sign law for `eulerCharFin`.** Appending a length-$n$ rank tuple after a
length-$m$ rank tuple twists its Euler characteristic by $(-1)^m$. -/
theorem eulerCharFin_append (m n : ℕ) (r₁ : Fin m → ℕ) (r₂ : Fin n → ℕ) :
    eulerCharFin (m + n) (Fin.append r₁ r₂) =
      eulerCharFin m r₁ + (-1 : ℤ) ^ m * eulerCharFin n r₂ := by
  rw [eulerCharFin_def, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.append_left, Fin.val_castAdd]
  · rw [eulerCharFin_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.append_right, Fin.val_natAdd, pow_add, mul_assoc]

@[simp, grind =] theorem eulerCharFin_const_zero (n : ℕ) : eulerCharFin n (fun _ ↦ 0) = 0 := by
  simp [eulerCharFin]

/-- **Termwise additivity of `eulerCharFin`.** -/
@[simp] theorem eulerCharFin_add (n : ℕ) (r' r'' : Fin n → ℕ) :
    eulerCharFin n (fun i ↦ r' i + r'' i) = eulerCharFin n r' + eulerCharFin n r'' := by
  rw [eulerCharFin_def, eulerCharFin_def, eulerCharFin_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring

@[simp, grind =] theorem eulerCharFin_pi_add (n : ℕ) (r' r'' : Fin n → ℕ) :
    eulerCharFin n (r' + r'') = eulerCharFin n r' + eulerCharFin n r'' :=
  eulerCharFin_add n r' r''

/-- Scaling every term rank by $k \in \mathbb{N}$ scales `eulerCharFin` by $(k : \mathbb{Z})$. -/
theorem eulerCharFin_nsmul (n k : ℕ) (r : Fin n → ℕ) :
    eulerCharFin n (fun i ↦ k * r i) = (k : ℤ) * eulerCharFin n r := by
  rw [eulerCharFin_def, eulerCharFin_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast
  ring

@[simp] theorem eulerCharFin_even_const (m c : ℕ) : eulerCharFin (2 * m) (fun _ ↦ c) = 0 := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hlen : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have hsnoc1 : (fun _ : Fin ((2 * k + 1) + 1) ↦ c) =
        Fin.snoc (Fin.snoc (fun _ : Fin (2 * k) ↦ c) c) c := by
      ext i
      refine Fin.lastCases (by simp) (fun j ↦ ?_) i
      rw [Fin.snoc_castSucc]
      exact Fin.lastCases (by simp) (fun _ ↦ by simp) j
    have heven : (-1 : ℤ) ^ (2 * k) = 1 := by
      rw [pow_mul]
      norm_num
    have hodd : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
      rw [pow_succ, heven]
      ring
    rw [hlen, hsnoc1, eulerCharFin_snoc, eulerCharFin_snoc, ih, heven, hodd]
    ring

@[simp] theorem eulerCharFin_odd_const (m c : ℕ) :
    eulerCharFin (2 * m + 1) (fun _ ↦ c) = (c : ℤ) := by
  have hsnoc : (fun _ : Fin (2 * m + 1) ↦ c) = Fin.snoc (fun _ : Fin (2 * m) ↦ c) c :=
    funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
  have heven : (-1 : ℤ) ^ (2 * m) = 1 := by
    rw [pow_mul]
    norm_num
  rw [hsnoc, eulerCharFin_snoc, eulerCharFin_even_const, heven, zero_add, one_mul]

/-- A rank tuple supported solely in degree $j$ with rank $c$ has Euler characteristic
$(-1)^j c$. -/
theorem eulerCharFin_single (n : ℕ) (j : Fin n) (c : ℕ) :
    eulerCharFin n (Pi.single j c) = (-1 : ℤ) ^ (j : ℕ) * (c : ℤ) := by
  rw [eulerCharFin_def, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij, Nat.cast_zero, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-! ### Section 2: Alternating Picard determinant of finite projective complexes -/

/-- The **alternating Knudsen–Mumford Picard determinant**
$\det(P^\bullet) := \prod_{i=0}^{n-1} [\det_{r_i}(P^i)]^{(-1)^i} \in \mathrm{Pic}(R)$ of a
length-$n$ family $P \colon \mathrm{Fin}\,n \to \mathrm{Type}^*$ of finitely generated projective
$R$-modules of constant stalk ranks $r \colon \mathrm{Fin}\,n \to \mathbb{N}$. -/
noncomputable def complexPicDet (R : Type u) [CommRing R] (n : ℕ) (r : Fin n → ℕ)
    (P : Fin n → Type v) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    CommRing.Pic R :=
  ∏ i : Fin n, (CommRing.Pic.picardDet R (r i) (P i) (hr i)) ^ ((-1 : ℤ) ^ (i : ℕ))

/-- Definitional expansion of `complexPicDet` as the alternating signed product in `Pic R`. -/
theorem complexPicDet_def (R : Type u) [CommRing R] (n : ℕ) (r : Fin n → ℕ)
    (P : Fin n → Type v) [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    complexPicDet R n r P hr =
      ∏ i : Fin n, (CommRing.Pic.picardDet R (r i) (P i) (hr i)) ^ ((-1 : ℤ) ^ (i : ℕ)) := rfl

section ComplexPicDetAPI

variable {R : Type u} [CommRing R]

/-- Termwise $R$-linearly isomorphic families of constant-rank finite projective modules have equal
alternating Picard determinants. -/
theorem complexPicDet_congr {n : ℕ} {r : Fin n → ℕ} {P : Fin n → Type v} {P' : Fin n → Type w}
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)]
    [∀ i, AddCommGroup (P' i)] [∀ i, Module R (P' i)]
    [∀ i, Module.Finite R (P' i)] [∀ i, Module.Projective R (P' i)]
    (e : ∀ i : Fin n, P i ≃ₗ[R] P' i)
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i)
    (hr' : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P' i) p = r i) :
    complexPicDet R n r P hr = complexPicDet R n r P' hr' :=
  Finset.prod_congr rfl fun i _ ↦ by rw [CommRing.Pic.picardDet_congr (e i) (hr i) (hr' i)]

/-- Rewriting the rank tuple along an equality preserves `complexPicDet`. -/
theorem complexPicDet_congr_rank {n : ℕ} {r r' : Fin n → ℕ} {P : Fin n → Type v}
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)] (hrr' : r = r')
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i)
    (hr' : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r' i) :
    complexPicDet R n r P hr = complexPicDet R n r' P hr' := by
  subst hrr'
  rfl

@[grind =] theorem complexPicDet_zero (r : Fin 0 → ℕ) (P : Fin 0 → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] [∀ i, Module.Finite R (P i)]
    [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin 0) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    complexPicDet R 0 r P hr = 1 := by simp [complexPicDet]

@[simp, grind =] theorem complexPicDet_one (r : Fin 1 → ℕ) (P : Fin 1 → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] [∀ i, Module.Finite R (P i)]
    [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin 1) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    complexPicDet R 1 r P hr = CommRing.Pic.picardDet R (r 0) (P 0) (hr 0) := by
  simp [complexPicDet]

/-- **Exact bridge at $n = 2$ to `CommRing.Pic.knudsenMumfordPic`.** -/
@[simp, grind =] theorem complexPicDet_two (r : Fin 2 → ℕ) (P : Fin 2 → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] [∀ i, Module.Finite R (P i)]
    [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin 2) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    complexPicDet R 2 r P hr =
      CommRing.Pic.knudsenMumfordPic R (r 0) (r 1) (P 0) (P 1) (hr 0) (hr 1) := by
  rw [complexPicDet_def, Fin.prod_univ_two, CommRing.Pic.knudsenMumfordPic_eq_mul_inv]
  simp only [Fin.val_zero, pow_zero, zpow_one, Fin.val_one, pow_one, zpow_neg_one]

/-- **Degree-shift (`Fin.succ`) inversion for `complexPicDet`.** -/
theorem complexPicDet_succ (n : ℕ) (r : Fin (n + 1) → ℕ) (P : Fin (n + 1) → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)] [∀ i, Module.Finite R (P i)]
    [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin (n + 1)) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    complexPicDet R (n + 1) r P hr =
      CommRing.Pic.picardDet R (r 0) (P 0) (hr 0) *
        (complexPicDet R n (fun i ↦ r i.succ) (fun i ↦ P i.succ) (fun i ↦ hr i.succ))⁻¹ := by
  rw [complexPicDet_def, Fin.prod_univ_succ, Fin.val_zero, pow_zero, zpow_one, complexPicDet_def,
    ← Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fin.val_succ, pow_succ, mul_neg_one, zpow_neg]

/-- **Degree-shift (`Fin.cons`) inversion for `complexPicDet`.** Prepending $P_0$ of constant stalk
rank $r_0$ at degree $0$ multiplies $[\det_{r_0}(P_0)]$ by the inverse of `complexPicDet` of $P$. -/
theorem complexPicDet_cons (n : ℕ) (r₀ : ℕ) (r : Fin n → ℕ) (P₀ : Type v) (P : Fin n → Type v)
    [instG₀ : AddCommGroup P₀] [instM₀ : Module R P₀]
    [instF₀ : Module.Finite R P₀] [instP₀ : Module.Projective R P₀]
    [instG : ∀ i, AddCommGroup (P i)] [instM : ∀ i, Module R (P i)]
    [instF : ∀ i, Module.Finite R (P i)] [instP : ∀ i, Module.Projective R (P i)]
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    let P' : Fin (n + 1) → Type v := Fin.cons P₀ P
    let r' : Fin (n + 1) → ℕ := Fin.cons r₀ r
    let : ∀ i, AddCommGroup (P' i) := @Fin.cons n (fun i ↦ AddCommGroup (P' i)) instG₀ instG
    let : ∀ i, Module R (P' i) := @Fin.cons n (fun i ↦ Module R (P' i)) instM₀ instM
    let : ∀ i, Module.Finite R (P' i) := @Fin.cons n (fun i ↦ Module.Finite R (P' i)) instF₀ instF
    let : ∀ i, Module.Projective R (P' i) :=
      @Fin.cons n (fun i ↦ Module.Projective R (P' i)) instP₀ instP
    complexPicDet R (n + 1) r' P'
      (@Fin.cons n (fun i ↦ ∀ p : PrimeSpectrum R, Module.rankAtStalk (P' i) p = r' i) hr₀ hr) =
      CommRing.Pic.picardDet R r₀ P₀ hr₀ * (complexPicDet R n r P hr)⁻¹ := by
  intro P' r' _ _ _ _
  exact complexPicDet_succ n r' P' _

/-- **Pure shift `[1]` inversion** when degree $0$ has stalk rank $0$. -/
theorem complexPicDet_of_rank_zero_head (n : ℕ) (r : Fin (n + 1) → ℕ) (P : Fin (n + 1) → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin (n + 1)) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i)
    (h0 : r 0 = 0) :
    complexPicDet R (n + 1) r P hr =
      (complexPicDet R n (fun i ↦ r i.succ) (fun i ↦ P i.succ) (fun i ↦ hr i.succ))⁻¹ := by
  rw [complexPicDet_succ]
  have hr0 : ∀ p : PrimeSpectrum R, Module.rankAtStalk (P 0) p = 0 := fun p ↦ (hr 0 p).trans h0
  rw [CommRing.Pic.picardDet_congr_rank h0 (hr 0) hr0, CommRing.Pic.picardDet_zero, one_mul]

/-- Splitting off top degree $n$ via `Fin.castSucc` multiplies by $[\det_{r_n}(P^n)]^{(-1)^n}$. -/
theorem complexPicDet_castSucc (n : ℕ) (r : Fin (n + 1) → ℕ) (P : Fin (n + 1) → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin (n + 1)) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    complexPicDet R (n + 1) r P hr =
      complexPicDet R n (fun i ↦ r i.castSucc) (fun i ↦ P i.castSucc) (fun i ↦ hr i.castSucc) *
        (CommRing.Pic.picardDet R (r (Fin.last n)) (P (Fin.last n)) (hr (Fin.last n))) ^
          ((-1 : ℤ) ^ n) := by
  rw [complexPicDet_def, Fin.prod_univ_castSucc, Fin.val_last, complexPicDet_def]
  simp only [Fin.val_castSucc]

/-- Explicit $3$-term expansion of `complexPicDet`. -/
theorem complexPicDet_three (r : Fin 3 → ℕ) (P : Fin 3 → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin 3) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    complexPicDet R 3 r P hr =
      CommRing.Pic.picardDet R (r 0) (P 0) (hr 0) *
        (CommRing.Pic.picardDet R (r 1) (P 1) (hr 1))⁻¹ *
        CommRing.Pic.picardDet R (r 2) (P 2) (hr 2) := by
  rw [complexPicDet_def, Fin.prod_univ_three]
  have h2 : ((-1 : ℤ) ^ ((2 : Fin 3) : ℕ)) = 1 := by decide
  rw [Fin.val_zero, pow_zero, zpow_one, Fin.val_one, pow_one, zpow_neg_one, h2, zpow_one,
    mul_assoc]

/-- Explicit $4$-term expansion of `complexPicDet`. -/
theorem complexPicDet_four (r : Fin 4 → ℕ) (P : Fin 4 → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin 4) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    complexPicDet R 4 r P hr =
      CommRing.Pic.picardDet R (r 0) (P 0) (hr 0) *
        (CommRing.Pic.picardDet R (r 1) (P 1) (hr 1))⁻¹ *
        CommRing.Pic.picardDet R (r 2) (P 2) (hr 2) *
        (CommRing.Pic.picardDet R (r 3) (P 3) (hr 3))⁻¹ := by
  rw [complexPicDet_def, Fin.prod_univ_four]
  have h2 : ((-1 : ℤ) ^ ((2 : Fin 4) : ℕ)) = 1 := by decide
  have h3 : ((-1 : ℤ) ^ ((3 : Fin 4) : ℕ)) = -1 := by decide
  rw [Fin.val_zero, pow_zero, zpow_one, Fin.val_one, pow_one, zpow_neg_one, h2, zpow_one, h3,
    zpow_neg_one]

/-- **Free-complex triviality** of `complexPicDet` on finite free modules of constant rank. -/
@[simp] theorem complexPicDet_of_free {n : ℕ} (r : Fin n → ℕ) (P : Fin n → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Finite R (P i)] [∀ i, Module.Free R (P i)]
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    complexPicDet R n r P hr = 1 :=
  Finset.prod_eq_one fun i _ ↦ by rw [CommRing.Pic.picardDet_of_free (hr i), one_zpow]

/-- Any finite projective complex whose terms all have stalk rank $0$ has `complexPicDet = 1`. -/
theorem complexPicDet_of_rank_zero {n : ℕ} (P : Fin n → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = 0) :
    complexPicDet R n (fun _ ↦ 0) P hr = 1 :=
  Finset.prod_eq_one fun i _ ↦ by rw [CommRing.Pic.picardDet_zero (hr i), one_zpow]

/-- **Termwise short-exact multiplicativity of `complexPicDet`.** Given exact sequences
$0 \to P'^i \to P^i \to P''^i \to 0$ for all $i$, $\det(P) = \det(P') \cdot \det(P'')$. -/
theorem complexPicDet_shortExact {n : ℕ} {r' r'' : Fin n → ℕ} {P' P P'' : Fin n → Type v}
    [∀ i, AddCommGroup (P' i)] [∀ i, Module R (P' i)]
    [∀ i, Module.Finite R (P' i)] [∀ i, Module.Projective R (P' i)]
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)]
    [∀ i, AddCommGroup (P'' i)] [∀ i, Module R (P'' i)]
    [∀ i, Module.Finite R (P'' i)] [∀ i, Module.Projective R (P'' i)]
    {f : ∀ i : Fin n, P' i →ₗ[R] P i} {g : ∀ i : Fin n, P i →ₗ[R] P'' i}
    (hf : ∀ i, Function.Injective (f i)) (hfg : ∀ i, Function.Exact (f i) (g i))
    (hg : ∀ i, Function.Surjective (g i))
    (hr' : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P' i) p = r' i)
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r' i + r'' i)
    (hr'' : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P'' i) p = r'' i) :
    complexPicDet R n (fun i ↦ r' i + r'' i) P hr =
      complexPicDet R n r' P' hr' * complexPicDet R n r'' P'' hr'' := by
  rw [complexPicDet_def, complexPicDet_def, complexPicDet_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [CommRing.Pic.picardDet_shortExact (hf i) (hfg i) (hg i) (hr' i) (hr i) (hr'' i), mul_zpow]

/-- **Termwise biproduct (`×`) multiplicativity of `complexPicDet`.** -/
theorem complexPicDet_prod {n : ℕ} {r' r'' : Fin n → ℕ} {P' P'' : Fin n → Type v}
    [∀ i, AddCommGroup (P' i)] [∀ i, Module R (P' i)]
    [∀ i, Module.Finite R (P' i)] [∀ i, Module.Projective R (P' i)]
    [∀ i, AddCommGroup (P'' i)] [∀ i, Module R (P'' i)]
    [∀ i, Module.Finite R (P'' i)] [∀ i, Module.Projective R (P'' i)]
    (hr' : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P' i) p = r' i)
    (hr'' : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P'' i) p = r'' i)
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R),
      Module.rankAtStalk (P' i × P'' i) p = r' i + r'' i := fun i p ↦ by
        rw [Module.rankAtStalk_prod, Pi.add_apply, hr' i p, hr'' i p]) :
    complexPicDet R n (fun i ↦ r' i + r'' i) (fun i ↦ P' i × P'' i) hr =
      complexPicDet R n r' P' hr' * complexPicDet R n r'' P'' hr'' := by
  refine complexPicDet_shortExact
    (f := fun i ↦ LinearMap.inl R (P' i) (P'' i)) (g := fun i ↦ LinearMap.snd R (P' i) (P'' i))
    (fun i ↦ LinearMap.inl_injective) (fun i y ↦ ?_) (fun i ↦ Prod.snd_surjective) hr' hr hr''
  simp only [LinearMap.coe_snd, LinearMap.coe_inl, Set.mem_range]
  exact ⟨fun hy ↦ ⟨y.1, Prod.ext rfl hy.symm⟩, fun ⟨x, hx⟩ ↦ by rw [← hx]⟩

/-- **Base-change commutation of `complexPicDet` along an arbitrary $R$-algebra $S$.** -/
theorem mapAlgebra_complexPicDet (S : Type w) [CommRing S] [Algebra R S]
    {n : ℕ} (r : Fin n → ℕ) (P : Fin n → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i)
    (hrS : ∀ (i : Fin n) (q : PrimeSpectrum S),
      Module.rankAtStalk (R := S) (S ⊗[R] P i) q = r i :=
        fun i q ↦ (Module.rankAtStalk_baseChange (S := S) (M := P i) q).trans (hr i _)) :
    CommRing.Pic.mapAlgebra R S (complexPicDet R n r P hr) =
      complexPicDet S n r (fun i ↦ S ⊗[R] P i) hrS := by
  rw [complexPicDet_def, complexPicDet_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_zpow, CommRing.Pic.mapAlgebra_picardDet S (hr i) (hrS i)]

/-- **Base-change commutation of `complexPicDet` along a ring homomorphism $\varphi \colon R \to
S$.** -/
theorem mapRingHom_complexPicDet {S : Type w} [CommRing S] (φ : R →+* S)
    {n : ℕ} (r : Fin n → ℕ) (P : Fin n → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)]
    (hr : ∀ (i : Fin n) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    let : Algebra R S := φ.toAlgebra
    CommRing.Pic.mapRingHom φ (complexPicDet R n r P hr) =
      complexPicDet S n r (fun i ↦ S ⊗[R] P i)
        (fun i q ↦ (Module.rankAtStalk_baseChange (S := S) (M := P i) q).trans (hr i _)) :=
  let : Algebra R S := φ.toAlgebra
  mapAlgebra_complexPicDet S r P hr _

end ComplexPicDetAPI

/-! ### Section 3: Acyclic 3-term triviality & 4-term Euler–Poincaré cohomology comparison -/

section AcyclicThreeTerm

variable {R : Type u} [CommRing R] {P₀ P₁ P₂ : Type*}
  [AddCommGroup P₀] [Module R P₀] [Module.Finite R P₀] [Module.Projective R P₀]
  [AddCommGroup P₁] [Module R P₁]
  [AddCommGroup P₂] [Module R P₂] [Module.Finite R P₂] [Module.Projective R P₂]
  {f : P₀ →ₗ[R] P₁} {g : P₁ →ₗ[R] P₂}

/-- **Rank additivity for exact $3$-term projective complexes** over a nontrivial ring $R$. -/
theorem three_term_exact_rank_eq [Nontrivial R] {r₀ r₁ r₂ : ℕ}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁)
    (hr₂ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₂ p = r₂) :
    r₁ = r₀ + r₂ := by
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum R) := inferInstance
  exact (hr₁ p).symm.trans (Module.rankAtStalk_eq_add_of_exact hf hfg hg hr₀ hr₂ p)

/-- Euler characteristic vanishing for any exact $3$-term projective complex over nontrivial $R$. -/
theorem three_term_exact_eulerChar_eq_zero [Nontrivial R] {r₀ r₁ r₂ : ℕ}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁)
    (hr₂ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₂ p = r₂) :
    eulerCharFin 3 ![r₀, r₁, r₂] = 0 := by
  have hr : r₁ = r₀ + r₂ := three_term_exact_rank_eq hf hfg hg hr₀ hr₁ hr₂
  subst hr
  rw [eulerCharFin_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  change (r₀ : ℤ) - ((r₀ + r₂ : ℕ) : ℤ) + (r₂ : ℤ) = 0
  push_cast
  ring

/-- **Unconditional $3$-term exact complex Picard triviality** over *any* commutative ring $R$. -/
theorem picardDet_three_term_exact_eq_one [Module.Finite R P₁] [Module.Projective R P₁]
    {r₀ r₁ r₂ : ℕ}
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁)
    (hr₂ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₂ p = r₂) :
    CommRing.Pic.picardDet R r₀ P₀ hr₀ *
      (CommRing.Pic.picardDet R r₁ P₁ hr₁)⁻¹ *
      CommRing.Pic.picardDet R r₂ P₂ hr₂ = 1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have hr : r₁ = r₀ + r₂ := three_term_exact_rank_eq hf hfg hg hr₀ hr₁ hr₂
    have hr₁' : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₀ + r₂ :=
      fun p ↦ (hr₁ p).trans hr
    rw [CommRing.Pic.picardDet_congr_rank hr hr₁ hr₁',
      CommRing.Pic.picardDet_shortExact hf hfg hg hr₀ hr₁' hr₂]
    let a₀ := CommRing.Pic.picardDet R r₀ P₀ hr₀
    let a₂ := CommRing.Pic.picardDet R r₂ P₂ hr₂
    change a₀ * (a₀ * a₂)⁻¹ * a₂ = 1
    rw [mul_inv_rev, mul_comm a₂⁻¹, ← mul_assoc, mul_inv_cancel, one_mul, inv_mul_cancel]

/-- **Acyclic $3$-term `complexPicDet` triviality.** -/
theorem complexPicDet_three_of_exact {r : Fin 3 → ℕ} {P : Fin 3 → Type v}
    [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
    [∀ i, Module.Finite R (P i)] [∀ i, Module.Projective R (P i)]
    {f' : P 0 →ₗ[R] P 1} {g' : P 1 →ₗ[R] P 2}
    (hf' : Function.Injective f') (hfg' : Function.Exact f' g') (hg' : Function.Surjective g')
    (hr : ∀ (i : Fin 3) (p : PrimeSpectrum R), Module.rankAtStalk (P i) p = r i) :
    complexPicDet R 3 r P hr = 1 := by
  rw [complexPicDet_three]
  exact picardDet_three_term_exact_eq_one hf' hfg' hg' (hr 0) (hr 1) (hr 2)

section AcyclicEquiv
variable {r₀ r₂ : ℕ} (hf : Function.Injective f) (hfg : Function.Exact f g)
  (hg : Function.Surjective g) (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
  (hr₂ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₂ p = r₂)

/-- **Canonical module-level $3$-term acyclic determinant trivialization**
$((\bigwedge^{r_0}_R P_0) \otimes_R (\bigwedge^{r_0 + r_2}_R P_1)^*) \otimes_R
(\bigwedge^{r_2}_R P_2) \simeq_R R$ via `exteriorPower.projectiveShortExactDetEquiv`. -/
noncomputable def acyclicThreeTermDetEquiv :
    ((⋀[R]^r₀ P₀) ⊗[R] Module.Dual R (⋀[R]^(r₀ + r₂) P₁)) ⊗[R] (⋀[R]^r₂ P₂) ≃ₗ[R] R :=
  let := exteriorPower.invertible_of_rankAtStalk_eq hr₀
  let := exteriorPower.invertible_of_rankAtStalk_eq hr₂
  let e := exteriorPower.projectiveShortExactDetEquiv hf hfg hg hr₀ hr₂
  (((TensorProduct.assoc R (⋀[R]^r₀ P₀) (Module.Dual R (⋀[R]^(r₀ + r₂) P₁)) (⋀[R]^r₂ P₂)).trans
    (TensorProduct.congr (LinearEquiv.refl R (⋀[R]^r₀ P₀))
      (TensorProduct.comm R (Module.Dual R (⋀[R]^(r₀ + r₂) P₁)) (⋀[R]^r₂ P₂)))).trans
    ((TensorProduct.assoc R (⋀[R]^r₀ P₀) (⋀[R]^r₂ P₂)
      (Module.Dual R (⋀[R]^(r₀ + r₂) P₁))).symm.trans
      (TensorProduct.congr (LinearEquiv.refl R ((⋀[R]^r₀ P₀) ⊗[R] (⋀[R]^r₂ P₂)))
        e.dualMap))).trans
    ((TensorProduct.comm R ((⋀[R]^r₀ P₀) ⊗[R] (⋀[R]^r₂ P₂))
      (Module.Dual R ((⋀[R]^r₀ P₀) ⊗[R] (⋀[R]^r₂ P₂)))).trans
      (Module.Invertible.linearEquiv R ((⋀[R]^r₀ P₀) ⊗[R] (⋀[R]^r₂ P₂))))

@[simp, grind =] theorem acyclicThreeTermDetEquiv_tmul
    (x : ⋀[R]^r₀ P₀) (φ : Module.Dual R (⋀[R]^(r₀ + r₂) P₁)) (y : ⋀[R]^r₂ P₂) :
    acyclicThreeTermDetEquiv hf hfg hg hr₀ hr₂ ((x ⊗ₜ[R] φ) ⊗ₜ[R] y) =
      φ (exteriorPower.projectiveShortExactDetEquiv hf hfg hg hr₀ hr₂ (x ⊗ₜ[R] y)) := by
  simp [acyclicThreeTermDetEquiv]

/-- **Wedge formula for `acyclicThreeTermDetEquiv` on elementary wedges.** -/
@[grind =] theorem acyclicThreeTermDetEquiv_tmul_ιMulti
    (u : Fin r₀ → P₀) (φ : Module.Dual R (⋀[R]^(r₀ + r₂) P₁)) (v : Fin r₂ → P₁) :
    acyclicThreeTermDetEquiv hf hfg hg hr₀ hr₂
        ((exteriorPower.ιMulti R r₀ u ⊗ₜ[R] φ) ⊗ₜ[R] exteriorPower.ιMulti R r₂ (g ∘ v)) =
      φ (exteriorPower.ιMulti R (r₀ + r₂) (Fin.append (f ∘ u) v)) := by
  rw [acyclicThreeTermDetEquiv_tmul, exteriorPower.projectiveShortExactDetEquiv_tmul_ιMulti]
end AcyclicEquiv

end AcyclicThreeTerm

section FourTermCohomologyComparison

variable {R : Type u} [CommRing R] {H₀ P₀ B₁ P₁ H₁ : Type*}
  [AddCommGroup H₀] [Module R H₀] [AddCommGroup P₀] [Module R P₀]
  [AddCommGroup B₁] [Module R B₁] [AddCommGroup P₁] [Module R P₁]
  [AddCommGroup H₁] [Module R H₁]
  {ι₀ : H₀ →ₗ[R] P₀} {p₀ : P₀ →ₗ[R] B₁} {ι₁ : B₁ →ₗ[R] P₁} {q₁ : P₁ →ₗ[R] H₁}

/-- **Epi-mono factorization induces $4$-term cochain exactness** for $d := \iota_1 \circ p_0$. -/
theorem four_term_exact_of_epi_mono
    (hex₀ : Function.Exact ι₀ p₀) (hp₀ : Function.Surjective p₀)
    (hι₁ : Function.Injective ι₁) (hex₁ : Function.Exact ι₁ q₁) :
    Function.Exact ι₀ (ι₁ ∘ₗ p₀) ∧ Function.Exact (ι₁ ∘ₗ p₀) q₁ := by
  refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
  · rw [LinearMap.comp_apply, ← hex₀ x]
    exact ⟨fun h ↦ hι₁ (h.trans ι₁.map_zero.symm), fun h ↦ by rw [h, map_zero]⟩
  · rw [hex₁ y]
    refine ⟨?_, ?_⟩
    · rintro ⟨b, rfl⟩
      obtain ⟨x, rfl⟩ := hp₀ b
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨p₀ x, rfl⟩

/-- **Euler–Poincaré rank conservation**: $(h_0 + b) - (b + h_1) = h_0 - h_1$. -/
theorem four_term_eulerChar_add_eq (h₀ b h₁ : ℕ) :
    eulerCharFin 2 ![h₀ + b, b + h₁] = eulerCharFin 2 ![h₀, h₁] := by
  rw [eulerCharFin_two, eulerCharFin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

variable [Module.Finite R H₀] [Module.Projective R H₀]
  [Module.Finite R B₁] [Module.Projective R B₁]
  [Module.Finite R H₁] [Module.Projective R H₁]

/-- **Euler–Poincaré characteristic conservation** $(r_0 : \mathbb{Z}) - r_1 = h_0 - h_1$ over any
nontrivial commutative ring $R$. -/
theorem four_term_eulerChar_eq [Nontrivial R] {r₀ r₁ h₀ b h₁ : ℕ}
    (hι₀ : Function.Injective ι₀) (hex₀ : Function.Exact ι₀ p₀) (hp₀ : Function.Surjective p₀)
    (hι₁ : Function.Injective ι₁) (hex₁ : Function.Exact ι₁ q₁) (hq₁ : Function.Surjective q₁)
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁)
    (hh₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk H₀ p = h₀)
    (hb : ∀ p : PrimeSpectrum R, Module.rankAtStalk B₁ p = b)
    (hh₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk H₁ p = h₁) :
    (r₀ : ℤ) - (r₁ : ℤ) = (h₀ : ℤ) - (h₁ : ℤ) := by
  have eq₀ : r₀ = h₀ + b := three_term_exact_rank_eq hι₀ hex₀ hp₀ hh₀ hr₀ hb
  have eq₁ : r₁ = b + h₁ := three_term_exact_rank_eq hι₁ hex₁ hq₁ hb hr₁ hh₁
  subst eq₀
  subst eq₁
  push_cast
  ring

/-- `eulerCharFin` form of $4$-term Euler–Poincaré conservation over a nontrivial ring $R$. -/
theorem eulerCharFin_two_cohomology_eq [Nontrivial R] {r₀ r₁ h₀ b h₁ : ℕ}
    (hι₀ : Function.Injective ι₀) (hex₀ : Function.Exact ι₀ p₀) (hp₀ : Function.Surjective p₀)
    (hι₁ : Function.Injective ι₁) (hex₁ : Function.Exact ι₁ q₁) (hq₁ : Function.Surjective q₁)
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁)
    (hh₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk H₀ p = h₀)
    (hb : ∀ p : PrimeSpectrum R, Module.rankAtStalk B₁ p = b)
    (hh₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk H₁ p = h₁) :
    eulerCharFin 2 ![r₀, r₁] = eulerCharFin 2 ![h₀, h₁] := by
  rw [eulerCharFin_two, eulerCharFin_two]
  exact four_term_eulerChar_eq hι₀ hex₀ hp₀ hι₁ hex₁ hq₁ hr₀ hr₁ hh₀ hb hh₁

/-- **Unconditional Picard cohomology invariance (`knudsenMumfordPic`).** Over *any* commutative
ring $R$, $[\det_{r_0, r_1}(P_0 \to P_1)] = [\det_{h_0, h_1}(H_0 \to H_1)]$ in $\mathrm{Pic}(R)$. -/
theorem knudsenMumfordPic_cohomology_eq
    [Module.Finite R P₀] [Module.Projective R P₀] [Module.Finite R P₁] [Module.Projective R P₁]
    {r₀ r₁ h₀ b h₁ : ℕ}
    (hι₀ : Function.Injective ι₀) (hex₀ : Function.Exact ι₀ p₀) (hp₀ : Function.Surjective p₀)
    (hι₁ : Function.Injective ι₁) (hex₁ : Function.Exact ι₁ q₁) (hq₁ : Function.Surjective q₁)
    (hr₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = r₀)
    (hr₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = r₁)
    (hh₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk H₀ p = h₀)
    (hb : ∀ p : PrimeSpectrum R, Module.rankAtStalk B₁ p = b)
    (hh₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk H₁ p = h₁) :
    CommRing.Pic.knudsenMumfordPic R r₀ r₁ P₀ P₁ hr₀ hr₁ =
      CommRing.Pic.knudsenMumfordPic R h₀ h₁ H₀ H₁ hh₀ hh₁ := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have eq₀ : r₀ = h₀ + b := three_term_exact_rank_eq hι₀ hex₀ hp₀ hh₀ hr₀ hb
    have eq₁ : r₁ = b + h₁ := three_term_exact_rank_eq hι₁ hex₁ hq₁ hb hr₁ hh₁
    have hr₀' : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₀ p = h₀ + b :=
      fun p ↦ (hr₀ p).trans eq₀
    have hr₁' : ∀ p : PrimeSpectrum R, Module.rankAtStalk P₁ p = b + h₁ :=
      fun p ↦ (hr₁ p).trans eq₁
    rw [CommRing.Pic.knudsenMumfordPic_eq_mul_inv, CommRing.Pic.knudsenMumfordPic_eq_mul_inv,
      CommRing.Pic.picardDet_congr_rank eq₀ hr₀ hr₀',
      CommRing.Pic.picardDet_congr_rank eq₁ hr₁ hr₁',
      CommRing.Pic.picardDet_shortExact hι₀ hex₀ hp₀ hh₀ hr₀' hb,
      CommRing.Pic.picardDet_shortExact hι₁ hex₁ hq₁ hb hr₁' hh₁,
      mul_inv_rev, mul_assoc, mul_comm (CommRing.Pic.picardDet R h₁ H₁ hh₁)⁻¹,
      mul_inv_cancel_left]

/-- **Canonical module-level Euler–Poincaré cohomology comparison isomorphism**
$\det_{h_0 + b, b + h_1}(P_0 \to P_1) \simeq_R \det_{h_0, h_1}(H_0 \to H_1)$. -/
noncomputable def cohomologyComparisonDetEquiv {h₀ b h₁ : ℕ}
    (hι₀ : Function.Injective ι₀) (hex₀ : Function.Exact ι₀ p₀) (hp₀ : Function.Surjective p₀)
    (hι₁ : Function.Injective ι₁) (hex₁ : Function.Exact ι₁ q₁) (hq₁ : Function.Surjective q₁)
    (hh₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk H₀ p = h₀)
    (hb : ∀ p : PrimeSpectrum R, Module.rankAtStalk B₁ p = b)
    (hh₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk H₁ p = h₁) :
    Module.knudsenMumfordDet R (h₀ + b) (b + h₁) P₀ P₁ ≃ₗ[R]
      Module.knudsenMumfordDet R h₀ h₁ H₀ H₁ :=
  let := exteriorPower.invertible_of_rankAtStalk_eq hb
  let := exteriorPower.invertible_of_rankAtStalk_eq hh₁
  let e₀ := exteriorPower.projectiveShortExactDetEquiv hι₀ hex₀ hp₀ hh₀ hb
  let e₁ := exteriorPower.projectiveShortExactDetEquiv hι₁ hex₁ hq₁ hb hh₁
  ((TensorProduct.congr e₀.symm
      (e₁.dualMap.trans (TensorProduct.dualDistribEquiv R (⋀[R]^b B₁) (⋀[R]^h₁ H₁)).symm)).trans
    (TensorProduct.assoc R (⋀[R]^h₀ H₀) (⋀[R]^b B₁)
      (Module.Dual R (⋀[R]^b B₁) ⊗[R] Module.Dual R (⋀[R]^h₁ H₁)))).trans
    (TensorProduct.congr (LinearEquiv.refl R (⋀[R]^h₀ H₀))
      (Module.Invertible.leftCancelDualEquiv R (⋀[R]^b B₁) (Module.Dual R (⋀[R]^h₁ H₁))))

/-- **Explicit wedge characterization of `cohomologyComparisonDetEquiv`.** -/
@[simp] theorem cohomologyComparisonDetEquiv_tmul_ιMulti {h₀ b h₁ : ℕ}
    (hι₀ : Function.Injective ι₀) (hex₀ : Function.Exact ι₀ p₀) (hp₀ : Function.Surjective p₀)
    (hι₁ : Function.Injective ι₁) (hex₁ : Function.Exact ι₁ q₁) (hq₁ : Function.Surjective q₁)
    (hh₀ : ∀ p : PrimeSpectrum R, Module.rankAtStalk H₀ p = h₀)
    (hb : ∀ p : PrimeSpectrum R, Module.rankAtStalk B₁ p = b)
    (hh₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk H₁ p = h₁)
    (u₀ : Fin h₀ → H₀) (v₀ : Fin b → P₀) (φ : Module.Dual R (⋀[R]^(b + h₁) P₁)) :
    cohomologyComparisonDetEquiv hι₀ hex₀ hp₀ hι₁ hex₁ hq₁ hh₀ hb hh₁
        (exteriorPower.ιMulti R (h₀ + b) (Fin.append (ι₀ ∘ u₀) v₀) ⊗ₜ[R] φ) =
      exteriorPower.ιMulti R h₀ u₀ ⊗ₜ[R]
        (φ ∘ₗ (exteriorPower.projectiveShortExactDetEquiv hι₁ hex₁ hq₁ hb hh₁).toLinearMap ∘ₗ
          TensorProduct.mk R (⋀[R]^b B₁) (⋀[R]^h₁ H₁) (exteriorPower.ιMulti R b (p₀ ∘ v₀))) := by
  let := exteriorPower.invertible_of_rankAtStalk_eq hb
  let := exteriorPower.invertible_of_rankAtStalk_eq hh₁
  simp only [cohomologyComparisonDetEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    exteriorPower.projectiveShortExactDetEquiv_symm_ιMulti, TensorProduct.assoc_tmul,
    LinearEquiv.refl_apply]
  congr 1
  refine LinearMap.ext fun z ↦ ?_
  rw [Module.Invertible.leftCancelDualEquiv_tmul_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- **Unconditional $4$-term exact complex triviality in `Pic R`.** -/
theorem complexPicDet_four_of_epi_mono {r : Fin 4 → ℕ} {K : Fin 4 → Type v}
    [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    [∀ i, Module.Finite R (K i)] [∀ i, Module.Projective R (K i)]
    {b : ℕ} {ι₀' : K 0 →ₗ[R] K 1} {p₀' : K 1 →ₗ[R] B₁} {ι₁' : B₁ →ₗ[R] K 2} {q₁' : K 2 →ₗ[R] K 3}
    (hι₀' : Function.Injective ι₀') (hex₀' : Function.Exact ι₀' p₀')
    (hp₀' : Function.Surjective p₀') (hι₁' : Function.Injective ι₁')
    (hex₁' : Function.Exact ι₁' q₁') (hq₁' : Function.Surjective q₁')
    (hr : ∀ (i : Fin 4) (p : PrimeSpectrum R), Module.rankAtStalk (K i) p = r i)
    (hb : ∀ p : PrimeSpectrum R, Module.rankAtStalk B₁ p = b) :
    complexPicDet R 4 r K hr = 1 := by
  rw [complexPicDet_four]
  have hkm := knudsenMumfordPic_cohomology_eq hι₀' hex₀' hp₀' hι₁' hex₁' hq₁'
    (hr 1) (hr 2) (hr 0) hb (hr 3)
  rw [CommRing.Pic.knudsenMumfordPic_eq_mul_inv,
    CommRing.Pic.knudsenMumfordPic_eq_mul_inv] at hkm
  let a0 := CommRing.Pic.picardDet R (r 0) (K 0) (hr 0)
  let a1 := CommRing.Pic.picardDet R (r 1) (K 1) (hr 1)
  let a2 := CommRing.Pic.picardDet R (r 2) (K 2) (hr 2)
  let a3 := CommRing.Pic.picardDet R (r 3) (K 3) (hr 3)
  change a0 * a1⁻¹ * a2 * a3⁻¹ = 1
  have hinv : a1⁻¹ * a2 = (a1 * a2⁻¹)⁻¹ := by rw [mul_inv_rev, inv_inv, mul_comm]
  rw [mul_assoc a0, hinv, hkm, mul_inv_rev, inv_inv, ← mul_assoc,
    mul_comm a0 a3, mul_assoc a3, mul_inv_cancel, mul_one, mul_inv_cancel]

/-- Evaluating the dual factor of `cohomologyComparisonDetEquiv` on $q_1(v_1)$ pairs $\varphi$ with
$((\iota_1 \circ p_0)(v_0)) \wedge v_1$. -/
theorem cohomologyComparisonDetEquiv_dual_eval_ιMulti {b h₁ : ℕ}
    (hι₁ : Function.Injective ι₁) (hex₁ : Function.Exact ι₁ q₁) (hq₁ : Function.Surjective q₁)
    (hb : ∀ p : PrimeSpectrum R, Module.rankAtStalk B₁ p = b)
    (hh₁ : ∀ p : PrimeSpectrum R, Module.rankAtStalk H₁ p = h₁)
    (v₀ : Fin b → P₀) (φ : Module.Dual R (⋀[R]^(b + h₁) P₁)) (v₁ : Fin h₁ → P₁) :
    (φ ∘ₗ (exteriorPower.projectiveShortExactDetEquiv hι₁ hex₁ hq₁ hb hh₁).toLinearMap ∘ₗ
        TensorProduct.mk R (⋀[R]^b B₁) (⋀[R]^h₁ H₁) (exteriorPower.ιMulti R b (p₀ ∘ v₀)))
      (exteriorPower.ιMulti R h₁ (q₁ ∘ v₁)) =
      φ (exteriorPower.ιMulti R (b + h₁) (Fin.append (⇑(ι₁ ∘ₗ p₀) ∘ v₀) v₁)) := by
  change φ (exteriorPower.projectiveShortExactDetEquiv hι₁ hex₁ hq₁ hb hh₁
      (exteriorPower.ιMulti R b (p₀ ∘ v₀) ⊗ₜ[R] exteriorPower.ιMulti R h₁ (q₁ ∘ v₁))) = _
  rw [exteriorPower.projectiveShortExactDetEquiv_tmul_ιMulti]
  rfl

end FourTermCohomologyComparison

/-! ### Section 4: Scheme-level bridge to `Perf(X)` and vector-bundle determinants -/

section SchemePerfectBridge

variable {X Y : Scheme.{u}}

/-- The **scheme-level determinant Picard class** $[\det_r(E)] \in \mathrm{LineBundleClass}(X)$ of
a fixed-rank vector bundle $E \in \mathrm{FixedRank}(X, r)$. -/
noncomputable def schemeBundleDetClass (X : Scheme.{u}) (r : ℕ) (E : FixedRank X r) :
    LineBundleClass X :=
  LineBundleClass.mk ((FiniteLocallyFreeSheaf.determinant X r).obj E)

/-- Definitional expansion of `schemeBundleDetClass`. -/
theorem schemeBundleDetClass_def (X : Scheme.{u}) (r : ℕ) (E : FixedRank X r) :
    schemeBundleDetClass X r E =
      LineBundleClass.mk ((FiniteLocallyFreeSheaf.determinant X r).obj E) := rfl

/-- Isomorphic fixed-rank vector bundles on $X$ have equal determinant classes. -/
theorem schemeBundleDetClass_congr {r : ℕ} {E F : FixedRank X r} (e : E ≅ F) :
    schemeBundleDetClass X r E = schemeBundleDetClass X r F := by
  rw [schemeBundleDetClass_def, schemeBundleDetClass_def, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso
    ((FiniteLocallyFreeSheaf.determinant X r).mapIso e)⟩

@[simp] theorem schemeBundleDetClass_zero (E : FixedRank X 0) : schemeBundleDetClass X 0 E = 1 := by
  rw [schemeBundleDetClass_def, ← LineBundleClass.mk_trivial, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso
    ((FiniteLocallyFreeSheaf.determinantZeroIso X).app E)⟩

@[simp] theorem schemeBundleDetClass_free (X : Scheme.{u}) (r : ℕ) :
    schemeBundleDetClass X r (FixedRank.free X r) = 1 := by
  rw [schemeBundleDetClass_def, ← LineBundleClass.mk_trivial, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso
    (FiniteLocallyFreeSheaf.determinantFreeIso X r)⟩

/-- **Pullback naturality of `schemeBundleDetClass` along $f \colon Y \to X$.** -/
@[simp] theorem schemeBundleDetClass_pullback (f : Y ⟶ X) {r : ℕ} (E : FixedRank X r) :
    LineBundleClass.pullback f (schemeBundleDetClass X r E) =
      schemeBundleDetClass Y r ((FixedRank.pullback f).obj E) := by
  rw [schemeBundleDetClass_def, schemeBundleDetClass_def,
    LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible Y).ι.mapIso
    ((FiniteLocallyFreeSheaf.pullbackDeterminantIso f r).app E)⟩

section BundleShortExact
variable {r₁ r₃ : ℕ} {E₁ : FixedRank X r₁} {E₂ : FixedRank X (r₁ + r₃)} {E₃ : FixedRank X r₃}
  {φ : E₁.obj.obj ⟶ E₂.obj.obj} {ψ : E₂.obj.obj ⟶ E₃.obj.obj} {w : φ ≫ ψ = 0}

/-- **Symmetric short-exact determinant isomorphism** $\det(E_3) \otimes \det(E_1) \simeq
\det(E_2)$ on any scheme $X$. -/
noncomputable def determinantShortExactSymmIso (hS : (ShortComplex.mk φ ψ w).ShortExact) :
    InvertibleSheaf.tensorProduct
        ((FiniteLocallyFreeSheaf.determinant X r₃).obj E₃)
        ((FiniteLocallyFreeSheaf.determinant X r₁).obj E₁) ≅
      (FiniteLocallyFreeSheaf.determinant X (r₁ + r₃)).obj E₂ :=
  InvertibleSheaf.tensorProductComm _ _ ≪≫ TauCeti.AlgebraicGeometry.determinantShortExactIso hS

@[simp] theorem determinantShortExactSymmIso_hom (hS : (ShortComplex.mk φ ψ w).ShortExact) :
    (determinantShortExactSymmIso hS).hom =
      (InvertibleSheaf.tensorProductComm _ _).hom ≫
        (TauCeti.AlgebraicGeometry.determinantShortExactIso hS).hom := rfl

@[simp] theorem determinantShortExactSymmIso_inv (hS : (ShortComplex.mk φ ψ w).ShortExact) :
    (determinantShortExactSymmIso hS).inv =
      (TauCeti.AlgebraicGeometry.determinantShortExactIso hS).inv ≫
        (InvertibleSheaf.tensorProductComm _ _).inv := rfl

/-- **Short-exact multiplicativity of `schemeBundleDetClass` on any scheme $X$.** -/
theorem schemeBundleDetClass_shortExact (hS : (ShortComplex.mk φ ψ w).ShortExact) :
    schemeBundleDetClass X (r₁ + r₃) E₂ =
      schemeBundleDetClass X r₁ E₁ * schemeBundleDetClass X r₃ E₃ := by
  rw [schemeBundleDetClass_def, schemeBundleDetClass_def, schemeBundleDetClass_def,
    ← LineBundleClass.mk_tensorProduct, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso
    (TauCeti.AlgebraicGeometry.determinantShortExactIso hS).symm⟩

/-- Symmetric class identity induced by `determinantShortExactSymmIso` in `LineBundleClass X`. -/
theorem mk_determinantShortExactSymmIso_eq (hS : (ShortComplex.mk φ ψ w).ShortExact) :
    LineBundleClass.mk (InvertibleSheaf.tensorProduct
        ((FiniteLocallyFreeSheaf.determinant X r₃).obj E₃)
        ((FiniteLocallyFreeSheaf.determinant X r₁).obj E₁)) =
      schemeBundleDetClass X (r₁ + r₃) E₂ := by
  rw [schemeBundleDetClass_def, LineBundleClass.mk_eq_mk_iff]
  exact ⟨(SheafOfModules.isInvertible X).ι.mapIso (determinantShortExactSymmIso hS)⟩

/-- **Base-change naturality of short-exact bundle determinant classes.** -/
theorem pullback_schemeBundleDetClass_shortExact (f : Y ⟶ X)
    (hS : (ShortComplex.mk φ ψ w).ShortExact) :
    LineBundleClass.pullbackHom f (schemeBundleDetClass X (r₁ + r₃) E₂) =
      schemeBundleDetClass Y r₁ ((FixedRank.pullback f).obj E₁) *
        schemeBundleDetClass Y r₃ ((FixedRank.pullback f).obj E₃) := by
  rw [schemeBundleDetClass_shortExact hS, map_mul, LineBundleClass.pullbackHom_apply,
    LineBundleClass.pullbackHom_apply, schemeBundleDetClass_pullback,
    schemeBundleDetClass_pullback]
end BundleShortExact

/-- **Flat-morphism exactness preservation on scheme modules.** -/
theorem pullback_shortExact_of_flat (f : Y ⟶ X) [Flat f]
    {M₁ M₂ M₃ : X.Modules} {φ : M₁ ⟶ M₂} {ψ : M₂ ⟶ M₃} {w : φ ≫ ψ = 0}
    (hS : (ShortComplex.mk φ ψ w).ShortExact) :
    ((ShortComplex.mk φ ψ w).map (Scheme.Modules.pullback f)).ShortExact :=
  ShortComplex.ShortExact.map_of_exact hS (Scheme.Modules.pullback f)

/-- The **scheme-level alternating complex determinant class**
$\det(E^\bullet) := \prod_{i=0}^{n-1} [\det_{r_i}(E^i)]^{(-1)^i}$ in `LineBundleClass X`. -/
noncomputable def schemeComplexDetClass (X : Scheme.{u}) (n : ℕ) (r : Fin n → ℕ)
    (E : ∀ i : Fin n, FixedRank X (r i)) : LineBundleClass X :=
  ∏ i : Fin n, (schemeBundleDetClass X (r i) (E i)) ^ ((-1 : ℤ) ^ (i : ℕ))

/-- Definitional expansion of `schemeComplexDetClass`. -/
theorem schemeComplexDetClass_def (X : Scheme.{u}) (n : ℕ) (r : Fin n → ℕ)
    (E : ∀ i : Fin n, FixedRank X (r i)) :
    schemeComplexDetClass X n r E =
      ∏ i : Fin n, (schemeBundleDetClass X (r i) (E i)) ^ ((-1 : ℤ) ^ (i : ℕ)) := rfl

@[simp] theorem schemeComplexDetClass_zero (r : Fin 0 → ℕ) (E : ∀ i : Fin 0, FixedRank X (r i)) :
    schemeComplexDetClass X 0 r E = 1 := by simp [schemeComplexDetClass]

@[simp] theorem schemeComplexDetClass_one (r : Fin 1 → ℕ) (E : ∀ i : Fin 1, FixedRank X (r i)) :
    schemeComplexDetClass X 1 r E = schemeBundleDetClass X (r 0) (E 0) := by
  simp [schemeComplexDetClass]

/-- **Degree-shift (`Fin.succ`) inversion for `schemeComplexDetClass`.** -/
theorem schemeComplexDetClass_succ (n : ℕ) (r : Fin (n + 1) → ℕ)
    (E : ∀ i : Fin (n + 1), FixedRank X (r i)) :
    schemeComplexDetClass X (n + 1) r E =
      schemeBundleDetClass X (r 0) (E 0) *
        (schemeComplexDetClass X n (fun i ↦ r i.succ) (fun i ↦ E i.succ))⁻¹ := by
  rw [schemeComplexDetClass_def, Fin.prod_univ_succ, Fin.val_zero, pow_zero, zpow_one,
    schemeComplexDetClass_def, ← Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fin.val_succ, pow_succ, mul_neg_one, zpow_neg]

@[simp] theorem schemeComplexDetClass_free (X : Scheme.{u}) (n : ℕ) (r : Fin n → ℕ) :
    schemeComplexDetClass X n r (fun i ↦ FixedRank.free X (r i)) = 1 := by
  rw [schemeComplexDetClass_def]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [schemeBundleDetClass_free, one_zpow]

/-- **Pullback commutation of `schemeComplexDetClass` along $f \colon Y \to X$.** -/
@[simp] theorem schemeComplexDetClass_pullback (f : Y ⟶ X) {n : ℕ} (r : Fin n → ℕ)
    (E : ∀ i : Fin n, FixedRank X (r i)) :
    LineBundleClass.pullback f (schemeComplexDetClass X n r E) =
      schemeComplexDetClass Y n r (fun i ↦ (FixedRank.pullback f).obj (E i)) := by
  rw [← LineBundleClass.pullbackHom_apply, schemeComplexDetClass_def, schemeComplexDetClass_def,
    map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_zpow, LineBundleClass.pullbackHom_apply, schemeBundleDetClass_pullback]

/-- **Termwise short-exact multiplicativity of `schemeComplexDetClass` on any scheme $X$.** -/
theorem schemeComplexDetClass_shortExact {n : ℕ} {r₁ r₃ : Fin n → ℕ}
    {E₁ : ∀ i : Fin n, FixedRank X (r₁ i)} {E₂ : ∀ i : Fin n, FixedRank X (r₁ i + r₃ i)}
    {E₃ : ∀ i : Fin n, FixedRank X (r₃ i)}
    {φ : ∀ i : Fin n, (E₁ i).obj.obj ⟶ (E₂ i).obj.obj}
    {ψ : ∀ i : Fin n, (E₂ i).obj.obj ⟶ (E₃ i).obj.obj}
    {w : ∀ i : Fin n, φ i ≫ ψ i = 0}
    (hS : ∀ i : Fin n, (ShortComplex.mk (φ i) (ψ i) (w i)).ShortExact) :
    schemeComplexDetClass X n (fun i ↦ r₁ i + r₃ i) E₂ =
      schemeComplexDetClass X n r₁ E₁ * schemeComplexDetClass X n r₃ E₃ := by
  rw [schemeComplexDetClass_def, schemeComplexDetClass_def, schemeComplexDetClass_def,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [schemeBundleDetClass_shortExact (hS i), mul_zpow]

/-- **Mapping cone of a morphism between fixed-rank bundles is strictly perfect and `K`-flat under
pullback.** -/
theorem mappingCone_fixedRank_isStrictlyPerfect_and_kFlat (f : Y ⟶ X)
    {r₀ r₁ : ℕ} (E₀ : FixedRank X r₀) (E₁ : FixedRank X r₁) (φ : E₀.obj.obj ⟶ E₁.obj.obj) :
    let C := CochainComplex.mappingCone ((CochainComplex.singleFunctor X.Modules 0).map φ)
    let _ : MonoidalPreadditive Y.Modules := TauCeti.SheafOfModules.monoidalPreadditive Y.sheaf
    IsStrictlyPerfect X C ∧
      IsStrictlyPerfect Y (((Scheme.Modules.pullback f).mapHomologicalComplex (.up ℤ)).obj C) ∧
      CochainComplex.IsKFlat
        (((Scheme.Modules.pullback f).mapHomologicalComplex (.up ℤ)).obj C) := by
  intro C _
  have h0 : IsStrictlyPerfect X ((CochainComplex.singleFunctor X.Modules 0).obj E₀.obj.obj) :=
    isStrictlyPerfect_single 0 E₀.obj.property
  have h1 : IsStrictlyPerfect X ((CochainComplex.singleFunctor X.Modules 0).obj E₁.obj.obj) :=
    isStrictlyPerfect_single 0 E₁.obj.property
  have hC : IsStrictlyPerfect X C := h0.mappingCone _ h1
  exact ⟨hC, hC.pullback f, hC.isKFlat_pullback f⟩

/-- **Flat derived pullback stability of `Perf(X)` on $2$-term vector-bundle mapping cones.** -/
theorem mappingCone_fixedRank_derivedPerfect_pullback
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    (f : Y ⟶ X) [Flat f]
    {r₀ r₁ : ℕ} (E₀ : FixedRank X r₀) (E₁ : FixedRank X r₁) (φ : E₀.obj.obj ⟶ E₁.obj.obj) :
    let C := CochainComplex.mappingCone ((CochainComplex.singleFunctor X.Modules 0).map φ)
    derivedPerfect X (DerivedCategory.Q.obj C) ∧
      derivedPerfect Y ((Scheme.Modules.pullback f).mapDerivedCategory.obj
        (DerivedCategory.Q.obj C)) := by
  intro C
  have h0 : IsStrictlyPerfect X ((CochainComplex.singleFunctor X.Modules 0).obj E₀.obj.obj) :=
    isStrictlyPerfect_single 0 E₀.obj.property
  have h1 : IsStrictlyPerfect X ((CochainComplex.singleFunctor X.Modules 0).obj E₁.obj.obj) :=
    isStrictlyPerfect_single 0 E₁.obj.property
  have hperfX : derivedPerfect X (DerivedCategory.Q.obj C) :=
    derivedPerfect_Q_obj (h0.mappingCone _ h1)
  exact ⟨hperfX, derivedPerfect_pullback_of_flat f hperfX⟩

end SchemePerfectBridge

/-! ### Section 5: Concrete `ℤ`, `ℤ[√-5]`, and `Spec ℤ` witnesses & torsion sharpness -/

section WitnessesAndSharpness

private theorem exact_inl_snd (R : Type*) [CommRing R] (A B : Type*)
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] :
    Function.Injective (LinearMap.inl R A B) ∧
      Function.Exact (LinearMap.inl R A B) (LinearMap.snd R A B) ∧
      Function.Surjective (LinearMap.snd R A B) := by
  refine ⟨LinearMap.inl_injective, fun y ↦ ?_, Prod.snd_surjective⟩
  simp only [LinearMap.coe_snd, LinearMap.coe_inl, Set.mem_range]
  exact ⟨fun hy ↦ ⟨y.1, Prod.ext rfl hy.symm⟩, fun ⟨x, hx⟩ ↦ by rw [← hx]⟩

private theorem rankAtStalk_self_one (R : Type*) [CommRing R] (p : PrimeSpectrum R) :
    Module.rankAtStalk R p = 1 := by
  have : Nontrivial R :=
    ⟨⟨1, 0, fun h ↦ p.isPrime.ne_top (p.asIdeal.eq_top_iff_one.mpr (h ▸ p.asIdeal.zero_mem))⟩⟩
  rw [Module.rankAtStalk_self]
  rfl

/-- Concrete unconditional inhabitant of `acyclicThreeTermDetEquiv` over $\mathbb{Z}$ for
$0 \to \mathbb{Z} \to \mathbb{Z} \times \mathbb{Z} \to \mathbb{Z} \to 0$. -/
theorem nonempty_acyclicThreeTermDetEquiv_int :
    eulerCharFin 3 ![1, 2, 1] = 0 ∧
      Nonempty (((⋀[ℤ]^1 ℤ) ⊗[ℤ] Module.Dual ℤ (⋀[ℤ]^(1 + 1) (ℤ × ℤ))) ⊗[ℤ]
        (⋀[ℤ]^1 ℤ) ≃ₗ[ℤ] ℤ) := by
  have hex := exact_inl_snd ℤ ℤ ℤ
  have hr1 := rankAtStalk_self_one ℤ
  refine ⟨?_, ⟨acyclicThreeTermDetEquiv (f := LinearMap.inl ℤ ℤ ℤ) (g := LinearMap.snd ℤ ℤ ℤ)
    hex.1 hex.2.1 hex.2.2 hr1 hr1⟩⟩
  rw [eulerCharFin_three]
  rfl

/-- Concrete unconditional $4$-term cohomology comparison witness over $\mathbb{Z}$ for
$\mathbb{Z}^2 \to \mathbb{Z}^2$, $(x, y) \mapsto (y, 0)$, with $H_0 = B_1 = H_1 = \mathbb{Z}$. -/
theorem cohomologyComparison_int_witness :
    eulerCharFin 2 ![2, 2] = eulerCharFin 2 ![1, 1] ∧
      Nonempty (Module.knudsenMumfordDet ℤ (1 + 1) (1 + 1) (ℤ × ℤ) (ℤ × ℤ) ≃ₗ[ℤ]
        Module.knudsenMumfordDet ℤ 1 1 ℤ ℤ) := by
  have hex := exact_inl_snd ℤ ℤ ℤ
  have hr1 := rankAtStalk_self_one ℤ
  exact ⟨four_term_eulerChar_add_eq 1 1 1,
    ⟨cohomologyComparisonDetEquiv
      (ι₀ := LinearMap.inl ℤ ℤ ℤ) (p₀ := LinearMap.snd ℤ ℤ ℤ)
      (ι₁ := LinearMap.inl ℤ ℤ ℤ) (q₁ := LinearMap.snd ℤ ℤ ℤ)
      hex.1 hex.2.1 hex.2.2 hex.1 hex.2.1 hex.2.2 hr1 hr1 hr1⟩⟩

/-- **Nontrivial Dedekind $2$-term complex witness over $\mathbb{Z}[\sqrt{-5}]$.** The $2$-term
projective complex $\mathfrak{p} \to \mathbb{Z}[\sqrt{-5}]$ ($\mathfrak{p} = (2, 1 + \sqrt{-5})$)
built via `Fin.cons` has Euler characteristic $0$, nontrivial `complexPicDet` ($\neq 1$), and
trivial square in $\mathrm{Pic}(\mathbb{Z}[\sqrt{-5}])$. -/
theorem complexPicDet_zsqrtdNegFive_two_ne_one :
    let r' : Fin 2 → ℕ := Fin.cons 1 (fun _ ↦ 1)
    ∃ (P : Fin 2 → Type) (instG : ∀ i, AddCommGroup (P i))
      (instM : ∀ i, Module (Zsqrtd (-5)) (P i)) (instF : ∀ i, Module.Finite (Zsqrtd (-5)) (P i))
      (instP : ∀ i, Module.Projective (Zsqrtd (-5)) (P i))
      (hr : ∀ (i : Fin 2) (p : PrimeSpectrum (Zsqrtd (-5))), Module.rankAtStalk (P i) p = r' i),
      eulerCharFin 2 r' = 0 ∧
        @complexPicDet (Zsqrtd (-5)) _ 2 r' P instG instM instF instP hr ≠ 1 ∧
        (@complexPicDet (Zsqrtd (-5)) _ 2 r' P instG instM instF instP hr) ^ 2 = 1 := by
  intro r'
  let P₀ : Type := Zsqrtd.zsqrtdNegFiveIdeal
  let P₁ : Fin 1 → Type := fun _ ↦ Zsqrtd (-5)
  let P' : Fin 2 → Type := Fin.cons P₀ P₁
  let : ∀ i, AddCommGroup (P' i) :=
    @Fin.cons 1 (fun i ↦ AddCommGroup (P' i))
      (inferInstance : AddCommGroup P₀) (inferInstance : ∀ i, AddCommGroup (P₁ i))
  let : ∀ i, Module (Zsqrtd (-5)) (P' i) :=
    @Fin.cons 1 (fun i ↦ Module (Zsqrtd (-5)) (P' i))
      (inferInstance : Module (Zsqrtd (-5)) P₀) (inferInstance : ∀ i, Module (Zsqrtd (-5)) (P₁ i))
  let : ∀ i, Module.Finite (Zsqrtd (-5)) (P' i) :=
    @Fin.cons 1 (fun i ↦ Module.Finite (Zsqrtd (-5)) (P' i))
      (inferInstance : Module.Finite (Zsqrtd (-5)) P₀)
      (inferInstance : ∀ i, Module.Finite (Zsqrtd (-5)) (P₁ i))
  let : ∀ i, Module.Projective (Zsqrtd (-5)) (P' i) :=
    @Fin.cons 1 (fun i ↦ Module.Projective (Zsqrtd (-5)) (P' i))
      (inferInstance : Module.Projective (Zsqrtd (-5)) P₀)
      (inferInstance : ∀ i, Module.Projective (Zsqrtd (-5)) (P₁ i))
  have h1 : ∀ (i : Fin 1) (p : PrimeSpectrum (Zsqrtd (-5))), Module.rankAtStalk (P₁ i) p = 1 :=
    fun _ ↦ rankAtStalk_self_one (Zsqrtd (-5))
  let hr : ∀ (i : Fin 2) (p : PrimeSpectrum (Zsqrtd (-5))),
      Module.rankAtStalk (P' i) p = r' i :=
    @Fin.cons 1 (fun i ↦ ∀ p : PrimeSpectrum (Zsqrtd (-5)), Module.rankAtStalk (P' i) p = r' i)
      Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal h1
  have hcons : complexPicDet (Zsqrtd (-5)) 2 r' P' hr =
      CommRing.Pic.picardDet (Zsqrtd (-5)) 1 P₀ Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal *
        (complexPicDet (Zsqrtd (-5)) 1 (fun _ ↦ 1) P₁ h1)⁻¹ :=
    complexPicDet_cons (R := Zsqrtd (-5)) 1 1 (fun _ ↦ 1) P₀ P₁
      Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal h1
  refine ⟨P', inferInstance, inferInstance, inferInstance, inferInstance, hr, by decide, ?_, ?_⟩
  · rw [hcons, complexPicDet_one, CommRing.Pic.picardDet_of_free (h1 0), inv_one, mul_one]
    exact Zsqrtd.picardDet_zsqrtdNegFiveIdeal_ne_one Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal
  · rw [hcons, complexPicDet_one, CommRing.Pic.picardDet_of_free (h1 0), inv_one, mul_one]
    exact Zsqrtd.picardDet_zsqrtdNegFiveIdeal_sq Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal

/-- Concrete unconditional inhabitant of `acyclicThreeTermDetEquiv` over $\mathbb{Z}[\sqrt{-5}]$ on
the non-free projective ideal $\mathfrak{p} = (2, 1 + \sqrt{-5})$. -/
theorem nonempty_acyclicThreeTermDetEquiv_zsqrtdNegFive :
    ¬ Module.Free (Zsqrtd (-5)) Zsqrtd.zsqrtdNegFiveIdeal ∧
      Nonempty (((⋀[Zsqrtd (-5)]^1 Zsqrtd.zsqrtdNegFiveIdeal) ⊗[Zsqrtd (-5)]
        Module.Dual (Zsqrtd (-5))
          (⋀[Zsqrtd (-5)]^(1 + 1) (Zsqrtd.zsqrtdNegFiveIdeal × Zsqrtd (-5)))) ⊗[Zsqrtd (-5)]
        (⋀[Zsqrtd (-5)]^1 (Zsqrtd (-5))) ≃ₗ[Zsqrtd (-5)] Zsqrtd (-5)) := by
  have hex := exact_inl_snd (Zsqrtd (-5)) Zsqrtd.zsqrtdNegFiveIdeal (Zsqrtd (-5))
  exact ⟨Zsqrtd.not_free_zsqrtdNegFiveIdeal,
    ⟨acyclicThreeTermDetEquiv
      (f := LinearMap.inl (Zsqrtd (-5)) Zsqrtd.zsqrtdNegFiveIdeal (Zsqrtd (-5)))
      (g := LinearMap.snd (Zsqrtd (-5)) Zsqrtd.zsqrtdNegFiveIdeal (Zsqrtd (-5)))
      hex.1 hex.2.1 hex.2.2 Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal
      (rankAtStalk_self_one (Zsqrtd (-5)))⟩⟩

/-- **Nontrivial $4$-term non-free projective cohomology comparison witness over
$\mathbb{Z}[\sqrt{-5}]$.** -/
theorem cohomologyComparison_zsqrtdNegFive_ne_one
    (hrP₀ : ∀ p : PrimeSpectrum (Zsqrtd (-5)),
      Module.rankAtStalk (Zsqrtd.zsqrtdNegFiveIdeal × Zsqrtd (-5)) p = 2 := fun p ↦ by
        rw [Module.rankAtStalk_prod, Pi.add_apply, Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal p,
          congrFun Module.rankAtStalk_self p]
        rfl)
    (hrP₁ : ∀ p : PrimeSpectrum (Zsqrtd (-5)),
      Module.rankAtStalk (Zsqrtd (-5) × Zsqrtd (-5)) p = 2 := fun p ↦ by
        rw [Module.rankAtStalk_prod, Pi.add_apply, congrFun Module.rankAtStalk_self p]
        rfl) :
    ¬ Module.Free (Zsqrtd (-5)) Zsqrtd.zsqrtdNegFiveIdeal ∧
      CommRing.Pic.knudsenMumfordPic (Zsqrtd (-5)) 2 2
          (Zsqrtd.zsqrtdNegFiveIdeal × Zsqrtd (-5)) (Zsqrtd (-5) × Zsqrtd (-5)) hrP₀ hrP₁ =
        CommRing.Pic.knudsenMumfordPic (Zsqrtd (-5)) 1 1
          Zsqrtd.zsqrtdNegFiveIdeal (Zsqrtd (-5))
          Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal (congrFun Module.rankAtStalk_self) ∧
      CommRing.Pic.knudsenMumfordPic (Zsqrtd (-5)) 2 2
          (Zsqrtd.zsqrtdNegFiveIdeal × Zsqrtd (-5)) (Zsqrtd (-5) × Zsqrtd (-5)) hrP₀ hrP₁ ≠ 1 ∧
      Nonempty (Module.knudsenMumfordDet (Zsqrtd (-5)) (1 + 1) (1 + 1)
          (Zsqrtd.zsqrtdNegFiveIdeal × Zsqrtd (-5)) (Zsqrtd (-5) × Zsqrtd (-5)) ≃ₗ[Zsqrtd (-5)]
        Module.knudsenMumfordDet (Zsqrtd (-5)) 1 1
          Zsqrtd.zsqrtdNegFiveIdeal (Zsqrtd (-5))) := by
  have hex₀ := exact_inl_snd (Zsqrtd (-5)) Zsqrtd.zsqrtdNegFiveIdeal (Zsqrtd (-5))
  have hex₁ := exact_inl_snd (Zsqrtd (-5)) (Zsqrtd (-5)) (Zsqrtd (-5))
  have h1 := Zsqrtd.rankAtStalk_zsqrtdNegFiveIdeal
  have hrR : ∀ p : PrimeSpectrum (Zsqrtd (-5)), Module.rankAtStalk (Zsqrtd (-5)) p = 1 :=
    congrFun Module.rankAtStalk_self
  have hpic := knudsenMumfordPic_cohomology_eq
    (ι₀ := LinearMap.inl (Zsqrtd (-5)) Zsqrtd.zsqrtdNegFiveIdeal (Zsqrtd (-5)))
    (p₀ := LinearMap.snd (Zsqrtd (-5)) Zsqrtd.zsqrtdNegFiveIdeal (Zsqrtd (-5)))
    (ι₁ := LinearMap.inl (Zsqrtd (-5)) (Zsqrtd (-5)) (Zsqrtd (-5)))
    (q₁ := LinearMap.snd (Zsqrtd (-5)) (Zsqrtd (-5)) (Zsqrtd (-5)))
    hex₀.1 hex₀.2.1 hex₀.2.2 hex₁.1 hex₁.2.1 hex₁.2.2 hrP₀ hrP₁ h1 hrR hrR
  refine ⟨Zsqrtd.not_free_zsqrtdNegFiveIdeal, hpic, ?_,
    ⟨cohomologyComparisonDetEquiv
      (ι₀ := LinearMap.inl (Zsqrtd (-5)) Zsqrtd.zsqrtdNegFiveIdeal (Zsqrtd (-5)))
      (p₀ := LinearMap.snd (Zsqrtd (-5)) Zsqrtd.zsqrtdNegFiveIdeal (Zsqrtd (-5)))
      (ι₁ := LinearMap.inl (Zsqrtd (-5)) (Zsqrtd (-5)) (Zsqrtd (-5)))
      (q₁ := LinearMap.snd (Zsqrtd (-5)) (Zsqrtd (-5)) (Zsqrtd (-5)))
      hex₀.1 hex₀.2.1 hex₀.2.2 hex₁.1 hex₁.2.1 hex₁.2.2 h1 hrR hrR⟩⟩
  rw [hpic]
  exact Zsqrtd.knudsenMumfordPic_zsqrtdNegFiveIdeal_ne_one h1 hrR

/-- **Scheme-level `Spec ℤ` perfect complex & determinant witness.** -/
theorem specInt_perfect_and_complexDet_witness
    [HasDerivedCategory.{v} (Spec (.of ℤ)).Modules] :
    schemeComplexDetClass (Spec (.of ℤ)) 2 ![1, 1]
        (fun i ↦ FixedRank.free (Spec (.of ℤ)) (![1, 1] i)) = 1 ∧
      (∃ E : DerivedCategory (Spec (.of ℤ)).Modules,
        ¬ IsZero E ∧ derivedPerfect (Spec (.of ℤ)) E) ∧
      (∃ F : DerivedCategory (Spec (.of ℤ)).Modules,
        ¬ IsZero F ∧ ¬ derivedPerfect (Spec (.of ℤ)) F) :=
  ⟨schemeComplexDetClass_free (Spec (.of ℤ)) 2 ![1, 1],
    derivedPerfect_specInt_nontrivial_witness⟩

/-- **Sharpness counterexample: the torsion module $\mathbb{Z} / 2\mathbb{Z}$ is not projective over
$\mathbb{Z}$.** -/
theorem not_projective_zmod_two_quotient :
    ¬ Module.Projective ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) := by
  intro hproj
  let I₂ : Ideal ℤ := Ideal.span {(2 : ℤ)}
  let q : ℤ →ₗ[ℤ] ℤ ⧸ I₂ := Submodule.mkQ I₂
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property q LinearMap.id (Submodule.mkQ_surjective I₂)
  have h2q : (2 : ℤ) • q 1 = 0 := by
    rw [← q.map_smul, smul_eq_mul, mul_one, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Ideal.subset_span rfl
  have h2σ : 2 * σ (q 1) = 0 := by
    have h := congrArg σ h2q
    rw [σ.map_smul, σ.map_zero, smul_eq_mul] at h
    exact h
  have hσ0 : σ (q 1) = 0 := by omega
  have hq1 : q 1 = 0 := by
    have h := LinearMap.congr_fun hσ (q 1)
    rw [LinearMap.comp_apply, LinearMap.id_apply, hσ0, q.map_zero] at h
    exact h.symm
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hq1
  obtain ⟨k, hk⟩ := hq1
  omega

/-- **Complete sharpness theorem for projective resolutions of torsion modules over $\mathbb{Z}$.**
For $0 \to \mathbb{Z} \xrightarrow{\cdot 2} \mathbb{Z} \to \mathbb{Z}/2\mathbb{Z} \to 0$, the
resolution terms are free of stalk rank $1$ with $[\det_{1, 1}(\mathbb{Z} \to \mathbb{Z})] = 1$,
while $\mathbb{Z}/2\mathbb{Z}$ is nonzero and **not** projective over $\mathbb{Z}$. -/
theorem int_mul_two_resolution_not_projective_cokernel
    (hr1 : ∀ p : PrimeSpectrum ℤ, Module.rankAtStalk ℤ p = 1 :=
      congrFun Module.rankAtStalk_self) :
    let I₂ : Ideal ℤ := Ideal.span {(2 : ℤ)}
    let d₂ : ℤ →ₗ[ℤ] ℤ := (2 : ℤ) • LinearMap.id
    let q₂ : ℤ →ₗ[ℤ] ℤ ⧸ I₂ := Submodule.mkQ I₂
    Function.Injective d₂ ∧
      Function.Exact d₂ q₂ ∧
      Function.Surjective q₂ ∧
      Nontrivial (ℤ ⧸ I₂) ∧
      ¬ Module.Projective ℤ (ℤ ⧸ I₂) ∧
      CommRing.Pic.knudsenMumfordPic ℤ 1 1 ℤ ℤ hr1 hr1 = 1 := by
  intro I₂ d₂ q₂
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_, Submodule.mkQ_surjective I₂, ?_,
    not_projective_zmod_two_quotient, ?_⟩
  · change (2 : ℤ) * x = (2 : ℤ) * y at hxy
    omega
  · rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩⟩
  · refine ⟨⟨q₂ 1, 0, fun h10 ↦ ?_⟩⟩
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at h10
    obtain ⟨k, hk⟩ := h10
    omega
  · rw [CommRing.Pic.knudsenMumfordPic_eq_mul_inv, CommRing.Pic.picardDet_of_free hr1,
      inv_one, mul_one]

end WitnessesAndSharpness

end AlgebraicGeometry.Arakelov

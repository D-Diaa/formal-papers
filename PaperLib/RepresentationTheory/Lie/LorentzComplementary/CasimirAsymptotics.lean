module

public import PaperLib.RepresentationTheory.Lie.LorentzComplementary.ZonalHarmonics
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Casimir Eigenvalues, Gautschi Asymptotics, Complementary Weights, and Weighted $\ell^2$ Spaces

Spectral, asymptotic, and Hilbert-space infrastructure for spherical complementary series
representations of $G = \mathrm{SO}(n, 1)$ and their restrictions to $H = \mathrm{SO}(n - 1, 1)$.

## Main definitions

* `PaperLib.Representation.casimirWeightM`, `PaperLib.Representation.casimirWeightK`: doubled
  compact Weyl vector entries for $M_n = \mathrm{SO}(n - 1)$ and $K_n = \mathrm{SO}(n)$.
* `PaperLib.Representation.casimirScalarG`, `PaperLib.Representation.casimirScalarK`,
  `PaperLib.Representation.laplaceEigenvalue`, `PaperLib.Representation.sobolevMultiplier`,
  `PaperLib.Representation.kWeightSupNorm`: Casimir eigenvalues, Laplace–Beltrami eigenvalue
  $\Delta$, Sobolev multiplier $(1 + \Delta)^s$, and weight sup-norm $\|\lambda\|_\infty$.
* `PaperLib.Representation.compSeriesWeight`: spherical complementary-series $K$-type weight
  $d_m(\nu) = (\rho_n - \nu)_m / (\rho_n + \nu)_m$.
* `PaperLib.Representation.resNormSqL2`, `PaperLib.Representation.resNormSqComp`,
  `PaperLib.Representation.resNormSqSobolev`: squared restriction mode norms in $L^2$,
  complementary series, and Sobolev norms.
* `PaperLib.Representation.WeightedL2Space`, `PaperLib.Representation.WeightedL2Space.coeff`,
  `PaperLib.Representation.WeightedL2Space.ofCoeff`,
  `PaperLib.Representation.WeightedL2Space.rieszRep`,
  `PaperLib.Representation.WeightedL2Space.functionalCLM`: complete real weighted $\ell^2$ Hilbert
  space and its continuous dual functionals.

## Main results

* `PaperLib.Representation.one_le_one_add_laplaceEigenvalue`,
  `PaperLib.Representation.exists_laplaceEigenvalue_asymp`,
  `PaperLib.Representation.exists_spherical_sobolevMultiplier_asymp`: positivity $1 \le 1 + \Delta$
  and two-sided quadratic/power-law equivalences.
* `PaperLib.Representation.gamma_add_div_gamma_le_rpow`,
  `PaperLib.Representation.rpow_le_gamma_add_div_gamma`,
  `PaperLib.Representation.exists_gamma_ratio_asymp`,
  `PaperLib.Representation.exists_gamma_ratio_asymp_ge`,
  `PaperLib.Representation.exists_ascPochhammer_ratio_asymp`: Gautschi Gamma-ratio bounds and
  uniform two-sided Gamma and Pochhammer ratio asymptotics.
* `PaperLib.Representation.compSeriesWeight_eq_gamma_ratio`,
  `PaperLib.Representation.exists_compSeriesWeight_asymp`,
  `PaperLib.Representation.exists_resNormSqL2_asymp`,
  `PaperLib.Representation.exists_resNormSqComp_asymp`,
  `PaperLib.Representation.exists_resNormSqSobolev_asymp`: exact Gamma-ratio formula and uniform
  two-sided power-law asymptotics for complementary weights and restriction norms.
* `PaperLib.Representation.WeightedL2Space.norm_functionalCLM_sq`,
  `PaperLib.Representation.sobolev_sup_bound_of_tsum_le`,
  `PaperLib.Representation.sobolev_sup_bound`,
  `PaperLib.Representation.exists_weyl_sobolev_sup_bound_of_gt_half_dim`,
  `PaperLib.Representation.exists_sobolev_sup_bound_of_gt_half_dim`: exact dual norm formula and
  abstract, Weyl-law, and degree-indexed Sobolev sup-norm embeddings for $r > d / 2$.

## References

* W. Gautschi, *Some Elementary Inequalities Relating to the Gamma and Incomplete Gamma Function*,
  Stud. Appl. Math. 38 (1959), 77–81, `doi:10.1002/sapm195938177`.
* K. D. Johnson and N. R. Wallach, *Composition Series and Intertwining Operators for the Spherical
  Principal Series. I*, Trans. Amer. Math. Soc. 229 (1977), 137–173,
  `doi:10.1090/s0002-9947-1977-0447483-0`.
* S. Helgason, *Groups and Geometric Analysis*, Mathematical Surveys and Monographs, vol. 83,
  Amer. Math. Soc., 2000, `doi:10.1090/surv/083`.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics, vol. 140,
  Birkhäuser, 2002, ISBN: 9780817642594.
* L. Flaminio and G. Forni, *Invariant distributions and time averages for horocycle flows*,
  Duke Math. J. 119 (2003), no. 3, 465–526, `doi:10.1215/s0012-7094-03-11932-8`.
-/

public section

noncomputable section

open Finset Real
open scoped ENNReal InnerProductSpace

namespace PaperLib.Representation

open PaperLib.LieAlgebra (lorentzHalfSumRoots lorentzHalfSumRoots_def)

/-! ### Casimir and Laplace–Beltrami eigenvalues -/

section CasimirLaplace

/-- The $i$-th entry of $2 \rho_{M_n}$ for $M_n = \mathrm{SO}(n - 1)$: $2i + 1$ for even $n$ and
$2i$ for odd $n$. -/
@[expose] def casimirWeightM (n : ℕ) (i : Fin ((n - 1) / 2)) : ℝ :=
  if Even n then 2 * (i.1 : ℝ) + 1 else 2 * (i.1 : ℝ)

/-- The $i$-th entry of $2 \rho_{K_n}$ for $K_n = \mathrm{SO}(n)$: $2i$ for even $n$ and
$2i + 1$ for odd $n$. -/
@[expose] def casimirWeightK (n : ℕ) (i : Fin (n / 2)) : ℝ :=
  if Even n then 2 * (i.1 : ℝ) else 2 * (i.1 : ℝ) + 1

/-- Definitional unfolding of `PaperLib.Representation.casimirWeightM`. -/
@[grind =] theorem casimirWeightM_apply (n : ℕ) (i : Fin ((n - 1) / 2)) :
    casimirWeightM n i = if Even n then 2 * (i.1 : ℝ) + 1 else 2 * (i.1 : ℝ) := rfl

/-- Definitional unfolding of `PaperLib.Representation.casimirWeightK`. -/
@[grind =] theorem casimirWeightK_apply (n : ℕ) (i : Fin (n / 2)) :
    casimirWeightK n i = if Even n then 2 * (i.1 : ℝ) else 2 * (i.1 : ℝ) + 1 := rfl

/-- The Casimir eigenvalue $c_n(\mu, \nu) = \rho_n^2 - \nu^2 - \langle \mu, \mu + 2 \rho_{M_n}
\rangle$ of $G = \mathrm{SO}(n, 1)$ on $\mathcal{H}_{\mu, \nu}$. -/
@[expose] def casimirScalarG (n : ℕ) (μ : Fin ((n - 1) / 2) → ℤ) (ν : ℝ) : ℝ :=
  lorentzHalfSumRoots n ^ 2 - ν ^ 2 -
    ∑ i : Fin ((n - 1) / 2), (μ i : ℝ) * ((μ i : ℝ) + casimirWeightM n i)

/-- Definitional unfolding of `PaperLib.Representation.casimirScalarG`. -/
theorem casimirScalarG_def (n : ℕ) (μ : Fin ((n - 1) / 2) → ℤ) (ν : ℝ) :
    casimirScalarG n μ ν = lorentzHalfSumRoots n ^ 2 - ν ^ 2 -
      ∑ i : Fin ((n - 1) / 2), (μ i : ℝ) * ((μ i : ℝ) + casimirWeightM n i) := rfl

@[simp, grind =] theorem casimirScalarG_zero_left (n : ℕ) (ν : ℝ) :
    casimirScalarG n 0 ν = lorentzHalfSumRoots n ^ 2 - ν ^ 2 := by simp [casimirScalarG_def]

/-- The positive Casimir eigenvalue $\langle \lambda, \lambda + 2 \rho_{K_n} \rangle$ of
$-\Box_{K_n}$ on the $K_n = \mathrm{SO}(n)$ representation of highest weight $\lambda$. -/
@[expose] def casimirScalarK (n : ℕ) (lam : Fin (n / 2) → ℤ) : ℝ :=
  ∑ i : Fin (n / 2), (lam i : ℝ) * ((lam i : ℝ) + casimirWeightK n i)

/-- Definitional unfolding of `PaperLib.Representation.casimirScalarK`. -/
theorem casimirScalarK_def (n : ℕ) (lam : Fin (n / 2) → ℤ) :
    casimirScalarK n lam =
      ∑ i : Fin (n / 2), (lam i : ℝ) * ((lam i : ℝ) + casimirWeightK n i) := rfl

/-- On a spherical $K$-type $\lambda = (0, \dots, 0, m)$ ($n \ge 2$), the $K$-Casimir eigenvalue is
$m(m + n - 2)$. -/
@[simp, grind =]
theorem casimirScalarK_sphericalKWeight {n : ℕ} (hn : 2 ≤ n) (m : ℤ) :
    casimirScalarK n (sphericalKWeight n m) = (m : ℝ) * ((m : ℝ) + (n : ℝ) - 2) := by
  rw [casimirScalarK_def, sum_eq_single ⟨n / 2 - 1, by omega⟩]
  · have htop : (n / 2 - 1 : ℕ) + 1 = n / 2 := by omega
    rw [sphericalKWeight_apply, casimirWeightK_apply]
    simp only [htop, ↓reduceIte]
    rcases Nat.even_or_odd n with hev | hod
    · simp only [hev, ↓reduceIte]; obtain ⟨k, rfl⟩ := hev
      have h1 : ((k + k) / 2 - 1 : ℕ) = k - 1 := by omega
      rw [h1, Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
    · simp only [Nat.not_even_iff_odd.mpr hod, ↓reduceIte]; obtain ⟨k, rfl⟩ := hod
      have h1 : ((2 * k + 1) / 2 - 1 : ℕ) = k - 1 := by omega
      rw [h1, Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
  · intro i _ hne
    have hnot : i.1 + 1 ≠ n / 2 := fun h ↦ hne (Fin.ext (by dsimp only; omega))
    simp [sphericalKWeight_apply, hnot]
  · intro h; exact absurd (mem_univ _) h

/-- The Laplace–Beltrami eigenvalue $\Delta = \Box_n - 2 \Box_{K_n}$ on $K$-type $\lambda$ inside
$\mathcal{H}_{\mu, \nu}$. -/
@[expose] def laplaceEigenvalue (n : ℕ) (μ : Fin ((n - 1) / 2) → ℤ) (ν : ℝ)
    (lam : Fin (n / 2) → ℤ) : ℝ :=
  casimirScalarG n μ ν + 2 * casimirScalarK n lam

/-- Definitional unfolding of `PaperLib.Representation.laplaceEigenvalue`. -/
theorem laplaceEigenvalue_def (n : ℕ) (μ : Fin ((n - 1) / 2) → ℤ) (ν : ℝ)
    (lam : Fin (n / 2) → ℤ) :
    laplaceEigenvalue n μ ν lam = casimirScalarG n μ ν + 2 * casimirScalarK n lam := rfl

@[simp, grind =]
theorem laplaceEigenvalue_spherical {n : ℕ} (hn : 2 ≤ n) (ν : ℝ) (m : ℤ) :
    laplaceEigenvalue n 0 ν (sphericalKWeight n m) =
      lorentzHalfSumRoots n ^ 2 - ν ^ 2 + 2 * ((m : ℝ) * ((m : ℝ) + (n : ℝ) - 2)) := by
  rw [laplaceEigenvalue_def, casimirScalarG_zero_left, casimirScalarK_sphericalKWeight hn]

/-- The Sobolev multiplier $(1 + \Delta)^s$ of order $s \in \mathbb{R}$ on $K$-type $\lambda$. -/
@[expose] def sobolevMultiplier (n : ℕ) (μ : Fin ((n - 1) / 2) → ℤ) (ν s : ℝ)
    (lam : Fin (n / 2) → ℤ) : ℝ :=
  (1 + laplaceEigenvalue n μ ν lam) ^ s

/-- Definitional unfolding of `PaperLib.Representation.sobolevMultiplier`. -/
theorem sobolevMultiplier_def (n : ℕ) (μ : Fin ((n - 1) / 2) → ℤ) (ν s : ℝ)
    (lam : Fin (n / 2) → ℤ) :
    sobolevMultiplier n μ ν s lam = (1 + laplaceEigenvalue n μ ν lam) ^ s := rfl

@[simp, grind =]
theorem sobolevMultiplier_zero_order (n : ℕ) (μ : Fin ((n - 1) / 2) → ℤ) (ν : ℝ)
    (lam : Fin (n / 2) → ℤ) :
    sobolevMultiplier n μ ν 0 lam = 1 := by rw [sobolevMultiplier_def, Real.rpow_zero]

/-- The $\ell^\infty$-norm $\|\lambda\|_\infty = \max_i |\lambda_i|$ of a weight
$\lambda : \mathrm{Fin}\, r \to \mathbb{Z}$. -/
@[expose] def kWeightSupNorm {r : ℕ} (lam : Fin r → ℤ) : ℝ :=
  ((Finset.univ.sup fun i ↦ (lam i).natAbs : ℕ) : ℝ)

/-- Definitional unfolding of `PaperLib.Representation.kWeightSupNorm`. -/
theorem kWeightSupNorm_def {r : ℕ} (lam : Fin r → ℤ) :
    kWeightSupNorm lam = ((Finset.univ.sup fun i ↦ (lam i).natAbs : ℕ) : ℝ) := rfl

theorem kWeightSupNorm_nonneg {r : ℕ} (lam : Fin r → ℤ) : 0 ≤ kWeightSupNorm lam :=
  Nat.cast_nonneg _

theorem abs_le_kWeightSupNorm {r : ℕ} (lam : Fin r → ℤ) (i : Fin r) :
    |(lam i : ℝ)| ≤ kWeightSupNorm lam := by
  rw [kWeightSupNorm_def, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact Nat.cast_le.mpr (Finset.le_sup (f := fun j ↦ (lam j).natAbs) (mem_univ i))

theorem exists_abs_eq_kWeightSupNorm {r : ℕ} (hr : 0 < r) (lam : Fin r → ℤ) :
    ∃ i : Fin r, |(lam i : ℝ)| = kWeightSupNorm lam := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨⟨0, hr⟩, mem_univ _⟩
    (fun j ↦ (lam j).natAbs)
  exact ⟨i, by rw [kWeightSupNorm_def, hi, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]⟩

/-- On any $K$-type $\lambda$ interlacing an admissible $M$-weight $\mu$, each term of the
$K$-Casimir sum dominates $\lambda_i^2$ and the $M$-Casimir term is bounded by $c_{K_n}^+(\lambda)$.
-/
theorem sum_mWeight_le_casimirScalarK {n : ℕ} {μ : Fin ((n - 1) / 2) → ℤ}
    {lam : Fin (n / 2) → ℤ} (hμ : IsMWeightAdmissible n μ) (hlam : IsKWeightInInduced n μ lam) :
    (∀ i : Fin (n / 2), (lam i : ℝ) ^ 2 ≤ (lam i : ℝ) * ((lam i : ℝ) + casimirWeightK n i)) ∧
      ∑ i : Fin ((n - 1) / 2), (μ i : ℝ) * ((μ i : ℝ) + casimirWeightM n i) ≤
        casimirScalarK n lam := by
  have hterm : ∀ i : Fin (n / 2),
      (lam i : ℝ) ^ 2 ≤ (lam i : ℝ) * ((lam i : ℝ) + casimirWeightK n i) := by
    intro i
    rcases Nat.even_or_odd n with hev | hod
    · rw [casimirWeightK_apply]; simp only [hev, ↓reduceIte]
      rcases eq_or_ne i.1 0 with hi0 | hi0
      · simp [hi0, sq]
      · have hi_lt : i.1 - 1 < (n - 1) / 2 := by obtain ⟨k, rfl⟩ := hev; have := i.2; omega
        have hle := (hlam.1 hev).2 ⟨i.1 - 1, hi_lt⟩
        have hidx : (⟨i.1 - 1 + 1, by obtain ⟨k, rfl⟩ := hev; omega⟩ : Fin (n / 2)) = i :=
          Fin.ext (by dsimp only; omega)
        rw [hidx] at hle
        have hli : (0 : ℝ) ≤ (lam i : ℝ) := by
          exact_mod_cast le_trans (hμ.2.1 hev ⟨i.1 - 1, hi_lt⟩) hle
        nlinarith [Nat.cast_nonneg (α := ℝ) i.1]
    · rw [casimirWeightK_apply]; simp only [Nat.not_even_iff_odd.mpr hod, ↓reduceIte]
      have hi_lt : i.1 < (n - 1) / 2 := by obtain ⟨k, rfl⟩ := hod; have := i.2; omega
      have hle := (hlam.2 hod).1 ⟨i.1, hi_lt⟩
      have hidx : (⟨i.1, by have := i.2; omega⟩ : Fin (n / 2)) = i := Fin.ext rfl
      rw [hidx] at hle
      have hnonneg : (0 : ℝ) ≤ (lam i : ℝ) := by
        by_cases hi0 : i.1 = 0
        · simp only [hi0, ↓reduceIte] at hle; exact_mod_cast le_trans (abs_nonneg _) hle
        · simp only [hi0, ↓reduceIte] at hle
          exact_mod_cast le_trans (abs_nonneg _)
            ((hμ.2.2 hod ⟨i.1, hi_lt⟩ (Nat.pos_of_ne_zero hi0)).trans hle)
      nlinarith [Nat.cast_nonneg (α := ℝ) i.1]
  refine ⟨hterm, ?_⟩
  rw [casimirScalarK_def]
  rcases Nat.even_or_odd n with hev | hod
  · let emb : Fin ((n - 1) / 2) ↪ Fin (n / 2) :=
      ⟨fun i ↦ ⟨i.1 + 1, by obtain ⟨k, rfl⟩ := hev; have := i.2; omega⟩,
        fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    calc ∑ i : Fin ((n - 1) / 2), (μ i : ℝ) * ((μ i : ℝ) + casimirWeightM n i)
        ≤ ∑ i : Fin ((n - 1) / 2),
            (lam (emb i) : ℝ) * ((lam (emb i) : ℝ) + casimirWeightK n (emb i)) := by
          refine sum_le_sum fun i _ ↦ ?_
          rw [casimirWeightM_apply, casimirWeightK_apply]; simp only [hev, ↓reduceIte]
          have hμ0 : (0 : ℝ) ≤ (μ i : ℝ) := by exact_mod_cast hμ.2.1 hev i
          have hle : (μ i : ℝ) ≤ (lam (emb i) : ℝ) := by exact_mod_cast (hlam.1 hev).2 i
          have hwi : 2 * (i.1 : ℝ) + 1 ≤ 2 * ((emb i).1 : ℝ) := by
            change 2 * (i.1 : ℝ) + 1 ≤ 2 * ((i.1 + 1 : ℕ) : ℝ); push_cast; linarith
          nlinarith [Nat.cast_nonneg (α := ℝ) i.1]
      _ = ∑ j ∈ Finset.univ.map emb, (lam j : ℝ) * ((lam j : ℝ) + casimirWeightK n j) := by
          rw [sum_map]
      _ ≤ ∑ j : Fin (n / 2), (lam j : ℝ) * ((lam j : ℝ) + casimirWeightK n j) :=
          sum_le_univ_sum_of_nonneg fun j ↦ le_trans (sq_nonneg _) (hterm j)
  · let emb : Fin ((n - 1) / 2) ↪ Fin (n / 2) :=
      ⟨fun i ↦ ⟨i.1, by have := i.2; omega⟩,
        fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    calc ∑ i : Fin ((n - 1) / 2), (μ i : ℝ) * ((μ i : ℝ) + casimirWeightM n i)
        ≤ ∑ i : Fin ((n - 1) / 2),
            (lam (emb i) : ℝ) * ((lam (emb i) : ℝ) + casimirWeightK n (emb i)) := by
          refine sum_le_sum fun i _ ↦ ?_
          rw [casimirWeightM_apply, casimirWeightK_apply]
          simp only [Nat.not_even_iff_odd.mpr hod, ↓reduceIte]
          have hle := (hlam.2 hod).1 i
          by_cases hi0 : i.1 = 0
          · simp only [hi0, ↓reduceIte] at hle
            have hi : emb i = ⟨0, by have := i.2; omega⟩ := Fin.ext hi0
            have habs : |(μ i : ℝ)| ≤ (lam (emb i) : ℝ) := by rw [hi]; exact_mod_cast hle
            have hsq : (μ i : ℝ) ^ 2 ≤ (lam (emb i) : ℝ) ^ 2 := by
              rw [← sq_abs (μ i : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
            simp only [emb, hi0, Nat.cast_zero, mul_zero, add_zero]
            nlinarith [abs_nonneg (μ i : ℝ)]
          · simp only [hi0, ↓reduceIte] at hle
            have hμ0 : (0 : ℝ) ≤ (μ i : ℝ) := by
              exact_mod_cast le_trans (abs_nonneg _) (hμ.2.2 hod i (Nat.pos_of_ne_zero hi0))
            have hle' : (μ i : ℝ) ≤ (lam (emb i) : ℝ) := by
              change (μ i : ℝ) ≤ (lam ⟨i.1, _⟩ : ℝ); exact_mod_cast hle
            have hwi : 2 * (i.1 : ℝ) ≤ 2 * ((emb i).1 : ℝ) + 1 := by
              change 2 * (i.1 : ℝ) ≤ 2 * (i.1 : ℝ) + 1; linarith
            nlinarith [Nat.cast_nonneg (α := ℝ) i.1]
      _ = ∑ j ∈ Finset.univ.map emb, (lam j : ℝ) * ((lam j : ℝ) + casimirWeightK n j) := by
          rw [sum_map]
      _ ≤ ∑ j : Fin (n / 2), (lam j : ℝ) * ((lam j : ℝ) + casimirWeightK n j) :=
          sum_le_univ_sum_of_nonneg fun j ↦ le_trans (sq_nonneg _) (hterm j)

/-- Universal positivity $1 \le 1 + \Delta$ on any interlacing $K$-type for $|\nu| \le \rho_n$. -/
theorem one_le_one_add_laplaceEigenvalue {n : ℕ} {μ : Fin ((n - 1) / 2) → ℤ}
    {lam : Fin (n / 2) → ℤ} {ν : ℝ} (hμ : IsMWeightAdmissible n μ)
    (hlam : IsKWeightInInduced n μ lam) (hν : |ν| ≤ lorentzHalfSumRoots n) :
    1 + casimirScalarK n lam ≤ 1 + laplaceEigenvalue n μ ν lam := by
  have ⟨_, hle⟩ := sum_mWeight_le_casimirScalarK hμ hlam
  have hνsq : ν ^ 2 ≤ lorentzHalfSumRoots n ^ 2 := by
    rw [← sq_abs ν]; exact pow_le_pow_left₀ (abs_nonneg ν) hν 2
  rw [laplaceEigenvalue_def, casimirScalarG_def]; linarith

/-- Two-sided quadratic equivalence $1 + \Delta \asymp_n 1 + \|\lambda\|_\infty^2$ on all
$K$-types $\lambda$ occurring in $\mathcal{H}_{\mu, \nu}$ ($n \ge 2$, $|\nu| \le \rho_n$), with
constants depending only on $n$. -/
theorem exists_laplaceEigenvalue_asymp {n : ℕ} (hn : 2 ≤ n) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {μ : Fin ((n - 1) / 2) → ℤ} {ν : ℝ},
      IsMWeightAdmissible n μ → |ν| ≤ lorentzHalfSumRoots n →
      ∀ lam : Fin (n / 2) → ℤ, IsKWeightInInduced n μ lam →
        c₁ * (1 + kWeightSupNorm lam ^ 2) ≤ 1 + laplaceEigenvalue n μ ν lam ∧
          1 + laplaceEigenvalue n μ ν lam ≤ c₂ * (1 + kWeightSupNorm lam ^ 2) := by
  let C₂ : ℝ := 1 + lorentzHalfSumRoots n ^ 2 + 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ)
  refine ⟨1, one_pos, C₂, by positivity, fun {μ ν} hμ hν lam hlam ↦ ⟨?_, ?_⟩⟩
  · have h1 := one_le_one_add_laplaceEigenvalue hμ hlam hν
    have ⟨hterm, _⟩ := sum_mWeight_le_casimirScalarK hμ hlam
    obtain ⟨i₀, hi₀⟩ := exists_abs_eq_kWeightSupNorm (by omega : 0 < n / 2) lam
    have hsup_le : kWeightSupNorm lam ^ 2 ≤ casimirScalarK n lam := by
      calc kWeightSupNorm lam ^ 2 = (lam i₀ : ℝ) ^ 2 := by rw [← hi₀, sq_abs]
        _ ≤ (lam i₀ : ℝ) * ((lam i₀ : ℝ) + casimirWeightK n i₀) := hterm i₀
        _ ≤ casimirScalarK n lam :=
          single_le_sum (fun j _ ↦ le_trans (sq_nonneg _) (hterm j)) (mem_univ i₀)
    linarith
  · have hm_nonneg : 0 ≤ ∑ i : Fin ((n - 1) / 2),
        (μ i : ℝ) * ((μ i : ℝ) + casimirWeightM n i) := by
      refine sum_nonneg fun i _ ↦ ?_
      rw [casimirWeightM_apply]
      rcases Nat.even_or_odd n with hev | hod
      · simp only [hev, ↓reduceIte]
        have h0 : (0 : ℝ) ≤ (μ i : ℝ) := by exact_mod_cast hμ.2.1 hev i
        nlinarith [Nat.cast_nonneg (α := ℝ) i.1]
      · simp only [Nat.not_even_iff_odd.mpr hod, ↓reduceIte]
        rcases eq_or_ne i.1 0 with hi0 | hi0
        · simp only [hi0, Nat.cast_zero, mul_zero, add_zero]; exact mul_self_nonneg _
        · have h0 : (0 : ℝ) ≤ (μ i : ℝ) := by
            exact_mod_cast le_trans (abs_nonneg _) (hμ.2.2 hod i (Nat.pos_of_ne_zero hi0))
          nlinarith [Nat.cast_nonneg (α := ℝ) i.1]
    have hK_ub : casimirScalarK n lam ≤ (n : ℝ) * ((n : ℝ) + 1) * (1 + kWeightSupNorm lam ^ 2) := by
      rw [casimirScalarK_def]
      have heach : ∀ i : Fin (n / 2),
          (lam i : ℝ) * ((lam i : ℝ) + casimirWeightK n i) ≤
            ((n : ℝ) + 1) * (1 + kWeightSupNorm lam ^ 2) := by
        intro i
        have habs := abs_le_kWeightSupNorm lam i
        have hsq : (lam i : ℝ) ^ 2 ≤ kWeightSupNorm lam ^ 2 := by
          rw [← sq_abs (lam i : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        have hw_le : casimirWeightK n i ≤ (n : ℝ) := by
          rw [casimirWeightK_apply]; have := i.2; split_ifs <;> exact_mod_cast (by omega : _)
        have hw0 : 0 ≤ casimirWeightK n i := by rw [casimirWeightK_apply]; split_ifs <;> positivity
        have h1 : (lam i : ℝ) ≤ kWeightSupNorm lam := (le_abs_self _).trans habs
        nlinarith [sq_nonneg (kWeightSupNorm lam - 1), kWeightSupNorm_nonneg lam,
          Nat.cast_nonneg (α := ℝ) n]
      calc ∑ i : Fin (n / 2), (lam i : ℝ) * ((lam i : ℝ) + casimirWeightK n i)
          ≤ ∑ _i : Fin (n / 2), ((n : ℝ) + 1) * (1 + kWeightSupNorm lam ^ 2) :=
            sum_le_sum fun i _ ↦ heach i
        _ = ((n / 2 : ℕ) : ℝ) * (((n : ℝ) + 1) * (1 + kWeightSupNorm lam ^ 2)) := by
            simp [sum_const, card_univ]
        _ ≤ (n : ℝ) * ((n : ℝ) + 1) * (1 + kWeightSupNorm lam ^ 2) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (Nat.cast_le.mpr (Nat.div_le_self n 2)) (by positivity)) (by positivity)
    rw [laplaceEigenvalue_def, casimirScalarG_def]; dsimp only [C₂]
    nlinarith [sq_nonneg ν, sq_nonneg (kWeightSupNorm lam)]

/-- Two-sided quadratic equivalence for spherical $K$-types $m \in \mathbb{N}$ ($n \ge 2$,
$|\nu| \le \rho_n$). -/
theorem exists_spherical_laplaceEigenvalue_asymp {n : ℕ} (hn : 2 ≤ n) {ν : ℝ}
    (hν : |ν| ≤ lorentzHalfSumRoots n) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ m : ℕ,
      c₁ * (1 + (m : ℝ)) ^ 2 ≤ 1 + laplaceEigenvalue n 0 ν (sphericalKWeight n m) ∧
        1 + laplaceEigenvalue n 0 ν (sphericalKWeight n m) ≤ c₂ * (1 + (m : ℝ)) ^ 2 := by
  have hνsq : 0 ≤ lorentzHalfSumRoots n ^ 2 - ν ^ 2 := by
    have : ν ^ 2 ≤ lorentzHalfSumRoots n ^ 2 := by
      rw [← sq_abs ν]; exact pow_le_pow_left₀ (abs_nonneg ν) hν 2
    linarith
  have hn' : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  refine ⟨1 / 2, by norm_num, 1 + lorentzHalfSumRoots n ^ 2 + 2 * (n : ℝ), by positivity,
    fun m ↦ ?_⟩
  rw [laplaceEigenvalue_spherical hn, Int.cast_natCast]
  exact ⟨by nlinarith [sq_nonneg ((m : ℝ) - 1)], by nlinarith [sq_nonneg ν, sq_nonneg (m : ℝ)]⟩

/-- Two-sided power-law equivalence for spherical Sobolev multipliers
$(1 + \Delta)^s \asymp (1 + m)^{2 s}$ ($n \ge 2$, $|\nu| \le \rho_n$, $s \in \mathbb{R}$). -/
theorem exists_spherical_sobolevMultiplier_asymp {n : ℕ} (hn : 2 ≤ n) {ν : ℝ}
    (hν : |ν| ≤ lorentzHalfSumRoots n) (s : ℝ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ m : ℕ,
      c₁ * (1 + (m : ℝ)) ^ (2 * s) ≤ sobolevMultiplier n 0 ν s (sphericalKWeight n m) ∧
        sobolevMultiplier n 0 ν s (sphericalKWeight n m) ≤ c₂ * (1 + (m : ℝ)) ^ (2 * s) := by
  obtain ⟨a₁, ha₁, a₂, ha₂, h⟩ := exists_spherical_laplaceEigenvalue_asymp hn hν
  have hpow : ∀ m : ℕ, ((1 + (m : ℝ)) ^ 2) ^ s = (1 + (m : ℝ)) ^ (2 * s) := fun m ↦ by
    rw [← Real.rpow_natCast (1 + (m : ℝ)) 2, ← Real.rpow_mul (by positivity)]; push_cast; rfl
  by_cases hs : 0 ≤ s
  · refine ⟨a₁ ^ s, Real.rpow_pos_of_pos ha₁ s, a₂ ^ s, Real.rpow_pos_of_pos ha₂ s, fun m ↦ ?_⟩
    rw [sobolevMultiplier_def, ← hpow m, ← Real.mul_rpow ha₁.le (by positivity),
      ← Real.mul_rpow ha₂.le (by positivity)]
    exact ⟨Real.rpow_le_rpow (by positivity) (h m).1 hs,
      Real.rpow_le_rpow (le_trans (by positivity) (h m).1) (h m).2 hs⟩
  · push Not at hs
    refine ⟨a₂ ^ s, Real.rpow_pos_of_pos ha₂ s, a₁ ^ s, Real.rpow_pos_of_pos ha₁ s, fun m ↦ ?_⟩
    rw [sobolevMultiplier_def, ← hpow m, ← Real.mul_rpow ha₂.le (by positivity),
      ← Real.mul_rpow ha₁.le (by positivity)]
    exact ⟨Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by positivity) (h m).1) (h m).2 hs.le,
      Real.rpow_le_rpow_of_nonpos (by positivity) (h m).1 hs.le⟩

end CasimirLaplace

/-! ### Gautschi Gamma and Pochhammer ratio asymptotics -/

section GautschiAsymptotics

/-- Upper Gautschi inequality: for $x > 0$ and $s \in [0, 1]$,
$\Gamma(x + s) / \Gamma(x) \le x^s$. -/
theorem gamma_add_div_gamma_le_rpow {x s : ℝ} (hx : 0 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.Gamma (x + s) / Real.Gamma x ≤ x ^ s := by
  have hconv := Real.convexOn_log_Gamma.2 (Set.mem_Ioi.mpr hx)
    (Set.mem_Ioi.mpr (by linarith : 0 < x + 1)) (by linarith : 0 ≤ 1 - s) hs0 (by ring)
  simp only [Function.comp_apply, smul_eq_mul] at hconv
  rw [show (1 - s) * x + s * (x + 1) = x + s by ring, Real.Gamma_add_one hx.ne',
    Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne'] at hconv
  have hlog : Real.log (Real.Gamma (x + s) / Real.Gamma x) ≤ Real.log (x ^ s) := by
    rw [Real.log_div (Real.Gamma_pos_of_pos (by linarith)).ne' (Real.Gamma_pos_of_pos hx).ne',
      Real.log_rpow hx]; linarith
  exact (Real.log_le_log_iff (div_pos (Real.Gamma_pos_of_pos (by linarith))
    (Real.Gamma_pos_of_pos hx)) (Real.rpow_pos_of_pos hx s)).mp hlog

/-- Lower Gautschi inequality: for $x > 0$ and $s \in [0, 1]$,
$x (x + s)^{s - 1} \le \Gamma(x + s) / \Gamma(x)$. -/
theorem rpow_le_gamma_add_div_gamma {x s : ℝ} (hx : 0 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    x * (x + s) ^ (s - 1) ≤ Real.Gamma (x + s) / Real.Gamma x := by
  have hup := gamma_add_div_gamma_le_rpow (x := x + s) (s := 1 - s) (by linarith) (by linarith)
    (by linarith)
  rw [show x + s + (1 - s) = x + 1 by ring, Real.Gamma_add_one hx.ne'] at hup
  have hinv : x * Real.Gamma x ≤ (x + s) ^ (1 - s) * Real.Gamma (x + s) :=
    (div_le_iff₀ (Real.Gamma_pos_of_pos (by linarith))).mp hup
  rw [show s - 1 = -(1 - s) by ring, Real.rpow_neg (by linarith), ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _) (Real.Gamma_pos_of_pos hx)]
  linarith

private lemma exists_gamma_unit_shift_asymp {a s : ℝ} (ha : 0 < a) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : ℝ, 0 ≤ x →
      c₁ * (x + 1) ^ s ≤ Real.Gamma (x + a + s) / Real.Gamma (x + a) ∧
        Real.Gamma (x + a + s) / Real.Gamma (x + a) ≤ c₂ * (x + 1) ^ s := by
  refine ⟨min a 1 / (a + 1), by positivity, (a + 1) ^ s, Real.rpow_pos_of_pos (by linarith) s,
    fun x hx ↦ ⟨?_, ?_⟩⟩
  · have hxa_ge : min a 1 * (x + 1) ≤ x + a := by
      rcases le_total a 1 with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; linarith
    have hrpow : ((a + 1) * (x + 1)) ^ (s - 1) ≤ (x + a + 1) ^ (s - 1) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) (by nlinarith) (by linarith)
    rw [Real.mul_rpow (by linarith) (by linarith)] at hrpow
    have hpow_a : (a + 1)⁻¹ ≤ (a + 1) ^ (s - 1) := by
      rw [← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hsplit : (x + 1) * (x + 1) ^ (s - 1) = (x + 1) ^ s := by
      calc (x + 1) * (x + 1) ^ (s - 1) = (x + 1) ^ (1 : ℝ) * (x + 1) ^ (s - 1) := by
              rw [Real.rpow_one]
        _ = (x + 1) ^ (1 + (s - 1)) := (Real.rpow_add (by linarith : 0 < x + 1) (1 : ℝ) _).symm
        _ = (x + 1) ^ s := by ring_nf
    calc min a 1 / (a + 1) * (x + 1) ^ s
        = (min a 1 * (x + 1)) * ((a + 1)⁻¹ * (x + 1) ^ (s - 1)) := by rw [← hsplit]; ring
      _ ≤ (x + a) * ((a + 1) ^ (s - 1) * (x + 1) ^ (s - 1)) :=
            mul_le_mul hxa_ge (mul_le_mul_of_nonneg_right hpow_a (by positivity))
              (by positivity) (by linarith)
      _ ≤ (x + a) * (x + a + 1) ^ (s - 1) := mul_le_mul_of_nonneg_left hrpow (by linarith)
      _ ≤ (x + a) * (x + a + s) ^ (s - 1) := mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)) (by linarith)
      _ ≤ Real.Gamma (x + a + s) / Real.Gamma (x + a) :=
            rpow_le_gamma_add_div_gamma (by linarith) hs0 hs1
  · calc Real.Gamma (x + a + s) / Real.Gamma (x + a)
        ≤ (x + a) ^ s := gamma_add_div_gamma_le_rpow (by linarith) hs0 hs1
      _ ≤ ((a + 1) * (x + 1)) ^ s := Real.rpow_le_rpow (by linarith) (by nlinarith) hs0
      _ = (a + 1) ^ s * (x + 1) ^ s := Real.mul_rpow (by linarith) (by linarith)

private lemma exists_gamma_nat_shift_asymp {a : ℝ} (ha : 0 < a) (k : ℕ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : ℝ, 0 ≤ x →
      c₁ * (x + 1) ^ (k : ℝ) ≤ Real.Gamma (x + a + (k : ℝ)) / Real.Gamma (x + a) ∧
        Real.Gamma (x + a + (k : ℝ)) / Real.Gamma (x + a) ≤ c₂ * (x + 1) ^ (k : ℝ) := by
  induction k with
  | zero =>
    refine ⟨1, one_pos, 1, one_pos, fun x hx ↦ ?_⟩
    simp [(Real.Gamma_pos_of_pos (by linarith : 0 < x + a)).ne']
  | succ k ih =>
    obtain ⟨c₁, hc₁, c₂, hc₂, h⟩ := ih
    let d₁ : ℝ := min (a + (k : ℝ)) 1
    let d₂ : ℝ := a + (k : ℝ) + 1
    refine ⟨c₁ * d₁, by positivity, c₂ * d₂, by positivity, fun x hx ↦ ?_⟩
    have hstep : Real.Gamma (x + a + ((k + 1 : ℕ) : ℝ)) / Real.Gamma (x + a) =
        (x + a + (k : ℝ)) * (Real.Gamma (x + a + (k : ℝ)) / Real.Gamma (x + a)) := by
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Real.Gamma_add_one (by positivity),
        mul_div_assoc]
    have hpow : (x + 1) ^ ((k + 1 : ℕ) : ℝ) = (x + 1) ^ (k : ℝ) * (x + 1) := by
      rw [Nat.cast_add, Nat.cast_one, Real.rpow_add (by linarith), Real.rpow_one]
    have hlow : d₁ * (x + 1) ≤ x + a + (k : ℝ) := by
      dsimp only [d₁]; rcases le_total (a + (k : ℝ)) 1 with hle | hle
      · rw [min_eq_left hle]; nlinarith
      · rw [min_eq_right hle]; linarith
    rw [hstep, hpow]
    exact ⟨by
      calc c₁ * d₁ * ((x + 1) ^ (k : ℝ) * (x + 1))
          = (d₁ * (x + 1)) * (c₁ * (x + 1) ^ (k : ℝ)) := by ring
        _ ≤ _ := mul_le_mul hlow (h x hx).1 (by positivity) (by positivity), by
      calc (x + a + (k : ℝ)) * (Real.Gamma (x + a + (k : ℝ)) / Real.Gamma (x + a))
          ≤ (d₂ * (x + 1)) * (c₂ * (x + 1) ^ (k : ℝ)) :=
            mul_le_mul (by dsimp only [d₂]; nlinarith) (h x hx).2
              (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
                (Real.Gamma_pos_of_pos (by linarith)).le) (by positivity)
        _ = c₂ * d₂ * ((x + 1) ^ (k : ℝ) * (x + 1)) := by ring⟩

/-- Uniform two-sided power-law asymptotics for ratios of real Gamma functions: for all $a, b > 0$,
$\Gamma(x + a) / \Gamma(x + b) \asymp_{a, b} (x + 1)^{a - b}$ uniformly for $x \ge 0$. -/
theorem exists_gamma_ratio_asymp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : ℝ, 0 ≤ x →
      c₁ * (x + 1) ^ (a - b) ≤ Real.Gamma (x + a) / Real.Gamma (x + b) ∧
        Real.Gamma (x + a) / Real.Gamma (x + b) ≤ c₂ * (x + 1) ^ (a - b) := by
  suffices hle : ∀ {p q : ℝ}, 0 < p → 0 < q → q ≤ p →
      ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : ℝ, 0 ≤ x →
        c₁ * (x + 1) ^ (p - q) ≤ Real.Gamma (x + p) / Real.Gamma (x + q) ∧
          Real.Gamma (x + p) / Real.Gamma (x + q) ≤ c₂ * (x + 1) ^ (p - q) by
    rcases le_total b a with hba | hab
    · exact hle ha hb hba
    · obtain ⟨c₁, hc₁, c₂, hc₂, h⟩ := hle hb ha hab
      refine ⟨c₂⁻¹, inv_pos.mpr hc₂, c₁⁻¹, inv_pos.mpr hc₁, fun x hx ↦ ?_⟩
      have hpos := div_pos (Real.Gamma_pos_of_pos (by linarith : 0 < x + b))
        (Real.Gamma_pos_of_pos (by linarith : 0 < x + a))
      rw [show a - b = -(b - a) by ring, Real.rpow_neg (by linarith),
        ← inv_div (Real.Gamma (x + b)), ← mul_inv, ← mul_inv]
      exact ⟨(inv_le_inv₀ (by positivity) hpos).mpr (h x hx).2,
        (inv_le_inv₀ hpos (by positivity)).mpr (h x hx).1⟩
  intro p q _ hq hqp
  set k : ℕ := Nat.floor (p - q)
  set s : ℝ := (p - q) - (k : ℝ)
  have hs0 : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le (sub_nonneg.mpr hqp))
  have hs1 : s ≤ 1 := by have := Nat.lt_floor_add_one (p - q); dsimp only [s]; linarith
  obtain ⟨u₁, hu₁, u₂, hu₂, hu⟩ := exists_gamma_unit_shift_asymp (a := q + (k : ℝ))
    (by positivity) hs0 hs1
  obtain ⟨v₁, hv₁, v₂, hv₂, hv⟩ := exists_gamma_nat_shift_asymp hq k
  refine ⟨u₁ * v₁, by positivity, u₂ * v₂, by positivity, fun x hx ↦ ?_⟩
  have hsplit : Real.Gamma (x + p) / Real.Gamma (x + q) =
      (Real.Gamma (x + (q + (k : ℝ)) + s) / Real.Gamma (x + (q + (k : ℝ)))) *
        (Real.Gamma (x + q + (k : ℝ)) / Real.Gamma (x + q)) := by
    rw [show x + (q + (k : ℝ)) + s = x + p by dsimp only [s]; ring,
      show x + (q + (k : ℝ)) = x + q + (k : ℝ) by ring,
      div_mul_div_cancel₀ (Real.Gamma_pos_of_pos (by positivity)).ne']
  have hpow : (x + 1) ^ (p - q) = (x + 1) ^ s * (x + 1) ^ (k : ℝ) := by
    rw [← Real.rpow_add (by linarith)]; congr 1; dsimp only [s]; ring
  rw [hsplit, hpow]
  exact ⟨by
    calc u₁ * v₁ * ((x + 1) ^ s * (x + 1) ^ (k : ℝ))
        = (u₁ * (x + 1) ^ s) * (v₁ * (x + 1) ^ (k : ℝ)) := by ring
      _ ≤ _ := mul_le_mul (hu x hx).1 (hv x hx).1 (by positivity)
          (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
            (Real.Gamma_pos_of_pos (by positivity)).le), by
    calc _ ≤ (u₂ * (x + 1) ^ s) * (v₂ * (x + 1) ^ (k : ℝ)) :=
          mul_le_mul (hu x hx).2 (hv x hx).2
            (div_nonneg (Real.Gamma_pos_of_pos (by positivity)).le
              (Real.Gamma_pos_of_pos (by linarith)).le) (by positivity)
      _ = u₂ * v₂ * ((x + 1) ^ s * (x + 1) ^ (k : ℝ)) := by ring⟩

/-- Uniform two-sided power-law asymptotics for ratios of real Gamma functions on $[x_0, \infty)$:
for all $a, b \in \mathbb{R}$ and $x_0 > \max(0, -a, -b)$,
$\Gamma(x + a) / \Gamma(x + b) \asymp_{a, b, x_0} (x + 1)^{a - b}$ uniformly for $x \ge x_0$. -/
theorem exists_gamma_ratio_asymp_ge {a b x₀ : ℝ} (hx₀ : 0 < x₀) (ha : 0 < x₀ + a)
    (hb : 0 < x₀ + b) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : ℝ, x₀ ≤ x →
      c₁ * (x + 1) ^ (a - b) ≤ Real.Gamma (x + a) / Real.Gamma (x + b) ∧
        Real.Gamma (x + a) / Real.Gamma (x + b) ≤ c₂ * (x + 1) ^ (a - b) := by
  obtain ⟨d₁, hd₁, d₂, hd₂, hd⟩ := exists_gamma_ratio_asymp ha hb
  have hbase : ∀ x : ℝ, x₀ ≤ x →
      (x₀ + 1)⁻¹ * (x + 1) ≤ (x - x₀) + 1 ∧ (x - x₀) + 1 ≤ x + 1 := by
    intro x hx
    refine ⟨?_, by linarith⟩
    rw [inv_mul_le_iff₀ (by linarith)]
    nlinarith
  by_cases hab : 0 ≤ a - b
  · refine ⟨d₁ * (x₀ + 1)⁻¹ ^ (a - b), by positivity, d₂, hd₂, fun x hx ↦ ?_⟩
    have hdx := hd (x - x₀) (sub_nonneg.mpr hx)
    rw [show (x - x₀) + (x₀ + a) = x + a by ring, show (x - x₀) + (x₀ + b) = x + b by ring,
      show (x₀ + a) - (x₀ + b) = a - b by ring] at hdx
    have ⟨hlo, hhi⟩ := hbase x hx
    have hpow_lo : (x₀ + 1)⁻¹ ^ (a - b) * (x + 1) ^ (a - b) ≤ (x - x₀ + 1) ^ (a - b) := by
      rw [← Real.mul_rpow (by positivity) (by linarith)]
      exact Real.rpow_le_rpow (mul_nonneg (by positivity) (by linarith)) hlo hab
    have hpow_hi : (x - x₀ + 1) ^ (a - b) ≤ (x + 1) ^ (a - b) :=
      Real.rpow_le_rpow (by linarith) hhi hab
    exact ⟨by
      calc d₁ * (x₀ + 1)⁻¹ ^ (a - b) * (x + 1) ^ (a - b)
          = d₁ * ((x₀ + 1)⁻¹ ^ (a - b) * (x + 1) ^ (a - b)) := by ring
        _ ≤ d₁ * (x - x₀ + 1) ^ (a - b) := mul_le_mul_of_nonneg_left hpow_lo hd₁.le
        _ ≤ Real.Gamma (x + a) / Real.Gamma (x + b) := hdx.1,
      hdx.2.trans (mul_le_mul_of_nonneg_left hpow_hi hd₂.le)⟩
  · push Not at hab
    refine ⟨d₁, hd₁, d₂ * (x₀ + 1)⁻¹ ^ (a - b), by positivity, fun x hx ↦ ?_⟩
    have hdx := hd (x - x₀) (sub_nonneg.mpr hx)
    rw [show (x - x₀) + (x₀ + a) = x + a by ring, show (x - x₀) + (x₀ + b) = x + b by ring,
      show (x₀ + a) - (x₀ + b) = a - b by ring] at hdx
    have ⟨hlo, hhi⟩ := hbase x hx
    have hpow_lo : (x + 1) ^ (a - b) ≤ (x - x₀ + 1) ^ (a - b) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) hhi hab.le
    have hpow_hi : (x - x₀ + 1) ^ (a - b) ≤ (x₀ + 1)⁻¹ ^ (a - b) * (x + 1) ^ (a - b) := by
      rw [← Real.mul_rpow (by positivity) (by linarith)]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos (by positivity) (by linarith)) hlo hab.le
    exact ⟨(mul_le_mul_of_nonneg_left hpow_lo hd₁.le).trans hdx.1, by
      calc Real.Gamma (x + a) / Real.Gamma (x + b)
          ≤ d₂ * (x - x₀ + 1) ^ (a - b) := hdx.2
        _ ≤ d₂ * ((x₀ + 1)⁻¹ ^ (a - b) * (x + 1) ^ (a - b)) :=
              mul_le_mul_of_nonneg_left hpow_hi hd₂.le
        _ = d₂ * (x₀ + 1)⁻¹ ^ (a - b) * (x + 1) ^ (a - b) := by ring⟩

/-- Exact Gamma-ratio representation of a ratio of ascending Pochhammer symbols ($a, b > 0$). -/
theorem ascPochhammer_div_eq_gamma_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    (ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval b =
      (Real.Gamma b / Real.Gamma a) * (Real.Gamma ((k : ℝ) + a) / Real.Gamma ((k : ℝ) + b)) := by
  have ha' := Real.Gamma_add_nat_div_Gamma_eq a
    (fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]) (n := k)
  have hb' := Real.Gamma_add_nat_div_Gamma_eq b
    (fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]) (n := k)
  rw [add_comm a (k : ℝ)] at ha'; rw [add_comm b (k : ℝ)] at hb'
  rw [← ha', ← hb']
  have hΓa := (Real.Gamma_pos_of_pos ha).ne'
  have hΓb := (Real.Gamma_pos_of_pos hb).ne'
  have hΓka := (Real.Gamma_pos_of_pos (by positivity : 0 < (k : ℝ) + a)).ne'
  have hΓkb := (Real.Gamma_pos_of_pos (by positivity : 0 < (k : ℝ) + b)).ne'
  field_simp [hΓa, hΓb, hΓka, hΓkb]

/-- Two-sided power-law asymptotics $(a)_k / (b)_k \asymp_{a, b} (1 + k)^{a - b}$ ($a, b > 0$). -/
theorem exists_ascPochhammer_ratio_asymp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ k : ℕ,
      c₁ * (1 + (k : ℝ)) ^ (a - b) ≤
          (ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval b ∧
        (ascPochhammer ℝ k).eval a / (ascPochhammer ℝ k).eval b ≤
          c₂ * (1 + (k : ℝ)) ^ (a - b) := by
  obtain ⟨d₁, hd₁, d₂, hd₂, h⟩ := exists_gamma_ratio_asymp ha hb
  set g : ℝ := Real.Gamma b / Real.Gamma a
  have hg : 0 < g := div_pos (Real.Gamma_pos_of_pos hb) (Real.Gamma_pos_of_pos ha)
  refine ⟨g * d₁, by positivity, g * d₂, by positivity, fun k ↦ ?_⟩
  rw [ascPochhammer_div_eq_gamma_ratio ha hb k, add_comm (1 : ℝ) (k : ℝ), mul_assoc, mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_left (h k (Nat.cast_nonneg k)).1 hg.le,
    mul_le_mul_of_nonneg_left (h k (Nat.cast_nonneg k)).2 hg.le⟩

end GautschiAsymptotics

/-! ### Complementary series weights and Zhang restriction norms -/

section ComplementaryWeightsAndZhangNorms

/-- The spherical complementary series weight $d_m(\nu) = (\rho_n - \nu)_m / (\rho_n + \nu)_m$. -/
@[expose] def compSeriesWeight (n : ℕ) (ν : ℝ) (m : ℕ) : ℝ :=
  (ascPochhammer ℝ m).eval (lorentzHalfSumRoots n - ν) /
    (ascPochhammer ℝ m).eval (lorentzHalfSumRoots n + ν)

/-- Definitional unfolding of `PaperLib.Representation.compSeriesWeight`. -/
theorem compSeriesWeight_def (n : ℕ) (ν : ℝ) (m : ℕ) :
    compSeriesWeight n ν m =
      (ascPochhammer ℝ m).eval (lorentzHalfSumRoots n - ν) /
        (ascPochhammer ℝ m).eval (lorentzHalfSumRoots n + ν) := rfl

@[simp, grind =] theorem compSeriesWeight_zero (n : ℕ) (ν : ℝ) : compSeriesWeight n ν 0 = 1 := by
  simp [compSeriesWeight_def]

/-- Reciprocal symmetry $d_m(-\nu) = d_m(\nu)^{-1}$. -/
theorem compSeriesWeight_neg (n : ℕ) (ν : ℝ) (m : ℕ) :
    compSeriesWeight n (-ν) m = (compSeriesWeight n ν m)⁻¹ := by
  rw [compSeriesWeight_def, compSeriesWeight_def, sub_neg_eq_add, ← sub_eq_add_neg, inv_div]

private lemma ascPochhammer_pos_of_pos {a : ℝ} (ha : 0 < a) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval a := by
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_pos ih (by positivity)

/-- Strict positivity of `compSeriesWeight n ν m` for $|\nu| < \rho_n$. -/
theorem compSeriesWeight_pos {n : ℕ} {ν : ℝ} (hν : |ν| < lorentzHalfSumRoots n) (m : ℕ) :
    0 < compSeriesWeight n ν m := by
  have ⟨h1, h2⟩ := abs_lt.mp hν
  rw [compSeriesWeight_def]
  exact div_pos (ascPochhammer_pos_of_pos (by linarith) m)
    (ascPochhammer_pos_of_pos (by linarith) m)

/-- Exact Gamma-ratio identity for `compSeriesWeight` ($|\nu| < \rho_n$). -/
theorem compSeriesWeight_eq_gamma_ratio {n : ℕ} {ν : ℝ} (hν : |ν| < lorentzHalfSumRoots n)
    (m : ℕ) :
    compSeriesWeight n (-ν) m =
      (Real.Gamma (lorentzHalfSumRoots n - ν) / Real.Gamma (lorentzHalfSumRoots n + ν)) *
        (Real.Gamma (lorentzHalfSumRoots n + ν + (m : ℝ)) /
          Real.Gamma (lorentzHalfSumRoots n - ν + (m : ℝ))) := by
  have ⟨h1, h2⟩ := abs_lt.mp hν
  rw [compSeriesWeight_def, sub_neg_eq_add, ← sub_eq_add_neg,
    ascPochhammer_div_eq_gamma_ratio (by linarith) (by linarith) m,
    add_comm (m : ℝ) (lorentzHalfSumRoots n + ν), add_comm (m : ℝ) (lorentzHalfSumRoots n - ν)]

/-- Two-sided power-law asymptotics $d_m(-\nu) \asymp_{n, \nu} (1 + m)^{2 \nu}$
($|\nu| < \rho_n$). -/
theorem exists_compSeriesWeight_asymp {n : ℕ} {ν : ℝ} (hν : |ν| < lorentzHalfSumRoots n) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ m : ℕ,
      c₁ * (1 + (m : ℝ)) ^ (2 * ν) ≤ compSeriesWeight n (-ν) m ∧
        compSeriesWeight n (-ν) m ≤ c₂ * (1 + (m : ℝ)) ^ (2 * ν) := by
  have ⟨h1, h2⟩ := abs_lt.mp hν
  obtain ⟨c₁, hc₁, c₂, hc₂, h⟩ :=
    exists_ascPochhammer_ratio_asymp (a := lorentzHalfSumRoots n + ν)
      (b := lorentzHalfSumRoots n - ν) (by linarith) (by linarith)
  refine ⟨c₁, hc₁, c₂, hc₂, fun m ↦ ?_⟩
  rw [compSeriesWeight_def, sub_neg_eq_add, ← sub_eq_add_neg]
  rw [show (lorentzHalfSumRoots n + ν) - (lorentzHalfSumRoots n - ν) = 2 * ν by ring] at h
  exact h m

/-- Zhang's $L^2(S^{n - 1}) \to L^2(S^{n - 2})$ squared operator norm of $\mathrm{Res}_{m, l}$. -/
@[expose] def resNormSqL2 (n m l : ℕ) : ℝ :=
  (2 * (m : ℝ) + (n : ℝ) - 2) * Real.Gamma ((n : ℝ) / 2) *
    Real.Gamma (((n : ℝ) + (m : ℝ) + (l : ℝ) - 2) / 2) *
    Real.Gamma (((m : ℝ) - (l : ℝ) + 1) / 2) /
    (Real.Gamma (((n : ℝ) - 1) / 2) * Real.Gamma (1 / 2) *
      Real.Gamma (((m : ℝ) - (l : ℝ) + 2) / 2) *
      Real.Gamma (((n : ℝ) + (m : ℝ) + (l : ℝ) - 1) / 2))

/-- Definitional unfolding of `PaperLib.Representation.resNormSqL2`. -/
theorem resNormSqL2_def (n m l : ℕ) :
    resNormSqL2 n m l =
      (2 * (m : ℝ) + (n : ℝ) - 2) * Real.Gamma ((n : ℝ) / 2) *
        Real.Gamma (((n : ℝ) + (m : ℝ) + (l : ℝ) - 2) / 2) *
        Real.Gamma (((m : ℝ) - (l : ℝ) + 1) / 2) /
        (Real.Gamma (((n : ℝ) - 1) / 2) * Real.Gamma (1 / 2) *
          Real.Gamma (((m : ℝ) - (l : ℝ) + 2) / 2) *
          Real.Gamma (((n : ℝ) + (m : ℝ) + (l : ℝ) - 1) / 2)) := rfl

/-- Squared complementary-series restriction norm on mode $(m, l)$. -/
@[expose] def resNormSqComp (n : ℕ) (ν : ℝ) (m l : ℕ) : ℝ :=
  compSeriesWeight (n - 1) (1 / 2 - ν) l / compSeriesWeight n (-ν) m * resNormSqL2 n m l

/-- Definitional unfolding of `PaperLib.Representation.resNormSqComp`. -/
theorem resNormSqComp_def (n : ℕ) (ν : ℝ) (m l : ℕ) :
    resNormSqComp n ν m l =
      compSeriesWeight (n - 1) (1 / 2 - ν) l / compSeriesWeight n (-ν) m * resNormSqL2 n m l := rfl

/-- Squared Sobolev restriction norm from $W^s_G(\mathcal{H}_{-\nu})$ to
$W^s_H(\mathcal{H}^\flat_{1 / 2 - \nu})$ on mode $(m, l)$. -/
@[expose] def resNormSqSobolev (n : ℕ) (ν s : ℝ) (m l : ℕ) : ℝ :=
  sobolevMultiplier (n - 1) 0 (1 / 2 - ν) s (sphericalKWeight (n - 1) l) /
    sobolevMultiplier n 0 (-ν) s (sphericalKWeight n m) * resNormSqComp n ν m l

/-- Definitional unfolding of `PaperLib.Representation.resNormSqSobolev`. -/
theorem resNormSqSobolev_def (n : ℕ) (ν s : ℝ) (m l : ℕ) :
    resNormSqSobolev n ν s m l =
      sobolevMultiplier (n - 1) 0 (1 / 2 - ν) s (sphericalKWeight (n - 1) l) /
        sobolevMultiplier n 0 (-ν) s (sphericalKWeight n m) * resNormSqComp n ν m l := rfl

/-- Two-sided asymptotics for Zhang's $L^2$ restriction norm squared ($n \ge 3$, $l \le m$). -/
theorem exists_resNormSqL2_asymp {n : ℕ} (hn : 3 ≤ n) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ m l : ℕ, l ≤ m →
      c₁ * (((m : ℝ) + 1) /
          (((m : ℝ) + (l : ℝ) + 1) ^ ((1 : ℝ) / 2) *
            ((m : ℝ) - (l : ℝ) + 1) ^ ((1 : ℝ) / 2))) ≤ resNormSqL2 n m l ∧
        resNormSqL2 n m l ≤ c₂ * (((m : ℝ) + 1) /
          (((m : ℝ) + (l : ℝ) + 1) ^ ((1 : ℝ) / 2) *
            ((m : ℝ) - (l : ℝ) + 1) ^ ((1 : ℝ) / 2))) := by
  have hn' : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  obtain ⟨a₁, ha₁, a₂, ha₂, ha⟩ := exists_gamma_ratio_asymp (a := ((n : ℝ) - 2) / 2)
    (b := ((n : ℝ) - 1) / 2) (by linarith) (by linarith)
  obtain ⟨b₁, hb₁, b₂, hb₂, hb⟩ := exists_gamma_ratio_asymp (a := (1 : ℝ) / 2) (b := 1)
    (by norm_num) one_pos
  set g : ℝ := Real.Gamma ((n : ℝ) / 2) / (Real.Gamma (((n : ℝ) - 1) / 2) * Real.Gamma (1 / 2))
  have hg : 0 < g := div_pos (Real.Gamma_pos_of_pos (by linarith))
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by norm_num)))
  refine ⟨g * a₁ * b₁ * 2 ^ (-(1 / 2 : ℝ)) * 2 ^ (-(1 / 2 : ℝ)), by positivity,
    g * (n : ℝ) * a₂ * b₂ * 2 ^ (1 / 2 : ℝ) * 2 ^ (1 / 2 : ℝ), by positivity, fun m l hlm ↦ ?_⟩
  have hml : (0 : ℝ) ≤ (m : ℝ) - (l : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hlm)
  have hml1 : (0 : ℝ) < (m : ℝ) - (l : ℝ) + 1 := by linarith
  have hA := ha (((m : ℝ) + (l : ℝ)) / 2) (by positivity)
  have hB := hb (((m : ℝ) - (l : ℝ)) / 2) (by linarith)
  rw [show ((n : ℝ) - 2) / 2 - ((n : ℝ) - 1) / 2 = -(1 / 2 : ℝ) by ring] at hA
  rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by ring] at hB
  have hpow_cmp (u : ℝ) (hu : 0 ≤ u) :
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (u + 1) ^ (-(1 / 2 : ℝ)) ≤ (u / 2 + 1) ^ (-(1 / 2 : ℝ)) ∧
        (u / 2 + 1) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * (u + 1) ^ (-(1 / 2 : ℝ)) := by
    refine ⟨?_, ?_⟩
    · rw [← Real.mul_rpow two_pos.le (by linarith)]
      exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
    · have h1 := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < (u + 1) / 2)
        (by linarith : (u + 1) / 2 ≤ u / 2 + 1) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      rw [Real.div_rpow (by linarith) two_pos.le, Real.rpow_neg two_pos.le, div_inv_eq_mul,
        mul_comm] at h1
      exact h1
  have hP := hpow_cmp ((m : ℝ) + (l : ℝ)) (by positivity)
  have hQ := hpow_cmp ((m : ℝ) - (l : ℝ)) hml
  have hA1 := le_trans (mul_le_mul_of_nonneg_left hP.1 ha₁.le) hA.1
  have hA2 := le_trans hA.2 (mul_le_mul_of_nonneg_left hP.2 ha₂.le)
  have hB1 := le_trans (mul_le_mul_of_nonneg_left hQ.1 hb₁.le) hB.1
  have hB2 := le_trans hB.2 (mul_le_mul_of_nonneg_left hQ.2 hb₂.le)
  have hfac : resNormSqL2 n m l =
      g * (2 * (m : ℝ) + (n : ℝ) - 2) *
        (Real.Gamma (((m : ℝ) + (l : ℝ)) / 2 + ((n : ℝ) - 2) / 2) /
          Real.Gamma (((m : ℝ) + (l : ℝ)) / 2 + ((n : ℝ) - 1) / 2)) *
        (Real.Gamma (((m : ℝ) - (l : ℝ)) / 2 + 1 / 2) /
          Real.Gamma (((m : ℝ) - (l : ℝ)) / 2 + 1)) := by
    rw [resNormSqL2_def]; dsimp only [g]
    rw [show ((n : ℝ) + (m : ℝ) + (l : ℝ) - 2) / 2 = ((m : ℝ) + (l : ℝ)) / 2 + ((n : ℝ) - 2) / 2
        by ring,
      show ((n : ℝ) + (m : ℝ) + (l : ℝ) - 1) / 2 = ((m : ℝ) + (l : ℝ)) / 2 + ((n : ℝ) - 1) / 2
        by ring,
      show ((m : ℝ) - (l : ℝ) + 1) / 2 = ((m : ℝ) - (l : ℝ)) / 2 + 1 / 2 by ring,
      show ((m : ℝ) - (l : ℝ) + 2) / 2 = ((m : ℝ) - (l : ℝ)) / 2 + 1 by ring]; ring
  rw [hfac, show ((m : ℝ) + 1) / (((m : ℝ) + (l : ℝ) + 1) ^ ((1 : ℝ) / 2) *
        ((m : ℝ) - (l : ℝ) + 1) ^ ((1 : ℝ) / 2)) =
      ((m : ℝ) + 1) * (((m : ℝ) + (l : ℝ) + 1) ^ (-(1 / 2 : ℝ)) *
        ((m : ℝ) - (l : ℝ) + 1) ^ (-(1 / 2 : ℝ))) by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg hml1.le, div_eq_mul_inv, mul_inv]]
  have hposA : 0 ≤ Real.Gamma (((m : ℝ) + (l : ℝ)) / 2 + ((n : ℝ) - 2) / 2) /
      Real.Gamma (((m : ℝ) + (l : ℝ)) / 2 + ((n : ℝ) - 1) / 2) :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le
  have hposB : 0 ≤ Real.Gamma (((m : ℝ) - (l : ℝ)) / 2 + 1 / 2) /
      Real.Gamma (((m : ℝ) - (l : ℝ)) / 2 + 1) :=
    div_nonneg (Real.Gamma_pos_of_pos (by linarith)).le (Real.Gamma_pos_of_pos (by linarith)).le
  have hlin1 : (m : ℝ) + 1 ≤ 2 * (m : ℝ) + (n : ℝ) - 2 := by linarith
  have hlin2 : 2 * (m : ℝ) + (n : ℝ) - 2 ≤ (n : ℝ) * ((m : ℝ) + 1) := by nlinarith
  exact ⟨by
    calc _ = g * ((m : ℝ) + 1) *
            (a₁ * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((m : ℝ) + (l : ℝ) + 1) ^ (-(1 / 2 : ℝ)))) *
            (b₁ * ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * ((m : ℝ) - (l : ℝ) + 1) ^ (-(1 / 2 : ℝ)))) := by
          ring
      _ ≤ _ := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hlin1 hg.le) hA1
          (by positivity) (mul_nonneg hg.le (by linarith))) hB1 (by positivity)
          (mul_nonneg (mul_nonneg hg.le (by linarith)) hposA), by
    calc _ ≤ g * ((n : ℝ) * ((m : ℝ) + 1)) *
            (a₂ * ((2 : ℝ) ^ (1 / 2 : ℝ) * ((m : ℝ) + (l : ℝ) + 1) ^ (-(1 / 2 : ℝ)))) *
            (b₂ * ((2 : ℝ) ^ (1 / 2 : ℝ) * ((m : ℝ) - (l : ℝ) + 1) ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hlin2 hg.le) hA2 hposA
            (by positivity)) hB2 hposB (by positivity)
      _ = _ := by ring⟩

/-- Two-sided asymptotics for `resNormSqComp` ($n \ge 3$, $\nu \in (\rho^\flat_n, \rho_n)$,
$l \le m$). -/
theorem exists_resNormSqComp_asymp {n : ℕ} (hn : 3 ≤ n) {ν : ℝ}
    (hν_low : lorentzSubgroupHalfSumRoots n < ν) (hν_high : ν < lorentzHalfSumRoots n) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ m l : ℕ, l ≤ m →
      c₁ * ((1 + (l : ℝ)) ^ (2 * ν - 1) / (1 + (m : ℝ)) ^ (2 * ν) * resNormSqL2 n m l) ≤
          resNormSqComp n ν m l ∧
        resNormSqComp n ν m l ≤
          c₂ * ((1 + (l : ℝ)) ^ (2 * ν - 1) / (1 + (m : ℝ)) ^ (2 * ν) * resNormSqL2 n m l) := by
  have hν_abs : |ν| < lorentzHalfSumRoots n :=
    abs_lt.mpr ⟨by linarith [lorentzSubgroupHalfSumRoots_nonneg (by omega : 2 ≤ n)], hν_high⟩
  have hν_flat : |ν - 1 / 2| < lorentzHalfSumRoots (n - 1) := by
    rw [← lorentzSubgroupHalfSumRoots_eq_pred (by omega), lorentzSubgroupHalfSumRoots_eq_sub_half,
      abs_lt]
    exact ⟨by linarith [half_le_lorentzSubgroupHalfSumRoots hn,
      lorentzSubgroupHalfSumRoots_eq_sub_half n], by linarith⟩
  obtain ⟨a₁, ha₁, a₂, ha₂, ha⟩ := exists_compSeriesWeight_asymp hν_abs
  obtain ⟨b₁, hb₁, b₂, hb₂, hb⟩ := exists_compSeriesWeight_asymp hν_flat
  obtain ⟨r₁, hr₁, _, _, hr⟩ := exists_resNormSqL2_asymp hn
  refine ⟨b₁ / a₂, by positivity, b₂ / a₁, by positivity, fun m l hlm ↦ ?_⟩
  have hml1 : (0 : ℝ) < (m : ℝ) - (l : ℝ) + 1 := by
    have : (l : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hlm; linarith
  have hL2 : 0 ≤ resNormSqL2 n m l := le_trans (by positivity) (hr m l hlm).1
  have hdm : 0 < compSeriesWeight n (-ν) m :=
    compSeriesWeight_pos (by rwa [abs_neg]) m
  have hdl : 0 ≤ compSeriesWeight (n - 1) (-(ν - 1 / 2)) l :=
    (compSeriesWeight_pos (by rwa [abs_neg]) l).le
  rw [resNormSqComp_def, show 1 / 2 - ν = -(ν - 1 / 2) by ring]
  have hbl := hb l; rw [show 2 * (ν - 1 / 2) = 2 * ν - 1 by ring] at hbl
  have ham := ha m
  exact ⟨by
    calc b₁ / a₂ * ((1 + (l : ℝ)) ^ (2 * ν - 1) / (1 + (m : ℝ)) ^ (2 * ν) * resNormSqL2 n m l)
        = (b₁ * (1 + (l : ℝ)) ^ (2 * ν - 1)) / (a₂ * (1 + (m : ℝ)) ^ (2 * ν)) *
            resNormSqL2 n m l := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div₀ hdl hbl.1 hdm ham.2) hL2, by
    calc _ ≤ (b₂ * (1 + (l : ℝ)) ^ (2 * ν - 1)) / (a₁ * (1 + (m : ℝ)) ^ (2 * ν)) *
            resNormSqL2 n m l := mul_le_mul_of_nonneg_right
          (div_le_div₀ (by positivity) hbl.2 (by positivity) ham.1) hL2
      _ = _ := by ring⟩

/-- Two-sided asymptotics for `resNormSqSobolev` ($n \ge 3$, $\nu \in (\rho^\flat_n, \rho_n)$,
$s \in \mathbb{R}$, $l \le m$). -/
theorem exists_resNormSqSobolev_asymp {n : ℕ} (hn : 3 ≤ n) {ν : ℝ}
    (hν_low : lorentzSubgroupHalfSumRoots n < ν) (hν_high : ν < lorentzHalfSumRoots n) (s : ℝ) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ m l : ℕ, l ≤ m →
      c₁ * ((1 + (l : ℝ)) ^ (2 * ν + 2 * s - 1) / (1 + (m : ℝ)) ^ (2 * ν + 2 * s) *
          (((m : ℝ) + 1) / (((m : ℝ) + (l : ℝ) + 1) ^ ((1 : ℝ) / 2) *
            ((m : ℝ) - (l : ℝ) + 1) ^ ((1 : ℝ) / 2)))) ≤ resNormSqSobolev n ν s m l ∧
        resNormSqSobolev n ν s m l ≤
          c₂ * ((1 + (l : ℝ)) ^ (2 * ν + 2 * s - 1) / (1 + (m : ℝ)) ^ (2 * ν + 2 * s) *
            (((m : ℝ) + 1) / (((m : ℝ) + (l : ℝ) + 1) ^ ((1 : ℝ) / 2) *
              ((m : ℝ) - (l : ℝ) + 1) ^ ((1 : ℝ) / 2)))) := by
  have hν_abs : |-ν| ≤ lorentzHalfSumRoots n := by
    rw [abs_neg, abs_le]
    exact ⟨by linarith [lorentzSubgroupHalfSumRoots_nonneg (by omega : 2 ≤ n)], hν_high.le⟩
  have hν_flat : |1 / 2 - ν| ≤ lorentzHalfSumRoots (n - 1) := by
    rw [← lorentzSubgroupHalfSumRoots_eq_pred (by omega), lorentzSubgroupHalfSumRoots_eq_sub_half,
      abs_le]
    exact ⟨by linarith, by linarith [half_le_lorentzSubgroupHalfSumRoots hn,
      lorentzSubgroupHalfSumRoots_eq_sub_half n]⟩
  obtain ⟨s₁, hs₁, s₂, hs₂, hs⟩ := exists_spherical_sobolevMultiplier_asymp (by omega : 2 ≤ n)
    hν_abs s
  obtain ⟨t₁, ht₁, t₂, ht₂, ht⟩ := exists_spherical_sobolevMultiplier_asymp (by omega : 2 ≤ n - 1)
    hν_flat s
  obtain ⟨u₁, hu₁, u₂, hu₂, hu⟩ := exists_resNormSqComp_asymp hn hν_low hν_high
  obtain ⟨v₁, hv₁, v₂, hv₂, hv⟩ := exists_resNormSqL2_asymp hn
  refine ⟨t₁ / s₂ * u₁ * v₁, by positivity, t₂ / s₁ * u₂ * v₂, by positivity, fun m l hlm ↦ ?_⟩
  rw [resNormSqSobolev_def]
  have hml1 : (0 : ℝ) < (m : ℝ) - (l : ℝ) + 1 := by
    have : (l : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hlm; linarith
  have hsm_pos : 0 < sobolevMultiplier n 0 (-ν) s (sphericalKWeight n m) :=
    lt_of_lt_of_le (by positivity) (hs m).1
  have hsl_nn : 0 ≤ sobolevMultiplier (n - 1) 0 (1 / 2 - ν) s (sphericalKWeight (n - 1) l) :=
    le_trans (by positivity) (ht l).1
  set L := ((m : ℝ) + 1) / (((m : ℝ) + (l : ℝ) + 1) ^ ((1 : ℝ) / 2) *
    ((m : ℝ) - (l : ℝ) + 1) ^ ((1 : ℝ) / 2))
  have h1 : t₁ / s₂ * ((1 + (l : ℝ)) ^ (2 * s) / (1 + (m : ℝ)) ^ (2 * s)) ≤
      sobolevMultiplier (n - 1) 0 (1 / 2 - ν) s (sphericalKWeight (n - 1) l) /
        sobolevMultiplier n 0 (-ν) s (sphericalKWeight n m) := by
    rw [show t₁ / s₂ * ((1 + (l : ℝ)) ^ (2 * s) / (1 + (m : ℝ)) ^ (2 * s)) =
        (t₁ * (1 + (l : ℝ)) ^ (2 * s)) / (s₂ * (1 + (m : ℝ)) ^ (2 * s)) by ring]
    exact div_le_div₀ hsl_nn (ht l).1 hsm_pos (hs m).2
  have h2 : sobolevMultiplier (n - 1) 0 (1 / 2 - ν) s (sphericalKWeight (n - 1) l) /
        sobolevMultiplier n 0 (-ν) s (sphericalKWeight n m) ≤
      t₂ / s₁ * ((1 + (l : ℝ)) ^ (2 * s) / (1 + (m : ℝ)) ^ (2 * s)) := by
    rw [show t₂ / s₁ * ((1 + (l : ℝ)) ^ (2 * s) / (1 + (m : ℝ)) ^ (2 * s)) =
        (t₂ * (1 + (l : ℝ)) ^ (2 * s)) / (s₁ * (1 + (m : ℝ)) ^ (2 * s)) by ring]
    exact div_le_div₀ (by positivity) (ht l).2 (by positivity) (hs m).1
  have hc1 : u₁ * v₁ * ((1 + (l : ℝ)) ^ (2 * ν - 1) / (1 + (m : ℝ)) ^ (2 * ν) * L) ≤
      resNormSqComp n ν m l := by
    calc u₁ * v₁ * ((1 + (l : ℝ)) ^ (2 * ν - 1) / (1 + (m : ℝ)) ^ (2 * ν) * L)
        = u₁ * ((1 + (l : ℝ)) ^ (2 * ν - 1) / (1 + (m : ℝ)) ^ (2 * ν) * (v₁ * L)) := by ring
      _ ≤ u₁ * ((1 + (l : ℝ)) ^ (2 * ν - 1) / (1 + (m : ℝ)) ^ (2 * ν) * resNormSqL2 n m l) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv m l hlm).1 (by positivity))
            hu₁.le
      _ ≤ resNormSqComp n ν m l := (hu m l hlm).1
  have hc2 : resNormSqComp n ν m l ≤
      u₂ * v₂ * ((1 + (l : ℝ)) ^ (2 * ν - 1) / (1 + (m : ℝ)) ^ (2 * ν) * L) := by
    calc resNormSqComp n ν m l
        ≤ u₂ * ((1 + (l : ℝ)) ^ (2 * ν - 1) / (1 + (m : ℝ)) ^ (2 * ν) * resNormSqL2 n m l) :=
          (hu m l hlm).2
      _ ≤ u₂ * ((1 + (l : ℝ)) ^ (2 * ν - 1) / (1 + (m : ℝ)) ^ (2 * ν) * (v₂ * L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv m l hlm).2 (by positivity))
            hu₂.le
      _ = u₂ * v₂ * ((1 + (l : ℝ)) ^ (2 * ν - 1) / (1 + (m : ℝ)) ^ (2 * ν) * L) := by ring
  have hcomp_nn : 0 ≤ resNormSqComp n ν m l := le_trans (by positivity) hc1
  rw [show (1 + (l : ℝ)) ^ (2 * ν + 2 * s - 1) =
        (1 + (l : ℝ)) ^ (2 * s) * (1 + (l : ℝ)) ^ (2 * ν - 1) by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring,
    show (1 + (m : ℝ)) ^ (2 * ν + 2 * s) =
        (1 + (m : ℝ)) ^ (2 * s) * (1 + (m : ℝ)) ^ (2 * ν) by
      rw [← Real.rpow_add (by positivity)]; congr 1; ring]
  exact ⟨by
    calc _ = (t₁ / s₂ * ((1 + (l : ℝ)) ^ (2 * s) / (1 + (m : ℝ)) ^ (2 * s))) *
            (u₁ * v₁ * ((1 + (l : ℝ)) ^ (2 * ν - 1) / (1 + (m : ℝ)) ^ (2 * ν) * L)) := by ring
      _ ≤ _ := mul_le_mul h1 hc1 (by positivity) (div_nonneg hsl_nn hsm_pos.le), by
    calc _ ≤ (t₂ / s₁ * ((1 + (l : ℝ)) ^ (2 * s) / (1 + (m : ℝ)) ^ (2 * s))) *
            (u₂ * v₂ * ((1 + (l : ℝ)) ^ (2 * ν - 1) / (1 + (m : ℝ)) ^ (2 * ν) * L)) :=
          mul_le_mul h2 hc2 hcomp_nn (by positivity)
      _ = _ := by ring⟩

end ComplementaryWeightsAndZhangNorms

/-! ### Weighted $\ell^2$ Hilbert spaces and Sobolev embedding -/

section WeightedL2

/-- The real weighted $\ell^2$ Hilbert space `WeightedL2Space ι w` of sequences `c : ι → ℝ` with
$\sum_i w(i) c(i)^2 < \infty$, realized via `toLp : i ↦ √(w i) * c i` onto `lp (fun _ : ι ↦ ℝ) 2`.
-/
@[ext]
structure WeightedL2Space (ι : Type*) (w : ι → ℝ) where
  /-- The underlying unweighted $\ell^2$ sequence `i ↦ √(w i) * coeff i`. -/
  toLp : lp (fun _ : ι ↦ ℝ) 2

namespace WeightedL2Space

variable {ι : Type*} {w : ι → ℝ}

instance : Zero (WeightedL2Space ι w) := ⟨⟨0⟩⟩

instance : Add (WeightedL2Space ι w) := ⟨fun f g ↦ ⟨f.toLp + g.toLp⟩⟩

instance : Neg (WeightedL2Space ι w) := ⟨fun f ↦ ⟨-f.toLp⟩⟩

instance : Sub (WeightedL2Space ι w) := ⟨fun f g ↦ ⟨f.toLp - g.toLp⟩⟩

instance : SMul ℕ (WeightedL2Space ι w) := ⟨fun n f ↦ ⟨n • f.toLp⟩⟩

instance : SMul ℤ (WeightedL2Space ι w) := ⟨fun n f ↦ ⟨n • f.toLp⟩⟩

instance : SMul ℝ (WeightedL2Space ι w) := ⟨fun r f ↦ ⟨r • f.toLp⟩⟩

@[simp, grind =] theorem toLp_zero : (0 : WeightedL2Space ι w).toLp = 0 := rfl

@[simp, grind =] theorem toLp_add (f g : WeightedL2Space ι w) :
    (f + g).toLp = f.toLp + g.toLp := rfl

@[simp, grind =] theorem toLp_neg (f : WeightedL2Space ι w) : (-f).toLp = -f.toLp := rfl

@[simp, grind =] theorem toLp_sub (f g : WeightedL2Space ι w) :
    (f - g).toLp = f.toLp - g.toLp := rfl

@[simp, grind =] theorem toLp_smul (r : ℝ) (f : WeightedL2Space ι w) :
    (r • f).toLp = r • f.toLp := rfl

instance : AddCommGroup (WeightedL2Space ι w) :=
  Function.Injective.addCommGroup WeightedL2Space.toLp (fun _ _ h ↦ WeightedL2Space.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module ℝ (WeightedL2Space ι w) :=
  Function.Injective.module ℝ (AddMonoidHom.mk' WeightedL2Space.toLp fun _ _ ↦ rfl)
    (fun _ _ h ↦ WeightedL2Space.ext h) (fun _ _ ↦ rfl)

instance : NormedAddCommGroup (WeightedL2Space ι w) :=
  NormedAddCommGroup.induced (WeightedL2Space ι w) (lp (fun _ : ι ↦ ℝ) 2)
    (AddMonoidHom.mk' WeightedL2Space.toLp fun _ _ ↦ rfl) (fun _ _ h ↦ WeightedL2Space.ext h)

instance : NormedSpace ℝ (WeightedL2Space ι w) :=
  { (inferInstance : Module ℝ (WeightedL2Space ι w)) with
    norm_smul_le := fun r f ↦ norm_smul_le r f.toLp }

instance : Inner ℝ (WeightedL2Space ι w) := ⟨fun f g ↦ ⟪f.toLp, g.toLp⟫_ℝ⟩

instance : InnerProductSpace ℝ (WeightedL2Space ι w) where
  norm_sq_eq_re_inner f := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ) f.toLp
  conj_inner_symm f g := InnerProductSpace.conj_inner_symm (𝕜 := ℝ) f.toLp g.toLp
  add_left f₁ f₂ g := InnerProductSpace.add_left (𝕜 := ℝ) f₁.toLp f₂.toLp g.toLp
  smul_left f g r := InnerProductSpace.smul_left (𝕜 := ℝ) f.toLp g.toLp r

@[simp, grind =] theorem norm_toLp (f : WeightedL2Space ι w) : ‖f.toLp‖ = ‖f‖ := rfl

@[simp, grind =] theorem inner_toLp (f g : WeightedL2Space ι w) :
    ⟪f.toLp, g.toLp⟫_ℝ = ⟪f, g⟫_ℝ := rfl

/-- The canonical linear isometry equivalence `WeightedL2Space ι w ≃ₗᵢ[ℝ] lp (fun _ : ι ↦ ℝ) 2`. -/
@[expose] def toLpEquiv : WeightedL2Space ι w ≃ₗᵢ[ℝ] lp (fun _ : ι ↦ ℝ) 2 where
  toFun := WeightedL2Space.toLp
  invFun := WeightedL2Space.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

instance : CompleteSpace (WeightedL2Space ι w) :=
  (toLpEquiv (ι := ι) (w := w)).toIsometryEquiv.completeSpace_iff.mpr inferInstance

/-- The $i$-th weighted sequence coefficient `c(i) = w(i)^{-1/2} * toLp(i)`. -/
@[expose] def coeff (f : WeightedL2Space ι w) (i : ι) : ℝ := (Real.sqrt (w i))⁻¹ * f.toLp i

/-- Definitional unfolding of `WeightedL2Space.coeff`. -/
theorem coeff_def (f : WeightedL2Space ι w) (i : ι) :
    f.coeff i = (Real.sqrt (w i))⁻¹ * f.toLp i := rfl

@[simp, grind =] theorem coeff_zero (i : ι) : (0 : WeightedL2Space ι w).coeff i = 0 := by
  simp [coeff_def]

@[simp, grind =] theorem coeff_add (f g : WeightedL2Space ι w) (i : ι) :
    (f + g).coeff i = f.coeff i + g.coeff i := by simp [coeff_def, mul_add]

@[simp, grind =] theorem coeff_neg (f : WeightedL2Space ι w) (i : ι) :
    (-f).coeff i = -f.coeff i := by simp [coeff_def]

@[simp, grind =] theorem coeff_sub (f g : WeightedL2Space ι w) (i : ι) :
    (f - g).coeff i = f.coeff i - g.coeff i := by simp [coeff_def, mul_sub]

@[simp, grind =] theorem coeff_smul (r : ℝ) (f : WeightedL2Space ι w) (i : ι) :
    (r • f).coeff i = r * f.coeff i := by simp [coeff_def]; ring

theorem sqrt_mul_coeff {i : ι} (hwi : 0 < w i) (f : WeightedL2Space ι w) :
    Real.sqrt (w i) * f.coeff i = f.toLp i := by
  rw [coeff_def, mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hwi).ne']

theorem ext_coeff (hw : ∀ i, 0 < w i) {f g : WeightedL2Space ι w}
    (h : ∀ i, f.coeff i = g.coeff i) : f = g := by
  ext i; rw [← sqrt_mul_coeff (hw i) f, ← sqrt_mul_coeff (hw i) g, h i]

/-- Construct an element of `WeightedL2Space ι w` from `c : ι → ℝ` with
`Summable (fun i ↦ w i * c i ^ 2)`. -/
def ofCoeff (hw : ∀ i, 0 < w i) (c : ι → ℝ) (hc : Summable fun i ↦ w i * c i ^ 2) :
    WeightedL2Space ι w :=
  ⟨⟨fun i ↦ Real.sqrt (w i) * c i, by
    change Memℓp (fun i ↦ Real.sqrt (w i) * c i) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt (hw _).le] using hc⟩⟩

@[simp, grind =]
theorem coeff_ofCoeff (hw : ∀ i, 0 < w i) (c : ι → ℝ) (hc : Summable fun i ↦ w i * c i ^ 2)
    (i : ι) : (ofCoeff hw c hc).coeff i = c i := by
  change (Real.sqrt (w i))⁻¹ * (Real.sqrt (w i) * c i) = c i
  rw [inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (hw i)).ne']

theorem summable_weight_mul_sq (hw : ∀ i, 0 < w i) (f : WeightedL2Space ι w) :
    Summable fun i ↦ w i * f.coeff i ^ 2 := by
  refine (lp.summable_inner (𝕜 := ℝ) f.toLp f.toLp).congr fun i ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, ← sq, ← sqrt_mul_coeff (hw i) f, mul_pow,
    Real.sq_sqrt (hw i).le]

theorem inner_eq_tsum (hw : ∀ i, 0 < w i) (f g : WeightedL2Space ι w) :
    ⟪f, g⟫_ℝ = ∑' i, w i * f.coeff i * g.coeff i := by
  rw [← inner_toLp, lp.inner_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, ← sqrt_mul_coeff (hw i) f, ← sqrt_mul_coeff (hw i) g]
  have hsq : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i).le
  calc Real.sqrt (w i) * g.coeff i * (Real.sqrt (w i) * f.coeff i)
      = (Real.sqrt (w i) * Real.sqrt (w i)) * f.coeff i * g.coeff i := by ring
    _ = w i * f.coeff i * g.coeff i := by rw [hsq]

theorem norm_sq_eq_tsum (hw : ∀ i, 0 < w i) (f : WeightedL2Space ι w) :
    ‖f‖ ^ 2 = ∑' i, w i * f.coeff i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_tsum hw f f]; exact tsum_congr fun i ↦ by ring

theorem summable_dual_pairing (hw : ∀ i, 0 < w i) {a : ι → ℝ}
    (ha : Summable fun i ↦ a i ^ 2 / w i) (f : WeightedL2Space ι w) :
    Summable fun i ↦ a i * f.coeff i := by
  let r : WeightedL2Space ι w := ofCoeff hw (fun i ↦ a i / w i)
    (ha.congr fun i ↦ by have hwi := (hw i).ne'; field_simp [hwi])
  refine (lp.summable_inner (𝕜 := ℝ) r.toLp f.toLp).congr fun i ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, ← sqrt_mul_coeff (hw i) r, ← sqrt_mul_coeff (hw i) f,
    coeff_ofCoeff]
  have hsq : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i).le
  have hwi := (hw i).ne'
  calc Real.sqrt (w i) * f.coeff i * (Real.sqrt (w i) * (a i / w i))
      = (Real.sqrt (w i) * Real.sqrt (w i)) / w i * (a i * f.coeff i) := by ring
    _ = a i * f.coeff i := by rw [hsq, div_self hwi, one_mul]

/-- The Riesz representative `i ↦ a i / w i` in `WeightedL2Space ι w`. -/
@[expose] def rieszRep (hw : ∀ i, 0 < w i) (a : ι → ℝ) (ha : Summable fun i ↦ a i ^ 2 / w i) :
    WeightedL2Space ι w :=
  ofCoeff hw (fun i ↦ a i / w i) (ha.congr fun i ↦ by have hwi := (hw i).ne'; field_simp [hwi])

@[simp, grind =]
theorem coeff_rieszRep (hw : ∀ i, 0 < w i) (a : ι → ℝ) (ha : Summable fun i ↦ a i ^ 2 / w i)
    (i : ι) : (rieszRep hw a ha).coeff i = a i / w i := coeff_ofCoeff hw _ _ i

/-- Continuous linear functional `f ↦ ∑' i, a i * f.coeff i` on `WeightedL2Space ι w`. -/
@[expose] def functionalCLM (hw : ∀ i, 0 < w i) (a : ι → ℝ)
    (ha : Summable fun i ↦ a i ^ 2 / w i) :
    StrongDual ℝ (WeightedL2Space ι w) :=
  InnerProductSpace.toDual ℝ (WeightedL2Space ι w) (rieszRep hw a ha)

/-- Definitional unfolding of `WeightedL2Space.functionalCLM`. -/
theorem functionalCLM_def (hw : ∀ i, 0 < w i) (a : ι → ℝ) (ha : Summable fun i ↦ a i ^ 2 / w i) :
    functionalCLM hw a ha = InnerProductSpace.toDual ℝ (WeightedL2Space ι w) (rieszRep hw a ha) :=
  rfl

@[simp, grind =]
theorem functionalCLM_apply (hw : ∀ i, 0 < w i) (a : ι → ℝ) (ha : Summable fun i ↦ a i ^ 2 / w i)
    (f : WeightedL2Space ι w) : functionalCLM hw a ha f = ∑' i, a i * f.coeff i := by
  rw [functionalCLM_def, InnerProductSpace.toDual_apply_apply, inner_eq_tsum hw]
  exact tsum_congr fun i ↦ by rw [coeff_rieszRep, mul_div_cancel₀ _ (hw i).ne']

/-- Exact dual norm squared `‖functionalCLM hw a ha‖ ^ 2 = ∑' i, a i ^ 2 / w i`. -/
theorem norm_functionalCLM_sq (hw : ∀ i, 0 < w i) (a : ι → ℝ)
    (ha : Summable fun i ↦ a i ^ 2 / w i) :
    ‖functionalCLM hw a ha‖ ^ 2 = ∑' i, a i ^ 2 / w i := by
  rw [functionalCLM_def, LinearIsometryEquiv.norm_map, norm_sq_eq_tsum hw]
  exact tsum_congr fun i ↦ by rw [coeff_rieszRep]; have hwi := (hw i).ne'; field_simp [hwi]

end WeightedL2Space

/-- **Abstract Sobolev sup-norm embedding**: if `∑' i, mode i x ^ 2 / w i ≤ M ^ 2` uniformly in
`x : X` (with `M ≥ 0`), then every `f : WeightedL2Space ι w` defines a convergent pointwise
expansion bounded by `M * ‖f‖`. -/
theorem sobolev_sup_bound_of_tsum_le {ι X : Type*} {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    (mode : ι → X → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hmode : ∀ x, Summable (fun i ↦ mode i x ^ 2 / w i) ∧ ∑' i, mode i x ^ 2 / w i ≤ M ^ 2)
    (f : WeightedL2Space ι w) (x : X) :
    Summable (fun i ↦ f.coeff i * mode i x) ∧ |∑' i, f.coeff i * mode i x| ≤ M * ‖f‖ := by
  have hmode_sum := (hmode x).1
  refine ⟨(WeightedL2Space.summable_dual_pairing hw hmode_sum f).congr fun i ↦ mul_comm _ _, ?_⟩
  have htsum : ∑' i, f.coeff i * mode i x =
      WeightedL2Space.functionalCLM hw (fun i ↦ mode i x) hmode_sum f := by
    rw [WeightedL2Space.functionalCLM_apply]; exact tsum_congr fun i ↦ mul_comm _ _
  rw [htsum, ← Real.norm_eq_abs]
  have hnorm_le : ‖WeightedL2Space.functionalCLM hw (fun i ↦ mode i x) hmode_sum‖ ≤ M := by
    rw [← Real.sqrt_sq (norm_nonneg _), WeightedL2Space.norm_functionalCLM_sq, ← Real.sqrt_sq hM]
    exact Real.sqrt_le_sqrt (hmode x).2
  exact (ContinuousLinearMap.le_opNorm _ f).trans
    (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg f))

/-- **Modewise Sobolev sup-norm embedding**: if `|mode i x| ≤ B i` and `∑' i, B i ^ 2 / w i < ∞`,
then every `f : WeightedL2Space ι w` defines a convergent pointwise expansion bounded by
`√(∑' i, B i ^ 2 / w i) * ‖f‖`. -/
theorem sobolev_sup_bound {ι X : Type*} {w B : ι → ℝ} (hw : ∀ i, 0 < w i)
    (mode : ι → X → ℝ) (hmode : ∀ i x, |mode i x| ≤ B i) (hsum : Summable fun i ↦ B i ^ 2 / w i)
    (f : WeightedL2Space ι w) (x : X) :
    Summable (fun i ↦ f.coeff i * mode i x) ∧
      |∑' i, f.coeff i * mode i x| ≤ Real.sqrt (∑' i, B i ^ 2 / w i) * ‖f‖ := by
  have htsum_nn : 0 ≤ ∑' i, B i ^ 2 / w i :=
    tsum_nonneg fun i ↦ div_nonneg (sq_nonneg _) (hw i).le
  refine sobolev_sup_bound_of_tsum_le hw mode (Real.sqrt_nonneg _) (fun y ↦ ?_) f x
  have hsq : ∀ i, mode i y ^ 2 ≤ B i ^ 2 := fun i ↦ by
    rw [← sq_abs (mode i y)]; exact pow_le_pow_left₀ (abs_nonneg _) (hmode i y) 2
  have hmode_sum : Summable fun i ↦ mode i y ^ 2 / w i :=
    hsum.of_nonneg_of_le (fun i ↦ div_nonneg (sq_nonneg _) (hw i).le) fun i ↦
      div_le_div_of_nonneg_right (hsq i) (hw i).le
  refine ⟨hmode_sum, ?_⟩
  rw [Real.sq_sqrt htsum_nn]
  exact hmode_sum.tsum_le_tsum (fun i ↦ div_le_div_of_nonneg_right (hsq i) (hw i).le) hsum

/-- **Weyl-law Sobolev embedding ($r > d / 2$)**: for $d > 0$, $r > d / 2$, eigenvalues satisfying
a Weyl lower bound $\mu_k \ge c_0 (1 + k)^{2 / d}$ ($c_0 > 0$), and uniformly bounded modes
$|\mathrm{mode}_k(x)| \le B$ ($B \ge 0$), there exists $C > 0$ such that
$|\sum_k f_k \mathrm{mode}_k(x)| \le C \|f\|_{w_r}$ for $w_r(k) = (1 + \mu_k)^r$. -/
theorem exists_weyl_sobolev_sup_bound_of_gt_half_dim {X : Type*} {d r c₀ B : ℝ}
    (hd : 0 < d) (hr : d / 2 < r) (hc₀ : 0 < c₀) (hB : 0 ≤ B)
    (μ : ℕ → ℝ) (hμ : ∀ k : ℕ, c₀ * (1 + (k : ℝ)) ^ (2 / d) ≤ μ k)
    (mode : ℕ → X → ℝ) (hmode : ∀ k x, |mode k x| ≤ B) :
    ∃ C > 0, ∀ (f : WeightedL2Space ℕ (fun k ↦ (1 + μ k) ^ r)) (x : X),
      |∑' k, f.coeff k * mode k x| ≤ C * ‖f‖ := by
  let w : ℕ → ℝ := fun k ↦ (1 + μ k) ^ r
  have hr0 : 0 < r := by linarith
  have hμ_pos : ∀ k : ℕ, 0 < c₀ * (1 + (k : ℝ)) ^ (2 / d) := fun k ↦ by positivity
  have h1μ_pos : ∀ k : ℕ, 0 < 1 + μ k := fun k ↦ by linarith [hμ k, hμ_pos k]
  have hw : ∀ k : ℕ, 0 < w k := fun k ↦ Real.rpow_pos_of_pos (h1μ_pos k) r
  have hw_ge : ∀ k : ℕ, c₀ ^ r * (1 + (k : ℝ)) ^ (2 * r / d) ≤ w k := fun k ↦ by
    dsimp only [w]
    calc c₀ ^ r * (1 + (k : ℝ)) ^ (2 * r / d)
        = c₀ ^ r * ((1 + (k : ℝ)) ^ (2 / d)) ^ r := by
            rw [← Real.rpow_mul (by positivity), div_mul_eq_mul_div]
      _ = (c₀ * (1 + (k : ℝ)) ^ (2 / d)) ^ r := (Real.mul_rpow hc₀.le (by positivity)).symm
      _ ≤ (1 + μ k) ^ r := Real.rpow_le_rpow (hμ_pos k).le (by linarith [hμ k]) hr0.le
  have hgt : (1 : ℝ) < 2 * r / d := by rw [one_lt_div hd]; linarith
  have hp : Summable fun k : ℕ ↦ (1 + (k : ℝ)) ^ (-(2 * r / d)) := by
    refine ((Real.summable_nat_rpow_inv.mpr hgt).comp_injective Nat.succ_injective).congr
      fun k ↦ by
        rw [Function.comp_apply, Real.rpow_neg (by positivity), Nat.cast_succ, add_comm (k : ℝ) 1]
  have hdom : Summable fun k : ℕ ↦ B ^ 2 / c₀ ^ r * (1 + (k : ℝ)) ^ (-(2 * r / d)) :=
    hp.mul_left (B ^ 2 / c₀ ^ r)
  have hpt : ∀ (x : X) (k : ℕ),
      mode k x ^ 2 / w k ≤ B ^ 2 / c₀ ^ r * (1 + (k : ℝ)) ^ (-(2 * r / d)) := fun x k ↦ by
    have hsq : mode k x ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (mode k x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hmode k x) 2
    have hbase : 0 < c₀ ^ r * (1 + (k : ℝ)) ^ (2 * r / d) := by positivity
    calc mode k x ^ 2 / w k
        ≤ B ^ 2 / (c₀ ^ r * (1 + (k : ℝ)) ^ (2 * r / d)) :=
          div_le_div₀ (sq_nonneg B) hsq hbase (hw_ge k)
      _ = B ^ 2 / c₀ ^ r * (1 + (k : ℝ)) ^ (-(2 * r / d)) := by
          rw [Real.rpow_neg (by positivity), div_mul_eq_div_div, div_eq_mul_inv]
  let S : ℝ := ∑' k : ℕ, (1 + (k : ℝ)) ^ (-(2 * r / d))
  have hS : 0 ≤ S := tsum_nonneg fun k ↦ by positivity
  let M : ℝ := B * Real.sqrt (S / c₀ ^ r)
  have hM : 0 ≤ M := mul_nonneg hB (Real.sqrt_nonneg _)
  let C : ℝ := M + 1
  have hC : 0 < C := by linarith
  refine ⟨C, hC, fun f x ↦ (sobolev_sup_bound_of_tsum_le hw mode hC.le (fun y ↦ ?_) f x).2⟩
  have hmode_sum : Summable fun k ↦ mode k y ^ 2 / w k :=
    hdom.of_nonneg_of_le (fun k ↦ div_nonneg (sq_nonneg _) (hw k).le) (hpt y)
  refine ⟨hmode_sum, (hmode_sum.tsum_le_tsum (hpt y) hdom).trans ?_⟩
  rw [tsum_mul_left]
  have hMsq : B ^ 2 / c₀ ^ r * S = M ^ 2 := by
    dsimp only [M]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hS (by positivity)), div_mul_eq_mul_div,
      mul_div_assoc]
  rw [hMsq]
  nlinarith

/-- **Compact-quotient Sobolev embedding ($r > d / 2$)**: for modes satisfying
$|\mathrm{mode}_k(x)| \le C_0 (1 + k)^{(d - 1) / 2}$ and weights $w_k = (1 + k)^{2 r}$ with
$r > d / 2$, there exists $C > 0$ such that $|\sum_k f_k \mathrm{mode}_k(x)| < C \|f\|_{W^r}$ for
every nonzero $f$ and every $x \in X$. -/
theorem exists_sobolev_sup_bound_of_gt_half_dim {X : Type*} {d : ℕ} {r C₀ : ℝ}
    (hr : (d : ℝ) / 2 < r) (mode : ℕ → X → ℝ)
    (hmode : ∀ k x, |mode k x| ≤ C₀ * (1 + (k : ℝ)) ^ (((d : ℝ) - 1) / 2)) :
    ∃ C > 0, ∀ (f : WeightedL2Space ℕ (fun k ↦ (1 + (k : ℝ)) ^ (2 * r))) (x : X),
      |∑' k, f.coeff k * mode k x| ≤ C * ‖f‖ ∧
        (f ≠ 0 → |∑' k, f.coeff k * mode k x| < C * ‖f‖) := by
  let w : ℕ → ℝ := fun k ↦ (1 + (k : ℝ)) ^ (2 * r)
  let B : ℕ → ℝ := fun k ↦ C₀ * (1 + (k : ℝ)) ^ (((d : ℝ) - 1) / 2)
  have hw : ∀ k, 0 < w k := fun k ↦ Real.rpow_pos_of_pos (by positivity) _
  have hsum : Summable fun k ↦ B k ^ 2 / w k := by
    have hgt : (1 : ℝ) < 2 * r - (d : ℝ) + 1 := by linarith
    have hp : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(2 * r - (d : ℝ) + 1)) := by
      refine ((Real.summable_nat_rpow_inv.mpr hgt).comp_injective Nat.succ_injective).congr
        fun k ↦ by rw [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg _)]
    refine (hp.mul_left (C₀ ^ 2)).congr fun k ↦ ?_
    dsimp only [B, w]
    rw [mul_pow, ← Real.rpow_natCast ((1 + (k : ℝ)) ^ (((d : ℝ) - 1) / 2)) 2,
      ← Real.rpow_mul (by positivity), Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
      mul_div_assoc, ← Real.rpow_sub (by positivity), Nat.cast_add, Nat.cast_one,
      add_comm (k : ℝ) 1]
    congr 2; ring
  let C : ℝ := Real.sqrt (∑' k, B k ^ 2 / w k) + 1
  refine ⟨C, by positivity, fun f x ↦ ?_⟩
  have hb := (sobolev_sup_bound hw mode hmode hsum f x).2
  refine ⟨hb.trans (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (norm_nonneg f)),
    fun hf ↦ lt_of_le_of_lt hb (mul_lt_mul_of_pos_right (by dsimp only [C]; linarith)
      (norm_pos_iff.mpr hf))⟩

end WeightedL2

end PaperLib.Representation

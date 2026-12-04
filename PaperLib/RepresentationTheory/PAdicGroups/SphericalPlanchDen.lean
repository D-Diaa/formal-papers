module

public import PaperLib.RepresentationTheory.PAdicGroups.UnramifiedBesselEq
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spherical-Variety Macdonald-Plancherel Density and Schur-Cauchy Reconstruction

This module formalizes the unramified spherical harmonic analysis of Sakellaridis
(*Amer. J. Math.* 135 (2013), Theorem 1.2.1 and *Duke Math. J.* 162 (2013), Theorem 1.2.1) and
Sakellaridis-Venkatesh (*Asterisque* 396 (2017), Theorem 16.3.2) for the strongly tempered unitary
Gan-Gross-Prasad spherical pair $(G_v, H_v) = (\mathrm{U}_{n+1} \times \mathrm{U}_n,
\mathrm{diag}(\mathrm{U}_n))$ over concrete algebraic and analytic carriers:

1. **Gindikin-Karpelevich $c$-function and Macdonald Plancherel kernel ($2 \le q_v$)**:
   Positive and off-diagonal root pair sets, regular Satake tuples $\alpha : \mathrm{Fin}\, m \to
   K^\times$, the positive-root Vandermonde product $\Delta(\alpha)$ and descending Vandermonde
   matrix determinant identity $\det V(\alpha) = \Delta(\alpha)$, the unit-guarded
   Gindikin-Karpelevich $c$-function $c_v(\alpha, q_v)$, and the symmetric Macdonald Plancherel
   kernel $\mu_{\mathrm{Mac}}(\alpha, q_v)$ together with its $\mathfrak{S}_m$-Weyl invariance,
   automatic non-polarity on unitary Satake parameters for $2 \le q_v$, reality, and strict
   positivity on regular unitary parameters.
2. **Schur polynomials and dual-group Schur-Cauchy summation**:
   Weyl alternant matrices and Schur polynomials $s_\lambda(\alpha)$, trivial-weight normalization
   $s_0(\alpha) = 1$, Weyl permutation invariance, homogeneous central scaling, rank-two complete
   homogeneous character evaluation $s_{(k, 0)}(\alpha_0, \alpha_1) = h_k(\alpha_0, \alpha_1)$,
   convergent rank-one and rank-$(2, 1)$ Schur-Cauchy generating series, and the dual-group
   Rankin-Selberg Euler weight $\mathcal{L}(\alpha, \beta, t)$.
3. **Strongly tempered Gan-Gross-Prasad $L^2(H_v \backslash G_v)$ spherical Plancherel density**:
   Unramified Satake pairs $P = (\alpha, \beta, q_v^{1/2})$, exact cancellation of deformed
   adjoint $L(1, \mathrm{Ad})$ denominators when multiplying Macdonald's Plancherel kernel against
   the normalized spherical Bessel spectral ratio, the unitary Weyl discriminant identity
   $D(\alpha) = |\Delta(\alpha)|^2$, strict positivity on regular unitary parameters, and Bochner
   $L^2$-Plancherel pairing positivity and $\sigma$-finite density uniqueness.
4. **Closed ground realizations at $q_v = 4$ and hypothesis-sharpness counterexamples**:
   Closed rational and unitary ground evaluations in ranks $(2, 1)$ and $(3, 2)$ at $q_v = 4$,
   degenerate $q_v = 1$ Macdonald collapse, non-tempered Cauchy divergence at $t \alpha \beta = 1$,
   singular Satake root wall vanishing, and characteristic-two Weyl group order collapse.
-/

@[expose] public section

namespace RepresentationTheory.PAdicGroups.SphericalPlanchDen

open scoped BigOperators Matrix

/-! ### Positive and off-diagonal root index sets, Vandermonde alternants, and Macdonald kernel -/

/-- The finite set of positive root index pairs $\{(i, j) \in \mathrm{Fin}\, m \times
\mathrm{Fin}\, m \mid i < j\}$ for the type-$A_{m-1}$ root system. -/
def posRootPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)

/-- Membership in `posRootPairs m` is equivalent to strict order `p.1 < p.2`. -/
@[scoped simp]
theorem mem_posRootPairs_iff {m : ℕ} {p : Fin m × Fin m} :
    p ∈ posRootPairs m ↔ p.1 < p.2 := by
  simp [posRootPairs]

/-- The finite set of off-diagonal root index pairs $\{(i, j) \in \mathrm{Fin}\, m \times
\mathrm{Fin}\, m \mid i \ne j\}$ for the type-$A_{m-1}$ root system. -/
def offDiagPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2)

/-- Membership in `offDiagPairs m` is equivalent to `p.1 ≠ p.2`. -/
@[scoped simp]
theorem mem_offDiagPairs_iff {m : ℕ} {p : Fin m × Fin m} :
    p ∈ offDiagPairs m ↔ p.1 ≠ p.2 := by
  simp [offDiagPairs]

/-- A Satake tuple $\alpha : \mathrm{Fin}\, m \to K^\times$ is regular if its underlying field
coordinates $i \mapsto (\alpha_i : K)$ are pairwise distinct. -/
def IsRegularSatake {K : Type*} [Field K] {m : ℕ} (α : Fin m → Kˣ) : Prop :=
  Function.Injective (fun i : Fin m => (α i : K))

/-- Permuting a regular Satake tuple by any Weyl permutation $\sigma \in \mathfrak{S}_m$ preserves
regularity. -/
theorem isRegularSatake_comp_perm {K : Type*} [Field K] {m : ℕ} {α : Fin m → Kˣ}
    (hreg : IsRegularSatake α) (σ : Equiv.Perm (Fin m)) :
    IsRegularSatake (α ∘ σ) :=
  hreg.comp σ.injective

/-- The full off-diagonal root-difference product
$D(\alpha) = \prod_{i \ne j} (1 - \alpha_i \alpha_j^{-1})$. -/
def rootDiffProd {K : Type*} [Field K] {m : ℕ} (α : Fin m → Kˣ) : K :=
  ∏ p ∈ offDiagPairs m, (1 - (α p.1 : K) * (((α p.2)⁻¹ : Kˣ) : K))

/-- The positive-root Vandermonde product $\Delta(\alpha) = \prod_{i < j} (\alpha_i - \alpha_j)$. -/
def vandermondeProd {K : Type*} [Field K] {m : ℕ} (α : Fin m → Kˣ) : K :=
  ∏ p ∈ posRootPairs m, ((α p.1 : K) - (α p.2 : K))

/-- On any regular Satake tuple, every positive-root difference is nonzero, so the Vandermonde
product $\Delta(\alpha)$ is nonzero. -/
theorem vandermondeProd_ne_zero {K : Type*} [Field K] {m : ℕ} {α : Fin m → Kˣ}
    (hreg : IsRegularSatake α) :
    vandermondeProd α ≠ 0 := by
  rw [vandermondeProd, Finset.prod_ne_zero_iff]
  intro p hp
  rw [mem_posRootPairs_iff] at hp
  exact sub_ne_zero.mpr (fun heq => hp.ne (hreg heq))

/-- The invertible Vandermonde unit $\Delta(\alpha) \in K^\times$ attached to a regular Satake
tuple $\alpha$. -/
noncomputable def vandermondeUnit {K : Type*} [Field K] {m : ℕ} (α : Fin m → Kˣ)
    (hreg : IsRegularSatake α) : Kˣ :=
  Units.mk0 (vandermondeProd α) (vandermondeProd_ne_zero hreg)

/-- The descending Vandermonde matrix $V(\alpha)_{i, j} = \alpha_i^{m - 1 - j}$, expressed cleanly
without natural-number subtraction via the order-reversing involution `Fin.rev`. -/
def vandermondeMat {K : Type*} [Field K] {m : ℕ} (α : Fin m → Kˣ) :
    Matrix (Fin m) (Fin m) K :=
  Matrix.of (fun i j : Fin m => (α i : K) ^ (j.rev : ℕ))

private theorem prod_iot_eq_posRootPairs {M : Type*} [CommMonoid M] {m : ℕ}
    (f : Fin m → Fin m → M) :
    (∏ i : Fin m, ∏ j ∈ Finset.Ioi i, f i j) =
      ∏ p ∈ posRootPairs m, f p.1 p.2 := by
  rw [posRootPairs, Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hflt : Finset.univ.filter (fun j : Fin m => i < j) = Finset.Ioi i := by
    ext j
    simp
  rw [← Finset.prod_filter, hflt]

/-- The determinant of the descending Vandermonde matrix $V(\alpha)$ coincides with the
positive-root Vandermonde product $\Delta(\alpha) = \prod_{i < j} (\alpha_i - \alpha_j)$. -/
theorem vandermondeMat_det_eq {K : Type*} [Field K] {m : ℕ} (α : Fin m → Kˣ) :
    (vandermondeMat α).det = vandermondeProd α := by
  have hsub :
      vandermondeMat α =
        (Matrix.vandermonde (fun i : Fin m => (α i.rev : K))).submatrix
          Fin.revPerm Fin.revPerm := by
    ext i j
    simp [vandermondeMat, Matrix.vandermonde]
  rw [hsub, Matrix.det_submatrix_equiv_self Fin.revPerm]
  rw [Matrix.det_vandermonde, prod_iot_eq_posRootPairs, vandermondeProd]
  refine Finset.prod_nbij (fun p : Fin m × Fin m => (p.2.rev, p.1.rev)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_posRootPairs_iff] at hp ⊢
    exact Fin.rev_lt_rev.mpr hp
  · intro p₁ _ p₂ _ heq
    have h1 : p₁.2.rev = p₂.2.rev := (Prod.mk.inj heq).1
    have h2 : p₁.1.rev = p₂.1.rev := (Prod.mk.inj heq).2
    exact Prod.ext (Fin.rev_injective h2) (Fin.rev_injective h1)
  · intro q hq
    rw [Finset.mem_coe, mem_posRootPairs_iff] at hq
    refine ⟨(q.2.rev, q.1.rev), ?_, ?_⟩
    · rw [Finset.mem_coe, mem_posRootPairs_iff]
      exact Fin.rev_lt_rev.mpr hq
    · simp
  · intro _ _
    rfl

/-- Permuting a Satake tuple $\alpha$ by $\sigma \in \mathfrak{S}_m$ multiplies the descending
Vandermonde determinant by $\mathrm{sgn}(\sigma)$. -/
theorem vandermondeMat_perm_det {K : Type*} [Field K] {m : ℕ} (α : Fin m → Kˣ)
    (σ : Equiv.Perm (Fin m)) :
    (vandermondeMat (α ∘ σ)).det = Equiv.Perm.sign σ • (vandermondeMat α).det := by
  have hperm : vandermondeMat (α ∘ σ) = (vandermondeMat α).submatrix σ id := by
    ext i j
    rfl
  rw [hperm, Matrix.det_permute, Units.smul_def, zsmul_eq_mul]

/-- The deformed $q_v^{-1}$-root product
$D_{q_v}(\alpha) = \prod_{i \ne j} (1 - q_v^{-1} \alpha_i \alpha_j^{-1})$. -/
def deformedRootProd {K : Type*} [Field K] {m : ℕ} (α : Fin m → Kˣ) (qv : Kˣ) : K :=
  ∏ p ∈ offDiagPairs m, (1 - ((qv⁻¹ : Kˣ) : K) * (α p.1 : K) * (((α p.2)⁻¹ : Kˣ) : K))

/-- A pair $(\alpha, q_v)$ lies in the non-polar Macdonald locus if every off-diagonal deformed
factor $1 - q_v^{-1} \alpha_i \alpha_j^{-1}$ is nonzero. -/
def IsNonpolarRoot {K : Type*} [Field K] {m : ℕ} (α : Fin m → Kˣ) (qv : Kˣ) : Prop :=
  ∀ i j : Fin m, i ≠ j → 1 - ((qv⁻¹ : Kˣ) : K) * (α i : K) * (((α j)⁻¹ : Kˣ) : K) ≠ 0

/-- The non-polar Macdonald root condition is invariant under Weyl permutations
$\sigma \in \mathfrak{S}_m$. -/
theorem isNonpolarRoot_comp_perm {K : Type*} [Field K] {m : ℕ} {α : Fin m → Kˣ} {qv : Kˣ}
    (hnp : IsNonpolarRoot α qv) (σ : Equiv.Perm (Fin m)) :
    IsNonpolarRoot (α ∘ σ) qv := by
  intro i j hij
  exact hnp (σ i) (σ j) (fun h => hij (σ.injective h))

/-- The unramified Gindikin-Karpelevich $c$-function
$c_v(\alpha, q_v) = \prod_{i < j} (1 - q_v^{-1} \alpha_i \alpha_j^{-1})
(1 - \alpha_i \alpha_j^{-1})^{-1}$ on a regular Satake tuple, guarded via `Units.mk0`. -/
noncomputable def gindikinCFunc {K : Type*} [Field K] {m : ℕ} (α : Fin m → Kˣ) (qv : Kˣ)
    (hreg : IsRegularSatake α) : K :=
  ∏ p ∈ posRootPairs m,
    if hp : p.1 < p.2 then
      (1 - ((qv⁻¹ : Kˣ) : K) * (α p.1 : K) * (((α p.2)⁻¹ : Kˣ) : K)) *
        (((Units.mk0 (1 - (α p.1 : K) * (((α p.2)⁻¹ : Kˣ) : K))
          (by
            intro hzero
            have h1 : (α p.1 : K) * (((α p.2)⁻¹ : Kˣ) : K) = 1 := (sub_eq_zero.mp hzero).symm
            have h2 : (α p.1 : K) = (α p.2 : K) := by
              calc
                (α p.1 : K) = (α p.1 : K) * (((α p.2)⁻¹ : Kˣ) : K) * (α p.2 : K) := by
                  rw [mul_assoc, Units.inv_mul, mul_one]
                _ = (α p.2 : K) := by rw [h1, one_mul]
            exact hp.ne (hreg h2)))⁻¹ : Kˣ) : K)
    else 1

/-- The symmetric Macdonald Plancherel kernel
$\mu_{\mathrm{Mac}}(\alpha, q_v) = \prod_{i < j}
\frac{(1 - \alpha_i \alpha_j^{-1})(1 - \alpha_j \alpha_i^{-1})}
{(1 - q_v^{-1} \alpha_i \alpha_j^{-1})(1 - q_v^{-1} \alpha_j \alpha_i^{-1})}$ on the non-polar
Macdonald locus, guarded via `Units.mk0`. -/
noncomputable def macdonaldKernel {K : Type*} [Field K] {m : ℕ} (α : Fin m → Kˣ) (qv : Kˣ)
    (hnp : IsNonpolarRoot α qv) : K :=
  ∏ p ∈ posRootPairs m,
    if hp : p.1 < p.2 then
      (1 - (α p.1 : K) * (((α p.2)⁻¹ : Kˣ) : K)) *
        (1 - (α p.2 : K) * (((α p.1)⁻¹ : Kˣ) : K)) *
        (((Units.mk0
          ((1 - ((qv⁻¹ : Kˣ) : K) * (α p.1 : K) * (((α p.2)⁻¹ : Kˣ) : K)) *
            (1 - ((qv⁻¹ : Kˣ) : K) * (α p.2 : K) * (((α p.1)⁻¹ : Kˣ) : K)))
          (mul_ne_zero (hnp p.1 p.2 hp.ne) (hnp p.2 p.1 hp.ne.symm)))⁻¹ : Kˣ) : K)
    else 1

private theorem prod_offDiagPairs_split {M : Type*} [CommMonoid M] {m : ℕ}
    (g : Fin m × Fin m → M) :
    (∏ p ∈ offDiagPairs m, g p) = ∏ p ∈ posRootPairs m, (g p * g p.swap) := by
  have hunion : offDiagPairs m =
      posRootPairs m ∪ (posRootPairs m).map ⟨Prod.swap, Prod.swap_injective⟩ := by
    ext ⟨i, j⟩
    simp only [mem_offDiagPairs_iff, Finset.mem_union, mem_posRootPairs_iff, Finset.mem_map]
    refine ⟨fun hij => ?_, ?_⟩
    · rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact Or.inl hlt
      · exact (hij rfl).elim
      · exact Or.inr ⟨(j, i), hgt, rfl⟩
    · rintro (hlt | ⟨⟨a, b⟩, hab, heq⟩)
      · exact hlt.ne
      · rw [← (Prod.mk.inj heq).1, ← (Prod.mk.inj heq).2]
        exact hab.ne'
  have hdisj : Disjoint (posRootPairs m)
      ((posRootPairs m).map ⟨Prod.swap, Prod.swap_injective⟩) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    rw [mem_posRootPairs_iff] at h1
    simp only [Finset.mem_map, mem_posRootPairs_iff] at h2
    rcases h2 with ⟨⟨a, b⟩, hab, heq⟩
    rw [(Prod.mk.inj heq).1, (Prod.mk.inj heq).2] at hab
    exact lt_asymm h1 hab
  rw [hunion, Finset.prod_union hdisj, Finset.prod_map, ← Finset.prod_mul_distrib]
  rfl

/-- On the non-polar Macdonald locus, $D_{q_v}(\alpha) \ne 0$ and the Macdonald Plancherel kernel
equals the full off-diagonal ratio $D(\alpha) \cdot D_{q_v}(\alpha)^{-1}$. -/
theorem macdonaldKernel_eq_offDiag {K : Type*} [Field K] {m : ℕ} (α : Fin m → Kˣ) (qv : Kˣ)
    (hnp : IsNonpolarRoot α qv) :
    macdonaldKernel α qv hnp =
      rootDiffProd α *
        (((Units.mk0 (deformedRootProd α qv)
          (Finset.prod_ne_zero_iff.mpr
            (fun p hp => hnp p.1 p.2 (mem_offDiagPairs_iff.mp hp))))⁻¹ : Kˣ) : K) := by
  have hkern : macdonaldKernel α qv hnp =
      (∏ p ∈ posRootPairs m, (1 - (α p.1 : K) * (((α p.2)⁻¹ : Kˣ) : K)) *
        (1 - (α p.2 : K) * (((α p.1)⁻¹ : Kˣ) : K))) *
      (∏ p ∈ posRootPairs m,
        ((1 - ((qv⁻¹ : Kˣ) : K) * (α p.1 : K) * (((α p.2)⁻¹ : Kˣ) : K)) *
          (1 - ((qv⁻¹ : Kˣ) : K) * (α p.2 : K) * (((α p.1)⁻¹ : Kˣ) : K)))⁻¹) := by
    rw [macdonaldKernel, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    rw [mem_posRootPairs_iff] at hp
    simp [hp]
  rw [hkern, rootDiffProd, prod_offDiagPairs_split]
  congr 1
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0, deformedRootProd, prod_offDiagPairs_split,
    Finset.prod_inv_distrib]
  rfl

private theorem offDiag_prod_comp_perm {K₀ M : Type*} [CommMonoid M] {m : ℕ}
    (g : K₀ → K₀ → M) (α : Fin m → K₀) (σ : Equiv.Perm (Fin m)) :
    (∏ p ∈ offDiagPairs m, g (α (σ p.1)) (α (σ p.2))) =
      ∏ p ∈ offDiagPairs m, g (α p.1) (α p.2) := by
  refine Finset.prod_nbij (fun p : Fin m × Fin m => (σ p.1, σ p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_offDiagPairs_iff] at hp ⊢
    exact fun h => hp (σ.injective h)
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (σ.injective (Prod.mk.inj heq).1) (σ.injective (Prod.mk.inj heq).2)
  · intro q hq
    rw [Finset.mem_coe, mem_offDiagPairs_iff] at hq
    refine ⟨(σ.symm q.1, σ.symm q.2), ?_, ?_⟩
    · rw [Finset.mem_coe, mem_offDiagPairs_iff]
      exact fun h => hq (σ.symm.injective h)
    · simp
  · intro _ _
    rfl

/-- Full symmetric Weyl group invariance of the Macdonald Plancherel kernel:
$\mu_{\mathrm{Mac}}(\alpha \circ \sigma, q_v) = \mu_{\mathrm{Mac}}(\alpha, q_v)$ for all
$\sigma \in \mathfrak{S}_m$. -/
theorem macdonaldKernel_comp_perm {K : Type*} [Field K] {m : ℕ} (α : Fin m → Kˣ) (qv : Kˣ)
    (hnp : IsNonpolarRoot α qv) (σ : Equiv.Perm (Fin m)) :
    macdonaldKernel (α ∘ σ) qv (isNonpolarRoot_comp_perm hnp σ) =
      macdonaldKernel α qv hnp := by
  rw [macdonaldKernel_eq_offDiag, macdonaldKernel_eq_offDiag]
  have h1 : rootDiffProd (α ∘ σ) = rootDiffProd α :=
    offDiag_prod_comp_perm (fun u v : Kˣ => 1 - (u : K) * ((v⁻¹ : Kˣ) : K)) α σ
  have h2 : deformedRootProd (α ∘ σ) qv = deformedRootProd α qv :=
    offDiag_prod_comp_perm
      (fun u v : Kˣ => 1 - ((qv⁻¹ : Kˣ) : K) * (u : K) * ((v⁻¹ : Kˣ) : K)) α σ
  change rootDiffProd (α ∘ σ) * (deformedRootProd (α ∘ σ) qv)⁻¹ =
    rootDiffProd α * (deformedRootProd α qv)⁻¹
  rw [h1, h2]

/-- A complex Satake tuple $\alpha : \mathrm{Fin}\, m \to \mathbb{C}^\times$ is unitary (tempered)
if $\|\alpha_i\| = 1$ for every coordinate $i$. -/
def IsUnitarySatake {m : ℕ} (α : Fin m → ℂˣ) : Prop :=
  ∀ i : Fin m, ‖(α i : ℂ)‖ = 1

private theorem complex_unit_inv_eq_conj {u : ℂˣ} (hu : ‖(u : ℂ)‖ = 1) :
    ((u : ℂ))⁻¹ = (starRingEnd ℂ) (u : ℂ) := by
  apply mul_left_cancel₀ u.ne_zero
  rw [mul_inv_cancel₀ u.ne_zero]
  have hnsq : Complex.normSq (u : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hu, one_pow]
  rw [Complex.mul_conj, hnsq, Complex.ofReal_one]

/-- Every unitary Satake tuple $\alpha : \mathrm{Fin}\, m \to \mathbb{C}^\times$ automatically
satisfies the non-polar Macdonald root condition for any real residue parameter $q_v \in
\mathbb{C}^\times$ with $\mathrm{Im}(q_v) = 0$ and $2 \le \mathrm{Re}(q_v)$. -/
theorem isNonpolarRoot_of_unitary {m : ℕ} {α : Fin m → ℂˣ} (hu : IsUnitarySatake α)
    {qv : ℂˣ} (hq_im : (qv : ℂ).im = 0) (hq_re : 2 ≤ (qv : ℂ).re) :
    IsNonpolarRoot α qv := by
  intro i j _ hzero
  have h1 : ((qv⁻¹ : ℂˣ) : ℂ) * (α i : ℂ) * (((α j)⁻¹ : ℂˣ) : ℂ) = 1 :=
    (sub_eq_zero.mp hzero).symm
  have hnorm := congrArg norm h1
  have hqv_eq : (qv : ℂ) = ((qv : ℂ).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hq_im]
  have hq_pos : 0 < (qv : ℂ).re := by linarith
  have hq_norm : ‖(qv : ℂ)‖ = (qv : ℂ).re := by
    conv_lhs => rw [hqv_eq]
    rw [Complex.norm_real, Real.norm_of_nonneg hq_pos.le]
  simp only [Units.val_inv_eq_inv_val, norm_mul, norm_inv, hq_norm, hu i, hu j, inv_one,
    mul_one, norm_one] at hnorm
  have hlt : ((qv : ℂ).re)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  linarith

private theorem macdonald_unitary_real_prod {m : ℕ} {α : Fin m → ℂˣ} (hu : IsUnitarySatake α)
    {qv : ℂˣ} (hq_im : (qv : ℂ).im = 0) (hq_re : 2 ≤ (qv : ℂ).re) :
    macdonaldKernel α qv (isNonpolarRoot_of_unitary hu hq_im hq_re) =
      ((∏ p ∈ posRootPairs m,
        Complex.normSq (1 - (α p.1 : ℂ) * ((α p.2 : ℂ))⁻¹) *
          (Complex.normSq (1 - (qv : ℂ)⁻¹ * (α p.1 : ℂ) *
            ((α p.2 : ℂ))⁻¹))⁻¹ : ℝ) : ℂ) := by
  have hqv_real : (qv : ℂ) = ((qv : ℂ).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hq_im]
  have hqinv_conj : (starRingEnd ℂ) ((qv : ℂ)⁻¹) = (qv : ℂ)⁻¹ := by
    rw [map_inv₀]
    conv_lhs => rw [hqv_real]
    rw [Complex.conj_ofReal, ← hqv_real]
  rw [macdonaldKernel, Complex.ofReal_prod]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  rw [mem_posRootPairs_iff] at hp
  simp only [hp, ↓reduceDIte, Units.val_inv_eq_inv_val, Units.val_mk0, Complex.ofReal_mul,
    Complex.ofReal_inv]
  have hconj_ratio :
      (α p.2 : ℂ) * ((α p.1 : ℂ))⁻¹ =
        (starRingEnd ℂ) ((α p.1 : ℂ) * ((α p.2 : ℂ))⁻¹) := by
    rw [complex_unit_inv_eq_conj (hu p.1), complex_unit_inv_eq_conj (hu p.2)]
    rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  have hnum :
      (1 - (α p.1 : ℂ) * ((α p.2 : ℂ))⁻¹) *
        (1 - (α p.2 : ℂ) * ((α p.1 : ℂ))⁻¹) =
        (Complex.normSq (1 - (α p.1 : ℂ) * ((α p.2 : ℂ))⁻¹) : ℂ) := by
    rw [hconj_ratio, ← Complex.mul_conj]
    simp [map_sub, map_one]
  have hden :
      (1 - (qv : ℂ)⁻¹ * (α p.1 : ℂ) * ((α p.2 : ℂ))⁻¹) *
        (1 - (qv : ℂ)⁻¹ * (α p.2 : ℂ) * ((α p.1 : ℂ))⁻¹) =
        (Complex.normSq (1 - (qv : ℂ)⁻¹ * (α p.1 : ℂ) * ((α p.2 : ℂ))⁻¹) : ℂ) := by
    calc
      (1 - (qv : ℂ)⁻¹ * (α p.1 : ℂ) * ((α p.2 : ℂ))⁻¹) *
          (1 - (qv : ℂ)⁻¹ * (α p.2 : ℂ) * ((α p.1 : ℂ))⁻¹) =
        (1 - (qv : ℂ)⁻¹ * ((α p.1 : ℂ) * ((α p.2 : ℂ))⁻¹)) *
          (starRingEnd ℂ) (1 - (qv : ℂ)⁻¹ * ((α p.1 : ℂ) * ((α p.2 : ℂ))⁻¹)) := by
        rw [map_sub, map_one, map_mul, hqinv_conj, ← hconj_ratio]
        ring
      _ = (Complex.normSq (1 - (qv : ℂ)⁻¹ * (α p.1 : ℂ) * ((α p.2 : ℂ))⁻¹) : ℂ) := by
        rw [← mul_assoc, Complex.mul_conj]
  rw [hnum, hden]

/-- On any unitary Satake tuple and real residue parameter $2 \le q_v$, the Macdonald Plancherel
kernel is real-valued ($\mathrm{Im}(\mu_{\mathrm{Mac}}(\alpha, q_v)) = 0$). -/
theorem macdonaldKernel_im_zero {m : ℕ} {α : Fin m → ℂˣ} (hu : IsUnitarySatake α)
    {qv : ℂˣ} (hq_im : (qv : ℂ).im = 0) (hq_re : 2 ≤ (qv : ℂ).re) :
    (macdonaldKernel α qv (isNonpolarRoot_of_unitary hu hq_im hq_re)).im = 0 := by
  rw [macdonald_unitary_real_prod hu hq_im hq_re, Complex.ofReal_im]

/-- On any regular unitary Satake tuple and real residue parameter $2 \le q_v$, the Macdonald
Plancherel kernel is strictly positive ($\mathrm{Re}(\mu_{\mathrm{Mac}}(\alpha, q_v)) > 0$). -/
theorem macdonaldKernel_re_pos {m : ℕ} {α : Fin m → ℂˣ} (hu : IsUnitarySatake α)
    (hreg : IsRegularSatake α) {qv : ℂˣ} (hq_im : (qv : ℂ).im = 0) (hq_re : 2 ≤ (qv : ℂ).re) :
    0 < (macdonaldKernel α qv (isNonpolarRoot_of_unitary hu hq_im hq_re)).re := by
  rw [macdonald_unitary_real_prod hu hq_im hq_re, Complex.ofReal_re]
  refine Finset.prod_pos (fun p hp => ?_)
  rw [mem_posRootPairs_iff] at hp
  have hnum_ne : 1 - (α p.1 : ℂ) * ((α p.2 : ℂ))⁻¹ ≠ 0 := by
    intro hzero
    have h1 : (α p.1 : ℂ) * ((α p.2 : ℂ))⁻¹ = 1 := (sub_eq_zero.mp hzero).symm
    have h2 : (α p.1 : ℂ) = (α p.2 : ℂ) := by
      calc
        (α p.1 : ℂ) = (α p.1 : ℂ) * ((α p.2 : ℂ))⁻¹ * (α p.2 : ℂ) := by
          rw [mul_assoc, inv_mul_cancel₀ (α p.2).ne_zero, mul_one]
        _ = (α p.2 : ℂ) := by rw [h1, one_mul]
    exact hp.ne (hreg h2)
  have hden_ne : 1 - (qv : ℂ)⁻¹ * (α p.1 : ℂ) * ((α p.2 : ℂ))⁻¹ ≠ 0 := by
    simpa only [Units.val_inv_eq_inv_val] using
      isNonpolarRoot_of_unitary hu hq_im hq_re p.1 p.2 hp.ne
  exact mul_pos (Complex.normSq_pos.mpr hnum_ne)
    (inv_pos.mpr (Complex.normSq_pos.mpr hden_ne))

/-! ### Schur polynomials and dual-group Schur-Cauchy summation -/

/-- The Schur alternant matrix $A_\lambda(\alpha)_{i, j} = \alpha_i^{\lambda_j + m - 1 - j}$,
expressed via `Fin.rev` without natural-number subtraction. -/
def schurAlternant {K : Type*} [Field K] {m : ℕ} (α : Fin m → Kˣ) (lam : Fin m → ℕ) :
    Matrix (Fin m) (Fin m) K :=
  Matrix.of (fun i j : Fin m => (α i : K) ^ (lam j + (j.rev : ℕ)))

/-- At the zero weight $\lambda = 0$, the Schur alternant matrix reduces to the descending
Vandermonde matrix $V(\alpha)$. -/
@[scoped simp]
theorem schurAlternant_zero {K : Type*} [Field K] {m : ℕ} (α : Fin m → Kˣ) :
    schurAlternant α 0 = vandermondeMat α := by
  ext i j
  simp [schurAlternant, vandermondeMat]

/-- Permuting the Satake coordinates by $\sigma \in \mathfrak{S}_m$ multiplies the Schur alternant
determinant by $\mathrm{sgn}(\sigma)$. -/
theorem schurAlternant_perm_det {K : Type*} [Field K] {m : ℕ} (α : Fin m → Kˣ)
    (lam : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    (schurAlternant (α ∘ σ) lam).det = Equiv.Perm.sign σ • (schurAlternant α lam).det := by
  have hperm : schurAlternant (α ∘ σ) lam = (schurAlternant α lam).submatrix σ id := by
    ext i j
    rfl
  rw [hperm, Matrix.det_permute, Units.smul_def, zsmul_eq_mul]

/-- The Schur polynomial (Weyl character value) $s_\lambda(\alpha) = \det A_\lambda(\alpha) \cdot
\Delta(\alpha)^{-1}$ on a regular Satake tuple $\alpha$. -/
noncomputable def schurPoly {K : Type*} [Field K] {m : ℕ} (α : Fin m → Kˣ) (lam : Fin m → ℕ)
    (hreg : IsRegularSatake α) : K :=
  (schurAlternant α lam).det * (((vandermondeUnit α hreg)⁻¹ : Kˣ) : K)

/-- At the trivial weight $\lambda = 0$, the Schur polynomial evaluates identically to $1$. -/
@[scoped simp]
theorem schurPoly_zero {K : Type*} [Field K] {m : ℕ} (α : Fin m → Kˣ)
    (hreg : IsRegularSatake α) :
    schurPoly α 0 hreg = 1 := by
  rw [schurPoly, schurAlternant_zero, vandermondeMat_det_eq, vandermondeUnit]
  exact mul_inv_cancel₀ (vandermondeProd_ne_zero hreg)

/-- Full Weyl permutation invariance of Schur polynomials:
$s_\lambda(\alpha \circ \sigma) = s_\lambda(\alpha)$ for every $\sigma \in \mathfrak{S}_m$. -/
theorem schurPoly_comp_perm {K : Type*} [Field K] {m : ℕ} (α : Fin m → Kˣ) (lam : Fin m → ℕ)
    (hreg : IsRegularSatake α) (σ : Equiv.Perm (Fin m)) :
    schurPoly (α ∘ σ) lam (isRegularSatake_comp_perm hreg σ) = schurPoly α lam hreg := by
  have hv_perm : vandermondeProd (α ∘ σ) = Equiv.Perm.sign σ • vandermondeProd α := by
    rw [← vandermondeMat_det_eq, ← vandermondeMat_det_eq]
    exact vandermondeMat_perm_det α σ
  have hsign_sq : ((Equiv.Perm.sign σ : ℤ) : K) * ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
    · simp [h1]
    · simp [hm1]
  have hsign_ne : ((Equiv.Perm.sign σ : ℤ) : K) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hsign_sq
    exact zero_ne_one hsign_sq
  unfold schurPoly
  rw [schurAlternant_perm_det]
  simp only [vandermondeUnit, Units.val_inv_eq_inv_val, Units.val_mk0, hv_perm, Units.smul_def,
    zsmul_eq_mul, mul_inv]
  calc
    ((Equiv.Perm.sign σ : ℤ) : K) * (schurAlternant α lam).det *
        ((((Equiv.Perm.sign σ : ℤ) : K))⁻¹ * (vandermondeProd α)⁻¹) =
      (((Equiv.Perm.sign σ : ℤ) : K) * (((Equiv.Perm.sign σ : ℤ) : K))⁻¹) *
        ((schurAlternant α lam).det * (vandermondeProd α)⁻¹) := by ring
    _ = (schurAlternant α lam).det * (vandermondeProd α)⁻¹ := by
      rw [mul_inv_cancel₀ hsign_ne, one_mul]

/-- Homogeneous central scaling of Schur polynomials: scaling every Satake coordinate by $c \in
K^\times$ multiplies $s_\lambda(\alpha)$ by $c^{\sum_j \lambda_j}$. -/
theorem schurPoly_homog_scale {K : Type*} [Field K] {m : ℕ} (c : Kˣ) (α : Fin m → Kˣ)
    (lam : Fin m → ℕ) (hreg : IsRegularSatake α) :
    schurPoly (fun i : Fin m => c * α i) lam
      (fun i j hij => hreg (mul_left_cancel₀ c.ne_zero (by simpa only [Units.val_mul] using hij))) =
      (c : K) ^ (∑ j : Fin m, lam j) * schurPoly α lam hreg := by
  have hcol : ∀ μ : Fin m → ℕ, (schurAlternant (fun i : Fin m => c * α i) μ).det =
      (∏ j : Fin m, (c : K) ^ (μ j + (j.rev : ℕ))) * (schurAlternant α μ).det := by
    intro μ
    have hmat : schurAlternant (fun i : Fin m => c * α i) μ = schurAlternant α μ *
        Matrix.diagonal (fun j : Fin m => (c : K) ^ (μ j + (j.rev : ℕ))) := by
      ext i j
      simp [schurAlternant, Matrix.mul_diagonal, mul_pow, mul_comm]
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
  have hv_scale : vandermondeProd (fun i : Fin m => c * α i) =
      (∏ j : Fin m, (c : K) ^ (j.rev : ℕ)) * vandermondeProd α := by
    rw [← vandermondeMat_det_eq, ← vandermondeMat_det_eq, ← schurAlternant_zero,
      ← schurAlternant_zero]
    simpa using hcol 0
  have hprod_split : (∏ j : Fin m, (c : K) ^ (lam j + (j.rev : ℕ))) =
      (c : K) ^ (∑ j : Fin m, lam j) * ∏ j : Fin m, (c : K) ^ (j.rev : ℕ) := by
    rw [Finset.prod_congr rfl (fun j _ => pow_add (c : K) (lam j) (j.rev : ℕ)),
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hrev_ne : (∏ j : Fin m, (c : K) ^ (j.rev : ℕ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ c.ne_zero)
  unfold schurPoly
  rw [hcol lam]
  simp only [vandermondeUnit, Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [hv_scale, hprod_split, mul_inv]
  calc
    (c : K) ^ (∑ j : Fin m, lam j) * (∏ j : Fin m, (c : K) ^ (j.rev : ℕ)) *
        (schurAlternant α lam).det *
        ((∏ j : Fin m, (c : K) ^ (j.rev : ℕ))⁻¹ * (vandermondeProd α)⁻¹) =
      ((∏ j : Fin m, (c : K) ^ (j.rev : ℕ)) * (∏ j : Fin m, (c : K) ^ (j.rev : ℕ))⁻¹) *
        ((c : K) ^ (∑ j : Fin m, lam j) *
          ((schurAlternant α lam).det * (vandermondeProd α)⁻¹)) := by ring
    _ = (c : K) ^ (∑ j : Fin m, lam j) *
        ((schurAlternant α lam).det * (vandermondeProd α)⁻¹) := by
      rw [mul_inv_cancel₀ hrev_ne, one_mul]

/-- The rank-two complete homogeneous symmetric character
$h_k(\alpha_0, \alpha_1) = (\alpha_0^{k+1} - \alpha_1^{k+1}) (\alpha_0 - \alpha_1)^{-1}$ on a
regular pair $\alpha : \mathrm{Fin}\, 2 \to K^\times$. -/
noncomputable def completeHomogTwo {K : Type*} [Field K] (α : Fin 2 → Kˣ)
    (hreg : IsRegularSatake α) (k : ℕ) : K :=
  ((α 0 : K) ^ (k + 1) - (α 1 : K) ^ (k + 1)) * (((vandermondeUnit α hreg)⁻¹ : Kˣ) : K)

private theorem vandermondeProd_fin_two {K : Type*} [Field K] (α : Fin 2 → Kˣ) :
    vandermondeProd α = (α 0 : K) - (α 1 : K) := by
  have hpairs : posRootPairs 2 = {(0, 1)} := by decide
  rw [vandermondeProd, hpairs, Finset.prod_singleton]

private theorem geom_diff_fin_sum {R : Type*} [CommRing R] (x y : R) (k : ℕ) :
    (x - y) * (∑ j : Fin (k + 1), x ^ (j : ℕ) * y ^ (j.rev : ℕ)) =
      x ^ (k + 1) - y ^ (k + 1) := by
  induction k with
  | zero =>
    rw [Fin.sum_univ_one]
    simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Fin.rev_last, Fin.val_zero, pow_zero, mul_one]
    have hcast_rev : ∀ j : Fin (k + 1), (Fin.castSucc j).rev.val = j.rev.val + 1 := by
      intro j
      simp [Fin.val_rev]
      omega
    have hsum :
        (∑ j : Fin (k + 1), x ^ (j : ℕ) * y ^ ((Fin.castSucc j).rev : ℕ)) =
          y * ∑ j : Fin (k + 1), x ^ (j : ℕ) * y ^ (j.rev : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hcast_rev j, pow_succ]
      ring
    rw [hsum]
    calc
      (x - y) * (y * (∑ j : Fin (k + 1), x ^ (j : ℕ) * y ^ (j.rev : ℕ)) + x ^ (k + 1)) =
          y * ((x - y) * ∑ j : Fin (k + 1), x ^ (j : ℕ) * y ^ (j.rev : ℕ)) +
            (x - y) * x ^ (k + 1) := by ring
      _ = y * (x ^ (k + 1) - y ^ (k + 1)) + (x - y) * x ^ (k + 1) := by rw [ih]
      _ = x ^ (k + 2) - y ^ (k + 2) := by ring

/-- Explicit monomial expansion of the rank-two complete homogeneous character:
$h_k(\alpha_0, \alpha_1) = \sum_{j=0}^k \alpha_0^j \alpha_1^{k-j}$ (indexed without natural
subtraction via `Fin.rev`). -/
theorem completeHomogTwo_eq_sum {K : Type*} [Field K] (α : Fin 2 → Kˣ)
    (hreg : IsRegularSatake α) (k : ℕ) :
    completeHomogTwo α hreg k =
      ∑ j : Fin (k + 1), (α 0 : K) ^ (j : ℕ) * (α 1 : K) ^ (j.rev : ℕ) := by
  have hv_ne := vandermondeProd_ne_zero hreg
  rw [completeHomogTwo]
  simp only [vandermondeUnit, Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [← geom_diff_fin_sum (α 0 : K) (α 1 : K) k, ← vandermondeProd_fin_two α]
  calc
    vandermondeProd α * (∑ j : Fin (k + 1), (α 0 : K) ^ (j : ℕ) * (α 1 : K) ^ (j.rev : ℕ)) *
        (vandermondeProd α)⁻¹ =
      (vandermondeProd α * (vandermondeProd α)⁻¹) *
        (∑ j : Fin (k + 1), (α 0 : K) ^ (j : ℕ) * (α 1 : K) ^ (j.rev : ℕ)) := by ring
    _ = ∑ j : Fin (k + 1), (α 0 : K) ^ (j : ℕ) * (α 1 : K) ^ (j.rev : ℕ) := by
      rw [mul_inv_cancel₀ hv_ne, one_mul]

/-- Closed evaluation of the rank-two single-row Schur polynomial:
$s_{(k, 0)}(\alpha_0, \alpha_1) = h_k(\alpha_0, \alpha_1)$. -/
theorem schurPoly_rankTwo_hook {K : Type*} [Field K] (α : Fin 2 → Kˣ)
    (hreg : IsRegularSatake α) (k : ℕ) :
    schurPoly α ![k, 0] hreg = completeHomogTwo α hreg k := by
  rw [schurPoly, completeHomogTwo]
  congr 1
  rw [Matrix.det_fin_two]
  simp [schurAlternant]

/-- Rank-one Schur-Cauchy geometric series summability for $\|t \alpha \beta\| < 1$. -/
theorem schurCauchyOne_summable {t : ℂ} {α β : ℂˣ}
    (hnorm : ‖t * (α : ℂ) * (β : ℂ)‖ < 1) :
    Summable (fun k : ℕ => (t * (α : ℂ) * (β : ℂ)) ^ k) :=
  summable_geometric_of_norm_lt_one hnorm

/-- Rank-one Schur-Cauchy generating identity:
$\sum_{k=0}^\infty (t \alpha \beta)^k = (1 - t \alpha \beta)^{-1}$ for $\|t \alpha \beta\| < 1$. -/
theorem schurCauchyOne_tsum {t : ℂ} {α β : ℂˣ}
    (hnorm : ‖t * (α : ℂ) * (β : ℂ)‖ < 1) :
    (∑' k : ℕ, (t * (α : ℂ) * (β : ℂ)) ^ k) = (1 - t * (α : ℂ) * (β : ℂ))⁻¹ :=
  tsum_geometric_of_norm_lt_one hnorm

private theorem schurCauchyTwo_term_eq (t : ℂ) {α : Fin 2 → ℂˣ} (hreg : IsRegularSatake α)
    (β₀ : ℂˣ) (k : ℕ) :
    t ^ k * completeHomogTwo α hreg k * (β₀ : ℂ) ^ k =
      (((vandermondeUnit α hreg)⁻¹ : ℂˣ) : ℂ) *
        ((α 0 : ℂ) * (t * (α 0 : ℂ) * (β₀ : ℂ)) ^ k -
          (α 1 : ℂ) * (t * (α 1 : ℂ) * (β₀ : ℂ)) ^ k) := by
  rw [completeHomogTwo]
  simp only [pow_succ, mul_pow]
  ring

/-- Summability of the rank-$(2, 1)$ two-variable Schur-Cauchy generating series
$\sum_{k=0}^\infty t^k h_k(\alpha_0, \alpha_1) \beta_0^k$ whenever $\|t \alpha_0 \beta_0\| < 1$
and $\|t \alpha_1 \beta_0\| < 1$. -/
theorem schurCauchyTwo_summable {t : ℂ} {α : Fin 2 → ℂˣ} (hreg : IsRegularSatake α) {β₀ : ℂˣ}
    (hn0 : ‖t * (α 0 : ℂ) * (β₀ : ℂ)‖ < 1) (hn1 : ‖t * (α 1 : ℂ) * (β₀ : ℂ)‖ < 1) :
    Summable (fun k : ℕ => t ^ k * completeHomogTwo α hreg k * (β₀ : ℂ) ^ k) := by
  have hs0 : Summable (fun k : ℕ => (α 0 : ℂ) * (t * (α 0 : ℂ) * (β₀ : ℂ)) ^ k) :=
    (summable_geometric_of_norm_lt_one hn0).mul_left (α 0 : ℂ)
  have hs1 : Summable (fun k : ℕ => (α 1 : ℂ) * (t * (α 1 : ℂ) * (β₀ : ℂ)) ^ k) :=
    (summable_geometric_of_norm_lt_one hn1).mul_left (α 1 : ℂ)
  have hcomb := (hs0.sub hs1).mul_left (((vandermondeUnit α hreg)⁻¹ : ℂˣ) : ℂ)
  exact hcomb.congr (fun k => (schurCauchyTwo_term_eq t hreg β₀ k).symm)

private theorem one_sub_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h0
  have h1 : z = 1 := (sub_eq_zero.mp h0).symm
  rw [h1, norm_one] at hz
  exact lt_irrefl 1 hz

/-- Explicit two-variable Schur-Cauchy generating identity:
$\sum_{k=0}^\infty t^k h_k(\alpha_0, \alpha_1) \beta_0^k =
((1 - t \alpha_0 \beta_0)(1 - t \alpha_1 \beta_0))^{-1}$. -/
theorem schurCauchyTwo_tsum {t : ℂ} {α : Fin 2 → ℂˣ} (hreg : IsRegularSatake α) {β₀ : ℂˣ}
    (hn0 : ‖t * (α 0 : ℂ) * (β₀ : ℂ)‖ < 1) (hn1 : ‖t * (α 1 : ℂ) * (β₀ : ℂ)‖ < 1) :
    (∑' k : ℕ, t ^ k * completeHomogTwo α hreg k * (β₀ : ℂ) ^ k) =
      ((1 - t * (α 0 : ℂ) * (β₀ : ℂ)) * (1 - t * (α 1 : ℂ) * (β₀ : ℂ)))⁻¹ := by
  have hs0 : HasSum (fun k : ℕ => (α 0 : ℂ) * (t * (α 0 : ℂ) * (β₀ : ℂ)) ^ k)
      ((α 0 : ℂ) * (1 - t * (α 0 : ℂ) * (β₀ : ℂ))⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hn0).mul_left (α 0 : ℂ)
  have hs1 : HasSum (fun k : ℕ => (α 1 : ℂ) * (t * (α 1 : ℂ) * (β₀ : ℂ)) ^ k)
      ((α 1 : ℂ) * (1 - t * (α 1 : ℂ) * (β₀ : ℂ))⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hn1).mul_left (α 1 : ℂ)
  have hcomb := (hs0.sub hs1).mul_left (((vandermondeUnit α hreg)⁻¹ : ℂˣ) : ℂ)
  have hcongr :
      HasSum (fun k : ℕ => t ^ k * completeHomogTwo α hreg k * (β₀ : ℂ) ^ k)
        ((((vandermondeUnit α hreg)⁻¹ : ℂˣ) : ℂ) *
          ((α 0 : ℂ) * (1 - t * (α 0 : ℂ) * (β₀ : ℂ))⁻¹ -
            (α 1 : ℂ) * (1 - t * (α 1 : ℂ) * (β₀ : ℂ))⁻¹)) :=
    hcomb.congr_fun (fun k => schurCauchyTwo_term_eq t hreg β₀ k)
  rw [hcongr.tsum_eq]
  have hv_ne : (α 0 : ℂ) - (α 1 : ℂ) ≠ 0 := by
    rw [← vandermondeProd_fin_two α]
    exact vandermondeProd_ne_zero hreg
  have hd0 := one_sub_ne_zero_of_norm_lt_one hn0
  have hd1 := one_sub_ne_zero_of_norm_lt_one hn1
  rw [vandermondeUnit, Units.val_inv_eq_inv_val, Units.val_mk0, vandermondeProd_fin_two]
  apply mul_left_cancel₀ hv_ne
  apply mul_right_cancel₀ (mul_ne_zero hd0 hd1)
  rw [← mul_assoc ((α 0 : ℂ) - (α 1 : ℂ)) ((α 0 : ℂ) - (α 1 : ℂ))⁻¹, mul_inv_cancel₀ hv_ne,
    one_mul, mul_assoc ((α 0 : ℂ) - (α 1 : ℂ)), inv_mul_cancel₀ (mul_ne_zero hd0 hd1), mul_one]
  linear_combination
    (α 0 : ℂ) * (1 - t * (α 1 : ℂ) * (β₀ : ℂ)) * inv_mul_cancel₀ hd0 -
      (α 1 : ℂ) * (1 - t * (α 0 : ℂ) * (β₀ : ℂ)) * inv_mul_cancel₀ hd1

/-- A triple $(\alpha, \beta, t)$ lies in the non-polar dual-group Euler locus if both forward and
contragredient local Rankin-Selberg denominators $1 - t \alpha_i \beta_j$ and
$1 - t \alpha_i^{-1} \beta_j^{-1}$ are nonzero for all $i, j$. -/
def IsNonpolarEuler {K : Type*} [Field K] {m n : ℕ} (α : Fin m → Kˣ) (β : Fin n → Kˣ)
    (t : K) : Prop :=
  ∀ (i : Fin m) (j : Fin n),
    1 - t * (α i : K) * (β j : K) ≠ 0 ∧
      1 - t * (((α i)⁻¹ : Kˣ) : K) * (((β j)⁻¹ : Kˣ) : K) ≠ 0

/-- Unitary complex Satake tuples $(\alpha, \beta)$ automatically lie in the non-polar dual Euler
locus for every central parameter $t \in \mathbb{C}$ satisfying $\|t\| < 1$. -/
theorem isNonpolarEuler_of_unitary {m n : ℕ} {α : Fin m → ℂˣ} {β : Fin n → ℂˣ}
    (hua : IsUnitarySatake α) (hub : IsUnitarySatake β) {t : ℂ} (ht : ‖t‖ < 1) :
    IsNonpolarEuler α β t := by
  intro i j
  constructor
  · apply one_sub_ne_zero_of_norm_lt_one
    rw [norm_mul, norm_mul, hua i, hub j, mul_one, mul_one]
    exact ht
  · apply one_sub_ne_zero_of_norm_lt_one
    rw [norm_mul, norm_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, norm_inv,
      norm_inv, hua i, hub j, inv_one, mul_one, mul_one]
    exact ht

/-- The Sakellaridis-Venkatesh dual-group central Rankin-Selberg Euler weight
$\mathcal{L}(\alpha, \beta, t) = \prod_{i, j}
((1 - t \alpha_i \beta_j)(1 - t \alpha_i^{-1} \beta_j^{-1}))^{-1}$, guarded via `Units.mk0`. -/
noncomputable def dualEulerWeight {K : Type*} [Field K] {m n : ℕ} (α : Fin m → Kˣ)
    (β : Fin n → Kˣ) (t : K) (hnp : IsNonpolarEuler α β t) : K :=
  ∏ i : Fin m, ∏ j : Fin n,
    (((Units.mk0
      ((1 - t * (α i : K) * (β j : K)) *
        (1 - t * (((α i)⁻¹ : Kˣ) : K) * (((β j)⁻¹ : Kˣ) : K)))
      (mul_ne_zero (hnp i j).1 (hnp i j).2))⁻¹ : Kˣ) : K)

/-- Bi-Weyl invariance of the dual-group Rankin-Selberg Euler weight under
$\mathfrak{S}_m \times \mathfrak{S}_n$. -/
theorem dualEulerWeight_comp_perm {K : Type*} [Field K] {m n : ℕ} (α : Fin m → Kˣ)
    (β : Fin n → Kˣ) (t : K) (hnp : IsNonpolarEuler α β t) (σ : Equiv.Perm (Fin m))
    (τ : Equiv.Perm (Fin n)) :
    dualEulerWeight (α ∘ σ) (β ∘ τ) t (fun i j => hnp (σ i) (τ j)) =
      dualEulerWeight α β t hnp := by
  simp only [dualEulerWeight, Function.comp_apply, Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [Equiv.prod_comp σ (fun i =>
    ∏ j : Fin n,
      ((1 - t * (α i : K) * (β (τ j) : K)) *
        (1 - t * ((α i : K))⁻¹ * ((β (τ j) : K))⁻¹))⁻¹)]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact Equiv.prod_comp τ
    (fun j => ((1 - t * (α i : K) * (β j : K)) * (1 - t * ((α i : K))⁻¹ * ((β j : K))⁻¹))⁻¹)

/-- Multiplying the forward and contragredient rank-$(2, 1)$ Schur-Cauchy generating series
recovers the two-variable dual-group Euler column factor
$\prod_{i=0}^1 ((1 - t \alpha_i \beta_0)(1 - t \alpha_i^{-1} \beta_0^{-1}))^{-1}$. -/
theorem dualEulerColumnTwo_tsum {t : ℂ} {α : Fin 2 → ℂˣ} (hreg : IsRegularSatake α) {β₀ : ℂˣ}
    (hn0 : ‖t * (α 0 : ℂ) * (β₀ : ℂ)‖ < 1) (hn1 : ‖t * (α 1 : ℂ) * (β₀ : ℂ)‖ < 1)
    (hni0 : ‖t * (((α 0)⁻¹ : ℂˣ) : ℂ) * ((β₀⁻¹ : ℂˣ) : ℂ)‖ < 1)
    (hni1 : ‖t * (((α 1)⁻¹ : ℂˣ) : ℂ) * ((β₀⁻¹ : ℂˣ) : ℂ)‖ < 1) :
    (∑' k : ℕ, t ^ k * completeHomogTwo α hreg k * (β₀ : ℂ) ^ k) *
      (∑' k : ℕ, t ^ k * completeHomogTwo (fun i => (α i)⁻¹)
        (fun i j hij => hreg (inv_inj.mp (by simpa only [Units.val_inv_eq_inv_val] using hij))) k *
        ((β₀⁻¹ : ℂˣ) : ℂ) ^ k) =
      ∏ i : Fin 2,
        ((1 - t * (α i : ℂ) * (β₀ : ℂ)) *
          (1 - t * (((α i)⁻¹ : ℂˣ) : ℂ) * ((β₀⁻¹ : ℂˣ) : ℂ)))⁻¹ := by
  rw [schurCauchyTwo_tsum hreg hn0 hn1]
  rw [schurCauchyTwo_tsum
    (fun i j hij => hreg (inv_inj.mp (by simpa only [Units.val_inv_eq_inv_val] using hij)))
    hni0 hni1]
  rw [Fin.prod_univ_two]
  simp only [mul_inv]
  ring

/-! ### Strongly tempered Gan-Gross-Prasad $L^2(H_v \backslash G_v)$ spherical Plancherel density -/

/-- An unramified Satake pair $P = (\alpha, \beta, q_v^{1/2})$ of rank $n$ over $K$ for the
unitary Gan-Gross-Prasad pair $(\mathrm{U}_{n+1} \times \mathrm{U}_n, \mathrm{diag}(\mathrm{U}_n))$,
storing the left Satake tuple $\alpha \in (K^\times)^{n+1}$, right Satake tuple
$\beta \in (K^\times)^n$, and invertible square-root residue parameter $q_v^{1/2} \in K^\times$. -/
structure SatakePair (K : Type*) [Field K] (n : ℕ) where
  /-- Left Satake parameter tuple $\alpha \in (K^\times)^{n+1}$ for $\mathrm{U}_{n+1}(F_v)$. -/
  leftSatake : Fin (n + 1) → Kˣ
  /-- Right Satake parameter tuple $\beta \in (K^\times)^n$ for $\mathrm{U}_n(F_v)$. -/
  rightSatake : Fin n → Kˣ
  /-- Invertible square-root residue cardinality parameter $q_v^{1/2} \in K^\times$. -/
  qSqrt : Kˣ

/-- Two rank-$n$ Satake pairs are equal if and only if their left Satake tuple, right Satake tuple,
and square-root residue parameter all coincide. -/
@[scoped ext]
theorem satakePair_ext {K : Type*} [Field K] {n : ℕ} {P Q : SatakePair K n}
    (hL : P.leftSatake = Q.leftSatake) (hR : P.rightSatake = Q.rightSatake)
    (hq : P.qSqrt = Q.qSqrt) :
    P = Q := by
  cases P
  cases Q
  simp only [SatakePair.mk.injEq]
  exact ⟨hL, hR, hq⟩

/-- Coordinatewise torus multiplication on `SatakePair K n`. -/
scoped instance instMulSatakePair {K : Type*} [Field K] {n : ℕ} : Mul (SatakePair K n) where
  mul P Q :=
    { leftSatake := fun i => P.leftSatake i * Q.leftSatake i
      rightSatake := fun j => P.rightSatake j * Q.rightSatake j
      qSqrt := P.qSqrt * Q.qSqrt }

/-- The residue cardinality scalar $q_v = (q_v^{1/2})^2 \in K$ attached to a Satake pair $P$. -/
def pairQVal {K : Type*} [Field K] {n : ℕ} (P : SatakePair K n) : K :=
  (P.qSqrt : K) ^ 2

/-- The central Rankin-Selberg parameter $t_v = q_v^{-1/2} \in K$ attached to a Satake pair $P$. -/
def pairInvSqrt {K : Type*} [Field K] {n : ℕ} (P : SatakePair K n) : K :=
  ((P.qSqrt⁻¹ : Kˣ) : K)

/-- A Satake pair $P = (\alpha, \beta, q_v^{1/2})$ lies in the non-polar tempered locus if both
left and right tuples are non-polar for the Macdonald kernel at $q_v = (q_v^{1/2})^2$ and the pair
$(\alpha, \beta)$ is non-polar for the dual-group Euler weight at $t_v = q_v^{-1/2}$. -/
def IsTemperedPair {K : Type*} [Field K] {n : ℕ} (P : SatakePair K n) : Prop :=
  IsNonpolarRoot P.leftSatake (P.qSqrt ^ 2) ∧
    IsNonpolarRoot P.rightSatake (P.qSqrt ^ 2) ∧
    IsNonpolarEuler P.leftSatake P.rightSatake (pairInvSqrt P)

/-- The unramified spherical Bessel spectral factor
$\mathcal{B}_v(P) = D_{q_v}(\alpha) \cdot D_{q_v}(\beta) \cdot
\mathcal{L}(\alpha, \beta, q_v^{-1/2})$ encoding the normalized Harris spherical Bessel ratio. -/
noncomputable def besselSpecRatio {K : Type*} [Field K] {n : ℕ}
    (P : SatakePair K n) (hT : IsTemperedPair P) : K :=
  deformedRootProd P.leftSatake (P.qSqrt ^ 2) *
    deformedRootProd P.rightSatake (P.qSqrt ^ 2) *
    dualEulerWeight P.leftSatake P.rightSatake (pairInvSqrt P) hT.2.2

/-- The Sakellaridis-Venkatesh unramified spherical Plancherel density
$\delta_{\mathrm{SV}}(P) = \mu_{\mathrm{Mac}}(\alpha, q_v) \cdot \mu_{\mathrm{Mac}}(\beta, q_v)
\cdot \mathcal{B}_v(P)$ for $L^2(\mathrm{diag}(\mathrm{U}_n) \backslash
(\mathrm{U}_{n+1} \times \mathrm{U}_n))$. -/
noncomputable def sphericalPlanchDen {K : Type*} [Field K] {n : ℕ}
    (P : SatakePair K n) (hT : IsTemperedPair P) : K :=
  macdonaldKernel P.leftSatake (P.qSqrt ^ 2) hT.1 *
    macdonaldKernel P.rightSatake (P.qSqrt ^ 2) hT.2.1 *
    besselSpecRatio P hT

/-- Bi-Weyl permutation invariance of the Sakellaridis-Venkatesh spherical Plancherel density under
$\mathfrak{S}_{n+1} \times \mathfrak{S}_n$. -/
theorem sphericalPlanchDen_weyl_inv {K : Type*} [Field K] {n : ℕ}
    (P : SatakePair K n) (hT : IsTemperedPair P) (σ : Equiv.Perm (Fin (n + 1)))
    (τ : Equiv.Perm (Fin n)) :
    sphericalPlanchDen
      { leftSatake := P.leftSatake ∘ σ
        rightSatake := P.rightSatake ∘ τ
        qSqrt := P.qSqrt }
      ⟨isNonpolarRoot_comp_perm hT.1 σ,
        isNonpolarRoot_comp_perm hT.2.1 τ,
        fun i j => hT.2.2 (σ i) (τ j)⟩ =
      sphericalPlanchDen P hT := by
  simp only [sphericalPlanchDen, besselSpecRatio, pairInvSqrt]
  have hmL := macdonaldKernel_comp_perm P.leftSatake (P.qSqrt ^ 2) hT.1 σ
  have hmR := macdonaldKernel_comp_perm P.rightSatake (P.qSqrt ^ 2) hT.2.1 τ
  have hdL :
      deformedRootProd (P.leftSatake ∘ σ) (P.qSqrt ^ 2) =
        deformedRootProd P.leftSatake (P.qSqrt ^ 2) :=
    offDiag_prod_comp_perm
      (fun u v : Kˣ => 1 - (((P.qSqrt ^ 2)⁻¹ : Kˣ) : K) * (u : K) * ((v⁻¹ : Kˣ) : K))
      P.leftSatake σ
  have hdR :
      deformedRootProd (P.rightSatake ∘ τ) (P.qSqrt ^ 2) =
        deformedRootProd P.rightSatake (P.qSqrt ^ 2) :=
    offDiag_prod_comp_perm
      (fun u v : Kˣ => 1 - (((P.qSqrt ^ 2)⁻¹ : Kˣ) : K) * (u : K) * ((v⁻¹ : Kˣ) : K))
      P.rightSatake τ
  have heul := dualEulerWeight_comp_perm P.leftSatake P.rightSatake
    ((P.qSqrt⁻¹ : Kˣ) : K) hT.2.2 σ τ
  rw [hmL, hmR, hdL, hdR, heul]

/-- Exact cancellation of the deformed adjoint $L(1, \mathrm{Ad})$ denominators when multiplying
Macdonald's Plancherel kernel against the normalized spherical Bessel spectral ratio:
$\delta_{\mathrm{SV}}(P) = D(\alpha) D(\beta) \mathcal{L}(\alpha, \beta, q_v^{-1/2})$. -/
theorem sphericalPlanchDen_bessel_cancel {K : Type*} [Field K] {n : ℕ}
    (P : SatakePair K n) (hT : IsTemperedPair P) :
    sphericalPlanchDen P hT =
      rootDiffProd P.leftSatake * rootDiffProd P.rightSatake *
        dualEulerWeight P.leftSatake P.rightSatake (pairInvSqrt P) hT.2.2 := by
  rw [sphericalPlanchDen, besselSpecRatio]
  rw [macdonaldKernel_eq_offDiag, macdonaldKernel_eq_offDiag]
  have hdL_ne : deformedRootProd P.leftSatake (P.qSqrt ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => hT.1 p.1 p.2 (mem_offDiagPairs_iff.mp hp))
  have hdR_ne : deformedRootProd P.rightSatake (P.qSqrt ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => hT.2.1 p.1 p.2 (mem_offDiagPairs_iff.mp hp))
  simp only [Units.val_inv_eq_inv_val]
  dsimp only [Units.mk0]
  simp only [inv_eq_one_div]
  field_simp [hdL_ne, hdR_ne]

/-- On any unitary complex Satake tuple $\alpha$, the off-diagonal root-difference product
$D(\alpha)$ coincides with $|\Delta(\alpha)|^2$ of the polynomial Vandermonde discriminant. -/
theorem rootDiffProd_unitary_normSq {m : ℕ} {α : Fin m → ℂˣ} (hu : IsUnitarySatake α) :
    rootDiffProd α = (Complex.normSq (vandermondeProd α) : ℂ) := by
  rw [rootDiffProd, prod_offDiagPairs_split, vandermondeProd, map_prod, Complex.ofReal_prod]
  refine Finset.prod_congr rfl (fun p _ => ?_)
  have h1 := complex_unit_inv_eq_conj (hu p.1)
  have h2 := complex_unit_inv_eq_conj (hu p.2)
  have hu1 : (α p.1 : ℂ) * (starRingEnd ℂ) (α p.1 : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu p.1, one_pow, Complex.ofReal_one]
  have hu2 : (α p.2 : ℂ) * (starRingEnd ℂ) (α p.2 : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu p.2, one_pow, Complex.ofReal_one]
  simp only [Prod.fst_swap, Prod.snd_swap, Units.val_inv_eq_inv_val, h1, h2]
  rw [← Complex.mul_conj, map_sub]
  linear_combination ((α p.1 : ℂ) * (starRingEnd ℂ) (α p.1 : ℂ) - 1) * hu2

private theorem sphericalPlanchDen_unitary_real {n : ℕ} (P : SatakePair ℂ n)
    (hT : IsTemperedPair P) (hua : IsUnitarySatake P.leftSatake)
    (hub : IsUnitarySatake P.rightSatake) (hq_im : (P.qSqrt : ℂ).im = 0) :
    sphericalPlanchDen P hT =
      ((Complex.normSq (vandermondeProd P.leftSatake) *
        Complex.normSq (vandermondeProd P.rightSatake) *
        ∏ i : Fin (n + 1), ∏ j : Fin n,
          (Complex.normSq (1 - pairInvSqrt P * (P.leftSatake i : ℂ) *
            (P.rightSatake j : ℂ)))⁻¹ : ℝ) : ℂ) := by
  rw [sphericalPlanchDen_bessel_cancel]
  rw [rootDiffProd_unitary_normSq hua, rootDiffProd_unitary_normSq hub]
  have hqs_real : (P.qSqrt : ℂ) = ((P.qSqrt : ℂ).re : ℂ) := by
    apply Complex.ext
    · simp
    · simp [hq_im]
  have ht_conj : (starRingEnd ℂ) (pairInvSqrt P) = pairInvSqrt P := by
    rw [pairInvSqrt, Units.val_inv_eq_inv_val, map_inv₀]
    conv_lhs => rw [hqs_real]
    rw [Complex.conj_ofReal, ← hqs_real]
  have heul :
      dualEulerWeight P.leftSatake P.rightSatake (pairInvSqrt P) hT.2.2 =
        ((∏ i : Fin (n + 1), ∏ j : Fin n,
          (Complex.normSq (1 - pairInvSqrt P * (P.leftSatake i : ℂ) *
            (P.rightSatake j : ℂ)))⁻¹ : ℝ) : ℂ) := by
    rw [dualEulerWeight, Complex.ofReal_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0, Complex.ofReal_inv]
    congr 1
    rw [complex_unit_inv_eq_conj (hua i), complex_unit_inv_eq_conj (hub j)]
    calc
      (1 - pairInvSqrt P * (P.leftSatake i : ℂ) * (P.rightSatake j : ℂ)) *
          (1 - pairInvSqrt P * (starRingEnd ℂ) (P.leftSatake i : ℂ) *
            (starRingEnd ℂ) (P.rightSatake j : ℂ)) =
        (1 - pairInvSqrt P * (P.leftSatake i : ℂ) * (P.rightSatake j : ℂ)) *
          (starRingEnd ℂ) (1 - pairInvSqrt P * (P.leftSatake i : ℂ) * (P.rightSatake j : ℂ)) := by
        simp [map_sub, map_one, map_mul, ht_conj, mul_assoc]
      _ = (Complex.normSq (1 - pairInvSqrt P * (P.leftSatake i : ℂ) *
            (P.rightSatake j : ℂ)) : ℂ) := Complex.mul_conj _
  rw [heul]
  push_cast
  rfl

/-- Real-valuedness ($\mathrm{Im}(\delta_{\mathrm{SV}}(P)) = 0$) of the Sakellaridis-Venkatesh
spherical Plancherel density on any unitary complex Satake pair with real $q_v^{1/2}$. -/
theorem sphericalPlanchDen_im_zero {n : ℕ} (P : SatakePair ℂ n) (hT : IsTemperedPair P)
    (hua : IsUnitarySatake P.leftSatake) (hub : IsUnitarySatake P.rightSatake)
    (hq_im : (P.qSqrt : ℂ).im = 0) :
    (sphericalPlanchDen P hT).im = 0 := by
  rw [sphericalPlanchDen_unitary_real P hT hua hub hq_im, Complex.ofReal_im]

/-- Strict positivity ($\mathrm{Re}(\delta_{\mathrm{SV}}(P)) > 0$) of the Sakellaridis-Venkatesh
spherical Plancherel density on any regular unitary complex Satake pair with real $q_v^{1/2}$. -/
theorem sphericalPlanchDen_re_pos {n : ℕ} (P : SatakePair ℂ n) (hT : IsTemperedPair P)
    (hua : IsUnitarySatake P.leftSatake) (hub : IsUnitarySatake P.rightSatake)
    (hrega : IsRegularSatake P.leftSatake) (hregb : IsRegularSatake P.rightSatake)
    (hq_im : (P.qSqrt : ℂ).im = 0) :
    0 < (sphericalPlanchDen P hT).re := by
  rw [sphericalPlanchDen_unitary_real P hT hua hub hq_im, Complex.ofReal_re]
  have hva : 0 < Complex.normSq (vandermondeProd P.leftSatake) :=
    Complex.normSq_pos.mpr (vandermondeProd_ne_zero hrega)
  have hvb : 0 < Complex.normSq (vandermondeProd P.rightSatake) :=
    Complex.normSq_pos.mpr (vandermondeProd_ne_zero hregb)
  have heul :
      0 < ∏ i : Fin (n + 1), ∏ j : Fin n,
        (Complex.normSq (1 - pairInvSqrt P * (P.leftSatake i : ℂ) * (P.rightSatake j : ℂ)))⁻¹ :=
    Finset.prod_pos (fun i _ => Finset.prod_pos (fun j _ =>
      inv_pos.mpr (Complex.normSq_pos.mpr (hT.2.2 i j).1)))
  exact mul_pos (mul_pos hva hvb) heul

/-- The Bochner spectral $L^2$-Plancherel inner-product pairing
$\langle f, f \rangle_{\mu, w} = \int_\Omega \|f(\omega)\|^2 w(\omega)\, d\mu(\omega)$ of a
wave-packet $f : \Omega \to \mathbb{C}$ against a spectral weight $w : \Omega \to \mathbb{R}$. -/
noncomputable def plancherelPairing {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (w : Ω → ℝ) (f : Ω → ℂ) : ℝ :=
  ∫ x, ‖f x‖ ^ 2 * w x ∂μ

/-- Bochner $L^2$-Plancherel inner-product nonnegativity: whenever the spectral Plancherel density
satisfies $0 \le w(\omega)$ pointwise, $\langle f, f \rangle_{\mu, w} \ge 0$ for every wave-packet
$f$. -/
theorem plancherelPairing_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) {w : Ω → ℝ} (hw : ∀ x : Ω, 0 ≤ w x) (f : Ω → ℂ) :
    0 ≤ plancherelPairing μ w f :=
  MeasureTheory.integral_nonneg (fun x => mul_nonneg (sq_nonneg ‖f x‖) (hw x))

/-- Uniqueness of the spherical Plancherel density on any $\sigma$-finite spectral measure space:
if two locally integrable real weights $w_1, w_2$ induce identical Plancherel pairings on all
finite-measure indicator wave-packets $\mathbf{1}_S$, then $w_1 = w_2$ $\mu$-almost everywhere. -/
theorem plancherel_density_ae_unique {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.SigmaFinite μ] {w₁ w₂ : Ω → ℝ}
    (hi₁ : ∀ s : Set Ω, MeasurableSet s → μ s < ⊤ → MeasureTheory.IntegrableOn w₁ s μ)
    (hi₂ : ∀ s : Set Ω, MeasurableSet s → μ s < ⊤ → MeasureTheory.IntegrableOn w₂ s μ)
    (heq : ∀ s : Set Ω, MeasurableSet s → μ s < ⊤ →
      plancherelPairing μ w₁ (s.indicator (fun _ => (1 : ℂ))) =
        plancherelPairing μ w₂ (s.indicator (fun _ => (1 : ℂ)))) :
    w₁ =ᵐ[μ] w₂ := by
  refine MeasureTheory.ae_eq_of_forall_setIntegral_eq_of_sigmaFinite hi₁ hi₂ (fun s hs hfin => ?_)
  have hind : ∀ (w : Ω → ℝ) (x : Ω),
      ‖s.indicator (fun _ : Ω => (1 : ℂ)) x‖ ^ 2 * w x = s.indicator w x := by
    intro w x
    by_cases hx : x ∈ s
    · simp [hx]
    · simp [hx]
  have h1 : plancherelPairing μ w₁ (s.indicator (fun _ => (1 : ℂ))) = ∫ x in s, w₁ x ∂μ := by
    rw [plancherelPairing]
    simp_rw [hind w₁]
    exact MeasureTheory.integral_indicator hs
  have h2 : plancherelPairing μ w₂ (s.indicator (fun _ => (1 : ℂ))) = ∫ x in s, w₂ x ∂μ := by
    rw [plancherelPairing]
    simp_rw [hind w₂]
    exact MeasureTheory.integral_indicator hs
  rw [← h1, ← h2]
  exact heq s hs hfin

/-! ### Cross-leaf Ichino-Ikeda Bessel period and Plancherel synthesis -/

/-- Canonical cross-leaf projection sending an `UnramifiedBesselEq.BesselPair`
$(\alpha, \beta, t_v, \mathrm{vol}_0)$ to its underlying `SatakePair` $(\alpha, \beta, t_v^{-1})$
with $q_v^{1/2} = t_v^{-1}$. -/
def besselToSatakePair {K : Type*} [Field K] {n : ℕ}
    (B : UnramifiedBesselEq.BesselPair K n) : SatakePair K n where
  leftSatake := B.bigSatake
  rightSatake := B.smallSatake
  qSqrt := B.halfStep⁻¹

/-- Factorization of `UnramifiedBesselEq.adjointInv` at $q_v^{-1}$ into the split Cartan torus
factor $(1 - q_v^{-1})^m$ and the off-diagonal deformed root product `deformedRootProd`. -/
theorem adjointInv_eq_torus_deformed {K : Type*} [Field K] {m : ℕ} (α : Fin m → Kˣ) (qv : Kˣ) :
    UnramifiedBesselEq.adjointInv α ((qv⁻¹ : Kˣ) : K) =
      (1 - ((qv⁻¹ : Kˣ) : K)) ^ m * deformedRootProd α qv := by
  rw [UnramifiedBesselEq.adjointInv_def, deformedRootProd]
  set x : K := ((qv⁻¹ : Kˣ) : K)
  have hsplit : ∀ i j : Fin m,
      1 - (α i : K) * (((α j)⁻¹ : Kˣ) : K) * x =
        (if i = j then 1 - x else 1) *
          (if i ≠ j then 1 - x * (α i : K) * (((α j)⁻¹ : Kˣ) : K) else 1) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
      ring
  simp_rw [hsplit, Finset.prod_mul_distrib]
  congr 1
  · simp
  · rw [offDiagPairs, Finset.prod_filter, Fintype.prod_prod_type]

/-- Sakellaridis-Venkatesh and Ichino-Ikeda cross-leaf Plancherel-Bessel synthesis: multiplying
the product Macdonald Plancherel kernel on $\mathrm{U}_{n+1} \times \mathrm{U}_n$ against the
unramified Ichino-Ikeda Bessel period ratio `UnramifiedBesselEq.besselPeriodAlg` recovers the
spherical Plancherel density `sphericalPlanchDen` scaled by $\mathrm{vol}_0 \cdot
\Delta_{\mathrm{U}_{n+1}, v}(q_v)^{-1} \cdot (1 - q_v^{-1})^{2n+1}$. -/
theorem sphericalPlanchDen_besselPeriod {K : Type*} [Field K] {n : ℕ}
    (B : UnramifiedBesselEq.BesselPair K n) (hT : IsTemperedPair (besselToSatakePair B))
    (hDelta : UnramifiedBesselEq.unitaryDelta ((B.halfStep ^ 2)⁻¹) (n + 1) ≠ 0)
    (hRS : UnramifiedBesselEq.baseChangeCentralInv B.bigSatake B.smallSatake
      (B.halfStep : K) ≠ 0) :
    macdonaldKernel B.bigSatake (B.halfStep⁻¹ ^ 2) hT.1 *
      macdonaldKernel B.smallSatake (B.halfStep⁻¹ ^ 2) hT.2.1 *
      UnramifiedBesselEq.besselPeriodAlg B hDelta hRS =
      B.compactVol *
        (((Units.mk0 (UnramifiedBesselEq.unitaryDelta ((B.halfStep ^ 2)⁻¹) (n + 1))
          hDelta)⁻¹ : Kˣ) : K) *
        (1 - (B.halfStep : K) ^ 2) ^ (2 * n + 1) *
        sphericalPlanchDen (besselToSatakePair B) hT := by
  have hq_inv : (((B.halfStep⁻¹ ^ 2)⁻¹ : Kˣ) : K) = (B.halfStep : K) ^ 2 := by
    simp [inv_pow]
  have hadL : UnramifiedBesselEq.adjointInv B.bigSatake ((B.halfStep : K) ^ 2) =
      (1 - (B.halfStep : K) ^ 2) ^ (n + 1) *
        deformedRootProd B.bigSatake (B.halfStep⁻¹ ^ 2) := by
    rw [← hq_inv]
    exact adjointInv_eq_torus_deformed B.bigSatake (B.halfStep⁻¹ ^ 2)
  have hadR : UnramifiedBesselEq.adjointInv B.smallSatake ((B.halfStep : K) ^ 2) =
      (1 - (B.halfStep : K) ^ 2) ^ n *
        deformedRootProd B.smallSatake (B.halfStep⁻¹ ^ 2) := by
    rw [← hq_inv]
    exact adjointInv_eq_torus_deformed B.smallSatake (B.halfStep⁻¹ ^ 2)
  have heul :
      ((∏ i : Fin (n + 1), ∏ j : Fin n,
          (1 - (B.bigSatake i : K) * (B.smallSatake j : K) * (B.halfStep : K))) *
        ∏ i : Fin (n + 1), ∏ j : Fin n,
          (1 - (((B.bigSatake i)⁻¹ : Kˣ) : K) * (((B.smallSatake j)⁻¹ : Kˣ) : K) *
            (B.halfStep : K)))⁻¹ =
      dualEulerWeight B.bigSatake B.smallSatake
        (pairInvSqrt (besselToSatakePair B)) hT.2.2 := by
    unfold dualEulerWeight pairInvSqrt besselToSatakePair
    simp only [inv_inv, Units.val_inv_eq_inv_val, Units.val_mk0]
    trans (∏ i : Fin (n + 1), ∏ j : Fin n,
      (1 - (B.halfStep : K) * (B.bigSatake i : K) * (B.smallSatake j : K)) *
        (1 - (B.halfStep : K) * (B.bigSatake i : K)⁻¹ * (B.smallSatake j : K)⁻¹))⁻¹
    · congr 1
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      ring
    · rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl (fun _ _ => (Finset.prod_inv_distrib ..).symm)
  rw [UnramifiedBesselEq.besselPeriodAlg_euler_def, sphericalPlanchDen, besselSpecRatio]
  have hL : (besselToSatakePair B).leftSatake = B.bigSatake := rfl
  have hR : (besselToSatakePair B).rightSatake = B.smallSatake := rfl
  have hQ : (besselToSatakePair B).qSqrt = B.halfStep⁻¹ := rfl
  simp_rw [hL, hR, hQ]
  rw [hadL, hadR, heul, show 2 * n + 1 = (n + 1) + n by omega, pow_add]
  ring
/-- Ground cross-leaf evaluation of `besselToSatakePair` at $q_v = 4$. -/
theorem besselToSatakePair_ratTwo_eval :
    pairQVal (besselToSatakePair UnramifiedBesselEq.besselPairRatTwo) = 4 ∧
      pairInvSqrt (besselToSatakePair UnramifiedBesselEq.besselPairRatTwo) = 1 / 2 ∧
      ((besselToSatakePair UnramifiedBesselEq.besselPairRatTwo).leftSatake 2 : ℚ) = 3 / 2 ∧
      ((besselToSatakePair UnramifiedBesselEq.besselPairRatTwo).rightSatake 0 : ℚ) = 2 / 3 := by
  obtain ⟨hh, hb, hs⟩ := UnramifiedBesselEq.besselPairRatTwo_fields
  unfold pairQVal pairInvSqrt besselToSatakePair
  dsimp only
  simp only [inv_inv, Units.val_inv_eq_inv_val, hh, hb, hs]
  norm_num

/-! ### Closed ground realizations at $q_v = 4$ and hypothesis-sharpness counterexamples -/
/-- Closed ground rank-two rational Satake tuple $\alpha = (1, 3) \in (\mathbb{Q}^\times)^2$. -/
def groundAlphaTwo : Fin 2 → ℚˣ := ![1, Units.mk0 3 (by norm_num)]
/-- Closed ground rational Satake scalar $\beta_0 = 5 \in \mathbb{Q}^\times$. -/
def groundBetaScalar : ℚˣ := Units.mk0 5 (by norm_num)
/-- First closed ground rank-$(3, 2)$ rational Satake pair
$P_A = ((1, 3, 5), (3, 7), 2)$ at residue cardinality $q_v = 2^2 = 4$. -/
def groundPairRatA : SatakePair ℚ 2 where
  leftSatake := ![1, Units.mk0 3 (by norm_num), Units.mk0 5 (by norm_num)]
  rightSatake := ![Units.mk0 3 (by norm_num), Units.mk0 7 (by norm_num)]
  qSqrt := Units.mk0 2 (by norm_num)
/-- Second distinct closed ground rank-$(3, 2)$ rational Satake pair
$P_B = ((-1, 1, 3), (-3, 3), -2)$ at residue cardinality $q_v = (-2)^2 = 4$. -/
def groundPairRatB : SatakePair ℚ 2 where
  leftSatake := ![Units.mk0 (-1) (by norm_num), 1, Units.mk0 3 (by norm_num)]
  rightSatake := ![Units.mk0 (-3) (by norm_num), Units.mk0 3 (by norm_num)]
  qSqrt := Units.mk0 (-2) (by norm_num)
/-- Closed ground rank-$(3, 2)$ unitary complex Satake pair
$P_U = ((1, i, -1), (-i, (3 + 4i)/5), 2)$ at residue cardinality $q_v = 2^2 = 4$. -/
noncomputable def groundPairUnitary : SatakePair ℂ 2 where
  leftSatake := ![1, Units.mk0 Complex.I Complex.I_ne_zero, Units.mk0 (-1) (by norm_num)]
  rightSatake :=
    ![Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero),
      Units.mk0 (((3 : ℂ) + 4 * Complex.I) / 5) (by norm_num [Complex.ext_iff])]
  qSqrt := Units.mk0 2 (by norm_num)

/-- Positive regularity witness: `groundAlphaTwo = (1, 3)` is a regular Satake tuple. -/
theorem groundAlphaTwo_regular : IsRegularSatake groundAlphaTwo := by
  simp only [IsRegularSatake, Function.Injective, Fin.forall_fin_two, groundAlphaTwo]
  norm_num

/-- Positive non-polar Macdonald witness: `groundAlphaTwo = (1, 3)` lies in the non-polar Macdonald
locus at $q_v = 4$. -/
theorem groundAlphaTwo_nonpolar :
    IsNonpolarRoot groundAlphaTwo (Units.mk0 (4 : ℚ) (by norm_num)) := by
  simp only [IsNonpolarRoot, Fin.forall_fin_two, groundAlphaTwo]
  norm_num

/-- Positive non-polar dual Euler witness in rank $(2, 2)$ at $t_v = 1/2$ ($q_v = 4$). -/
theorem groundRankTwoOne_euler_nonpolar :
    IsNonpolarEuler groundAlphaTwo
      ![groundBetaScalar, Units.mk0 (7 : ℚ) (by norm_num)] (1 / 2 : ℚ) := by
  simp only [IsNonpolarEuler, Fin.forall_fin_two, groundAlphaTwo, groundBetaScalar]
  norm_num

/-- Positive tempered-locus witness for the first rational rank-$(3, 2)$ pair `groundPairRatA`. -/
theorem groundPairRatA_tempered : IsTemperedPair groundPairRatA := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [IsNonpolarRoot, Fin.forall_fin_succ, IsEmpty.forall_iff, groundPairRatA, sq]
    norm_num
  · simp only [IsNonpolarRoot, Fin.forall_fin_two, groundPairRatA, sq]
    norm_num
  · simp only [IsNonpolarEuler, Fin.forall_fin_succ, IsEmpty.forall_iff,
      groundPairRatA, pairInvSqrt]
    norm_num

/-- Positive tempered-locus witness for the second rational rank-$(3, 2)$ pair `groundPairRatB`. -/
theorem groundPairRatB_tempered : IsTemperedPair groundPairRatB := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [IsNonpolarRoot, Fin.forall_fin_succ, IsEmpty.forall_iff, groundPairRatB, sq]
    norm_num
  · simp only [IsNonpolarRoot, Fin.forall_fin_two, groundPairRatB, sq]
    norm_num
  · simp only [IsNonpolarEuler, Fin.forall_fin_succ, IsEmpty.forall_iff,
      groundPairRatB, pairInvSqrt]
    norm_num

/-- Positive unitarity witness: both left and right Satake tuples of `groundPairUnitary` lie on the
unit circle $S^1 \subset \mathbb{C}^\times$. -/
theorem groundPairUnitary_unitary :
    IsUnitarySatake groundPairUnitary.leftSatake ∧
      IsUnitarySatake groundPairUnitary.rightSatake := by
  constructor
  · intro i
    fin_cases i
    · simp [groundPairUnitary]
    · simp [groundPairUnitary]
    · simp [groundPairUnitary]
  · intro j
    fin_cases j
    · simp [groundPairUnitary]
    · change ‖((3 : ℂ) + 4 * Complex.I) / 5‖ = 1
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      norm_num

private theorem offDiagPairs_two_eq : offDiagPairs 2 = {(0, 1), (1, 0)} := by decide

private theorem offDiagPairs_three_eq :
    offDiagPairs 3 = {(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)} := by decide

private theorem posRootPairs_three_eq : posRootPairs 3 = {(0, 1), (0, 2), (1, 2)} := by decide

/-- Closed ground evaluation of the Vandermonde, Gindikin-Karpelevich, and Macdonald invariants on
`groundAlphaTwo = (1, 3)` at $q_v = 4$. -/
theorem groundRankTwoOne_eval :
    (posRootPairs 2).card = 1 ∧
      (vandermondeUnit groundAlphaTwo groundAlphaTwo_regular : ℚ) = -2 ∧
      gindikinCFunc groundAlphaTwo (Units.mk0 (4 : ℚ) (by norm_num))
        groundAlphaTwo_regular = 11 / 8 ∧
      macdonaldKernel groundAlphaTwo (Units.mk0 (4 : ℚ) (by norm_num))
        groundAlphaTwo_nonpolar = -64 / 11 := by
  have hp2 : posRootPairs 2 = {(0, 1)} := by decide
  refine ⟨by decide, ?_, ?_, ?_⟩
  · norm_num [vandermondeUnit, vandermondeProd_fin_two, groundAlphaTwo]
  · rw [gindikinCFunc, hp2, Finset.prod_singleton]
    norm_num [groundAlphaTwo]
  · rw [macdonaldKernel, hp2, Finset.prod_singleton]
    norm_num [groundAlphaTwo]

/-- Closed ground evaluation of the descending Vandermonde matrix, Schur alternant, Schur
polynomial, complete homogeneous character, and dual Euler weight on `groundAlphaTwo = (1, 3)` and
`groundBetaScalar = 5` at $q_v = 4$. -/
theorem groundRankTwoOne_schur_eval :
    (vandermondeMat groundAlphaTwo).det = -2 ∧
      (schurAlternant groundAlphaTwo ![2, 0]).det = -26 ∧
      schurPoly groundAlphaTwo ![2, 0] groundAlphaTwo_regular = 13 ∧
      dualEulerWeight groundAlphaTwo ![groundBetaScalar, Units.mk0 (7 : ℚ) (by norm_num)]
        (1 / 2 : ℚ) groundRankTwoOne_euler_nonpolar = 62720 / 11453637 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [vandermondeMat_det_eq, vandermondeProd_fin_two]
    norm_num [groundAlphaTwo]
  · rw [Matrix.det_fin_two]
    norm_num [schurAlternant, groundAlphaTwo]
  · rw [schurPoly_rankTwo_hook, completeHomogTwo]
    norm_num [vandermondeUnit, vandermondeProd_fin_two, groundAlphaTwo]
  · rw [dualEulerWeight, Fin.prod_univ_two]
    simp only [Fin.prod_univ_two, groundAlphaTwo, groundBetaScalar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_one]
    norm_num

/-- Closed ground evaluation of `pairQVal`, `pairInvSqrt`, `besselSpecRatio`, and
`sphericalPlanchDen` on the first rational rank-$(3, 2)$ pair `groundPairRatA` at $q_v = 4$. -/
theorem groundPairRatA_eval :
    pairQVal groundPairRatA = 4 ∧
      pairInvSqrt groundPairRatA = 1 / 2 ∧
      besselSpecRatio groundPairRatA groundPairRatA_tempered = -245 / 73946288 ∧
      sphericalPlanchDen groundPairRatA groundPairRatA_tempered = 117440512 / 410517439475 := by
  have hdL : deformedRootProd groundPairRatA.leftSatake (groundPairRatA.qSqrt ^ 2) =
      -24871 / 921600 := by
    rw [deformedRootProd, offDiagPairs_three_eq]
    norm_num [groundPairRatA, sq]
  have hdR : deformedRootProd groundPairRatA.rightSatake (groundPairRatA.qSqrt ^ 2) =
      125 / 336 := by
    rw [deformedRootProd, offDiagPairs_two_eq]
    norm_num [groundPairRatA, sq]
  have hrL : rootDiffProd groundPairRatA.leftSatake = -256 / 225 := by
    rw [rootDiffProd, offDiagPairs_three_eq]
    norm_num [groundPairRatA]
  have hrR : rootDiffProd groundPairRatA.rightSatake = -16 / 21 := by
    rw [rootDiffProd, offDiagPairs_two_eq]
    norm_num [groundPairRatA]
  have heul : dualEulerWeight groundPairRatA.leftSatake groundPairRatA.rightSatake
      (pairInvSqrt groundPairRatA) groundPairRatA_tempered.2.2 = 5419008 / 16420697579 := by
    rw [dualEulerWeight, Fin.prod_univ_three]
    simp only [Fin.prod_univ_two, groundPairRatA, pairInvSqrt]
    norm_num
  refine ⟨by norm_num [pairQVal, groundPairRatA], by simp [pairInvSqrt, groundPairRatA], ?_, ?_⟩
  · rw [besselSpecRatio, hdL, hdR, heul]
    norm_num
  · rw [sphericalPlanchDen_bessel_cancel, hrL, hrR, heul]
    norm_num

/-- Closed ground evaluation of torus multiplication `groundPairRatA * groundPairRatB` and the
Sakellaridis-Venkatesh spherical Plancherel density on `groundPairRatB` at $q_v = 4$. -/
theorem groundPairRatB_eval :
    ((groundPairRatA * groundPairRatB).qSqrt : ℚ) = -4 ∧
      ((groundPairRatA * groundPairRatB).leftSatake 1 : ℚ) = 3 ∧
      ((groundPairRatA * groundPairRatB).rightSatake 1 : ℚ) = 21 ∧
      sphericalPlanchDen groundPairRatB groundPairRatB_tempered = 3057647616 / 761674375 := by
  have hrL : rootDiffProd groundPairRatB.leftSatake = -256 / 9 := by
    rw [rootDiffProd, offDiagPairs_three_eq]
    norm_num [groundPairRatB]
  have hrR : rootDiffProd groundPairRatB.rightSatake = 4 := by
    rw [rootDiffProd, offDiagPairs_two_eq]
    norm_num [groundPairRatB]
  have heul : dualEulerWeight groundPairRatB.leftSatake groundPairRatB.rightSatake
      (pairInvSqrt groundPairRatB) groundPairRatB_tempered.2.2 = -26873856 / 761674375 := by
    rw [dualEulerWeight, Fin.prod_univ_three]
    simp only [Fin.prod_univ_two, groundPairRatB, pairInvSqrt]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (groundPairRatA.qSqrt * groundPairRatB.qSqrt : ℚ) = -4
    norm_num [groundPairRatA, groundPairRatB]
  · change (groundPairRatA.leftSatake 1 * groundPairRatB.leftSatake 1 : ℚ) = 3
    norm_num [groundPairRatA, groundPairRatB]
  · change (groundPairRatA.rightSatake 1 * groundPairRatB.rightSatake 1 : ℚ) = 21
    norm_num [groundPairRatA, groundPairRatB]
  · rw [sphericalPlanchDen_bessel_cancel, hrL, hrR, heul]
    norm_num

private theorem groundPairUnitary_regular :
    IsRegularSatake groundPairUnitary.leftSatake ∧
      IsRegularSatake groundPairUnitary.rightSatake := by
  constructor
  · intro i j hij
    have hre := congrArg Complex.re hij
    have him := congrArg Complex.im hij
    fin_cases i
    · fin_cases j
      · rfl
      · simp [groundPairUnitary] at hre
      · norm_num [groundPairUnitary] at hre
    · fin_cases j
      · simp [groundPairUnitary] at hre
      · rfl
      · simp [groundPairUnitary] at him
    · fin_cases j
      · norm_num [groundPairUnitary] at hre
      · simp [groundPairUnitary] at him
      · rfl
  · intro i j hij
    have hre := congrArg Complex.re hij
    fin_cases i
    · fin_cases j
      · rfl
      · norm_num [groundPairUnitary] at hre
    · fin_cases j
      · norm_num [groundPairUnitary] at hre
      · rfl

/-- Closed ground evaluation of the polynomial Weyl discriminants $|\Delta(\alpha)|^2 = 16$,
$|\Delta(\beta)|^2 = 18/5$, and strict Dirac-mass Plancherel pairing positivity on the unitary
rank-$(3, 2)$ pair `groundPairUnitary` at $q_v = 4$. -/
theorem groundPairUnitary_planch_pos :
    Complex.normSq (vandermondeProd groundPairUnitary.leftSatake) = 16 ∧
      Complex.normSq (vandermondeProd groundPairUnitary.rightSatake) = 18 / 5 ∧
      0 < plancherelPairing (MeasureTheory.Measure.dirac (0 : ℕ))
        (fun _ : ℕ =>
          (sphericalPlanchDen groundPairUnitary
            ⟨isNonpolarRoot_of_unitary groundPairUnitary_unitary.1
              (by simp [groundPairUnitary, sq])
              (by norm_num [groundPairUnitary, sq]),
              isNonpolarRoot_of_unitary groundPairUnitary_unitary.2
                (by simp [groundPairUnitary, sq])
                (by norm_num [groundPairUnitary, sq]),
              isNonpolarEuler_of_unitary groundPairUnitary_unitary.1 groundPairUnitary_unitary.2
                (by norm_num [pairInvSqrt, groundPairUnitary])⟩).re)
        (fun _ : ℕ => (1 : ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [vandermondeProd, posRootPairs_three_eq]
    simp [groundPairUnitary, Complex.normSq_apply]
    norm_num
  · rw [vandermondeProd_fin_two]
    simp [groundPairUnitary, Complex.normSq_apply]
    norm_num
  · rw [plancherelPairing, MeasureTheory.integral_dirac]
    simp only [norm_one, one_pow, one_mul]
    exact sphericalPlanchDen_re_pos groundPairUnitary
      ⟨isNonpolarRoot_of_unitary groundPairUnitary_unitary.1
        (by simp [groundPairUnitary, sq])
        (by norm_num [groundPairUnitary, sq]),
        isNonpolarRoot_of_unitary groundPairUnitary_unitary.2
          (by simp [groundPairUnitary, sq])
          (by norm_num [groundPairUnitary, sq]),
        isNonpolarEuler_of_unitary groundPairUnitary_unitary.1 groundPairUnitary_unitary.2
          (by norm_num [pairInvSqrt, groundPairUnitary])⟩
      groundPairUnitary_unitary.1 groundPairUnitary_unitary.2
      groundPairUnitary_regular.1 groundPairUnitary_regular.2
      (by simp [groundPairUnitary])

/-- Sharpness of $2 \le q_v$: at the degenerate parameter $q_v = 1$, $D_1(\alpha) = D(\alpha)$,
$c_v(\alpha, 1) = 1$, and $\mu_{\mathrm{Mac}}(\alpha, 1) = 1$ identically, destroying the adjoint
$L(1, \mathrm{Ad})$ denominator ratio. -/
theorem sharpness_macdonald_q_eq_one {K : Type*} [Field K] {m : ℕ} (α : Fin m → Kˣ)
    (hreg : IsRegularSatake α) :
    deformedRootProd α 1 = rootDiffProd α ∧
      gindikinCFunc α 1 hreg = 1 ∧
      macdonaldKernel α 1
        (fun i j hij hz =>
          hij (hreg (mul_right_cancel₀ ((α j)⁻¹ : Kˣ).ne_zero
            (by
              rw [inv_one, Units.val_one, one_mul] at hz
              exact (sub_eq_zero.mp hz).symm.trans (Units.mul_inv (α j)).symm)))) = 1 := by
  have hd : deformedRootProd α 1 = rootDiffProd α := by
    simp [deformedRootProd, rootDiffProd]
  have hne : ∀ {i j : Fin m}, i ≠ j → 1 - (α i : K) * ((α j : K))⁻¹ ≠ 0 := by
    intro i j hij hz
    have h1 : (α i : K) * ((α j : K))⁻¹ = 1 := (sub_eq_zero.mp hz).symm
    have h2 : (α i : K) = (α j : K) := by
      calc
        (α i : K) = (α i : K) * ((α j : K))⁻¹ * (α j : K) := by
          rw [mul_assoc, inv_mul_cancel₀ (α j).ne_zero, mul_one]
        _ = (α j : K) := by rw [h1, one_mul]
    exact hij (hreg h2)
  refine ⟨hd, ?_, ?_⟩
  · rw [gindikinCFunc]
    refine Finset.prod_eq_one (fun p hp => ?_)
    rw [mem_posRootPairs_iff] at hp
    simp only [hp, ↓reduceDIte, inv_one, Units.val_one, one_mul, Units.val_inv_eq_inv_val,
      Units.val_mk0]
    exact mul_inv_cancel₀ (hne hp.ne)
  · unfold macdonaldKernel
    refine Finset.prod_eq_one (fun p hp => ?_)
    rw [mem_posRootPairs_iff] at hp
    simp only [hp, ↓reduceDIte, inv_one, Units.val_one, one_mul, Units.val_inv_eq_inv_val,
      Units.val_mk0]
    exact mul_inv_cancel₀ (mul_ne_zero (hne hp.ne) (hne hp.ne.symm))

/-- Sharpness of temperedness $\|t \alpha \beta\| < 1$: at the non-tempered boundary
$t \alpha \beta = 1$, the rank-one Schur-Cauchy series $\sum_{k=0}^\infty (t \alpha \beta)^k$ is
not summable in $\mathbb{C}$. -/
theorem sharpness_cauchy_not_summable {t : ℂ} {α β : ℂˣ}
    (h1 : t * (α : ℂ) * (β : ℂ) = 1) :
    ¬ Summable (fun k : ℕ => (t * (α : ℂ) * (β : ℂ)) ^ k) := by
  simp only [h1, one_pow]
  intro hs
  exact one_ne_zero (tendsto_const_nhds_iff.mp hs.tendsto_atTop_zero)

/-- Sharpness of Satake regularity: on any singular root wall $\alpha_i = \alpha_j$ with $i \ne j$,
the Macdonald Plancherel numerator $D(\alpha)$ vanishes identically. -/
theorem sharpness_singular_wall_zero {K : Type*} [Field K] {m : ℕ} (α : Fin m → Kˣ)
    {i j : Fin m} (hij : i ≠ j) (hwall : α i = α j) :
    rootDiffProd α = 0 := by
  rw [rootDiffProd]
  refine Finset.prod_eq_zero (mem_offDiagPairs_iff.mpr (show ((i, j) : Fin m × Fin m).1 ≠ (i, j).2
    from hij)) ?_
  dsimp only
  rw [hwall, Units.mul_inv, sub_self]

/-- Sharpness of `[CharZero K]`: for every rank $2 \le m$, the symmetric Weyl group cardinality
$|\mathfrak{S}_m| = m!$ vanishes in characteristic two (`ZMod 2`), obstructing $|W|^{-1}$
Plancherel normalization. -/
theorem sharpness_charTwo_weyl_zero {m : ℕ} (hm : 2 ≤ m) :
    (Fintype.card (Equiv.Perm (Fin m)) : ZMod 2) = 0 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  have hdvd : 2 ∣ Nat.factorial m := Nat.dvd_factorial (by norm_num) hm
  exact (ZMod.natCast_eq_zero_iff (Nat.factorial m) 2).mpr hdvd

end RepresentationTheory.PAdicGroups.SphericalPlanchDen

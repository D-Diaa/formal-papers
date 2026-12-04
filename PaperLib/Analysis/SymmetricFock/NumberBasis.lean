/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SymmetricFock.CreationAnnihilation
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Single-Mode Fock Number Basis, Finite-Particle Endomorphisms, Shifts, and Newton Normal Ordering

Develops the single-mode bosonic number basis `SymmetricFock.fockKet` on `SymFock ℂ`, total
ladder/number/weight endomorphisms on `FiniteParticleSubmodule H`, finite-dimensional physical
cutoff blocks `SymmetricFock.physicalSubmodule`, discrete shift identities on finite-particle and
unbounded domains, and falling-factorial normal ordering via Newton forward-difference series.

## Main declarations

* `SymmetricFock.fockKet`, `SymmetricFock.orthonormal_fockKet`,
  `SymmetricFock.orthogonal_span_fockKet_eq_bot`, `SymmetricFock.fockHilbertBasis`,
  `SymmetricFock.numberOp_fockKet`, `SymmetricFock.annihilOp_fockKet`,
  `SymmetricFock.createOp_fockKet`, `SymmetricFock.fockWeightOp_fockKet`
* `SymmetricFock.finiteParticleSubmodule_le_fockWeightDomain`,
  `SymmetricFock.finiteParticleSubmodule_le_numberOp_domain`,
  `SymmetricFock.annihilFin`, `SymmetricFock.createFin`, `SymmetricFock.numberFin`,
  `SymmetricFock.weightFin`, `SymmetricFock.weightFinZ`,
  `SymmetricFock.numberFin_eq_createFin_comp_annihilFin`,
  `SymmetricFock.annihilFin_one_comp_createFin_one_sub`
* `SymmetricFock.physicalSubmodule`, `SymmetricFock.physicalBasis`,
  `SymmetricFock.finrank_physicalSubmodule`, `SymmetricFock.physicalProj`,
  `SymmetricFock.blockCompress`, `SymmetricFock.blockMatrix`, `SymmetricFock.blockMatrix_apply`
* `SymmetricFock.shiftDown`, `SymmetricFock.annihilFin_one_comp_weightFin`,
  `SymmetricFock.weightFin_comp_createFin_one`, `SymmetricFock.weightFin_comp_annihilFin_one`,
  `SymmetricFock.createFin_one_comp_weightFin`, `SymmetricFock.annihilFin_one_comp_weightFinZ`,
  `SymmetricFock.weightFinZ_comp_createFin_one`, `SymmetricFock.weightFinZ_comp_annihilFin_one`,
  `SymmetricFock.createFin_one_comp_weightFinZ`, `SymmetricFock.annihilOp_one_fockWeightOp`,
  `SymmetricFock.fockWeightOp_createOp_one`
* `SymmetricFock.fwdDiff`, `SymmetricFock.fwdDiff_iter_eq_binomial_sum`,
  `SymmetricFock.newtonInterp`, `SymmetricFock.newtonInterp_eq_of_le`,
  `SymmetricFock.createFin_pow_mul_annihilFin_pow`, `SymmetricFock.newton_normal_order_eq`,
  `SymmetricFock.newton_normal_order_physicalSubmodule`
-/

@[expose] public section

noncomputable section

open Complex Filter Set Submodule
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace SymmetricFock

open PaperLib.SymmetricFock

universe u

private theorem memℓp_two_of_finite_support {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    {f : ∀ n : ℕ, E n} (hf : {n : ℕ | f n ≠ 0}.Finite) : Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  refine summable_of_ne_finset_zero (s := hf.toFinset) fun n hn ↦ ?_
  have h0 : f n = 0 := by
    by_contra hne
    exact hn (hf.mem_toFinset.mpr hne)
  rw [h0, norm_zero, zero_pow two_ne_zero]

/-! ### 1. Single-Mode Fock Number Basis (`H = ℂ`) -/

section NumberBasis

private theorem symSector_complex_eq_smul (m : ℕ) (ψ : SymSector ℂ m) :
    ψ = ⟪symPow m (1 : ℂ), ψ⟫_ℂ • symPow m (1 : ℂ) := by
  let K : Submodule ℂ (SymSector ℂ m) := Submodule.span ℂ ({symPow m (1 : ℂ)} : Set (SymSector ℂ m))
  have hK_fin : FiniteDimensional ℂ K := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  have hK_closed : IsClosed (K : Set (SymSector ℂ m)) := K.isClosed_of_finiteDimensional
  have hspan_le : Submodule.span ℂ (Set.range (symPow (H := ℂ) m)) ≤ K := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨f, rfl⟩
    rw [show symPow m f = symPow m (f • (1 : ℂ)) by simp, symPow_smul]
    exact K.smul_mem (f ^ m) (Submodule.subset_span (Set.mem_singleton _))
  have htop : (⊤ : Submodule ℂ (SymSector ℂ m)) ≤ K := by
    calc
      (⊤ : Submodule ℂ (SymSector ℂ m)) =
          (Submodule.span ℂ (Set.range (symPow (H := ℂ) m))).topologicalClosure :=
        (topologicalClosure_span_range_symPow m).symm
      _ ≤ K.topologicalClosure := Submodule.topologicalClosure_mono hspan_le
      _ = K := hK_closed.submodule_topologicalClosure_eq
  have hmem : ψ ∈ K := htop Submodule.mem_top
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, rfl⟩ := hmem
  rw [inner_smul_right, inner_symPow]; simp

private theorem norm_annihilSector_one (n : ℕ) (ψ : SymSector ℂ (n + 1)) :
    ‖annihilSector n (1 : ℂ) ψ‖ = Real.sqrt (n + 1 : ℝ) * ‖ψ‖ := by
  conv_lhs => rw [symSector_complex_eq_smul (n + 1) ψ]
  rw [map_smul, annihilSector_symPow, smul_smul, norm_smul, norm_symPow, norm_one, one_pow,
    mul_one, Complex.norm_mul, Complex.norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), show ‖⟪(1 : ℂ), (1 : ℂ)⟫_ℂ‖ = 1 by simp, mul_one,
    mul_comm]
  congr 1
  conv_rhs => rw [symSector_complex_eq_smul (n + 1) ψ]
  rw [norm_smul, norm_symPow, norm_one, one_pow, mul_one]

private theorem norm_createSector_one (n : ℕ) (ψ : SymSector ℂ n) :
    ‖createSector n (1 : ℂ) ψ‖ = Real.sqrt (n + 1 : ℝ) * ‖ψ‖ := by
  conv_lhs => rw [symSector_complex_eq_smul n ψ]
  rw [map_smul, createSector_symPow_self, smul_smul, norm_smul, norm_symPow, norm_one, one_pow,
    mul_one, Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_comm]
  congr 1
  conv_rhs => rw [symSector_complex_eq_smul n ψ]
  rw [norm_smul, norm_symPow, norm_one, one_pow, mul_one]

private theorem createSector_one_annihilSector_one (n : ℕ) (ψ : SymSector ℂ (n + 1)) :
    createSector n (1 : ℂ) (annihilSector n (1 : ℂ) ψ) = ((n + 1 : ℕ) : ℂ) • ψ := by
  conv_lhs => rw [symSector_complex_eq_smul (n + 1) ψ]
  simp only [map_smul, annihilSector_symPow, createSector_symPow_self, smul_smul]
  rw [show ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ = 1 by simp, mul_one]
  have hsq : ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) =
      ((n + 1 : ℕ) : ℂ) := by
    push_cast
    exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ n + 1)
  rw [mul_assoc, hsq, mul_comm]
  conv_rhs => rw [symSector_complex_eq_smul (n + 1) ψ]
  rw [smul_smul]

/-- The $n$-photon Fock number state $|n\rangle = \mathrm{sectorIncl}\,n\,(1^{\otimes n})$ in
`SymFock ℂ`. -/
def fockKet (n : ℕ) : SymFock ℂ := sectorIncl n (symPow n (1 : ℂ))

/-- Unfolding lemma for `fockKet n`. -/
theorem fockKet_def (n : ℕ) : fockKet n = sectorIncl n (symPow n (1 : ℂ)) := rfl

/-- The $0$-photon state `fockKet 0` equals `vacuum`. -/
@[simp] theorem fockKet_zero : fockKet 0 = vacuum := by
  rw [fockKet_def, vacuum_def, symPow_zero_eq_const (1 : ℂ) (0 : ℂ)]

/-- Coordinate of `fockKet n` in its own sector `n`. -/
@[simp] theorem fockKet_apply_same (n : ℕ) : fockKet n n = symPow n (1 : ℂ) :=
  sectorIncl_apply_same n _

/-- Coordinate of `fockKet n` in any distinct sector `m ≠ n` vanishes. -/
theorem fockKet_apply_of_ne {n m : ℕ} (h : m ≠ n) : fockKet n m = 0 :=
  sectorIncl_apply_of_ne h _

/-- Every Fock number state `fockKet n` is normalized: `‖fockKet n‖ = 1`. -/
@[simp] theorem norm_fockKet (n : ℕ) : ‖fockKet n‖ = 1 := by
  rw [fockKet_def, norm_sectorIncl, norm_symPow, norm_one, one_pow]

/-- Inner product between Fock number states `⟪fockKet m, fockKet n⟫_ℂ = δ_{m, n}`. -/
@[simp] theorem inner_fockKet (m n : ℕ) :
    ⟪fockKet m, fockKet n⟫_ℂ = if m = n then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [fockKet_def, inner_sectorIncl_left, sectorIncl_apply_same, inner_symPow]; simp
  · rw [fockKet_def, fockKet_def, inner_sectorIncl_left, sectorIncl_apply_of_ne h,
      inner_zero_right]

/-- The Fock number states `fockKet : ℕ → SymFock ℂ` form an orthonormal family. -/
theorem orthonormal_fockKet : Orthonormal ℂ fockKet :=
  orthonormal_iff_ite.mpr inner_fockKet

/-- Totality of `fockKet`: the orthogonal complement of `span ℂ (Set.range fockKet)` is `⊥`. -/
theorem orthogonal_span_fockKet_eq_bot :
    (Submodule.span ℂ (Set.range fockKet))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro Ψ hΨ
  refine eq_zero_of_forall_inner_expVec_eq_zero fun f ↦ ?_
  have hket : ∀ n : ℕ, ⟪Ψ n, symPow n (1 : ℂ)⟫_ℂ = 0 := fun n ↦ by
    have horth := (Submodule.mem_orthogonal' _ Ψ).mp hΨ (fockKet n)
      (Submodule.subset_span ⟨n, rfl⟩)
    rw [fockKet_def, inner_sectorIncl_right] at horth
    exact horth
  have hsym : ∀ n : ℕ, ⟪Ψ n, symPow n f⟫_ℂ = 0 := fun n ↦ by
    rw [show symPow n f = symPow n (f • (1 : ℂ)) by simp, symPow_smul, inner_smul_right, hket n,
      mul_zero]
  rw [lp.inner_eq_tsum]
  have hzero : ∀ n : ℕ, ⟪Ψ n, expVec f n⟫_ℂ = 0 := fun n ↦ by
    rw [expVec_apply, inner_smul_right, hsym n, mul_zero]
  simp only [hzero, tsum_zero]

/-- The closed linear span of `{fockKet n | n ∈ ℕ}` equals `SymFock ℂ`. -/
@[simp] theorem topologicalClosure_span_range_fockKet :
    (Submodule.span ℂ (Set.range fockKet)).topologicalClosure = ⊤ :=
  Submodule.topologicalClosure_eq_top_iff.mpr orthogonal_span_fockKet_eq_bot

/-- Density of `span ℂ (Set.range fockKet)` in `SymFock ℂ`. -/
theorem dense_span_range_fockKet :
    Dense (Submodule.span ℂ (Set.range fockKet) : Set (SymFock ℂ)) :=
  Submodule.dense_iff_topologicalClosure_eq_top.mpr topologicalClosure_span_range_fockKet

/-- The canonical Hilbert basis of `SymFock ℂ` formed by the Fock number states `fockKet`. -/
def fockHilbertBasis : HilbertBasis ℕ ℂ (SymFock ℂ) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_fockKet orthogonal_span_fockKet_eq_bot

/-- Coercion of `fockHilbertBasis` to a sequence in `SymFock ℂ` equals `fockKet`. -/
@[simp] theorem coe_fockHilbertBasis : ⇑fockHilbertBasis = fockKet :=
  HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_fockKet orthogonal_span_fockKet_eq_bot

/-- Every Fock number state `fockKet n` belongs to `FiniteParticleSubmodule ℂ`. -/
theorem fockKet_mem_finiteParticleSubmodule (n : ℕ) :
    fockKet n ∈ FiniteParticleSubmodule ℂ :=
  sectorIncl_mem_finiteParticleSubmodule n _

/-- Every Fock number state `fockKet n` belongs to `fockWeightDomain w`. -/
theorem fockKet_mem_fockWeightDomain (w : ℕ → ℂ) (n : ℕ) :
    fockKet n ∈ fockWeightDomain (H := ℂ) w :=
  sectorIncl_mem_fockWeightDomain w n _

/-- Every Fock number state `fockKet n` belongs to `(numberOp (H := ℂ)).domain`. -/
theorem fockKet_mem_numberOp_domain (n : ℕ) :
    fockKet n ∈ (numberOp (H := ℂ)).domain :=
  sectorIncl_mem_fockWeightDomain _ n _

/-- Every Fock number state `fockKet n` belongs to `(numberOpSqrt (H := ℂ)).domain`. -/
theorem fockKet_mem_numberOpSqrt_domain (n : ℕ) :
    fockKet n ∈ (numberOpSqrt (H := ℂ)).domain :=
  sectorIncl_mem_fockWeightDomain _ n _

/-- Every Fock number state `fockKet n` belongs to `(numberOpShiftSqrt (H := ℂ)).domain`. -/
theorem fockKet_mem_numberOpShiftSqrt_domain (n : ℕ) :
    fockKet n ∈ (numberOpShiftSqrt (H := ℂ)).domain :=
  sectorIncl_mem_fockWeightDomain _ n _

/-- Action of `fockWeightOp w` on `fockKet n`: `fockWeightOp w |n⟩ = w n • |n⟩`. -/
@[simp] theorem fockWeightOp_fockKet (w : ℕ → ℂ) (n : ℕ)
    (h : fockKet n ∈ (fockWeightOp (H := ℂ) w).domain) :
    fockWeightOp w ⟨fockKet n, h⟩ = w n • fockKet n :=
  fockWeightOp_sectorIncl w n (symPow n (1 : ℂ))

/-- Action of `numberOp` on `fockKet n`: `N |n⟩ = n • |n⟩`. -/
@[simp] theorem numberOp_fockKet (n : ℕ) (h : fockKet n ∈ (numberOp (H := ℂ)).domain) :
    numberOp ⟨fockKet n, h⟩ = (n : ℂ) • fockKet n :=
  fockWeightOp_sectorIncl (fun m : ℕ ↦ (m : ℂ)) n (symPow n (1 : ℂ))

/-- Action of `annihilOp 1` on `fockKet 0`: `a(1) |0⟩ = 0`. -/
theorem annihilOp_fockKet_zero (h : fockKet 0 ∈ (annihilOp (1 : ℂ)).domain) :
    annihilOp (1 : ℂ) ⟨fockKet 0, h⟩ = 0 := by
  refine lp.ext (funext fun m ↦ ?_)
  change annihilSector m (1 : ℂ) (fockKet 0 (m + 1)) = 0
  rw [fockKet_apply_of_ne (Nat.succ_ne_zero m), map_zero]

/-- Action of `annihilOp 1` on `fockKet (n + 1)`: `a(1) |n + 1⟩ = √(n + 1) • |n⟩`. -/
@[simp] theorem annihilOp_fockKet_succ (n : ℕ)
    (h : fockKet (n + 1) ∈ (annihilOp (1 : ℂ)).domain) :
    annihilOp (1 : ℂ) ⟨fockKet (n + 1), h⟩ =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • fockKet n := by
  refine lp.ext (funext fun m ↦ ?_)
  change annihilSector m (1 : ℂ) (fockKet (n + 1) (m + 1)) =
    (((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • fockKet n) m
  rw [lp.coeFn_smul, Pi.smul_apply]
  rcases eq_or_ne m n with rfl | hmn
  · rw [fockKet_apply_same, fockKet_apply_same, annihilSector_symPow]; simp
  · rw [fockKet_apply_of_ne (Nat.succ_ne_succ_iff.mpr hmn), map_zero,
      fockKet_apply_of_ne hmn, smul_zero]

/-- Unified action of `annihilOp 1` on `fockKet n`: `a(1) |n⟩ = √n • |n - 1⟩`. -/
theorem annihilOp_fockKet (n : ℕ) (h : fockKet n ∈ (annihilOp (1 : ℂ)).domain) :
    annihilOp (1 : ℂ) ⟨fockKet n, h⟩ = ((Real.sqrt (n : ℝ) : ℝ) : ℂ) • fockKet (n - 1) := by
  cases n with
  | zero => rw [annihilOp_fockKet_zero h]; simp
  | succ m => simpa using annihilOp_fockKet_succ m h

/-- Action of `createOp 1` on `fockKet n`: `a^*(1) |n⟩ = √(n + 1) • |n + 1⟩`. -/
@[simp] theorem createOp_fockKet (n : ℕ) (h : fockKet n ∈ (createOp (1 : ℂ)).domain) :
    createOp (1 : ℂ) ⟨fockKet n, h⟩ = ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • fockKet (n + 1) := by
  refine lp.ext (funext fun m ↦ ?_)
  rw [lp.coeFn_smul, Pi.smul_apply]
  cases m with
  | zero =>
    change (0 : SymSector ℂ 0) = _
    rw [fockKet_apply_of_ne (Nat.zero_ne_add_one n), smul_zero]
  | succ k =>
    change createSector k (1 : ℂ) (fockKet n k) = _
    rcases eq_or_ne k n with rfl | hkn
    · rw [fockKet_apply_same, fockKet_apply_same, createSector_symPow_self]
    · rw [fockKet_apply_of_ne hkn, map_zero, fockKet_apply_of_ne (Nat.succ_ne_succ_iff.mpr hkn),
        smul_zero]

end NumberBasis

/-! ### 2. Total Endomorphisms on `FiniteParticleSubmodule` and Physical Blocks -/

section FiniteParticleEndomorphisms

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Characterization of `FiniteParticleSubmodule H` by existence of a sector cutoff `N`. -/
theorem mem_finiteParticleSubmodule_iff_exists_cutoff {Ψ : SymFock H} :
    Ψ ∈ FiniteParticleSubmodule H ↔ ∃ N : ℕ, ∀ n ≥ N, Ψ n = 0 := by
  rw [mem_finiteParticleSubmodule_iff]
  constructor
  · intro hΨ
    refine ⟨hΨ.toFinset.sup Nat.succ, fun n hn ↦ ?_⟩
    by_contra h0
    exact Nat.not_succ_le_self n ((Finset.le_sup (f := Nat.succ) (hΨ.mem_toFinset.mpr h0)).trans hn)
  · rintro ⟨N, hN⟩
    refine (Finset.range N).finite_toSet.subset fun n hn ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hle
    exact hn (hN n (not_lt.mp hle))

/-- `FiniteParticleSubmodule H` is contained in `fockWeightDomain w` for every weight `w`. -/
theorem finiteParticleSubmodule_le_fockWeightDomain (w : ℕ → ℂ) :
    FiniteParticleSubmodule H ≤ fockWeightDomain (H := H) w := by
  intro Ψ hΨ
  rw [mem_fockWeightDomain_iff]
  refine memℓp_two_of_finite_support (hΨ.subset fun n hn h0 ↦ hn ?_)
  rw [h0, smul_zero]

/-- `FiniteParticleSubmodule H` is contained in `(fockWeightOp w).domain` for every `w`. -/
theorem finiteParticleSubmodule_le_fockWeightOp_domain (w : ℕ → ℂ) :
    FiniteParticleSubmodule H ≤ (fockWeightOp (H := H) w).domain :=
  finiteParticleSubmodule_le_fockWeightDomain w

/-- `FiniteParticleSubmodule H` is contained in `(numberOp (H := H)).domain`. -/
theorem finiteParticleSubmodule_le_numberOp_domain :
    FiniteParticleSubmodule H ≤ (numberOp (H := H)).domain :=
  finiteParticleSubmodule_le_fockWeightDomain _

/-- `FiniteParticleSubmodule H` is contained in `(numberOpSqrt (H := H)).domain`. -/
theorem finiteParticleSubmodule_le_numberOpSqrt_domain :
    FiniteParticleSubmodule H ≤ (numberOpSqrt (H := H)).domain :=
  finiteParticleSubmodule_le_fockWeightDomain _

/-- `FiniteParticleSubmodule H` is contained in `(numberOpShiftSqrt (H := H)).domain`. -/
theorem finiteParticleSubmodule_le_numberOpShiftSqrt_domain :
    FiniteParticleSubmodule H ≤ (numberOpShiftSqrt (H := H)).domain :=
  finiteParticleSubmodule_le_fockWeightDomain _

/-- `fockWeightOp w` preserves `FiniteParticleSubmodule H` for every `w : ℕ → ℂ`. -/
theorem fockWeightOp_mem_finiteParticleSubmodule (w : ℕ → ℂ) {Ψ : SymFock H}
    (hΨ : Ψ ∈ FiniteParticleSubmodule H) :
    fockWeightOp w ⟨Ψ, finiteParticleSubmodule_le_fockWeightDomain w hΨ⟩ ∈
      FiniteParticleSubmodule H := by
  refine hΨ.subset fun n hn h0 ↦ hn ?_
  rw [fockWeightOp_apply, h0, smul_zero]

/-- `numberOp` preserves `FiniteParticleSubmodule H`. -/
theorem numberOp_mem_finiteParticleSubmodule {Ψ : SymFock H}
    (hΨ : Ψ ∈ FiniteParticleSubmodule H) :
    numberOp ⟨Ψ, finiteParticleSubmodule_le_numberOp_domain hΨ⟩ ∈ FiniteParticleSubmodule H :=
  fockWeightOp_mem_finiteParticleSubmodule _ hΨ

/-- `annihilOp f` preserves `FiniteParticleSubmodule H`. -/
theorem annihilOp_mem_finiteParticleSubmodule (f : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ FiniteParticleSubmodule H) :
    annihilOp f ⟨Ψ, finiteParticleSubmodule_le_numberOpSqrt_domain hΨ⟩ ∈
      FiniteParticleSubmodule H := by
  obtain ⟨N, hN⟩ := mem_finiteParticleSubmodule_iff_exists_cutoff.mp hΨ
  refine mem_finiteParticleSubmodule_iff_exists_cutoff.mpr ⟨N, fun n hn ↦ ?_⟩
  change annihilSector n f (Ψ (n + 1)) = 0
  rw [hN (n + 1) (Nat.le_succ_of_le hn), map_zero]

/-- `createOp f` preserves `FiniteParticleSubmodule H`. -/
theorem createOp_mem_finiteParticleSubmodule (f : H) {Ψ : SymFock H}
    (hΨ : Ψ ∈ FiniteParticleSubmodule H) :
    createOp f ⟨Ψ, finiteParticleSubmodule_le_numberOpSqrt_domain hΨ⟩ ∈
      FiniteParticleSubmodule H := by
  obtain ⟨N, hN⟩ := mem_finiteParticleSubmodule_iff_exists_cutoff.mp hΨ
  refine mem_finiteParticleSubmodule_iff_exists_cutoff.mpr ⟨N + 1, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  change createSector (k + N) f (Ψ (k + N)) = 0
  rw [hN (k + N) (Nat.le_add_left N k), map_zero]

/-- Total annihilation endomorphism `annihilFin f` on `FiniteParticleSubmodule H`. -/
def annihilFin (f : H) : FiniteParticleSubmodule H →ₗ[ℂ] FiniteParticleSubmodule H where
  toFun Ψ := ⟨annihilOp f ⟨Ψ.1, finiteParticleSubmodule_le_numberOpSqrt_domain Ψ.2⟩,
    annihilOp_mem_finiteParticleSubmodule f Ψ.2⟩
  map_add' Ψ Φ := Subtype.ext <| (annihilOp f).map_add ⟨Ψ.1, _⟩ ⟨Φ.1, _⟩
  map_smul' c Ψ := Subtype.ext <| (annihilOp f).map_smul c ⟨Ψ.1, _⟩

/-- Total creation endomorphism `createFin f` on `FiniteParticleSubmodule H`. -/
def createFin (f : H) : FiniteParticleSubmodule H →ₗ[ℂ] FiniteParticleSubmodule H where
  toFun Ψ := ⟨createOp f ⟨Ψ.1, finiteParticleSubmodule_le_numberOpSqrt_domain Ψ.2⟩,
    createOp_mem_finiteParticleSubmodule f Ψ.2⟩
  map_add' Ψ Φ := Subtype.ext <| (createOp f).map_add ⟨Ψ.1, _⟩ ⟨Φ.1, _⟩
  map_smul' c Ψ := Subtype.ext <| (createOp f).map_smul c ⟨Ψ.1, _⟩

/-- Total number endomorphism `numberFin` on `FiniteParticleSubmodule H`. -/
def numberFin : FiniteParticleSubmodule H →ₗ[ℂ] FiniteParticleSubmodule H where
  toFun Ψ := ⟨numberOp ⟨Ψ.1, finiteParticleSubmodule_le_numberOp_domain Ψ.2⟩,
    numberOp_mem_finiteParticleSubmodule Ψ.2⟩
  map_add' Ψ Φ := Subtype.ext <| numberOp.map_add ⟨Ψ.1, _⟩ ⟨Φ.1, _⟩
  map_smul' c Ψ := Subtype.ext <| numberOp.map_smul c ⟨Ψ.1, _⟩

/-- Total sector-weight endomorphism `weightFin w` on `FiniteParticleSubmodule H`. -/
def weightFin (w : ℕ → ℂ) : FiniteParticleSubmodule H →ₗ[ℂ] FiniteParticleSubmodule H where
  toFun Ψ := ⟨fockWeightOp w ⟨Ψ.1, finiteParticleSubmodule_le_fockWeightOp_domain w Ψ.2⟩,
    fockWeightOp_mem_finiteParticleSubmodule w Ψ.2⟩
  map_add' Ψ Φ := Subtype.ext <| (fockWeightOp w).map_add ⟨Ψ.1, _⟩ ⟨Φ.1, _⟩
  map_smul' c Ψ := Subtype.ext <| (fockWeightOp w).map_smul c ⟨Ψ.1, _⟩

/-- Total `ℤ`-indexed sector-weight endomorphism `weightFinZ w` on `FiniteParticleSubmodule H`. -/
def weightFinZ (w : ℤ → ℂ) : FiniteParticleSubmodule H →ₗ[ℂ] FiniteParticleSubmodule H :=
  weightFin (fun n : ℕ ↦ w (n : ℤ))

/-- Unfolding lemma for `weightFinZ`. -/
theorem weightFinZ_def (w : ℤ → ℂ) :
    (weightFinZ (H := H) w) = weightFin (fun n : ℕ ↦ w (n : ℤ)) := rfl

/-- Coercion of `annihilFin f Ψ` to `SymFock H`. -/
@[grind =] theorem coe_annihilFin (f : H) (Ψ : FiniteParticleSubmodule H) :
    (annihilFin f Ψ : SymFock H) =
      annihilOp f ⟨Ψ.1, finiteParticleSubmodule_le_numberOpSqrt_domain Ψ.2⟩ := rfl

/-- Coercion of `createFin f Ψ` to `SymFock H`. -/
@[grind =] theorem coe_createFin (f : H) (Ψ : FiniteParticleSubmodule H) :
    (createFin f Ψ : SymFock H) =
      createOp f ⟨Ψ.1, finiteParticleSubmodule_le_numberOpSqrt_domain Ψ.2⟩ := rfl

/-- Coercion of `numberFin Ψ` to `SymFock H`. -/
@[grind =] theorem coe_numberFin (Ψ : FiniteParticleSubmodule H) :
    (numberFin Ψ : SymFock H) =
      numberOp ⟨Ψ.1, finiteParticleSubmodule_le_numberOp_domain Ψ.2⟩ := rfl

/-- Coercion of `weightFin w Ψ` to `SymFock H`. -/
@[grind =] theorem coe_weightFin (w : ℕ → ℂ) (Ψ : FiniteParticleSubmodule H) :
    (weightFin w Ψ : SymFock H) =
      fockWeightOp w ⟨Ψ.1, finiteParticleSubmodule_le_fockWeightDomain w Ψ.2⟩ := rfl

/-- Coercion of `weightFinZ w Ψ` to `SymFock H`. -/
@[grind =] theorem coe_weightFinZ (w : ℤ → ℂ) (Ψ : FiniteParticleSubmodule H) :
    (weightFinZ w Ψ : SymFock H) =
      fockWeightOp (fun n : ℕ ↦ w (n : ℤ))
        ⟨Ψ.1, finiteParticleSubmodule_le_fockWeightDomain _ Ψ.2⟩ := rfl

/-- Sector coordinate of `annihilFin f Ψ`. -/
@[simp] theorem annihilFin_apply (f : H) (Ψ : FiniteParticleSubmodule H) (n : ℕ) :
    (annihilFin f Ψ : SymFock H) n = annihilSector n f ((Ψ : SymFock H) (n + 1)) := rfl

/-- Zero-sector coordinate of `createFin f Ψ`. -/
@[simp] theorem createFin_apply_zero (f : H) (Ψ : FiniteParticleSubmodule H) :
    (createFin f Ψ : SymFock H) 0 = 0 := rfl

/-- Positive-sector coordinate of `createFin f Ψ`. -/
@[simp] theorem createFin_apply_succ (f : H) (Ψ : FiniteParticleSubmodule H) (n : ℕ) :
    (createFin f Ψ : SymFock H) (n + 1) = createSector n f ((Ψ : SymFock H) n) := rfl

/-- Sector coordinate of `numberFin Ψ`. -/
@[simp] theorem numberFin_apply (Ψ : FiniteParticleSubmodule H) (n : ℕ) :
    (numberFin Ψ : SymFock H) n = (n : ℂ) • (Ψ : SymFock H) n := rfl

/-- Sector coordinate of `weightFin w Ψ`. -/
@[simp] theorem weightFin_apply (w : ℕ → ℂ) (Ψ : FiniteParticleSubmodule H) (n : ℕ) :
    (weightFin w Ψ : SymFock H) n = w n • (Ψ : SymFock H) n := rfl

/-- Sector coordinate of `weightFinZ w Ψ`. -/
@[simp] theorem weightFinZ_apply (w : ℤ → ℂ) (Ψ : FiniteParticleSubmodule H) (n : ℕ) :
    (weightFinZ w Ψ : SymFock H) n = w (n : ℤ) • (Ψ : SymFock H) n := rfl

private theorem endFinite_ext {S T : FiniteParticleSubmodule H →ₗ[ℂ] FiniteParticleSubmodule H}
    (h : ∀ (Ψ : FiniteParticleSubmodule H) (n : ℕ), (S Ψ : SymFock H) n = (T Ψ : SymFock H) n) :
    S = T :=
  LinearMap.ext fun Ψ ↦ Subtype.ext (lp.ext (funext (h Ψ)))

/-- `weightFin 0 = 0`. -/
@[simp] theorem weightFin_zero : weightFin (H := H) 0 = 0 := by
  refine endFinite_ext fun Ψ n ↦ ?_; simp

/-- `weightFin 1 = LinearMap.id`. -/
@[simp] theorem weightFin_one : weightFin (H := H) 1 = LinearMap.id := by
  refine endFinite_ext fun Ψ n ↦ ?_; simp

/-- Additivity `weightFin (u + v) = weightFin u + weightFin v`. -/
theorem weightFin_add (u v : ℕ → ℂ) :
    weightFin (H := H) (u + v) = weightFin u + weightFin v := by
  refine endFinite_ext fun Ψ n ↦ ?_; simp [add_smul]

/-- Subtractivity `weightFin (u - v) = weightFin u - weightFin v`. -/
theorem weightFin_sub (u v : ℕ → ℂ) :
    weightFin (H := H) (u - v) = weightFin u - weightFin v := by
  refine endFinite_ext fun Ψ n ↦ ?_; simp [sub_smul]

/-- Scalar homogeneity `weightFin (c • u) = c • weightFin u`. -/
theorem weightFin_smul (c : ℂ) (u : ℕ → ℂ) :
    weightFin (H := H) (c • u) = c • weightFin u := by
  refine endFinite_ext fun Ψ n ↦ ?_; simp [smul_smul]

/-- Multiplicativity `weightFin (u * v) = weightFin u ∘ₗ weightFin v`. -/
theorem weightFin_mul (u v : ℕ → ℂ) :
    weightFin (H := H) (u * v) = weightFin u ∘ₗ weightFin v := by
  refine endFinite_ext fun Ψ n ↦ ?_; simp [mul_smul]

/-- Finite sums of weighted endomorphisms `∑ k ∈ s, c k • weightFin (w k)`. -/
theorem weightFin_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (w : ι → ℕ → ℂ) :
    (∑ k ∈ s, c k • weightFin (H := H) (w k)) =
      weightFin (fun n : ℕ ↦ ∑ k ∈ s, c k * w k n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact weightFin_zero.symm
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← weightFin_smul, ← weightFin_add]
    congr 1; ext n; rw [Finset.sum_insert ha]; rfl

/-- Exact bosonic CCR on `FiniteParticleSubmodule H`:
`annihilFin f ∘ₗ createFin g - createFin g ∘ₗ annihilFin f = ⟪f, g⟫_ℂ • LinearMap.id`. -/
theorem annihilFin_comp_createFin_sub (f g : H) :
    annihilFin f ∘ₗ createFin g - createFin g ∘ₗ annihilFin f =
      ⟪f, g⟫_ℂ • LinearMap.id := by
  refine endFinite_ext fun Ψ n ↦ ?_
  have h := annihilOp_createOp_sub_createOp_annihilOp f g
    (finiteParticleSubmodule_le_numberOp_domain Ψ.2)
  exact congrArg (fun Φ : SymFock H ↦ Φ n) h

end FiniteParticleEndomorphisms

section SingleModeFiniteParticle

/-- Evaluation of `annihilFin 1` on `⟨fockKet n, h⟩`. -/
@[simp] theorem annihilFin_fockKet (n : ℕ) (h : fockKet n ∈ FiniteParticleSubmodule ℂ) :
    annihilFin (1 : ℂ) ⟨fockKet n, h⟩ =
      ((Real.sqrt (n : ℝ) : ℝ) : ℂ) • ⟨fockKet (n - 1), fockKet_mem_finiteParticleSubmodule _⟩ :=
  Subtype.ext (annihilOp_fockKet n (finiteParticleSubmodule_le_numberOpSqrt_domain h))

/-- Evaluation of `annihilFin 1` on `⟨fockKet 0, h⟩`. -/
theorem annihilFin_fockKet_zero (h : fockKet 0 ∈ FiniteParticleSubmodule ℂ) :
    annihilFin (1 : ℂ) ⟨fockKet 0, h⟩ = 0 := by
  rw [annihilFin_fockKet]; simp

/-- Evaluation of `annihilFin 1` on `⟨fockKet (n + 1), h⟩`. -/
theorem annihilFin_fockKet_succ (n : ℕ) (h : fockKet (n + 1) ∈ FiniteParticleSubmodule ℂ) :
    annihilFin (1 : ℂ) ⟨fockKet (n + 1), h⟩ =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) • ⟨fockKet n, fockKet_mem_finiteParticleSubmodule n⟩ := by
  simp

/-- Evaluation of `createFin 1` on `⟨fockKet n, h⟩`. -/
@[simp] theorem createFin_fockKet (n : ℕ) (h : fockKet n ∈ FiniteParticleSubmodule ℂ) :
    createFin (1 : ℂ) ⟨fockKet n, h⟩ =
      ((Real.sqrt (n + 1 : ℝ) : ℝ) : ℂ) •
        ⟨fockKet (n + 1), fockKet_mem_finiteParticleSubmodule (n + 1)⟩ :=
  Subtype.ext (createOp_fockKet n (finiteParticleSubmodule_le_numberOpSqrt_domain h))

/-- Evaluation of `numberFin` on `⟨fockKet n, h⟩`. -/
@[simp] theorem numberFin_fockKet (n : ℕ) (h : fockKet n ∈ FiniteParticleSubmodule ℂ) :
    numberFin ⟨fockKet n, h⟩ = (n : ℂ) • ⟨fockKet n, h⟩ :=
  Subtype.ext (numberOp_fockKet n (finiteParticleSubmodule_le_numberOp_domain h))

/-- Evaluation of `weightFin w` on `⟨fockKet n, h⟩`. -/
@[simp] theorem weightFin_fockKet (w : ℕ → ℂ) (n : ℕ) (h : fockKet n ∈ FiniteParticleSubmodule ℂ) :
    weightFin w ⟨fockKet n, h⟩ = w n • ⟨fockKet n, h⟩ :=
  Subtype.ext (fockWeightOp_fockKet w n (finiteParticleSubmodule_le_fockWeightDomain w h))

/-- Evaluation of `weightFinZ w` on `⟨fockKet n, h⟩`. -/
@[simp] theorem weightFinZ_fockKet (w : ℤ → ℂ) (n : ℕ) (h : fockKet n ∈ FiniteParticleSubmodule ℂ) :
    weightFinZ w ⟨fockKet n, h⟩ = w (n : ℤ) • ⟨fockKet n, h⟩ :=
  weightFin_fockKet (fun m : ℕ ↦ w (m : ℤ)) n h

/-- Single-mode factorization `numberFin = createFin 1 ∘ₗ annihilFin 1`. -/
theorem numberFin_eq_createFin_comp_annihilFin :
    (numberFin : FiniteParticleSubmodule ℂ →ₗ[ℂ] FiniteParticleSubmodule ℂ) =
      createFin (1 : ℂ) ∘ₗ annihilFin (1 : ℂ) := by
  refine endFinite_ext fun Ψ n ↦ ?_
  cases n with
  | zero =>
    rw [numberFin_apply, Nat.cast_zero, zero_smul]
    exact (createFin_apply_zero (1 : ℂ) (annihilFin (1 : ℂ) Ψ)).symm
  | succ m =>
    rw [numberFin_apply]
    change ((m + 1 : ℕ) : ℂ) • (Ψ : SymFock ℂ) (m + 1) =
      createSector m (1 : ℂ) (annihilSector m (1 : ℂ) ((Ψ : SymFock ℂ) (m + 1)))
    exact (createSector_one_annihilSector_one m ((Ψ : SymFock ℂ) (m + 1))).symm

/-- Single-mode CCR `[a(1), a^*(1)] = id` on `FiniteParticleSubmodule ℂ`. -/
theorem annihilFin_one_comp_createFin_one_sub :
    annihilFin (1 : ℂ) ∘ₗ createFin (1 : ℂ) - createFin (1 : ℂ) ∘ₗ annihilFin (1 : ℂ) =
      LinearMap.id := by
  simpa using annihilFin_comp_createFin_sub (1 : ℂ) (1 : ℂ)

/-- Finite-dimensional physical block of states supported below `d` photons in `SymFock ℂ`. -/
def physicalSubmodule (d : ℕ) : Submodule ℂ (SymFock ℂ) where
  carrier := {Ψ : SymFock ℂ | ∀ n ≥ d, Ψ n = 0}
  zero_mem' _ _ := rfl
  add_mem' hΨ hΦ n hn := by rw [lp.coeFn_add, Pi.add_apply, hΨ n hn, hΦ n hn, add_zero]
  smul_mem' c {Ψ} hΨ n hn := by rw [lp.coeFn_smul, Pi.smul_apply, hΨ n hn, smul_zero]

/-- Membership characterization of `physicalSubmodule d`. -/
@[simp, grind =] theorem mem_physicalSubmodule_iff (d : ℕ) (Ψ : SymFock ℂ) :
    Ψ ∈ physicalSubmodule d ↔ ∀ n ≥ d, Ψ n = 0 := Iff.rfl

/-- Every physical block `physicalSubmodule d` lies inside `FiniteParticleSubmodule ℂ`. -/
theorem physicalSubmodule_le_finiteParticleSubmodule (d : ℕ) :
    physicalSubmodule d ≤ FiniteParticleSubmodule ℂ :=
  fun _ hΨ ↦ mem_finiteParticleSubmodule_iff_exists_cutoff.mpr ⟨d, hΨ⟩

/-- Monotonicity of `physicalSubmodule d` with respect to `d`. -/
theorem physicalSubmodule_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    physicalSubmodule d₁ ≤ physicalSubmodule d₂ :=
  fun _ hΨ n hn ↦ hΨ n (h.trans hn)

/-- `fockKet n` belongs to `physicalSubmodule d` iff `n < d`. -/
theorem fockKet_mem_physicalSubmodule_iff (n d : ℕ) :
    fockKet n ∈ physicalSubmodule d ↔ n < d := by
  constructor
  · intro h
    by_contra hlt
    have h0 : fockKet n n = 0 := h n (not_lt.mp hlt)
    have hn : ‖fockKet n n‖ = 1 := by rw [fockKet_apply_same, norm_symPow, norm_one, one_pow]
    rw [h0, norm_zero] at hn
    norm_num at hn
  · intro hn m hm
    exact fockKet_apply_of_ne (Nat.ne_of_gt (lt_of_lt_of_le hn hm))

/-- `fockKet n` belongs to `physicalSubmodule d` whenever `n < d`. -/
theorem fockKet_mem_physicalSubmodule {n d : ℕ} (h : n < d) :
    fockKet n ∈ physicalSubmodule d :=
  (fockKet_mem_physicalSubmodule_iff n d).mpr h

private theorem physicalSubmodule_eq_sum (d : ℕ) (Ψ : physicalSubmodule d) :
    (Ψ : SymFock ℂ) = ∑ i : Fin d, ⟪fockKet i.1, (Ψ : SymFock ℂ)⟫_ℂ • fockKet i.1 := by
  refine lp.ext (funext fun m ↦ ?_)
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases hm : m < d
  · let i₀ : Fin d := ⟨m, hm⟩
    rw [Finset.sum_eq_single i₀]
    · rw [lp.coeFn_smul, Pi.smul_apply, fockKet_apply_same, fockKet_def, inner_sectorIncl_left]
      exact symSector_complex_eq_smul m ((Ψ : SymFock ℂ) m)
    · intro i _ hi
      rw [lp.coeFn_smul, Pi.smul_apply,
        fockKet_apply_of_ne (fun h ↦ hi (Fin.ext h.symm)), smul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i₀) hi
  · rw [Ψ.2 m (not_lt.mp hm)]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    rw [lp.coeFn_smul, Pi.smul_apply,
      fockKet_apply_of_ne (Nat.ne_of_gt (lt_of_lt_of_le i.2 (not_lt.mp hm))), smul_zero]

/-- Canonical orthonormal basis `(|0⟩, ..., |d - 1⟩)` of `physicalSubmodule d`. -/
def physicalBasis (d : ℕ) : OrthonormalBasis (Fin d) ℂ (physicalSubmodule d) :=
  OrthonormalBasis.mk
    (v := fun i : Fin d ↦ ⟨fockKet i.1, fockKet_mem_physicalSubmodule i.2⟩)
    (orthonormal_iff_ite.mpr fun i j ↦ by
      change ⟪fockKet i.1, fockKet j.1⟫_ℂ = if i = j then 1 else 0
      rw [inner_fockKet]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Fin.val_ne_of_ne h])
    (fun Ψ _ ↦ by
      have hsum : Ψ = ∑ i : Fin d, ⟪fockKet i.1, (Ψ : SymFock ℂ)⟫_ℂ •
          (⟨fockKet i.1, fockKet_mem_physicalSubmodule i.2⟩ : physicalSubmodule d) := by
        ext1; rw [Submodule.coe_sum]
        simp only [Submodule.coe_smul]; exact physicalSubmodule_eq_sum d Ψ
      rw [hsum]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

/-- Coercion of `physicalBasis d` to `Fin d → physicalSubmodule d`. -/
@[simp] theorem coe_physicalBasis (d : ℕ) :
    ⇑(physicalBasis d) =
      fun i : Fin d ↦ (⟨fockKet i.1, fockKet_mem_physicalSubmodule i.2⟩ : physicalSubmodule d) :=
  OrthonormalBasis.coe_mk _ _

/-- Ambient Fock-space vector underlying `physicalBasis d i`. -/
theorem coe_physicalBasis_apply (d : ℕ) (i : Fin d) :
    ((physicalBasis d i : physicalSubmodule d) : SymFock ℂ) = fockKet i.1 := by
  rw [coe_physicalBasis]

/-- Every physical block `physicalSubmodule d` is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalPhysicalSubmodule (d : ℕ) :
    FiniteDimensional ℂ (physicalSubmodule d) :=
  Module.Finite.of_basis (physicalBasis d).toBasis

/-- Dimension `Module.finrank ℂ (physicalSubmodule d) = d`. -/
@[simp] theorem finrank_physicalSubmodule (d : ℕ) :
    Module.finrank ℂ (physicalSubmodule d) = d := by
  rw [Module.finrank_eq_card_basis (physicalBasis d).toBasis, Fintype.card_fin]

/-- Orthogonal projection from `SymFock ℂ` onto `physicalSubmodule d`. -/
def physicalProj (d : ℕ) : SymFock ℂ →L[ℂ] physicalSubmodule d :=
  (physicalSubmodule d).orthogonalProjectionOnto

/-- Unfolding lemma for `physicalProj d`. -/
theorem physicalProj_def (d : ℕ) :
    physicalProj d = (physicalSubmodule d).orthogonalProjectionOnto := rfl

/-- `physicalProj d` fixes every vector in `physicalSubmodule d`. -/
@[simp] theorem physicalProj_apply_mem (d : ℕ) (Ψ : physicalSubmodule d) :
    physicalProj d (Ψ : SymFock ℂ) = Ψ :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self Ψ

/-- Inner product of `physicalBasis d i` with `physicalProj d Ψ`. -/
theorem inner_physicalProj_left (d : ℕ) (i : Fin d) (Ψ : SymFock ℂ) :
    ⟪physicalBasis d i, physicalProj d Ψ⟫_ℂ = ⟪fockKet i.1, Ψ⟫_ℂ := by
  rw [physicalProj_def, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    coe_physicalBasis_apply]

/-- Basis expansion of `physicalProj d Ψ`. -/
theorem physicalProj_eq_sum (d : ℕ) (Ψ : SymFock ℂ) :
    physicalProj d Ψ = ∑ i : Fin d, ⟪fockKet i.1, Ψ⟫_ℂ • physicalBasis d i := by
  conv_lhs => rw [← (physicalBasis d).sum_repr' (physicalProj d Ψ)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_physicalProj_left]

/-- Coordinatewise cutoff formula for `physicalProj d Ψ`. -/
@[simp] theorem coe_physicalProj_apply (d : ℕ) (Ψ : SymFock ℂ) (n : ℕ) :
    ((physicalProj d Ψ : physicalSubmodule d) : SymFock ℂ) n = if n < d then Ψ n else 0 := by
  rw [physicalProj_eq_sum, Submodule.coe_sum, lp.coeFn_sum, Finset.sum_apply]
  split_ifs with hn
  · let i₀ : Fin d := ⟨n, hn⟩
    rw [Finset.sum_eq_single i₀]
    · rw [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, coe_physicalBasis_apply,
        fockKet_apply_same, fockKet_def, inner_sectorIncl_left]
      exact (symSector_complex_eq_smul n (Ψ n)).symm
    · intro i _ hi
      rw [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, coe_physicalBasis_apply,
        fockKet_apply_of_ne (fun h ↦ hi (Fin.ext h.symm)), smul_zero]
    · exact fun hi ↦ absurd (Finset.mem_univ i₀) hi
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Submodule.coe_smul, lp.coeFn_smul, Pi.smul_apply, coe_physicalBasis_apply,
      fockKet_apply_of_ne (Nat.ne_of_gt (lt_of_lt_of_le i.2 (not_lt.mp hn))), smul_zero]

/-- Compression of a finite-particle endomorphism `T` to `physicalSubmodule d`. -/
def blockCompress (d : ℕ) (T : FiniteParticleSubmodule ℂ →ₗ[ℂ] FiniteParticleSubmodule ℂ) :
    physicalSubmodule d →ₗ[ℂ] physicalSubmodule d :=
  (physicalProj d).toLinearMap ∘ₗ (FiniteParticleSubmodule ℂ).subtype ∘ₗ T ∘ₗ
    Submodule.inclusion (physicalSubmodule_le_finiteParticleSubmodule d)

/-- Unfolding lemma for `blockCompress d T`. -/
theorem blockCompress_def (d : ℕ)
    (T : FiniteParticleSubmodule ℂ →ₗ[ℂ] FiniteParticleSubmodule ℂ) :
    blockCompress d T = (physicalProj d).toLinearMap ∘ₗ (FiniteParticleSubmodule ℂ).subtype ∘ₗ
      T ∘ₗ Submodule.inclusion (physicalSubmodule_le_finiteParticleSubmodule d) := rfl

/-- Matrix representation of `blockCompress d T` in the Fock number basis `physicalBasis d`. -/
def blockMatrix (d : ℕ) (T : FiniteParticleSubmodule ℂ →ₗ[ℂ] FiniteParticleSubmodule ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  LinearMap.toMatrix (physicalBasis d).toBasis (physicalBasis d).toBasis (blockCompress d T)

/-- Unfolding lemma for `blockMatrix d T`. -/
theorem blockMatrix_def (d : ℕ)
    (T : FiniteParticleSubmodule ℂ →ₗ[ℂ] FiniteParticleSubmodule ℂ) :
    blockMatrix d T = LinearMap.toMatrix (physicalBasis d).toBasis (physicalBasis d).toBasis
      (blockCompress d T) := rfl

/-- Explicit Fock-basis matrix element formula `(blockMatrix d T) i j = ⟪|i⟩, T |j⟩⟫`. -/
@[simp] theorem blockMatrix_apply (d : ℕ)
    (T : FiniteParticleSubmodule ℂ →ₗ[ℂ] FiniteParticleSubmodule ℂ) (i j : Fin d) :
    blockMatrix d T i j =
      ⟪fockKet i.1, (T ⟨fockKet j.1, fockKet_mem_finiteParticleSubmodule j.1⟩ : SymFock ℂ)⟫_ℂ := by
  rw [blockMatrix_def, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, blockCompress_def]
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Submodule.coe_subtype,
    inner_physicalProj_left]
  have harg : Submodule.inclusion (physicalSubmodule_le_finiteParticleSubmodule d)
      ((physicalBasis d).toBasis j) =
      ⟨fockKet j.1, fockKet_mem_finiteParticleSubmodule j.1⟩ := by
    ext1; simp
  rw [harg]

/-- Matrix of `weightFin w` on `physicalSubmodule d` is diagonal with entries `w i.1`. -/
@[simp] theorem blockMatrix_weightFin (d : ℕ) (w : ℕ → ℂ) :
    blockMatrix d (weightFin w) = Matrix.diagonal (fun i : Fin d ↦ w i.1) := by
  ext i j
  rw [blockMatrix_apply, weightFin_fockKet, Submodule.coe_smul, inner_smul_right, inner_fockKet,
    Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Fin.val_ne_of_ne h]

end SingleModeFiniteParticle

/-! ### 3. Shift Identities on Finite-Particle and Unbounded Domains -/

section ShiftIdentities

/-- Downward sequence shift `shiftDown F 0 = 0`, `shiftDown F (n + 1) = F n` (matching
$F(-1) = 0$). -/
def shiftDown (F : ℕ → ℂ) : ℕ → ℂ := fun n ↦ if n = 0 then 0 else F (n - 1)

/-- Value of `shiftDown F` at `0`. -/
@[simp] theorem shiftDown_zero (F : ℕ → ℂ) : shiftDown F 0 = 0 := rfl

/-- Value of `shiftDown F` at `n + 1`. -/
@[simp] theorem shiftDown_succ (F : ℕ → ℂ) (n : ℕ) : shiftDown F (n + 1) = F n := rfl

/-- Finite-particle shift identity `a(1) ∘ F(N) = F(N + 1) ∘ a(1)`. -/
theorem annihilFin_one_comp_weightFin (F : ℕ → ℂ) :
    annihilFin (1 : ℂ) ∘ₗ weightFin F =
      weightFin (fun n : ℕ ↦ F (n + 1)) ∘ₗ annihilFin (1 : ℂ) := by
  refine endFinite_ext fun Ψ n ↦ ?_; simp [map_smul]

/-- Finite-particle shift identity `F(N) ∘ a^*(1) = a^*(1) ∘ F(N + 1)`. -/
theorem weightFin_comp_createFin_one (F : ℕ → ℂ) :
    weightFin F ∘ₗ createFin (1 : ℂ) =
      createFin (1 : ℂ) ∘ₗ weightFin (fun n : ℕ ↦ F (n + 1)) := by
  refine endFinite_ext fun Ψ n ↦ ?_
  cases n with | zero => simp | succ m => simp [map_smul]

private theorem weightFin_comp_annihilFin_one_of_succ {F G : ℕ → ℂ}
    (hG : ∀ n : ℕ, G (n + 1) = F n) :
    weightFin F ∘ₗ annihilFin (1 : ℂ) = annihilFin (1 : ℂ) ∘ₗ weightFin G := by
  refine endFinite_ext fun Ψ n ↦ ?_; simp [hG n, map_smul]

private theorem createFin_one_comp_weightFin_of_succ {F G : ℕ → ℂ}
    (hG : ∀ n : ℕ, G (n + 1) = F n) :
    createFin (1 : ℂ) ∘ₗ weightFin F = weightFin G ∘ₗ createFin (1 : ℂ) := by
  refine endFinite_ext fun Ψ n ↦ ?_
  cases n with | zero => simp | succ m => simp [hG m, map_smul]

/-- Finite-particle shift identity `F(N) ∘ a(1) = a(1) ∘ (shiftDown F)(N)`. -/
theorem weightFin_comp_annihilFin_one (F : ℕ → ℂ) :
    weightFin F ∘ₗ annihilFin (1 : ℂ) = annihilFin (1 : ℂ) ∘ₗ weightFin (shiftDown F) :=
  weightFin_comp_annihilFin_one_of_succ (shiftDown_succ F)

/-- Finite-particle shift identity `a^*(1) ∘ F(N) = (shiftDown F)(N) ∘ a^*(1)`. -/
theorem createFin_one_comp_weightFin (F : ℕ → ℂ) :
    createFin (1 : ℂ) ∘ₗ weightFin F = weightFin (shiftDown F) ∘ₗ createFin (1 : ℂ) :=
  createFin_one_comp_weightFin_of_succ (shiftDown_succ F)

/-- `ℤ`-indexed shift identity `a(1) ∘ F(N) = F(N + 1) ∘ a(1)` on `FiniteParticleSubmodule ℂ`. -/
theorem annihilFin_one_comp_weightFinZ (F : ℤ → ℂ) :
    annihilFin (1 : ℂ) ∘ₗ weightFinZ F =
      weightFinZ (fun n : ℤ ↦ F (n + 1)) ∘ₗ annihilFin (1 : ℂ) := by
  simpa only [weightFinZ_def, Nat.cast_add, Nat.cast_one] using
    annihilFin_one_comp_weightFin (fun n : ℕ ↦ F (n : ℤ))

/-- `ℤ`-indexed shift identity `F(N) ∘ a^*(1) = a^*(1) ∘ F(N + 1)` on `FiniteParticleSubmodule ℂ`.
-/
theorem weightFinZ_comp_createFin_one (F : ℤ → ℂ) :
    weightFinZ F ∘ₗ createFin (1 : ℂ) =
      createFin (1 : ℂ) ∘ₗ weightFinZ (fun n : ℤ ↦ F (n + 1)) := by
  simpa only [weightFinZ_def, Nat.cast_add, Nat.cast_one] using
    weightFin_comp_createFin_one (fun n : ℕ ↦ F (n : ℤ))

/-- `ℤ`-indexed shift identity `F(N) ∘ a(1) = a(1) ∘ F(N - 1)` on `FiniteParticleSubmodule ℂ`. -/
theorem weightFinZ_comp_annihilFin_one (F : ℤ → ℂ) :
    weightFinZ F ∘ₗ annihilFin (1 : ℂ) =
      annihilFin (1 : ℂ) ∘ₗ weightFinZ (fun n : ℤ ↦ F (n - 1)) :=
  weightFin_comp_annihilFin_one_of_succ fun n ↦ by
    dsimp only; rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- `ℤ`-indexed shift identity `a^*(1) ∘ F(N) = F(N - 1) ∘ a^*(1)` on `FiniteParticleSubmodule ℂ`.
-/
theorem createFin_one_comp_weightFinZ (F : ℤ → ℂ) :
    createFin (1 : ℂ) ∘ₗ weightFinZ F =
      weightFinZ (fun n : ℤ ↦ F (n - 1)) ∘ₗ createFin (1 : ℂ) :=
  createFin_one_comp_weightFin_of_succ fun n ↦ by
    dsimp only; rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- Common-domain equivalence for `a(1) F(N) = F(N + 1) a(1)` on `SymFock ℂ`. -/
theorem fockWeightOp_mem_numberOpSqrt_domain_iff (F : ℕ → ℂ) {Ψ : SymFock ℂ}
    (hN : Ψ ∈ (numberOpSqrt (H := ℂ)).domain) (hF : Ψ ∈ (fockWeightOp F).domain) :
    fockWeightOp F ⟨Ψ, hF⟩ ∈ (numberOpSqrt (H := ℂ)).domain ↔
      annihilOp (1 : ℂ) ⟨Ψ, hN⟩ ∈ (fockWeightOp (fun n : ℕ ↦ F (n + 1))).domain := by
  rw [mem_numberOpSqrt_domain_iff, fockWeightOp_domain (w := fun n : ℕ ↦ F (n + 1)),
    mem_fockWeightDomain_iff_summable, ← summable_nat_add_iff 1]
  refine summable_congr fun n ↦ ?_
  change ((n + 1 : ℕ) : ℝ) * ‖F (n + 1) • Ψ (n + 1)‖ ^ 2 =
    ‖F (n + 1)‖ ^ 2 * ‖annihilSector n (1 : ℂ) (Ψ (n + 1))‖ ^ 2
  rw [norm_smul, norm_annihilSector_one, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Nat.cast_add, Nat.cast_one]
  ring

/-- Unbounded shift identity `a(1) (F(N) Ψ) = F(N + 1) (a(1) Ψ)` on the common domain. -/
theorem annihilOp_one_fockWeightOp (F : ℕ → ℂ) {Ψ : SymFock ℂ}
    (hN : Ψ ∈ (numberOpSqrt (H := ℂ)).domain) (hF : Ψ ∈ (fockWeightOp F).domain)
    (hFN : fockWeightOp F ⟨Ψ, hF⟩ ∈ (numberOpSqrt (H := ℂ)).domain) :
    annihilOp (1 : ℂ) ⟨fockWeightOp F ⟨Ψ, hF⟩, hFN⟩ =
      fockWeightOp (fun n : ℕ ↦ F (n + 1))
        ⟨annihilOp (1 : ℂ) ⟨Ψ, hN⟩, (fockWeightOp_mem_numberOpSqrt_domain_iff F hN hF).mp hFN⟩ := by
  refine lp.ext (funext fun n ↦ ?_)
  exact map_smul (annihilSector n (1 : ℂ)) (F (n + 1)) (Ψ (n + 1))

/-- Common-domain equivalence for `F(N) a^*(1) = a^*(1) F(N + 1)` on `SymFock ℂ`. -/
theorem createOp_one_mem_fockWeightDomain_iff (F : ℕ → ℂ) {Ψ : SymFock ℂ}
    (hN : Ψ ∈ (numberOpSqrt (H := ℂ)).domain)
    (hG : Ψ ∈ (fockWeightOp (fun n : ℕ ↦ F (n + 1))).domain) :
    createOp (1 : ℂ) ⟨Ψ, hN⟩ ∈ (fockWeightOp F).domain ↔
      fockWeightOp (fun n : ℕ ↦ F (n + 1)) ⟨Ψ, hG⟩ ∈ (numberOpSqrt (H := ℂ)).domain := by
  rw [fockWeightOp_domain (w := F), mem_fockWeightDomain_iff_summable, ← summable_nat_add_iff 1,
    mem_numberOpSqrt_domain_iff]
  have hGsum : Summable (fun n : ℕ ↦ ‖F (n + 1) • Ψ n‖ ^ 2) := by
    simpa only [norm_smul, mul_pow] using
      (mem_fockWeightDomain_iff_summable (fun n : ℕ ↦ F (n + 1)) Ψ).mp hG
  have hterm : (fun n : ℕ ↦ ‖F (n + 1)‖ ^ 2 * ‖createOp (1 : ℂ) ⟨Ψ, hN⟩ (n + 1)‖ ^ 2) =
      fun n : ℕ ↦ (n : ℝ) * ‖F (n + 1) • Ψ n‖ ^ 2 + ‖F (n + 1) • Ψ n‖ ^ 2 := by
    ext n
    change ‖F (n + 1)‖ ^ 2 * ‖createSector n (1 : ℂ) (Ψ n)‖ ^ 2 = _
    rw [norm_smul, norm_createSector_one, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  change _ ↔ Summable (fun n : ℕ ↦ (n : ℝ) * ‖F (n + 1) • Ψ n‖ ^ 2)
  rw [hterm]
  exact ⟨fun h ↦ (h.sub hGsum).congr fun n ↦ by ring, fun h ↦ h.add hGsum⟩

/-- Unbounded shift identity `F(N) (a^*(1) Ψ) = a^*(1) (F(N + 1) Ψ)` on the common domain. -/
theorem fockWeightOp_createOp_one (F : ℕ → ℂ) {Ψ : SymFock ℂ}
    (hN : Ψ ∈ (numberOpSqrt (H := ℂ)).domain)
    (hG : Ψ ∈ (fockWeightOp (fun n : ℕ ↦ F (n + 1))).domain)
    (hGN : fockWeightOp (fun n : ℕ ↦ F (n + 1)) ⟨Ψ, hG⟩ ∈ (numberOpSqrt (H := ℂ)).domain) :
    fockWeightOp F ⟨createOp (1 : ℂ) ⟨Ψ, hN⟩,
        (createOp_one_mem_fockWeightDomain_iff F hN hG).mpr hGN⟩ =
      createOp (1 : ℂ) ⟨fockWeightOp (fun n : ℕ ↦ F (n + 1)) ⟨Ψ, hG⟩, hGN⟩ := by
  refine lp.ext (funext fun n ↦ ?_)
  cases n with
  | zero => exact smul_zero (F 0)
  | succ m => exact (map_smul (createSector m (1 : ℂ)) (F (m + 1)) (Ψ m)).symm

end ShiftIdentities

/-! ### 4. Forward Differences, Falling-Factorial Normal Ordering, and Newton Series -/

section NewtonSeries

/-- Forward difference operator `(Δ F) n = F (n + 1) - F n` on `ℕ → ℂ`. -/
def fwdDiff (F : ℕ → ℂ) (n : ℕ) : ℂ := F (n + 1) - F n

/-- Unfolding lemma for `fwdDiff F n`. -/
@[simp] theorem fwdDiff_apply (F : ℕ → ℂ) (n : ℕ) : fwdDiff F n = F (n + 1) - F n := rfl

/-- Explicit binomial transform formula for iterated forward differences `(Δ^k F) n`. -/
theorem fwdDiff_iter_eq_binomial_sum (F : ℕ → ℂ) (k n : ℕ) :
    (fwdDiff^[k] F) n =
      ∑ l ∈ Finset.range (k + 1), ((-1 : ℂ) ^ (k - l) * (Nat.choose k l : ℂ)) * F (n + l) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', fwdDiff_apply, ih (n + 1), ih n]
    have hsplit : ∑ l ∈ Finset.range (k + 2),
        ((-1 : ℂ) ^ (k + 1 - l) * (Nat.choose (k + 1) l : ℂ)) * F (n + l) =
        (∑ l ∈ Finset.range (k + 1),
          ((-1 : ℂ) ^ (k - l) * (Nat.choose k l : ℂ)) * F (n + 1 + l)) +
        ((∑ l ∈ Finset.range (k + 1),
          ((-1 : ℂ) ^ (k - l) * (Nat.choose k (l + 1) : ℂ)) * F (n + (l + 1))) +
          (-1 : ℂ) ^ (k + 1) * F n) := by
      rw [Finset.sum_range_succ' (fun l ↦
        ((-1 : ℂ) ^ (k + 1 - l) * (Nat.choose (k + 1) l : ℂ)) * F (n + l)) (k + 1)]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.add_zero]
      have hterm : (fun l : ℕ ↦
          ((-1 : ℂ) ^ (k + 1 - (l + 1)) * (Nat.choose (k + 1) (l + 1) : ℂ)) * F (n + (l + 1))) =
          fun l : ℕ ↦
            ((-1 : ℂ) ^ (k - l) * (Nat.choose k l : ℂ)) * F (n + 1 + l) +
            ((-1 : ℂ) ^ (k - l) * (Nat.choose k (l + 1) : ℂ)) * F (n + (l + 1)) := by
        ext l
        rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add,
          show n + (l + 1) = n + 1 + l by omega]
        ring
      rw [hterm, Finset.sum_add_distrib, add_assoc]
    have htail : (∑ l ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ (k - l) * (Nat.choose k (l + 1) : ℂ)) * F (n + (l + 1))) +
        (-1 : ℂ) ^ (k + 1) * F n =
        - ∑ l ∈ Finset.range (k + 1),
          ((-1 : ℂ) ^ (k - l) * (Nat.choose k l : ℂ)) * F (n + l) := by
      rw [Finset.sum_range_succ (fun l ↦
        ((-1 : ℂ) ^ (k - l) * (Nat.choose k (l + 1) : ℂ)) * F (n + (l + 1))) k,
        Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k), Nat.cast_zero, mul_zero, zero_mul, add_zero,
        Finset.sum_range_succ' (fun l ↦
          ((-1 : ℂ) ^ (k - l) * (Nat.choose k l : ℂ)) * F (n + l)) k]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.add_zero]
      have hsign : (∑ l ∈ Finset.range k,
          ((-1 : ℂ) ^ (k - l) * (Nat.choose k (l + 1) : ℂ)) * F (n + (l + 1))) =
          - ∑ l ∈ Finset.range k,
            ((-1 : ℂ) ^ (k - (l + 1)) * (Nat.choose k (l + 1) : ℂ)) * F (n + (l + 1)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        rw [show k - l = (k - (l + 1)) + 1 by have := Finset.mem_range.mp hl; omega, pow_succ]
        ring
      rw [hsign, pow_succ]; ring
    rw [hsplit, htail, sub_eq_add_neg]

/-- Degree-`N` Newton forward-difference interpolation series evaluated at `n : ℕ`. -/
def newtonInterp (F : ℕ → ℂ) (N n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1),
    (fwdDiff^[k] F 0 / (k.factorial : ℂ)) * (Nat.descFactorial n k : ℂ)

/-- Unfolding lemma for `newtonInterp F N n`. -/
theorem newtonInterp_def (F : ℕ → ℂ) (N n : ℕ) :
    newtonInterp F N n = ∑ k ∈ Finset.range (N + 1),
      (fwdDiff^[k] F 0 / (k.factorial : ℂ)) * (Nat.descFactorial n k : ℂ) := rfl

private theorem descFactorial_succ_succ_eq (n k : ℕ) :
    Nat.descFactorial (n + 1) (k + 1) =
      Nat.descFactorial n (k + 1) + (k + 1) * Nat.descFactorial n k := by
  rcases le_or_gt k n with hkn | hnk
  · rw [Nat.succ_descFactorial_succ]
    rcases eq_or_lt_of_le hkn with rfl | hlt
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_self k), zero_add]
    · rw [show Nat.descFactorial n (k + 1) = (n - k) * Nat.descFactorial n k by
        rw [Nat.descFactorial_succ, mul_comm], ← add_mul]
      congr 1; omega
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.succ_lt_succ hnk),
      Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_of_lt hnk),
      Nat.descFactorial_eq_zero_iff_lt.mpr hnk, mul_zero, add_zero]

private theorem newtonInterp_self (n : ℕ) : ∀ F : ℕ → ℂ, newtonInterp F n n = F n := by
  induction n with
  | zero => intro F; simp [newtonInterp]
  | succ n ih =>
    intro F
    rw [newtonInterp_def, Finset.sum_range_succ' (fun k ↦
      (fwdDiff^[k] F 0 / (k.factorial : ℂ)) * (Nat.descFactorial (n + 1) k : ℂ)) (n + 1)]
    simp only [Function.iterate_zero, id_eq, Nat.factorial_zero, Nat.cast_one, div_one,
      Nat.descFactorial_zero, mul_one]
    have hsplit : (∑ k ∈ Finset.range (n + 1),
        (fwdDiff^[k + 1] F 0 / ((k + 1).factorial : ℂ)) *
          (Nat.descFactorial (n + 1) (k + 1) : ℂ)) =
        (∑ k ∈ Finset.range (n + 1),
          (fwdDiff^[k + 1] F 0 / ((k + 1).factorial : ℂ)) *
            (Nat.descFactorial n (k + 1) : ℂ)) +
        ∑ k ∈ Finset.range (n + 1),
          (fwdDiff^[k] (fwdDiff F) 0 / (k.factorial : ℂ)) * (Nat.descFactorial n k : ℂ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [descFactorial_succ_succ_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        mul_add]
      congr 1
      rw [Function.iterate_succ_apply, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
        Nat.cast_one]
      have hk_ne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      field_simp [hk_ne]
    have hfirst : (∑ k ∈ Finset.range (n + 1),
        (fwdDiff^[k + 1] F 0 / ((k + 1).factorial : ℂ)) *
          (Nat.descFactorial n (k + 1) : ℂ)) + F 0 = newtonInterp F n n := by
      rw [Finset.sum_range_succ (fun k ↦
        (fwdDiff^[k + 1] F 0 / ((k + 1).factorial : ℂ)) *
          (Nat.descFactorial n (k + 1) : ℂ)) n,
        Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_self n), Nat.cast_zero, mul_zero,
        add_zero, newtonInterp_def, Finset.sum_range_succ' (fun k ↦
          (fwdDiff^[k] F 0 / (k.factorial : ℂ)) * (Nat.descFactorial n k : ℂ)) n]
      simp
    rw [hsplit, add_assoc, add_comm _ (F 0), ← add_assoc, hfirst, ih F]
    change F n + newtonInterp (fwdDiff F) n n = F (n + 1)
    rw [ih (fwdDiff F), fwdDiff_apply]; ring

/-- Exact Newton forward-difference interpolation for all `n ≤ N`: `newtonInterp F N n = F n`. -/
theorem newtonInterp_eq_of_le {F : ℕ → ℂ} {N n : ℕ} (hn : n ≤ N) :
    newtonInterp F N n = F n := by
  have hsum : newtonInterp F N n = newtonInterp F n n := by
    rw [newtonInterp_def, newtonInterp_def]
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn)) fun k _ hk ↦ ?_).symm
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (not_lt.mp (Finset.mem_range.not.mp hk)),
      Nat.cast_zero, mul_zero]
  rw [hsum, newtonInterp_self]

/-- Falling-factorial normal ordering `(a^*(1))^k (a(1))^k = (N)_k` on `FiniteParticleSubmodule ℂ`.
-/
theorem createFin_pow_mul_annihilFin_pow (k : ℕ) :
    (createFin (1 : ℂ)) ^ k * (annihilFin (1 : ℂ)) ^ k =
      weightFin (fun n : ℕ ↦ (Nat.descFactorial n k : ℂ)) := by
  induction k with
  | zero =>
    simp only [pow_zero, mul_one, Nat.descFactorial_zero, Nat.cast_one]
    exact weightFin_one.symm
  | succ k ih =>
    have hpow : (createFin (1 : ℂ)) ^ (k + 1) * (annihilFin (1 : ℂ)) ^ (k + 1) =
        createFin (1 : ℂ) ∘ₗ ((createFin (1 : ℂ)) ^ k * (annihilFin (1 : ℂ)) ^ k) ∘ₗ
          annihilFin (1 : ℂ) := by rw [pow_succ', pow_succ]; rfl
    rw [hpow, ih, ← LinearMap.comp_assoc, createFin_one_comp_weightFin, LinearMap.comp_assoc,
      ← numberFin_eq_createFin_comp_annihilFin]
    change weightFin (shiftDown (fun n : ℕ ↦ (Nat.descFactorial n k : ℂ))) ∘ₗ
        weightFin (fun n : ℕ ↦ (n : ℂ)) =
      weightFin (fun n : ℕ ↦ (Nat.descFactorial n (k + 1) : ℂ))
    rw [← weightFin_mul]
    congr 1; ext n
    cases n with
    | zero => simp
    | succ m =>
      rw [Pi.mul_apply, shiftDown_succ, Nat.succ_descFactorial_succ, Nat.cast_mul, mul_comm]

/-- Finite-order Newton normal-ordering identity on `FiniteParticleSubmodule ℂ`:
`∑_{k=0}^N ((Δ^k F)(0) / k!) (a^*(1))^k (a(1))^k = (newtonInterp F N)(N)`. -/
theorem newton_normal_order_eq (F : ℕ → ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1),
      (fwdDiff^[k] F 0 / (k.factorial : ℂ)) •
        ((createFin (1 : ℂ)) ^ k * (annihilFin (1 : ℂ)) ^ k)) =
      weightFin (newtonInterp F N) := by
  simp_rw [createFin_pow_mul_annihilFin_pow]
  rw [weightFin_sum]; rfl

/-- Exact Newton normal-ordering identity on every `(N + 1)`-dimensional physical block:
`∑_{k=0}^N ((Δ^k F)(0) / k!) (a^*(1))^k (a(1))^k Ψ = F(N) Ψ` for every
`Ψ ∈ physicalSubmodule (N + 1)`. -/
theorem newton_normal_order_physicalSubmodule (F : ℕ → ℂ) (N : ℕ)
    (Ψ : physicalSubmodule (N + 1)) :
    (∑ k ∈ Finset.range (N + 1), (fwdDiff^[k] F 0 / (k.factorial : ℂ)) •
        ((createFin (1 : ℂ)) ^ k * (annihilFin (1 : ℂ)) ^ k))
      ⟨Ψ.1, physicalSubmodule_le_finiteParticleSubmodule _ Ψ.2⟩ =
      weightFin F ⟨Ψ.1, physicalSubmodule_le_finiteParticleSubmodule _ Ψ.2⟩ := by
  rw [newton_normal_order_eq F N]
  refine Subtype.ext (lp.ext (funext fun n ↦ ?_))
  rw [weightFin_apply, weightFin_apply]
  by_cases hn : n < N + 1
  · rw [newtonInterp_eq_of_le (Nat.lt_succ_iff.mp hn)]
  · rw [Ψ.2 n (not_lt.mp hn), smul_zero, smul_zero]

end NewtonSeries

end SymmetricFock

end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Convex.AtomicGauge
public import PaperLib.Analysis.Matrix.NuclearNorm

import PaperLib.Analysis.Matrix.SymmetricNuclearDuality
import PaperLib.Data.EReal.Scaling
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Conic Atomic Norms, Dual Pairing Certificates, and Spectral Specializations

For a subset `A : Set E` of a real vector space `E`, the conic gauge (**atomic norm**) `‖x‖_A` is
the infimum in `EReal` of `∑ i, c i` over all finite conic decompositions `x = ∑ i, c i • a i`
with `c i ≥ 0` and `a i ∈ A`, taking the value `⊤` outside the conic hull of `A`
(Chandrasekaran, Recht, Parrilo, and Willsky, 2012; Bhaskar, Tang, and Recht, 2013). This module
develops the universe-polymorphic `EReal`-valued atomic norm carrier, its sublinear gauge calculus,
bridges to `Convex.atomicGauge` and `Convex.realPolar` / `Convex.erealSupportFun`, bilinear
dual-pairing lower bounds and `TauCeti.subdifferential` optimality certificates, and three canonical
finite-dimensional specializations, all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Conic atomic decompositions and `atomicNorm` calculus**:
   `PaperLib.Optimization.IsAtomicDecomp` and `PaperLib.Optimization.atomicNorm`, with
   nonnegativity, zero evaluation, `Fin` and `Finset` upper bounds, unit bound on atoms,
   antitonicity in `A`, subadditivity (`atomicNorm_add_le`), nonnegative homogeneity
   (`atomicNorm_smul_of_nonneg`), conic-hull finiteness (`atomicNorm_lt_top_iff`), and equivalence
   with `Convex.atomicGauge` (`PaperLib.Optimization.atomicNorm_eq_atomicGauge`).
2. **Dual pairing lower bounds, polar bridges, and subdifferential certificates**: for any bilinear
   pairing `B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ`, `PaperLib.Optimization.pairing_le_mul_atomicNorm` bounds
   `B x z` by `μ₀ * atomicNorm A x` whenever `0 < μ₀` and `∀ a ∈ A, B a z ≤ μ₀`, and
   `PaperLib.Optimization.atomicNorm_eq_of_dual_certificate` simultaneously certifies exactness of
   a primal atomic decomposition and membership
   `z ∈ TauCeti.subdifferential B (μ₀ * atomicNorm A ·) x`, together with Fenchel-conjugate and
   one-sided real polar bridges
   (`PaperLib.Optimization.fenchelConjugate_smul_atomicNorm_eq_erealIndicator`,
   `PaperLib.Optimization.biconjugate_smul_atomicNorm_eq_erealSupportFun`,
   `PaperLib.Optimization.mem_subdifferential_atomicNorm_iff_realPolar`).
3. **Canonical vector and matrix specializations**:
   - `PaperLib.Optimization.signedBasisAtoms`:
     `atomicNorm (signedBasisAtoms ι) x = ∑ i, |x i|` (`ℓ₁`-norm);
   - `PaperLib.Optimization.rankOneMatrixAtoms`:
     `atomicNorm (rankOneMatrixAtoms m n) X = X.nuclearNorm`;
   - `PaperLib.Optimization.symmPsdRankOneAtoms` and
     `PaperLib.Optimization.symmSignedRankOneAtoms`: trace formula on `X.PosSemidef`, exact
     `PosSemidef` effective-domain characterization, and `X.nuclearNorm` on `X.IsSymm` with exact
     `IsSymm` effective-domain characterization.
4. **Sharpness and separation examples (`Fin 2` and `ℝ`)**: concrete `Fin 2` diagonal and
   off-diagonal separations among `symmPsdRankOneAtoms`, `symmSignedRankOneAtoms`, and
   `rankOneMatrixAtoms` (`diag(2, -3)` has PSD atomic norm `⊤` and signed symmetric atomic norm
   `5`), plus a sharpness counterexample at `μ₀ = 0` for `pairing_le_mul_atomicNorm`.

## Main definitions

- `PaperLib.Optimization.IsAtomicDecomp`: finite `Fin k`-indexed conic atomic decomposition.
- `PaperLib.Optimization.atomicNorm`: extended-real conic gauge over finite atomic decompositions.
- `PaperLib.Optimization.signedBasisAtoms`: signed canonical basis atoms `{±eᵢ}` in `ι → ℝ`.
- `PaperLib.Optimization.rankOneMatrixAtoms`: unit rank-one outer-product atoms `u vᵀ`.
- `PaperLib.Optimization.symmPsdRankOneAtoms`: symmetric PSD unit rank-one atoms `u uᵀ`.
- `PaperLib.Optimization.symmSignedRankOneAtoms`: signed symmetric unit rank-one atoms `± u uᵀ`.

## Main results

- **Atomic decompositions & gauge**: `PaperLib.Optimization.isAtomicDecomp_def`,
  `PaperLib.Optimization.isAtomicDecomp_iff`, `PaperLib.Optimization.IsAtomicDecomp.zero`,
  `PaperLib.Optimization.IsAtomicDecomp.single`, `PaperLib.Optimization.IsAtomicDecomp.smul`,
  `PaperLib.Optimization.IsAtomicDecomp.add`, `PaperLib.Optimization.IsAtomicDecomp.mono`,
  `PaperLib.Optimization.atomicNorm_def`, `PaperLib.Optimization.atomicNorm_nonneg`,
  `PaperLib.Optimization.atomicNorm_ne_bot`,
  `PaperLib.Optimization.atomicNorm_le_sum_of_isAtomicDecomp`,
  `PaperLib.Optimization.atomicNorm_zero`, `PaperLib.Optimization.atomicNorm_le_finset_sum`,
  `PaperLib.Optimization.atomicNorm_le_of_mem`, `PaperLib.Optimization.atomicNorm_mono`,
  `PaperLib.Optimization.atomicNorm_add_le`, `PaperLib.Optimization.atomicNorm_smul_of_nonneg`,
  `PaperLib.Optimization.atomicNorm_lt_top_iff`, `PaperLib.Optimization.atomicNorm_eq_top_iff`.
- **Bridges to `Convex.atomicGauge` & `Convex.realPolar`**:
  `PaperLib.Optimization.atomicNorm_eq_atomicGauge`,
  `PaperLib.Optimization.atomicNorm_eq_atomicGauge_fun`,
  `PaperLib.Optimization.smul_realPolar_eq_setOf_inner_le`,
  `PaperLib.Optimization.mem_smul_realPolar_iff`,
  `PaperLib.Optimization.zero_mem_smul_realPolar`,
  `PaperLib.Optimization.fenchelConjugate_atomicNorm_eq_erealIndicator_realPolar`,
  `PaperLib.Optimization.fenchelConjugate_smul_atomicNorm_eq_erealIndicator`,
  `PaperLib.Optimization.biconjugate_smul_atomicNorm_eq_erealSupportFun`,
  `PaperLib.Optimization.erealSupportFun_smul_realPolar_le_mul_atomicNorm`,
  `PaperLib.Optimization.mem_subdifferential_atomicNorm_iff_realPolar`.
- **Dual pairing & subdifferential certificates**:
  `PaperLib.Optimization.pairing_le_mul_sum_of_isAtomicDecomp`,
  `PaperLib.Optimization.pairing_le_mul_atomicNorm`,
  `PaperLib.Optimization.pairing_le_mul_atomicNorm_of_lt_top`,
  `PaperLib.Optimization.pairing_le_atomicNorm`,
  `PaperLib.Optimization.atomicNorm_eq_of_dual_certificate`,
  `PaperLib.Optimization.mem_subdifferential_atomicNorm_of_dual_certificate`.
- **Specializations & separation examples**:
  `PaperLib.Optimization.atomicNorm_signedBasisAtoms_eq_l1`,
  `PaperLib.Optimization.atomicNorm_rankOneMatrixAtoms_eq_nuclearNorm`,
  `PaperLib.Optimization.symmPsdRankOneAtoms_subset_symmSignedRankOneAtoms`,
  `PaperLib.Optimization.symmSignedRankOneAtoms_subset_rankOneMatrixAtoms`,
  `PaperLib.Optimization.symmPsdRankOneAtoms_subset_rankOneMatrixAtoms`,
  `PaperLib.Optimization.atomicNorm_symmPsdRankOneAtoms_eq_trace`,
  `PaperLib.Optimization.atomicNorm_symmPsdRankOneAtoms_lt_top_iff`,
  `PaperLib.Optimization.atomicNorm_symmPsdRankOneAtoms_eq_top_of_not_posSemidef`,
  `PaperLib.Optimization.atomicNorm_symmSignedRankOneAtoms_eq_nuclearNorm`,
  `PaperLib.Optimization.atomicNorm_symmSignedRankOneAtoms_lt_top_iff`,
  `PaperLib.Optimization.atomicNorm_symmSignedRankOneAtoms_eq_top_of_not_isSymm`,
  `PaperLib.Optimization.not_pairing_le_zero_mul_atomicNorm_singleton_zero`,
  `PaperLib.Optimization.not_posSemidef_diag_two_neg_three_fin_two`,
  `PaperLib.Optimization.atomicNorm_symmPsdRankOneAtoms_diag_two_neg_three_fin_two`,
  `PaperLib.Optimization.atomicNorm_symmSignedRankOneAtoms_diag_two_neg_three_fin_two`,
  `PaperLib.Optimization.atomicNorm_symmPsdRankOneAtoms_diag_two_three_fin_two`,
  `PaperLib.Optimization.atomicNorm_symmSignedRankOneAtoms_offDiag_eq_top_fin_two`.

## References

- V. Chandrasekaran, B. Recht, P. A. Parrilo, and A. S. Willsky,
  *The Convex Geometry of Linear Inverse Problems*, Found. Comput. Math. **12** (2012), no. 6,
  805–849, `doi:10.1007/s10208-012-9135-7`.
- B. N. Bhaskar, G. Tang, and B. Recht,
  *Atomic Norm Denoising With Applications to Line Spectral Estimation*, IEEE Trans. Signal Process.
  **61** (2013), no. 23, 5987–5999, `doi:10.1109/tsp.2013.2273443`.
- B. Recht, M. Fazel, and P. A. Parrilo,
  *Guaranteed Minimum-Rank Solutions of Linear Matrix Equations via Nuclear Norm Minimization*,
  SIAM Rev. **52** (2010), no. 3, 471–501, `doi:10.1137/070697835`.
- R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series, no. 28, Princeton University
  Press, Princeton, NJ, 1970, `doi:10.1515/9781400873173`, `ISBN 0-691-08069-0`.

## Tags

atomic norm, conic gauge, dual certificate, nuclear norm, polar set, convex optimization
-/

public section

namespace PaperLib.Optimization

open scoped InnerProductSpace Matrix

/-! ### 1. Conic Atomic Decompositions and Atomic Norm -/

section AtomicGauge

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A finite conic atomic decomposition of `x : E` over an atom set `A : Set E` of length `k : ℕ`:
nonnegative weights `c : Fin k → ℝ` and atoms `a : Fin k → E` belonging to `A` such that
`x = ∑ i, c i • a i`. -/
@[expose]
def IsAtomicDecomp (A : Set E) (x : E) {k : ℕ} (c : Fin k → ℝ) (a : Fin k → E) : Prop :=
  (∀ i, 0 ≤ c i ∧ a i ∈ A) ∧ x = ∑ i, c i • a i

/-- Definitional expansion of `PaperLib.Optimization.IsAtomicDecomp`. -/
theorem isAtomicDecomp_def (A : Set E) (x : E) {k : ℕ} (c : Fin k → ℝ) (a : Fin k → E) :
    IsAtomicDecomp A x c a ↔ (∀ i, 0 ≤ c i ∧ a i ∈ A) ∧ x = ∑ i, c i • a i :=
  Iff.rfl

/-- Characterization of `PaperLib.Optimization.IsAtomicDecomp`. -/
theorem isAtomicDecomp_iff {A : Set E} {x : E} {k : ℕ} {c : Fin k → ℝ} {a : Fin k → E} :
    IsAtomicDecomp A x c a ↔ (∀ i, 0 ≤ c i ∧ a i ∈ A) ∧ x = ∑ i, c i • a i :=
  Iff.rfl

/-- Every weight in a conic atomic decomposition is nonnegative. -/
theorem IsAtomicDecomp.coeff_nonneg {A : Set E} {x : E} {k : ℕ} {c : Fin k → ℝ} {a : Fin k → E}
    (h : IsAtomicDecomp A x c a) (i : Fin k) : 0 ≤ c i :=
  (h.1 i).1

/-- Every atom in a conic atomic decomposition belongs to `A`. -/
theorem IsAtomicDecomp.atom_mem {A : Set E} {x : E} {k : ℕ} {c : Fin k → ℝ} {a : Fin k → E}
    (h : IsAtomicDecomp A x c a) (i : Fin k) : a i ∈ A :=
  (h.1 i).2

/-- Reversed reconstruction equation `∑ i, c i • a i = x` for an atomic decomposition. -/
theorem IsAtomicDecomp.sum_smul_eq {A : Set E} {x : E} {k : ℕ} {c : Fin k → ℝ} {a : Fin k → E}
    (h : IsAtomicDecomp A x c a) : ∑ i, c i • a i = x :=
  h.2.symm

/-- The total weight `∑ i, c i` of any conic atomic decomposition is nonnegative. -/
theorem IsAtomicDecomp.sum_nonneg {A : Set E} {x : E} {k : ℕ} {c : Fin k → ℝ} {a : Fin k → E}
    (h : IsAtomicDecomp A x c a) : 0 ≤ ∑ i, c i :=
  Finset.sum_nonneg fun i _ ↦ h.coeff_nonneg i

/-- Empty (`k = 0`) conic atomic decomposition of `0 : E` over any atom set `A`. -/
theorem IsAtomicDecomp.zero (A : Set E) :
    IsAtomicDecomp A (0 : E) (fun _ : Fin 0 ↦ (0 : ℝ)) (fun _ : Fin 0 ↦ (0 : E)) :=
  ⟨fun i ↦ i.elim0, by simp⟩

/-- Singleton (`k = 1`) unit-weight atomic decomposition of an element `a₀ ∈ A`. -/
theorem IsAtomicDecomp.single {A : Set E} {a₀ : E} (ha₀ : a₀ ∈ A) :
    IsAtomicDecomp A a₀ (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Fin 1 ↦ a₀) :=
  ⟨fun _ ↦ ⟨zero_le_one, ha₀⟩, by simp⟩

/-- Scaling a conic atomic decomposition of `x` by `r ≥ 0` yields one of `r • x`. -/
theorem IsAtomicDecomp.smul {A : Set E} {x : E} {k : ℕ} {c : Fin k → ℝ} {a : Fin k → E}
    {r : ℝ} (hr : 0 ≤ r) (h : IsAtomicDecomp A x c a) :
    IsAtomicDecomp A (r • x) (fun i ↦ r * c i) a :=
  ⟨fun i ↦ ⟨mul_nonneg hr (h.coeff_nonneg i), h.atom_mem i⟩, by
    rw [h.2, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_smul r (c i) (a i)).symm⟩

/-- Concatenating atomic decompositions of `x` and `y` via `Fin.addCases` yields an atomic
decomposition of `x + y`. -/
theorem IsAtomicDecomp.add {A : Set E} {x y : E} {k₁ k₂ : ℕ}
    {c₁ : Fin k₁ → ℝ} {a₁ : Fin k₁ → E} {c₂ : Fin k₂ → ℝ} {a₂ : Fin k₂ → E}
    (hx : IsAtomicDecomp A x c₁ a₁) (hy : IsAtomicDecomp A y c₂ a₂) :
    IsAtomicDecomp A (x + y) (Fin.addCases c₁ c₂) (Fin.addCases a₁ a₂) := by
  refine ⟨Fin.addCases
    (motive := fun i ↦ (0 : ℝ) ≤ Fin.addCases c₁ c₂ i ∧ Fin.addCases a₁ a₂ i ∈ A)
    (fun j ↦ ?_) (fun j ↦ ?_), ?_⟩
  · simpa only [Fin.addCases_left] using hx.1 j
  · simpa only [Fin.addCases_right] using hy.1 j
  · rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, ← hx.2, ← hy.2]

/-- Enlarging the atom set `A₁ ⊆ A₂` preserves conic atomic decompositions. -/
theorem IsAtomicDecomp.mono {A₁ A₂ : Set E} (hsub : A₁ ⊆ A₂) {x : E} {k : ℕ}
    {c : Fin k → ℝ} {a : Fin k → E} (h : IsAtomicDecomp A₁ x c a) :
    IsAtomicDecomp A₂ x c a :=
  ⟨fun i ↦ ⟨h.coeff_nonneg i, hsub (h.atom_mem i)⟩, h.2⟩

/-- The conic gauge (**atomic norm**) `atomicNorm A x : EReal` induced by an atom set `A : Set E`,
defined as the infimum in `EReal` of `∑ i, c i` over all finite conic atomic decompositions of `x`
over `A` (and equal to `⊤` when no such decomposition exists). -/
@[expose]
noncomputable def atomicNorm (A : Set E) (x : E) : EReal :=
  sInf {t : EReal | ∃ (k : ℕ) (c : Fin k → ℝ) (a : Fin k → E),
    IsAtomicDecomp A x c a ∧ t = ((∑ i, c i : ℝ) : EReal)}

/-- Definitional expansion of `PaperLib.Optimization.atomicNorm`. -/
theorem atomicNorm_def (A : Set E) (x : E) :
    atomicNorm A x = sInf {t : EReal | ∃ (k : ℕ) (c : Fin k → ℝ) (a : Fin k → E),
      IsAtomicDecomp A x c a ∧ t = ((∑ i, c i : ℝ) : EReal)} :=
  rfl

/-- The atomic norm is everywhere nonnegative in `EReal`. -/
theorem atomicNorm_nonneg (A : Set E) (x : E) : (0 : EReal) ≤ atomicNorm A x :=
  le_sInf fun _ ⟨_, _, _, h, ht⟩ ↦ ht ▸ EReal.coe_nonneg.mpr h.sum_nonneg

/-- The atomic norm never takes the value `⊥`. -/
theorem atomicNorm_ne_bot (A : Set E) (x : E) : atomicNorm A x ≠ ⊥ :=
  ne_of_gt ((EReal.bot_lt_coe 0).trans_le (atomicNorm_nonneg A x))

/-- Every conic atomic decomposition of `x` bounds `atomicNorm A x` above by `∑ i, c i`. -/
theorem atomicNorm_le_sum_of_isAtomicDecomp {A : Set E} {x : E} {k : ℕ}
    {c : Fin k → ℝ} {a : Fin k → E} (h : IsAtomicDecomp A x c a) :
    atomicNorm A x ≤ ((∑ i, c i : ℝ) : EReal) :=
  sInf_le ⟨k, c, a, h, rfl⟩

@[simp, grind =]
theorem atomicNorm_zero (A : Set E) : atomicNorm A (0 : E) = 0 :=
  le_antisymm
    (by simpa using atomicNorm_le_sum_of_isAtomicDecomp (IsAtomicDecomp.zero A))
    (atomicNorm_nonneg A 0)

/-- Upper bound on `atomicNorm A x` from a conic decomposition indexed by an arbitrary `Finset`. -/
theorem atomicNorm_le_finset_sum {A : Set E} {x : E} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (a : ι → E) (hca : ∀ i ∈ s, 0 ≤ c i ∧ a i ∈ A)
    (hx : x = ∑ i ∈ s, c i • a i) :
    atomicNorm A x ≤ ((∑ i ∈ s, c i : ℝ) : EReal) := by
  let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  let c' : Fin (Fintype.card s) → ℝ := fun j ↦ c (e.symm j).1
  let a' : Fin (Fintype.card s) → E := fun j ↦ a (e.symm j).1
  have hdec : IsAtomicDecomp A x c' a' := by
    refine ⟨fun j ↦ hca (e.symm j).1 (e.symm j).2, ?_⟩
    rw [hx, ← Finset.sum_coe_sort s (fun i ↦ c i • a i)]
    exact Fintype.sum_equiv e (fun p : s ↦ c p.1 • a p.1) (fun j ↦ c' j • a' j) fun p ↦ by
      simp [c', a']
  have hsum : ∑ j, c' j = ∑ i ∈ s, c i := by
    rw [← Finset.sum_coe_sort s c]
    exact (Fintype.sum_equiv e (fun p : s ↦ c p.1) c' fun p ↦ by simp [c']).symm
  exact hsum ▸ atomicNorm_le_sum_of_isAtomicDecomp hdec

/-- Every atom `x ∈ A` has atomic norm at most `1`. -/
theorem atomicNorm_le_of_mem {A : Set E} {x : E} (hx : x ∈ A) : atomicNorm A x ≤ 1 := by
  simpa using atomicNorm_le_sum_of_isAtomicDecomp (IsAtomicDecomp.single hx)

/-- Antitonicity of `atomicNorm` in the atom set: if `A₁ ⊆ A₂`, then
`atomicNorm A₂ x ≤ atomicNorm A₁ x`. -/
@[gcongr]
theorem atomicNorm_mono {A₁ A₂ : Set E} (hsub : A₁ ⊆ A₂) (x : E) :
    atomicNorm A₂ x ≤ atomicNorm A₁ x :=
  sInf_le_sInf fun _ ⟨k, c, a, h, ht⟩ ↦ ⟨k, c, a, h.mono hsub, ht⟩

/-- Subadditivity (triangle inequality) of `atomicNorm A`. -/
theorem atomicNorm_add_le (A : Set E) (x y : E) :
    atomicNorm A (x + y) ≤ atomicNorm A x + atomicNorm A y := by
  rcases eq_or_ne (atomicNorm A x) ⊤ with hx | hx
  · rw [hx, EReal.top_add_of_ne_bot (atomicNorm_ne_bot A y)]; exact le_top
  rcases eq_or_ne (atomicNorm A y) ⊤ with hy | hy
  · rw [hy, EReal.add_top_of_ne_bot (atomicNorm_ne_bot A x)]; exact le_top
  set rx := (atomicNorm A x).toReal
  set ry := (atomicNorm A y).toReal
  have hrx : (rx : EReal) = atomicNorm A x := EReal.coe_toReal hx (atomicNorm_ne_bot A x)
  have hry : (ry : EReal) = atomicNorm A y := EReal.coe_toReal hy (atomicNorm_ne_bot A y)
  have hbound : ∀ ε : ℝ, 0 < ε → atomicNorm A (x + y) ≤ ((rx + ry + ε : ℝ) : EReal) := by
    intro ε hε
    have hx_lt : atomicNorm A x < ((rx + ε / 2 : ℝ) : EReal) := by
      rw [← hrx]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
    have hy_lt : atomicNorm A y < ((ry + ε / 2 : ℝ) : EReal) := by
      rw [← hry]; exact EReal.coe_lt_coe_iff.mpr (by linarith)
    obtain ⟨_, ⟨k₁, c₁, a₁, hd₁, rfl⟩, hc₁⟩ := sInf_lt_iff.mp hx_lt
    obtain ⟨_, ⟨k₂, c₂, a₂, hd₂, rfl⟩, hc₂⟩ := sInf_lt_iff.mp hy_lt
    rw [EReal.coe_lt_coe_iff] at hc₁ hc₂
    refine (atomicNorm_le_sum_of_isAtomicDecomp (hd₁.add hd₂)).trans ?_
    rw [Fin.sum_univ_add]
    simp only [Fin.addCases_left, Fin.addCases_right, EReal.coe_le_coe_iff]
    linarith
  have hxy_ne_top : atomicNorm A (x + y) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hbound 1 zero_lt_one)
  rw [← hrx, ← hry, ← EReal.coe_add,
    ← EReal.coe_toReal hxy_ne_top (atomicNorm_ne_bot A (x + y)), EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h := hbound ε hε
  rw [← EReal.coe_toReal hxy_ne_top (atomicNorm_ne_bot A (x + y)), EReal.coe_le_coe_iff] at h
  exact h

private lemma atomicNorm_smul_le_of_pos {r : ℝ} (hr : 0 < r) (A : Set E) (x : E) :
    atomicNorm A (r • x) ≤ (r : EReal) * atomicNorm A x := by
  rw [atomicNorm_def A x, EReal.coe_mul_sInf_of_pos hr]
  refine le_iInf₂ fun _ ⟨k, c, a, h, ht⟩ ↦ ?_
  rw [ht, ← EReal.coe_mul, Finset.mul_sum]
  exact atomicNorm_le_sum_of_isAtomicDecomp (h.smul hr.le)

/-- Positive/nonnegative homogeneity of `atomicNorm A`: for `r ≥ 0`,
`atomicNorm A (r • x) = (r : EReal) * atomicNorm A x` (including at `r = 0`, where both sides
evaluate to `0` even if `atomicNorm A x = ⊤`). -/
theorem atomicNorm_smul_of_nonneg {r : ℝ} (hr : 0 ≤ r) (A : Set E) (x : E) :
    atomicNorm A (r • x) = (r : EReal) * atomicNorm A x := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · refine le_antisymm (atomicNorm_smul_le_of_pos hr_pos A x) ?_
    have hinv : atomicNorm A x ≤ ((r⁻¹ : ℝ) : EReal) * atomicNorm A (r • x) := by
      simpa [inv_smul_smul₀ hr_pos.ne'] using
        atomicNorm_smul_le_of_pos (inv_pos.mpr hr_pos) A (r • x)
    calc (r : EReal) * atomicNorm A x
        ≤ (r : EReal) * (((r⁻¹ : ℝ) : EReal) * atomicNorm A (r • x)) :=
          mul_le_mul_of_nonneg_left hinv (EReal.coe_nonneg.mpr hr_pos.le)
      _ = atomicNorm A (r • x) := EReal.coe_mul_inv_cancel_left hr_pos.ne' _

/-- `atomicNorm A x` is finite (`< ⊤`) if and only if `x` admits a conic atomic decomposition over
`A` (i.e. lies in the conic hull of `A`). -/
theorem atomicNorm_lt_top_iff {A : Set E} {x : E} :
    atomicNorm A x < ⊤ ↔ ∃ (k : ℕ) (c : Fin k → ℝ) (a : Fin k → E), IsAtomicDecomp A x c a := by
  rw [atomicNorm_def, sInf_lt_iff]
  exact ⟨fun ⟨_, ⟨k, c, a, h, _⟩, _⟩ ↦ ⟨k, c, a, h⟩,
    fun ⟨k, c, a, h⟩ ↦ ⟨((∑ i, c i : ℝ) : EReal), ⟨k, c, a, h, rfl⟩, EReal.coe_lt_top _⟩⟩

/-- `atomicNorm A x = ⊤` if and only if `x` admits no conic atomic decomposition over `A`. -/
theorem atomicNorm_eq_top_iff {A : Set E} {x : E} :
    atomicNorm A x = ⊤ ↔ ¬ ∃ (k : ℕ) (c : Fin k → ℝ) (a : Fin k → E), IsAtomicDecomp A x c a := by
  rw [← not_lt_top_iff, atomicNorm_lt_top_iff]

end AtomicGauge

/-! ### 2. Dual Pairing Lower Bound and Subdifferential Optimality Certificate -/

section DualPairingMonoid

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
variable (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)

/-- If a dual vector `z : F` satisfies `B a z ≤ μ₀` on all atoms `a ∈ A`, then any conic atomic
decomposition `x = ∑ i, c i • a i` satisfies `B x z ≤ μ₀ * ∑ i, c i`. -/
theorem pairing_le_mul_sum_of_isAtomicDecomp {A : Set E} {x : E} {z : F} {μ₀ : ℝ}
    {k : ℕ} {c : Fin k → ℝ} {a : Fin k → E}
    (hdu : ∀ u ∈ A, B u z ≤ μ₀) (h : IsAtomicDecomp A x c a) :
    B x z ≤ μ₀ * ∑ i, c i := by
  have hx : B x z = ∑ i, c i * B (a i) z := by
    rw [h.2, map_sum, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [hx, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    rw [mul_comm μ₀]
    exact mul_le_mul_of_nonneg_left (hdu (a i) (h.atom_mem i)) (h.coeff_nonneg i)

/-- **Dual pairing lower bound** (`0 < μ₀`): if `∀ u ∈ A, B u z ≤ μ₀` with `0 < μ₀`, then
`(B x z : EReal) ≤ (μ₀ : EReal) * atomicNorm A x` for every `x : E` (including infeasible `x`
where `atomicNorm A x = ⊤`). -/
theorem pairing_le_mul_atomicNorm {A : Set E} {z : F} {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀) (hdu : ∀ u ∈ A, B u z ≤ μ₀) (x : E) :
    (B x z : EReal) ≤ (μ₀ : EReal) * atomicNorm A x := by
  rw [atomicNorm_def A x, EReal.coe_mul_sInf_of_pos hμ₀]
  refine le_iInf₂ fun _ ⟨k, c, a, h, ht⟩ ↦ ?_
  rw [ht, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  exact pairing_le_mul_sum_of_isAtomicDecomp B hdu h

/-- **Dual pairing lower bound on the conic hull** (`0 ≤ μ₀`): if `0 ≤ μ₀`,
`∀ u ∈ A, B u z ≤ μ₀`, and `atomicNorm A x < ⊤`, then
`(B x z : EReal) ≤ (μ₀ : EReal) * atomicNorm A x`. -/
theorem pairing_le_mul_atomicNorm_of_lt_top {A : Set E} {z : F} {μ₀ : ℝ}
    (hμ₀ : 0 ≤ μ₀) (hdu : ∀ u ∈ A, B u z ≤ μ₀) {x : E} (hx : atomicNorm A x < ⊤) :
    (B x z : EReal) ≤ (μ₀ : EReal) * atomicNorm A x := by
  rcases eq_or_lt_of_le hμ₀ with rfl | hpos
  · obtain ⟨k, c, a, h⟩ := atomicNorm_lt_top_iff.mp hx
    have hle := pairing_le_mul_sum_of_isAtomicDecomp B hdu h
    rw [zero_mul] at hle
    simpa using EReal.coe_le_coe_iff.mpr hle
  · exact pairing_le_mul_atomicNorm B hpos hdu x

/-- Unit-threshold (`μ₀ = 1`) dual pairing lower bound: if `∀ u ∈ A, B u z ≤ 1`, then
`(B x z : EReal) ≤ atomicNorm A x` for all `x : E`. -/
theorem pairing_le_atomicNorm {A : Set E} {z : F} (hdu : ∀ u ∈ A, B u z ≤ 1) (x : E) :
    (B x z : EReal) ≤ atomicNorm A x := by
  simpa using pairing_le_mul_atomicNorm B zero_lt_one hdu x

end DualPairingMonoid

section DualCertificateGroup

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
variable (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)

/-- **Dual optimality and subgradient certificate**: if `0 < μ₀`, `∀ u ∈ A, B u z ≤ μ₀`,
`IsAtomicDecomp A x c a`, and `B x z = μ₀ * ∑ i, c i`, then `atomicNorm A x = ∑ i, c i` and `z` is
a subgradient of `u ↦ (μ₀ : EReal) * atomicNorm A u` at `x` with respect to `B`. -/
theorem atomicNorm_eq_of_dual_certificate {A : Set E} {x : E} {z : F} {μ₀ : ℝ}
    {k : ℕ} {c : Fin k → ℝ} {a : Fin k → E}
    (hμ₀ : 0 < μ₀) (hdu : ∀ u ∈ A, B u z ≤ μ₀) (hdecomp : IsAtomicDecomp A x c a)
    (heq : B x z = μ₀ * ∑ i, c i) :
    atomicNorm A x = ((∑ i, c i : ℝ) : EReal) ∧
      z ∈ TauCeti.subdifferential B (fun u ↦ (μ₀ : EReal) * atomicNorm A u) x := by
  have hlow : ((∑ i, c i : ℝ) : EReal) ≤ atomicNorm A x := by
    have hp := pairing_le_mul_atomicNorm B hμ₀ hdu x
    rw [heq, EReal.coe_mul] at hp
    exact (EReal.coe_mul_le_coe_mul_iff hμ₀ _ _).mp hp
  have hnorm : atomicNorm A x = ((∑ i, c i : ℝ) : EReal) :=
    le_antisymm (atomicNorm_le_sum_of_isAtomicDecomp hdecomp) hlow
  refine ⟨hnorm, ?_⟩
  rw [TauCeti.mem_subdifferential_iff, hnorm, ← EReal.coe_mul, ← heq]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun u ↦ ?_⟩
  rw [← EReal.coe_add]
  have hlin : B x z + B (u - x) z = B u z := by
    simp only [map_sub, LinearMap.sub_apply]; ring
  rw [hlin]
  exact pairing_le_mul_atomicNorm B hμ₀ hdu u

/-- Unit-threshold (`μ₀ = 1`) dual optimality and subgradient certificate for `atomicNorm A`. -/
theorem mem_subdifferential_atomicNorm_of_dual_certificate {A : Set E} {x : E} {z : F}
    {k : ℕ} {c : Fin k → ℝ} {a : Fin k → E}
    (hdu : ∀ u ∈ A, B u z ≤ 1) (hdecomp : IsAtomicDecomp A x c a) (heq : B x z = ∑ i, c i) :
    atomicNorm A x = ((∑ i, c i : ℝ) : EReal) ∧
      z ∈ TauCeti.subdifferential B (atomicNorm A) x := by
  have h := atomicNorm_eq_of_dual_certificate B zero_lt_one hdu hdecomp (by rw [one_mul]; exact heq)
  simpa only [EReal.coe_one, one_mul] using h

end DualCertificateGroup

section AtomicGaugePolarBridge

/-- On any real vector space `[AddCommGroup E] [Module ℝ E]`, `PaperLib.Optimization.atomicNorm`
coincides pointwise with `Convex.atomicGauge`. -/
theorem atomicNorm_eq_atomicGauge {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Set E) (x : E) : atomicNorm A x = Convex.atomicGauge A x := by
  classical
  refine le_antisymm ?_ ?_
  · rw [Convex.atomicGauge_def]
    refine le_sInf fun _ ⟨c, hc, hsum, ht⟩ ↦ ht ▸ ?_
    exact atomicNorm_le_finset_sum c.support (fun a ↦ c a) (fun a ↦ (a : E))
      (fun a _ ↦ ⟨hc a, a.2⟩) hsum.symm
  · rw [atomicNorm_def]
    refine le_sInf fun _ ⟨k, c, a, hdec, ht⟩ ↦ ht ▸ ?_
    let f : Fin k → A →₀ ℝ := fun i ↦ Finsupp.single ⟨a i, hdec.atom_mem i⟩ (c i)
    let d : A →₀ ℝ := ∑ i : Fin k, f i
    have hd_nn : ∀ b : A, 0 ≤ d b := fun b ↦ by
      change 0 ≤ (∑ i : Fin k, f i) b
      rw [show (∑ i : Fin k, f i) b = ∑ i : Fin k, f i b from
        map_sum (Finsupp.applyAddHom b) f Finset.univ]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      dsimp only [f]; rw [Finsupp.single_apply]
      split_ifs
      · exact hdec.coeff_nonneg i
      · exact le_rfl
    have hd_sum : d.sum (fun b r ↦ r • (b : E)) = x := by
      have hlc : Finsupp.linearCombination ℝ (fun b : A ↦ (b : E)) d =
          ∑ i : Fin k, c i • a i := by
        dsimp only [d]; rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [f]
      simpa only [Finsupp.linearCombination_apply] using hlc.trans hdec.2.symm
    have hd_wt : d.sum (fun _ r ↦ r) = ∑ i : Fin k, c i := by
      have hlc : Finsupp.linearCombination ℝ (fun _ : A ↦ (1 : ℝ)) d = ∑ i : Fin k, c i := by
        dsimp only [d]; rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [f]
      simpa only [Finsupp.linearCombination_apply, smul_eq_mul, mul_one] using hlc
    exact hd_wt ▸ Convex.atomicGauge_le_of_finsupp hd_nn hd_sum

/-- Functional equality `PaperLib.Optimization.atomicNorm A = Convex.atomicGauge A` on real vector
spaces. -/
theorem atomicNorm_eq_atomicGauge_fun {E : Type*} [AddCommGroup E] [Module ℝ E] (A : Set E) :
    atomicNorm A = Convex.atomicGauge A :=
  funext (atomicNorm_eq_atomicGauge A)

section InnerPolarBridge

open scoped Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `0 < μ₀`, the scaled one-sided real polar `μ₀ • Convex.realPolar A` equals the dual
atomic-norm ball `{z | ∀ a ∈ A, ⟪a, z⟫_ℝ ≤ μ₀}`. -/
theorem smul_realPolar_eq_setOf_inner_le (A : Set E) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    μ₀ • Convex.realPolar A = {z : E | ∀ a ∈ A, ⟪a, z⟫_ℝ ≤ μ₀} := by
  rw [Convex.smul_realPolar_eq_setOf_erealSupportFun_le A hμ₀]
  ext z
  simp only [Set.mem_ofPred_eq, Convex.erealSupportFun_le_iff, EReal.coe_le_coe_iff]

/-- Membership characterization for the scaled real polar `μ₀ • Convex.realPolar A` (`0 < μ₀`). -/
theorem mem_smul_realPolar_iff (A : Set E) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {z : E} :
    z ∈ μ₀ • Convex.realPolar A ↔ ∀ a ∈ A, ⟪a, z⟫_ℝ ≤ μ₀ := by
  rw [smul_realPolar_eq_setOf_inner_le A hμ₀, Set.mem_ofPred_eq]

/-- The origin `0` belongs to `μ₀ • Convex.realPolar A` for every `μ₀ : ℝ`. -/
theorem zero_mem_smul_realPolar (A : Set E) (μ₀ : ℝ) : (0 : E) ∈ μ₀ • Convex.realPolar A :=
  ⟨0, Convex.zero_mem_realPolar A, smul_zero μ₀⟩

/-- The Legendre–Fenchel conjugate of `PaperLib.Optimization.atomicNorm A` is the extended-real
indicator of `Convex.realPolar A`. -/
theorem fenchelConjugate_atomicNorm_eq_erealIndicator_realPolar (A : Set E) :
    TauCeti.fenchelConjugate (innerₗ E) (atomicNorm A) =
      TauCeti.erealIndicator (Convex.realPolar A) := by
  rw [atomicNorm_eq_atomicGauge_fun A]
  exact Convex.fenchelConjugate_atomicGauge_eq_erealIndicator A

/-- For `0 < μ₀`, the Legendre–Fenchel conjugate of
`x ↦ (μ₀ : EReal) * PaperLib.Optimization.atomicNorm A x` is
`TauCeti.erealIndicator (μ₀ • Convex.realPolar A)`. -/
theorem fenchelConjugate_smul_atomicNorm_eq_erealIndicator (A : Set E) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (μ₀ : EReal) * atomicNorm A x) =
      TauCeti.erealIndicator (μ₀ • Convex.realPolar A) := by
  simp_rw [atomicNorm_eq_atomicGauge A]
  exact Convex.fenchelConjugate_smul_atomicGauge A hμ₀

/-- For `0 < μ₀`, the Legendre–Fenchel biconjugate of `x ↦ (μ₀ : EReal) * atomicNorm A x` is the
extended-real support function `Convex.erealSupportFun (μ₀ • Convex.realPolar A)`. -/
theorem biconjugate_smul_atomicNorm_eq_erealSupportFun (A : Set E) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    TauCeti.fenchelConjugate (innerₗ E)
        (TauCeti.fenchelConjugate (innerₗ E) (fun x ↦ (μ₀ : EReal) * atomicNorm A x)) =
      Convex.erealSupportFun (μ₀ • Convex.realPolar A) := by
  rw [fenchelConjugate_smul_atomicNorm_eq_erealIndicator A hμ₀]
  rfl

/-- For `0 < μ₀`, `Convex.erealSupportFun (μ₀ • Convex.realPolar A)` minorizes
`x ↦ (μ₀ : EReal) * atomicNorm A x`. -/
theorem erealSupportFun_smul_realPolar_le_mul_atomicNorm (A : Set E) {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (x : E) :
    Convex.erealSupportFun (μ₀ • Convex.realPolar A) x ≤ (μ₀ : EReal) * atomicNorm A x := by
  rw [Convex.erealSupportFun_le_iff]
  intro z hz
  have hdu : ∀ a ∈ A, innerₗ E a z ≤ μ₀ := fun a ha ↦ by
    rw [innerₗ_apply_apply]
    exact (mem_smul_realPolar_iff A hμ₀).mp hz a ha
  simpa [innerₗ_apply_apply, real_inner_comm] using pairing_le_mul_atomicNorm (innerₗ E) hμ₀ hdu x

/-- Subdifferential characterization of `x ↦ (μ₀ : EReal) * atomicNorm A x` (`0 < μ₀`) at finite
points via `μ₀ • Convex.realPolar A` and complementary slackness. -/
theorem mem_subdifferential_atomicNorm_iff_realPolar {A : Set E} {x z : E} {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hx : atomicNorm A x < ⊤) :
    z ∈ TauCeti.subdifferential (innerₗ E) (fun u ↦ (μ₀ : EReal) * atomicNorm A u) x ↔
      z ∈ μ₀ • Convex.realPolar A ∧ (⟪x, z⟫_ℝ : EReal) = (μ₀ : EReal) * atomicNorm A x := by
  set r : ℝ := (atomicNorm A x).toReal
  have hax : atomicNorm A x = (r : EReal) := (EReal.coe_toReal hx.ne (atomicNorm_ne_bot A x)).symm
  constructor
  · intro hz
    have hconj := TauCeti.fenchelConjugate_eq_of_mem_subdifferential (innerₗ E) hz
    rw [fenchelConjugate_smul_atomicNorm_eq_erealIndicator A hμ₀, innerₗ_apply_apply, hax,
      ← EReal.coe_mul, ← EReal.coe_sub] at hconj
    have hz_mem : z ∈ μ₀ • Convex.realPolar A := by
      by_contra hnot
      rw [TauCeti.erealIndicator_of_notMem hnot] at hconj
      exact EReal.coe_ne_top _ hconj.symm
    rw [TauCeti.erealIndicator_of_mem hz_mem] at hconj
    have hsub : ⟪x, z⟫_ℝ - μ₀ * r = 0 := EReal.coe_eq_coe_iff.mp hconj.symm
    refine ⟨hz_mem, ?_⟩
    rw [hax, ← EReal.coe_mul, EReal.coe_eq_coe_iff]
    linarith
  · rintro ⟨hz, heq⟩
    have hdu : ∀ a ∈ A, innerₗ E a z ≤ μ₀ := fun a ha ↦ by
      rw [innerₗ_apply_apply]
      exact (mem_smul_realPolar_iff A hμ₀).mp hz a ha
    rw [TauCeti.mem_subdifferential_iff, ← heq]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun u ↦ ?_⟩
    rw [← EReal.coe_add, innerₗ_apply_apply,
      show ⟪x, z⟫_ℝ + ⟪u - x, z⟫_ℝ = innerₗ E u z by
        rw [innerₗ_apply_apply, ← inner_add_left]; congr 1; abel]
    exact pairing_le_mul_atomicNorm (innerₗ E) hμ₀ hdu u

end InnerPolarBridge

end AtomicGaugePolarBridge

/-! ### 3. Three Canonical Specializations -/

section SignedBasisL1

/-- The signed canonical basis atom set `{± e_i | i : ι}` in `ι → ℝ`. -/
@[expose]
def signedBasisAtoms (ι : Type*) [DecidableEq ι] : Set (ι → ℝ) :=
  {v | ∃ i : ι, v = Pi.single i (1 : ℝ) ∨ v = -Pi.single i (1 : ℝ)}

/-- Definitional expansion of `PaperLib.Optimization.signedBasisAtoms`. -/
theorem signedBasisAtoms_def (ι : Type*) [DecidableEq ι] :
    signedBasisAtoms ι = {v | ∃ i : ι, v = Pi.single i (1 : ℝ) ∨ v = -Pi.single i (1 : ℝ)} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.signedBasisAtoms`. -/
theorem mem_signedBasisAtoms_iff {ι : Type*} [DecidableEq ι] {v : ι → ℝ} :
    v ∈ signedBasisAtoms ι ↔ ∃ i : ι, v = Pi.single i (1 : ℝ) ∨ v = -Pi.single i (1 : ℝ) :=
  Iff.rfl

/-- Positive standard basis vectors `Pi.single i 1` belong to `signedBasisAtoms ι`. -/
theorem single_one_mem_signedBasisAtoms {ι : Type*} [DecidableEq ι] (i : ι) :
    Pi.single i (1 : ℝ) ∈ signedBasisAtoms ι :=
  ⟨i, Or.inl rfl⟩

/-- Negated standard basis vectors `-Pi.single i 1` belong to `signedBasisAtoms ι`. -/
theorem neg_single_one_mem_signedBasisAtoms {ι : Type*} [DecidableEq ι] (i : ι) :
    -Pi.single i (1 : ℝ) ∈ signedBasisAtoms ι :=
  ⟨i, Or.inr rfl⟩

private def dotProductBilin (ι : Type*) [Fintype ι] : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ dotProduct
    (fun _ _ _ ↦ add_dotProduct _ _ _)
    (fun _ _ _ ↦ smul_dotProduct _ _ _)
    (fun _ _ _ ↦ dotProduct_add _ _ _)
    (fun _ _ _ ↦ dotProduct_smul _ _ _)

/-- **Signed-basis specialization (`ℓ₁`-norm)**: on `ι → ℝ` for `[Fintype ι]`, the atomic norm over
`signedBasisAtoms ι` coincides with `∑ i, |x i|`. -/
theorem atomicNorm_signedBasisAtoms_eq_l1 {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    atomicNorm (signedBasisAtoms ι) x = ((∑ i : ι, |x i| : ℝ) : EReal) := by
  let a : ι → (ι → ℝ) := fun i ↦ if 0 ≤ x i then Pi.single i (1 : ℝ) else -Pi.single i (1 : ℝ)
  have hup : atomicNorm (signedBasisAtoms ι) x ≤ ((∑ i : ι, |x i| : ℝ) : EReal) := by
    refine atomicNorm_le_finset_sum Finset.univ (fun i ↦ |x i|) a (fun i _ ↦ ⟨abs_nonneg _, ?_⟩) ?_
    · dsimp only [a]; split_ifs
      · exact single_one_mem_signedBasisAtoms i
      · exact neg_single_one_mem_signedBasisAtoms i
    · ext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · dsimp only [a]; split_ifs with hxj
        · simp [abs_of_nonneg hxj]
        · simp [abs_of_neg (lt_of_not_ge hxj)]
      · intro i _ hij
        dsimp only [a]; split_ifs <;> simp [Pi.single_eq_of_ne hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
  let z : ι → ℝ := fun i ↦ if 0 ≤ x i then (1 : ℝ) else -1
  have hdu : ∀ v ∈ signedBasisAtoms ι, dotProductBilin ι v z ≤ 1 := by
    rintro _ ⟨i, rfl | rfl⟩
    · change Pi.single i (1 : ℝ) ⬝ᵥ z ≤ 1
      rw [single_dotProduct, one_mul]; dsimp only [z]; split_ifs <;> norm_num
    · change (-Pi.single i (1 : ℝ)) ⬝ᵥ z ≤ 1
      rw [neg_dotProduct, single_dotProduct, one_mul]; dsimp only [z]; split_ifs <;> norm_num
  have hxz : dotProductBilin ι x z = ∑ i : ι, |x i| := by
    change ∑ i : ι, x i * z i = ∑ i : ι, |x i|
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [z]; split_ifs with hxi
    · rw [mul_one, abs_of_nonneg hxi]
    · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hxi)]
  have hlow : ((∑ i : ι, |x i| : ℝ) : EReal) ≤ atomicNorm (signedBasisAtoms ι) x := by
    rw [← hxz]; exact pairing_le_atomicNorm (dotProductBilin ι) hdu x
  exact le_antisymm hup hlow

end SignedBasisL1

private lemma norm_toLp_eq_one_of_dot {p : Type*} [Fintype p] {w : p → ℝ} (hw : w ⬝ᵥ w = 1) :
    ‖WithLp.toLp 2 w‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 w‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simpa only [RCLike.inner_apply, conj_trivial, dotProduct, one_pow] using hw
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

section MatrixAtoms

/-- The set of unit rank-one outer-product matrices `u vᵀ` (`‖u‖₂ = ‖v‖₂ = 1`) in `Matrix m n ℝ`.
-/
@[expose]
def rankOneMatrixAtoms (m n : Type*) [Fintype m] [Fintype n] : Set (Matrix m n ℝ) :=
  {M | ∃ (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n),
    ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ M = Matrix.vecMulVec u.ofLp v.ofLp}

/-- Definitional expansion of `PaperLib.Optimization.rankOneMatrixAtoms`. -/
theorem rankOneMatrixAtoms_def (m n : Type*) [Fintype m] [Fintype n] :
    rankOneMatrixAtoms m n = {M | ∃ (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ M = Matrix.vecMulVec u.ofLp v.ofLp} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.rankOneMatrixAtoms`. -/
theorem mem_rankOneMatrixAtoms_iff {m n : Type*} [Fintype m] [Fintype n] {M : Matrix m n ℝ} :
    M ∈ rankOneMatrixAtoms m n ↔ ∃ (u : EuclideanSpace ℝ m) (v : EuclideanSpace ℝ n),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ M = Matrix.vecMulVec u.ofLp v.ofLp :=
  Iff.rfl

private lemma norm_col_toLp_eq_one {p r : Type*} [Fintype p] [DecidableEq r]
    {Q : Matrix p r ℝ} (hQ : Qᵀ * Q = 1) (k : r) :
    ‖WithLp.toLp 2 (fun i : p ↦ Q i k)‖ = 1 := by
  refine norm_toLp_eq_one_of_dot ?_
  have hkk := congrFun (congrFun hQ k) k
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, dotProduct] using hkk

/-- **Rank-one outer-product specialization (`Matrix.nuclearNorm`)**: on `Matrix m n ℝ`, the atomic
norm over unit rank-one outer products equals `X.nuclearNorm`. -/
theorem atomicNorm_rankOneMatrixAtoms_eq_nuclearNorm
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (X : Matrix m n ℝ) :
    atomicNorm (rankOneMatrixAtoms m n) X = (X.nuclearNorm : EReal) := by
  obtain ⟨U, V, σ, hU, hV, hσ, hX⟩ := Matrix.exists_compactSVD_pos X
  let a : Fin X.rank → Matrix m n ℝ := fun k ↦
    Matrix.vecMulVec (fun i ↦ U i k) (fun j ↦ V j k)
  have hdec : IsAtomicDecomp (rankOneMatrixAtoms m n) X σ a := by
    refine ⟨fun k ↦ ⟨(hσ k).le, ⟨WithLp.toLp 2 (fun i ↦ U i k), WithLp.toLp 2 (fun j ↦ V j k),
      norm_col_toLp_eq_one hU k, norm_col_toLp_eq_one hV k, rfl⟩⟩, ?_⟩
    conv_lhs => rw [hX]
    ext i j
    rw [Matrix.mul_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.smul_apply, a,
      Matrix.vecMulVec_apply, smul_eq_mul]
    ring
  have hnn : X.nuclearNorm = ∑ k : Fin X.rank, σ k := by
    conv_lhs => rw [hX]
    exact Matrix.nuclearNorm_of_svd hU hV fun k ↦ (hσ k).le
  have hup : atomicNorm (rankOneMatrixAtoms m n) X ≤ (X.nuclearNorm : EReal) :=
    hnn ▸ atomicNorm_le_sum_of_isAtomicDecomp hdec
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨G, hG, htr⟩ := Matrix.exists_polar_factor_trace_eq X
  have hdu : ∀ M ∈ rankOneMatrixAtoms m n, Matrix.frobeniusBilin m n G M ≤ 1 := by
    rintro _ ⟨u, v, hu, hv, rfl⟩
    rw [Matrix.frobeniusBilin_eq_trace_transpose_mul]
    have habs := Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm G
      (Matrix.vecMulVec u.ofLp v.ofLp)
    rw [Matrix.nuclearNorm_vecMulVec, WithLp.toLp_ofLp, WithLp.toLp_ofLp, hu, hv, mul_one,
      mul_one] at habs
    exact (le_abs_self _).trans (habs.trans hG)
  have hlow : (X.nuclearNorm : EReal) ≤ atomicNorm (rankOneMatrixAtoms m n) X := by
    have hGX : Matrix.frobeniusBilin m n G X = X.nuclearNorm := by
      rw [Matrix.frobeniusBilin_eq_trace_transpose_mul, htr]
    rw [← hGX]
    exact pairing_le_atomicNorm (Matrix.frobeniusBilin m n).flip hdu X
  exact le_antisymm hup hlow

/-- The set of symmetric positive-semidefinite unit rank-one outer products `u uᵀ` (`‖u‖₂ = 1`) in
`Matrix n n ℝ`. -/
@[expose]
def symmPsdRankOneAtoms (n : Type*) [Fintype n] : Set (Matrix n n ℝ) :=
  {M | ∃ u : EuclideanSpace ℝ n, ‖u‖ = 1 ∧ M = Matrix.vecMulVec u.ofLp u.ofLp}

/-- Definitional expansion of `PaperLib.Optimization.symmPsdRankOneAtoms`. -/
theorem symmPsdRankOneAtoms_def (n : Type*) [Fintype n] :
    symmPsdRankOneAtoms n =
      {M | ∃ u : EuclideanSpace ℝ n, ‖u‖ = 1 ∧ M = Matrix.vecMulVec u.ofLp u.ofLp} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.symmPsdRankOneAtoms`. -/
theorem mem_symmPsdRankOneAtoms_iff {n : Type*} [Fintype n] {M : Matrix n n ℝ} :
    M ∈ symmPsdRankOneAtoms n ↔
      ∃ u : EuclideanSpace ℝ n, ‖u‖ = 1 ∧ M = Matrix.vecMulVec u.ofLp u.ofLp :=
  Iff.rfl

/-- The set of signed symmetric unit rank-one outer products `± u uᵀ` (`‖u‖₂ = 1`) in
`Matrix n n ℝ`. -/
@[expose]
def symmSignedRankOneAtoms (n : Type*) [Fintype n] : Set (Matrix n n ℝ) :=
  {M | ∃ u : EuclideanSpace ℝ n, ‖u‖ = 1 ∧
    (M = Matrix.vecMulVec u.ofLp u.ofLp ∨ M = -Matrix.vecMulVec u.ofLp u.ofLp)}

/-- Definitional expansion of `PaperLib.Optimization.symmSignedRankOneAtoms`. -/
theorem symmSignedRankOneAtoms_def (n : Type*) [Fintype n] :
    symmSignedRankOneAtoms n = {M | ∃ u : EuclideanSpace ℝ n, ‖u‖ = 1 ∧
      (M = Matrix.vecMulVec u.ofLp u.ofLp ∨ M = -Matrix.vecMulVec u.ofLp u.ofLp)} :=
  rfl

/-- Membership characterization for `PaperLib.Optimization.symmSignedRankOneAtoms`. -/
theorem mem_symmSignedRankOneAtoms_iff {n : Type*} [Fintype n] {M : Matrix n n ℝ} :
    M ∈ symmSignedRankOneAtoms n ↔ ∃ u : EuclideanSpace ℝ n, ‖u‖ = 1 ∧
      (M = Matrix.vecMulVec u.ofLp u.ofLp ∨ M = -Matrix.vecMulVec u.ofLp u.ofLp) :=
  Iff.rfl

/-- Every symmetric PSD rank-one atom is a signed symmetric rank-one atom. -/
theorem symmPsdRankOneAtoms_subset_symmSignedRankOneAtoms (n : Type*) [Fintype n] :
    symmPsdRankOneAtoms n ⊆ symmSignedRankOneAtoms n :=
  fun _ ⟨u, hu, hM⟩ ↦ ⟨u, hu, Or.inl hM⟩

/-- Every signed symmetric rank-one atom `± u uᵀ` is a unit rank-one outer-product atom `u (±u)ᵀ`.
-/
theorem symmSignedRankOneAtoms_subset_rankOneMatrixAtoms (n : Type*) [Fintype n] :
    symmSignedRankOneAtoms n ⊆ rankOneMatrixAtoms n n := by
  rintro _ ⟨u, hu, rfl | rfl⟩
  · exact ⟨u, u, hu, hu, rfl⟩
  · refine ⟨u, -u, hu, by rw [norm_neg, hu], ?_⟩
    ext i j; simp [Matrix.vecMulVec_apply]

/-- Every symmetric PSD rank-one atom is a unit rank-one outer-product atom. -/
theorem symmPsdRankOneAtoms_subset_rankOneMatrixAtoms (n : Type*) [Fintype n] :
    symmPsdRankOneAtoms n ⊆ rankOneMatrixAtoms n n :=
  (symmPsdRankOneAtoms_subset_symmSignedRankOneAtoms n).trans
    (symmSignedRankOneAtoms_subset_rankOneMatrixAtoms n)

private lemma symm_eq_sum_eigenvalues_vecMulVec {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hXh : X.IsHermitian) :
    X = ∑ k : n, hXh.eigenvalues k •
      Matrix.vecMulVec (hXh.eigenvectorBasis k).ofLp (hXh.eigenvectorBasis k).ofLp := by
  ext i j
  rw [Matrix.sum_apply, hXh.apply_eq_sum_eigenvalues i j]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [RCLike.ofReal_real_eq_id, id_eq, star_trivial,
    Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, mul_assoc]

/-- **Symmetric PSD rank-one specialization**: for any positive semidefinite matrix `X`,
`atomicNorm (symmPsdRankOneAtoms n) X = X.trace`. -/
theorem atomicNorm_symmPsdRankOneAtoms_eq_trace {n : Type*} [Fintype n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    atomicNorm (symmPsdRankOneAtoms n) X = (X.trace : EReal) := by
  classical
  have hXh : X.IsHermitian := hX.isHermitian
  let a : n → Matrix n n ℝ := fun k ↦
    Matrix.vecMulVec (hXh.eigenvectorBasis k).ofLp (hXh.eigenvectorBasis k).ofLp
  have hup : atomicNorm (symmPsdRankOneAtoms n) X ≤ (X.trace : EReal) := by
    have htr : ∑ k : n, hXh.eigenvalues k = X.trace := by
      simpa using hXh.trace_eq_sum_eigenvalues.symm
    rw [← htr]
    exact atomicNorm_le_finset_sum Finset.univ hXh.eigenvalues a
      (fun k _ ↦ ⟨hX.eigenvalues_nonneg k, ⟨hXh.eigenvectorBasis k,
        hXh.eigenvectorBasis.norm_eq_one k, rfl⟩⟩)
      (symm_eq_sum_eigenvalues_vecMulVec hXh)
  have hlow : (X.trace : EReal) ≤ atomicNorm (symmPsdRankOneAtoms n) X := by
    rw [(Matrix.trace_eq_nuclearNorm_iff X).mpr hX,
      ← atomicNorm_rankOneMatrixAtoms_eq_nuclearNorm X]
    exact atomicNorm_mono (symmPsdRankOneAtoms_subset_rankOneMatrixAtoms n) X
  exact le_antisymm hup hlow

/-- **Effective domain of `atomicNorm (symmPsdRankOneAtoms n)`**: `X` has finite symmetric PSD
atomic norm if and only if `X` is positive semidefinite. -/
theorem atomicNorm_symmPsdRankOneAtoms_lt_top_iff {n : Type*} [Fintype n] (X : Matrix n n ℝ) :
    atomicNorm (symmPsdRankOneAtoms n) X < ⊤ ↔ X.PosSemidef := by
  refine ⟨fun hlt ↦ ?_, fun hX ↦ by
    rw [atomicNorm_symmPsdRankOneAtoms_eq_trace hX]; exact EReal.coe_lt_top _⟩
  obtain ⟨k, c, a, h⟩ := atomicNorm_lt_top_iff.mp hlt
  rw [h.2]
  have hterm : ∀ i : Fin k, (c i • a i).PosSemidef := fun i ↦ by
    obtain ⟨u, _, ha⟩ := h.atom_mem i
    rw [ha]
    have hpsd : (Matrix.vecMulVec u.ofLp u.ofLp).PosSemidef := by
      simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star u.ofLp
    exact hpsd.smul (h.coeff_nonneg i)
  exact Finset.sum_induction (fun i ↦ c i • a i) Matrix.PosSemidef
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero (fun i _ ↦ hterm i)

/-- Outside the positive semidefinite cone, `atomicNorm (symmPsdRankOneAtoms n) X = ⊤`. -/
theorem atomicNorm_symmPsdRankOneAtoms_eq_top_of_not_posSemidef {n : Type*} [Fintype n]
    {X : Matrix n n ℝ} (hX : ¬ X.PosSemidef) :
    atomicNorm (symmPsdRankOneAtoms n) X = ⊤ := by
  rw [← not_lt_top_iff, atomicNorm_symmPsdRankOneAtoms_lt_top_iff]
  exact hX

/-- **Signed symmetric rank-one specialization**: for any real symmetric matrix `X`,
`atomicNorm (symmSignedRankOneAtoms n) X = X.nuclearNorm`. -/
theorem atomicNorm_symmSignedRankOneAtoms_eq_nuclearNorm {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.IsSymm) :
    atomicNorm (symmSignedRankOneAtoms n) X = (X.nuclearNorm : EReal) := by
  have hXh : X.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hX
  let ev := hXh.eigenvalues
  let b := hXh.eigenvectorBasis
  let a : n → Matrix n n ℝ := fun k ↦
    if 0 ≤ ev k then Matrix.vecMulVec (b k).ofLp (b k).ofLp
    else -Matrix.vecMulVec (b k).ofLp (b k).ofLp
  have hup : atomicNorm (symmSignedRankOneAtoms n) X ≤ (X.nuclearNorm : EReal) := by
    rw [hX.nuclearNorm_eq_sum_abs_eigenvalues]
    refine atomicNorm_le_finset_sum Finset.univ (fun k ↦ |ev k|) a
      (fun k _ ↦ ⟨abs_nonneg _, ?_⟩) ?_
    · dsimp only [a]; split_ifs
      · exact ⟨b k, b.norm_eq_one k, Or.inl rfl⟩
      · exact ⟨b k, b.norm_eq_one k, Or.inr rfl⟩
    · conv_lhs => rw [symm_eq_sum_eigenvalues_vecMulVec hXh]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [a]; split_ifs with hk
      · rw [abs_of_nonneg hk]
      · rw [abs_of_neg (lt_of_not_ge hk), smul_neg, neg_smul, neg_neg]
  have hlow : (X.nuclearNorm : EReal) ≤ atomicNorm (symmSignedRankOneAtoms n) X := by
    rw [← atomicNorm_rankOneMatrixAtoms_eq_nuclearNorm X]
    exact atomicNorm_mono (symmSignedRankOneAtoms_subset_rankOneMatrixAtoms n) X
  exact le_antisymm hup hlow

/-- **Effective domain of `atomicNorm (symmSignedRankOneAtoms n)`**: `X` has finite signed
symmetric rank-one atomic norm if and only if `X` is symmetric. -/
theorem atomicNorm_symmSignedRankOneAtoms_lt_top_iff {n : Type*} [Fintype n] (X : Matrix n n ℝ) :
    atomicNorm (symmSignedRankOneAtoms n) X < ⊤ ↔ X.IsSymm := by
  classical
  refine ⟨fun hlt ↦ ?_, fun hX ↦ by
    rw [atomicNorm_symmSignedRankOneAtoms_eq_nuclearNorm hX]; exact EReal.coe_lt_top _⟩
  obtain ⟨k, c, a, h⟩ := atomicNorm_lt_top_iff.mp hlt
  rw [h.2]
  have hsymm : ∀ i : Fin k, (c i • a i).IsSymm := fun i ↦ by
    have ha_symm : (a i).IsSymm := by
      rcases h.atom_mem i with ⟨u, _, ha | ha⟩
      · rw [ha]; exact Matrix.transpose_vecMulVec u.ofLp u.ofLp
      · rw [ha, Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_vecMulVec]
    exact ha_symm.smul (c i)
  exact Finset.sum_induction (fun i ↦ c i • a i) Matrix.IsSymm
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.isSymm_zero (fun i _ ↦ hsymm i)

/-- For any non-symmetric matrix `X`, `atomicNorm (symmSignedRankOneAtoms n) X = ⊤`. -/
theorem atomicNorm_symmSignedRankOneAtoms_eq_top_of_not_isSymm {n : Type*} [Fintype n]
    {X : Matrix n n ℝ} (hX : ¬ X.IsSymm) :
    atomicNorm (symmSignedRankOneAtoms n) X = ⊤ := by
  rw [← not_lt_top_iff, atomicNorm_symmSignedRankOneAtoms_lt_top_iff]
  exact hX

end MatrixAtoms

/-! ### 4. Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- **Sharpness of `0 < μ₀` in `pairing_le_mul_atomicNorm`**: for `A = {(0 : ℝ)}`, `x = 1`, `z = 1`,
and `μ₀ = 0`, every `a ∈ A` satisfies `a * z ≤ 0`, yet `atomicNorm A 1 = ⊤` and
`((1 * 1 : ℝ) : EReal) ≤ (0 : EReal) * atomicNorm A 1` is false because `(0 : EReal) * ⊤ = 0`. -/
theorem not_pairing_le_zero_mul_atomicNorm_singleton_zero :
    (∀ a ∈ ({(0 : ℝ)} : Set ℝ), LinearMap.mul ℝ ℝ a 1 ≤ (0 : ℝ)) ∧
      atomicNorm ({(0 : ℝ)} : Set ℝ) 1 = ⊤ ∧
      ¬ ((LinearMap.mul ℝ ℝ (1 : ℝ) 1 : EReal) ≤
        ((0 : ℝ) : EReal) * atomicNorm ({(0 : ℝ)} : Set ℝ) 1) := by
  have htop : atomicNorm ({(0 : ℝ)} : Set ℝ) 1 = ⊤ := by
    rw [atomicNorm_eq_top_iff]
    rintro ⟨k, c, a, h⟩
    have hzero : ∑ i : Fin k, c i • a i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [Set.mem_singleton_iff.mp (h.atom_mem i), smul_zero]
    linarith [h.2]
  refine ⟨fun a ha ↦ by simp [Set.mem_singleton_iff.mp ha], htop, ?_⟩
  rw [htop]; simp

/-- The symmetric indefinite matrix `diagonal ![2, -3]` on `Fin 2` is not positive semidefinite. -/
theorem not_posSemidef_diag_two_neg_three_fin_two :
    ¬ (Matrix.diagonal (![2, -3] : Fin 2 → ℝ)).PosSemidef := by
  intro hpsd
  have hq := hpsd.dotProduct_mulVec_nonneg (![0, 1] : Fin 2 → ℝ)
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.diagonal] at hq
  linarith

/-- **Indefinite symmetric witness (`⊤` on PSD atoms)**: `diagonal ![2, -3]` on `Fin 2` has
`atomicNorm (symmPsdRankOneAtoms (Fin 2)) = ⊤`. -/
theorem atomicNorm_symmPsdRankOneAtoms_diag_two_neg_three_fin_two :
    atomicNorm (symmPsdRankOneAtoms (Fin 2)) (Matrix.diagonal (![2, -3] : Fin 2 → ℝ)) = ⊤ :=
  atomicNorm_symmPsdRankOneAtoms_eq_top_of_not_posSemidef not_posSemidef_diag_two_neg_three_fin_two

/-- **Indefinite symmetric witness (`5` on signed symmetric atoms)**: `diagonal ![2, -3]` on `Fin 2`
has `atomicNorm (symmSignedRankOneAtoms (Fin 2)) = 5`. -/
theorem atomicNorm_symmSignedRankOneAtoms_diag_two_neg_three_fin_two :
    atomicNorm (symmSignedRankOneAtoms (Fin 2)) (Matrix.diagonal (![2, -3] : Fin 2 → ℝ)) = 5 := by
  rw [atomicNorm_symmSignedRankOneAtoms_eq_nuclearNorm (Matrix.isSymm_diagonal _),
    Matrix.nuclearNorm_diag_two_neg_three_fin_two]
  rfl

/-- **Positive semidefinite `Fin 2` witness**: `diagonal ![2, 3]` on `Fin 2` is positive
semidefinite and has `atomicNorm (symmPsdRankOneAtoms (Fin 2)) = 5`. -/
theorem atomicNorm_symmPsdRankOneAtoms_diag_two_three_fin_two :
    atomicNorm (symmPsdRankOneAtoms (Fin 2)) (Matrix.diagonal (![2, 3] : Fin 2 → ℝ)) = 5 := by
  have hpsd : (Matrix.diagonal (![2, 3] : Fin 2 → ℝ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  rw [atomicNorm_symmPsdRankOneAtoms_eq_trace hpsd, Matrix.trace_diagonal, Fin.sum_univ_two]
  norm_num
  rfl

/-- **Asymmetric rank-one `Fin 2` witness**: the off-diagonal rank-one matrix
`vecMulVec ![1, 0] ![0, 1]` has `atomicNorm (symmSignedRankOneAtoms (Fin 2)) = ⊤` while
`atomicNorm (rankOneMatrixAtoms (Fin 2) (Fin 2)) = 1`. -/
theorem atomicNorm_symmSignedRankOneAtoms_offDiag_eq_top_fin_two :
    let E₀₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.vecMulVec (![1, 0] : Fin 2 → ℝ) ![0, 1]
    atomicNorm (symmSignedRankOneAtoms (Fin 2)) E₀₁ = ⊤ ∧
      atomicNorm (rankOneMatrixAtoms (Fin 2) (Fin 2)) E₀₁ = 1 := by
  intro E₀₁
  have hnsym : ¬ E₀₁.IsSymm := fun hs ↦ by
    have h01 := congrFun (congrFun hs.eq 0) 1
    norm_num [E₀₁, Matrix.vecMulVec_apply, Matrix.transpose_apply] at h01
  refine ⟨atomicNorm_symmSignedRankOneAtoms_eq_top_of_not_isSymm hnsym, ?_⟩
  rw [atomicNorm_rankOneMatrixAtoms_eq_nuclearNorm, Matrix.nuclearNorm_vecMulVec]
  have hn0 : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ = 1 :=
    norm_toLp_eq_one_of_dot (by simp [dotProduct, Fin.sum_univ_two])
  have hn1 : ‖WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)‖ = 1 :=
    norm_toLp_eq_one_of_dot (by simp [dotProduct, Fin.sum_univ_two])
  rw [hn0, hn1, mul_one, EReal.coe_one]

end Witnesses

end PaperLib.Optimization

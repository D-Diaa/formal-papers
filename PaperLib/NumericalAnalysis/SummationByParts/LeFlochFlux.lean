module

public import PaperLib.NumericalAnalysis.SummationByParts.TwoPointFlux

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# High-Order LeFloch Stencil Fluxes and Tadmor Entropy Conservation

Reusable finite-difference infrastructure for high-order entropy-conservative schemes built on
symmetric consistent two-point fluxes:

1. **High-order LeFloch stencil fluxes (`stencilFlux`)**: multi-pair symmetric stencil
   combinations $\sum_{r=0}^{p-1} w_r \sum_{s=0}^r \tilde{f}(u_{i-s}, u_{i-s+r+1})$,
   telescoping difference `stencilFlux_sub_prev`, finite-interval telescoping identities
   `sum_stencil_sub_prev_Ico` and `sum_stencil_sub_prev_periodic`, constant-state consistency
   `stencilFlux_const`, second-order and fourth-order weight predicates `IsLeFlochSecondWeights` and
   `IsLeFlochFourthWeights`, canonical weights `leflochSecondWeights` (`1`) and
   `leflochFourthWeights` (`4/3`, `-1/6`), and explicit 4th-order flux `leflochFourthFlux`.
2. **Tadmor/LeFloch semi-discrete conservation and entropy balance (1D & 2D)**:
   `twoPointEntropyFlux`, `tadmorEntropyFlux`, exact dot-product identity
   `dotProduct_stencilFlux_sub_prev`, 1D semi-discrete mass and entropy conservation (with balanced
   sources orthogonal to entropy variables and periodic finite grids `Finset.Ico 0 N`), and 2D
   Cartesian semi-discrete mass and entropy conservation.
3. **Fourth-order Taylor consistency (`stencilFlux_fourthOrder_consistency`)**:
   explicit $O(h^4)$ truncation error bound for any `IsLeFlochFourthWeights` stencil built from a
   smooth symmetric consistent two-point flux, specialized to `leflochFourthFlux`.
4. **Non-vacuity and sharpness witnesses**:
   inviscid Burgers 4th-order LeFloch EC flux witness and failure of non-LeFloch weights `+1/6`.

## Main declarations

- `NumericalAnalysis.SummationByParts`: `stencilFlux`, `stencilFlux_def`, `stencilFlux_zero`,
  `stencilFlux_one`, `stencilFlux_sub_prev`, `sum_stencil_sub_prev_Ico`,
  `sum_stencil_sub_prev_periodic`, `IsLeFlochSecondWeights`, `isLeFlochSecondWeights_def`,
  `isLeFlochSecondWeights_iff`, `IsLeFlochFourthWeights`, `isLeFlochFourthWeights_def`,
  `isLeFlochFourthWeights_iff`, `stencilFlux_const`, `leflochSecondWeights`,
  `leflochSecondWeights_zero`, `isLeFlochSecondWeights_leflochSecondWeights`,
  `leflochFourthWeights`, `leflochFourthWeights_zero`, `leflochFourthWeights_one`,
  `isLeFlochFourthWeights_leflochFourthWeights`, `leflochFourthFlux`, `leflochFourthFlux_eq`,
  `leflochFourthFlux_const`, `twoPointEntropyFlux`, `twoPointEntropyFlux_def`,
  `twoPointEntropyFlux_self`, `dotProduct_left_fEC_eq`, `dotProduct_right_fEC_eq`,
  `tadmorEntropyFlux`, `tadmorEntropyFlux_def`, `tadmorEntropyFlux_const`,
  `dotProduct_stencilFlux_sub_prev`, `hasDerivAt_entropy_1d_ec`,
  `hasDerivAt_totalMass_1d_periodic`, `hasDerivAt_totalEntropy_1d_ec_periodic`,
  `hasDerivAt_entropy_2d_ec`, `hasDerivAt_totalMass_2d_periodic`,
  `hasDerivAt_totalEntropy_2d_ec_periodic`, `stencilFlux_fourthOrder_consistency`,
  `leflochFourthFlux_fourthOrder_consistency`, `burgers_leflochFourth_entropy_witness`,
  `not_isLeFlochFourthWeights_plusSixth`.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Matrix Topology

namespace NumericalAnalysis.SummationByParts

/-! ### 1. High-Order LeFloch Stencil Fluxes and Telescoping Conservation -/

section StencilFlux

variable {α β : Type*}

/-- Multi-pair symmetric LeFloch interface flux at `i + 1/2`:
`∑ r : Fin p, wts r • ∑ s ∈ Finset.range (r.1 + 1), fNum (u (i - s)) (u (i - s + (r.1 + 1)))`.
-/
def stencilFlux [AddCommMonoid β] [Module ℝ β] {p : ℕ} (fNum : α → α → β)
    (wts : Fin p → ℝ) (u : ℤ → α) (i : ℤ) : β :=
  ∑ r : Fin p, wts r • ∑ s ∈ Finset.range (r.1 + 1), fNum (u (i - s)) (u (i - s + (r.1 + 1)))

/-- Definitional unfolding of `stencilFlux`. -/
theorem stencilFlux_def [AddCommMonoid β] [Module ℝ β] {p : ℕ} (fNum : α → α → β)
    (wts : Fin p → ℝ) (u : ℤ → α) (i : ℤ) :
    stencilFlux fNum wts u i =
      ∑ r : Fin p,
        wts r • ∑ s ∈ Finset.range (r.1 + 1), fNum (u (i - s)) (u (i - s + (r.1 + 1))) :=
  rfl

/-- An empty weight vector gives zero `stencilFlux`. -/
@[simp, grind =]
theorem stencilFlux_zero [AddCommMonoid β] [Module ℝ β] (fNum : α → α → β)
    (wts : Fin 0 → ℝ) (u : ℤ → α) (i : ℤ) :
    stencilFlux fNum wts u i = 0 := by
  simp [stencilFlux]

/-- A single-pair stencil simplifies to `wts 0 • fNum (u i) (u (i + 1))`. -/
@[simp, grind =]
theorem stencilFlux_one [AddCommMonoid β] [Module ℝ β] (fNum : α → α → β)
    (wts : Fin 1 → ℝ) (u : ℤ → α) (i : ℤ) :
    stencilFlux fNum wts u i = wts 0 • fNum (u i) (u (i + 1)) := by
  simp [stencilFlux]

private lemma sum_range_sub_prev [AddCommGroup β] (g : ℤ → ℕ → β) (n : ℕ) (i : ℤ) :
    (∑ s ∈ Finset.range (n + 1), g (i - s) (n + 1)) -
        (∑ s ∈ Finset.range (n + 1), g (i - 1 - s) (n + 1)) =
      g i (n + 1) - g (i - (n + 1 : ℕ)) (n + 1) := by
  have h1 :
      ∑ s ∈ Finset.range (n + 1), g (i - s) (n + 1) =
        g i (n + 1) + ∑ s ∈ Finset.range n, g (i - (s + 1 : ℕ)) (n + 1) := by
    rw [Finset.sum_range_succ']
    simp [add_comm]
  have h2 :
      ∑ s ∈ Finset.range (n + 1), g (i - 1 - s) (n + 1) =
        (∑ s ∈ Finset.range n, g (i - (s + 1 : ℕ)) (n + 1)) + g (i - (n + 1 : ℕ)) (n + 1) := by
    rw [Finset.sum_range_succ]
    congr 1
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      congr 1; omega
    · congr 1; omega
  rw [h1, h2]
  abel

/-- Fundamental LeFloch telescoping difference at cell `i`:
`F_{i+1/2} - F_{i-1/2} = ∑ r, wts r • (fNum u_i u_{i+r+1} - fNum u_{i-r-1} u_i)`. -/
theorem stencilFlux_sub_prev [AddCommGroup β] [Module ℝ β] {p : ℕ} (fNum : α → α → β)
    (wts : Fin p → ℝ) (u : ℤ → α) (i : ℤ) :
    stencilFlux fNum wts u i - stencilFlux fNum wts u (i - 1) =
      ∑ r : Fin p,
        wts r • (fNum (u i) (u (i + (r.1 + 1 : ℕ))) - fNum (u (i - (r.1 + 1 : ℕ))) (u i)) := by
  rw [stencilFlux_def, stencilFlux_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← smul_sub]
  congr 1
  have h := sum_range_sub_prev (fun j k ↦ fNum (u j) (u (j + k))) r.1 i
  have hri : i - (r.1 + 1 : ℕ) + (r.1 + 1 : ℕ) = i := by omega
  simpa [hri, Nat.cast_add, Nat.cast_one] using h

/-- Discrete telescoping divergence identity on any finite interval `Finset.Ico 0 N`. -/
theorem sum_stencil_sub_prev_Ico [AddCommGroup β] (F : ℤ → β) (N : ℕ) :
    ∑ i ∈ Finset.Ico (0 : ℤ) N, (F i - F (i - 1)) = F (N - 1) - F (-1) := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hmem : (k : ℤ) ∉ Finset.Ico (0 : ℤ) k := by simp
    have hsplit : Finset.Ico (0 : ℤ) (k + 1 : ℕ) =
        insert (k : ℤ) (Finset.Ico (0 : ℤ) k) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hsplit, Finset.sum_insert hmem, ih, hsub]
    abel

/-- Periodic discrete flux cancellation over `Finset.Ico 0 N`. -/
theorem sum_stencil_sub_prev_periodic [AddCommGroup β] (F : ℤ → β) (N : ℕ)
    (hper : F (N - 1) = F (-1)) :
    ∑ i ∈ Finset.Ico (0 : ℤ) N, (F i - F (i - 1)) = 0 := by
  rw [sum_stencil_sub_prev_Ico, hper, sub_self]

/-- Weight condition for 2nd-order LeFloch consistency: `∑ r, (r + 1) * wts r = 1`. -/
def IsLeFlochSecondWeights {p : ℕ} (wts : Fin p → ℝ) : Prop :=
  ∑ r : Fin p, ((r : ℝ) + 1) * wts r = 1

/-- Definitional characterization of `IsLeFlochSecondWeights`. -/
theorem isLeFlochSecondWeights_def {p : ℕ} (wts : Fin p → ℝ) :
    IsLeFlochSecondWeights wts = (∑ r : Fin p, ((r : ℝ) + 1) * wts r = 1) :=
  rfl

/-- Equivalence characterization of `IsLeFlochSecondWeights`. -/
@[simp, grind =]
theorem isLeFlochSecondWeights_iff {p : ℕ} (wts : Fin p → ℝ) :
    IsLeFlochSecondWeights wts ↔ ∑ r : Fin p, ((r : ℝ) + 1) * wts r = 1 :=
  Iff.rfl

/-- Weight condition for 4th-order LeFloch consistency:
`∑ r, (r + 1) * wts r = 1` and `∑ r, (r + 1)^3 * wts r = 0`. -/
def IsLeFlochFourthWeights {p : ℕ} (wts : Fin p → ℝ) : Prop :=
  IsLeFlochSecondWeights wts ∧ ∑ r : Fin p, ((r : ℝ) + 1) ^ 3 * wts r = 0

/-- Definitional characterization of `IsLeFlochFourthWeights`. -/
theorem isLeFlochFourthWeights_def {p : ℕ} (wts : Fin p → ℝ) :
    IsLeFlochFourthWeights wts =
      (IsLeFlochSecondWeights wts ∧ ∑ r : Fin p, ((r : ℝ) + 1) ^ 3 * wts r = 0) :=
  rfl

/-- Equivalence characterization of `IsLeFlochFourthWeights`. -/
@[simp, grind =]
theorem isLeFlochFourthWeights_iff {p : ℕ} (wts : Fin p → ℝ) :
    IsLeFlochFourthWeights wts ↔
      IsLeFlochSecondWeights wts ∧ ∑ r : Fin p, ((r : ℝ) + 1) ^ 3 * wts r = 0 :=
  Iff.rfl

/-- On a constant lattice state `u ≡ c`, `stencilFlux` equals `fNum c c` whenever
`IsLeFlochSecondWeights wts`. -/
theorem stencilFlux_const [AddCommMonoid β] [Module ℝ β] {p : ℕ} {fNum : α → α → β}
    {wts : Fin p → ℝ} (hw : IsLeFlochSecondWeights wts) (c : α) (i : ℤ) :
    stencilFlux fNum wts (fun _ ↦ c) i = fNum c c := by
  rw [stencilFlux_def]
  have hterm : ∀ r : Fin p,
      wts r • ∑ _s ∈ Finset.range (r.1 + 1), fNum c c =
        (((r : ℝ) + 1) * wts r) • fNum c c := fun r ↦ by
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1; push_cast; ring
  have hw' : ∑ r : Fin p, ((r : ℝ) + 1) * wts r = 1 := hw
  simp_rw [hterm, ← Finset.sum_smul, hw', one_smul]

/-- Canonical 2nd-order LeFloch weight vector `![1]`. -/
def leflochSecondWeights : Fin 1 → ℝ :=
  fun _ ↦ 1

/-- Value of `leflochSecondWeights 0`. -/
@[simp, grind =]
theorem leflochSecondWeights_zero : leflochSecondWeights 0 = 1 :=
  rfl

/-- Verification that `leflochSecondWeights` satisfies `IsLeFlochSecondWeights`. -/
theorem isLeFlochSecondWeights_leflochSecondWeights :
    IsLeFlochSecondWeights leflochSecondWeights := by
  rw [isLeFlochSecondWeights_iff]
  simp

/-- Canonical 4th-order LeFloch weight vector `![4 / 3, -(1 / 6)]`. -/
noncomputable def leflochFourthWeights : Fin 2 → ℝ :=
  ![4 / 3, -(1 / 6)]

/-- First weight entry `leflochFourthWeights 0 = 4 / 3`. -/
@[simp, grind =]
theorem leflochFourthWeights_zero : leflochFourthWeights 0 = 4 / 3 :=
  rfl

/-- Second weight entry `leflochFourthWeights 1 = -(1 / 6)`. -/
@[simp, grind =]
theorem leflochFourthWeights_one : leflochFourthWeights 1 = -(1 / 6) :=
  rfl

/-- Verification that `leflochFourthWeights` satisfies `IsLeFlochFourthWeights`. -/
theorem isLeFlochFourthWeights_leflochFourthWeights :
    IsLeFlochFourthWeights leflochFourthWeights := by
  rw [isLeFlochFourthWeights_iff, isLeFlochSecondWeights_iff]
  refine ⟨?_, ?_⟩ <;> simp [Fin.sum_univ_two] <;> norm_num

/-- Explicit 4th-order LeFloch flux
`(4/3) • fNum u_i u_{i+1} - (1/6) • (fNum u_{i-1} u_{i+1} + fNum u_i u_{i+2})`. -/
noncomputable def leflochFourthFlux [AddCommGroup β] [Module ℝ β] (fNum : α → α → β)
    (u : ℤ → α) (i : ℤ) : β :=
  (4 / 3 : ℝ) • fNum (u i) (u (i + 1)) -
    (1 / 6 : ℝ) • (fNum (u (i - 1)) (u (i + 1)) + fNum (u i) (u (i + 2)))

/-- Identification of `leflochFourthFlux` with `stencilFlux fNum leflochFourthWeights`. -/
theorem leflochFourthFlux_eq [AddCommGroup β] [Module ℝ β] (fNum : α → α → β)
    (u : ℤ → α) (i : ℤ) :
    leflochFourthFlux fNum u i = stencilFlux fNum leflochFourthWeights u i := by
  rw [leflochFourthFlux, stencilFlux_def, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.reduceAdd, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty, zero_add, Nat.cast_zero, sub_zero, Nat.cast_one,
    leflochFourthWeights_zero, leflochFourthWeights_one]
  rw [show (i - 1 + (1 + 1) : ℤ) = i + 1 by omega, show (i + (1 + 1) : ℤ) = i + 2 by omega]
  module

/-- On a constant state `u ≡ c`, `leflochFourthFlux` reduces to `fNum c c`. -/
theorem leflochFourthFlux_const [AddCommGroup β] [Module ℝ β] (fNum : α → α → β)
    (c : α) (i : ℤ) :
    leflochFourthFlux fNum (fun _ ↦ c) i = fNum c c := by
  rw [leflochFourthFlux_eq]
  exact stencilFlux_const isLeFlochFourthWeights_leflochFourthWeights.1 c i

end StencilFlux

/-! ### 2. Tadmor/LeFloch Entropy Conservation and 1D/2D Semi-Discrete Balances -/

section EntropyConservation

variable {m : ℕ}

/-- Two-point numerical entropy flux `(1/2) * ((w uL + w uR) ⬝ᵥ fEC uL uR - (ψ uL + ψ uR))`
associated with physical flux `f`, entropy flux `F`, entropy variables `w`, and EC flux `fEC`. -/
noncomputable def twoPointEntropyFlux (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (uL uR : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((w uL + w uR) ⬝ᵥ fEC uL uR - (fluxPotential f F w uL + fluxPotential f F w uR))

/-- Definitional unfolding of `twoPointEntropyFlux`. -/
theorem twoPointEntropyFlux_def (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (uL uR : Fin m → ℝ) :
    twoPointEntropyFlux f F w fEC uL uR =
      (1 / 2 : ℝ) *
        ((w uL + w uR) ⬝ᵥ fEC uL uR - (fluxPotential f F w uL + fluxPotential f F w uR)) :=
  rfl

/-- Diagonal consistency of `twoPointEntropyFlux`: `twoPointEntropyFlux f F w fEC u u = F u`. -/
theorem twoPointEntropyFlux_self {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hcons : IsConsistentFlux Ω f fEC) {u : Fin m → ℝ} (hu : u ∈ Ω) :
    twoPointEntropyFlux f F w fEC u u = F u := by
  rw [twoPointEntropyFlux_def, hcons.apply hu, fluxPotential_apply]
  simp only [← two_smul ℝ, smul_dotProduct, smul_eq_mul]
  ring

/-- Left-state dot-product identity for an entropy-conservative two-point flux:
`w uL ⬝ᵥ fEC uL uR = twoPointEntropyFlux f F w fEC uL uR + fluxPotential f F w uL`. -/
theorem dotProduct_left_fEC_eq {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hEC : IsEntropyConservativeFlux Ω f F w fEC)
    {uL uR : Fin m → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    w uL ⬝ᵥ fEC uL uR = twoPointEntropyFlux f F w fEC uL uR + fluxPotential f F w uL := by
  have hT := hEC.tadmor_eq huL huR
  rw [sub_dotProduct] at hT
  rw [twoPointEntropyFlux_def, add_dotProduct]
  linarith

/-- Right-state dot-product identity for an entropy-conservative two-point flux:
`w uR ⬝ᵥ fEC uL uR = twoPointEntropyFlux f F w fEC uL uR + fluxPotential f F w uR`. -/
theorem dotProduct_right_fEC_eq {Ω : Set (Fin m → ℝ)}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hEC : IsEntropyConservativeFlux Ω f F w fEC)
    {uL uR : Fin m → ℝ} (huL : uL ∈ Ω) (huR : uR ∈ Ω) :
    w uR ⬝ᵥ fEC uL uR = twoPointEntropyFlux f F w fEC uL uR + fluxPotential f F w uR := by
  have hT := hEC.tadmor_eq huL huR
  rw [sub_dotProduct] at hT
  have hL := dotProduct_left_fEC_eq hEC huL huR
  linarith

/-- High-order Tadmor/LeFloch numerical entropy flux `stencilFlux (twoPointEntropyFlux ...) wts`.
-/
noncomputable def tadmorEntropyFlux {p : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (wts : Fin p → ℝ)
    (u : ℤ → Fin m → ℝ) (i : ℤ) : ℝ :=
  stencilFlux (twoPointEntropyFlux f F w fEC) wts u i

/-- Definitional unfolding of `tadmorEntropyFlux`. -/
theorem tadmorEntropyFlux_def {p : ℕ} (f : (Fin m → ℝ) → (Fin m → ℝ))
    (F : (Fin m → ℝ) → ℝ) (w : (Fin m → ℝ) → (Fin m → ℝ))
    (fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)) (wts : Fin p → ℝ)
    (u : ℤ → Fin m → ℝ) (i : ℤ) :
    tadmorEntropyFlux f F w fEC wts u i =
      stencilFlux (twoPointEntropyFlux f F w fEC) wts u i :=
  rfl

/-- Consistency of `tadmorEntropyFlux` on constant states `u ≡ c` under `IsLeFlochSecondWeights`. -/
theorem tadmorEntropyFlux_const {Ω : Set (Fin m → ℝ)} {p : ℕ}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)} {wts : Fin p → ℝ}
    (hcons : IsConsistentFlux Ω f fEC) (hw : IsLeFlochSecondWeights wts)
    {c : Fin m → ℝ} (hc : c ∈ Ω) (i : ℤ) :
    tadmorEntropyFlux f F w fEC wts (fun _ ↦ c) i = F c := by
  rw [tadmorEntropyFlux_def, stencilFlux_const hw c i, twoPointEntropyFlux_self hcons hc]

/-- Exact discrete entropy-flux divergence identity for arbitrary LeFloch weights `wts`:
`w(u_i) ⬝ᵥ (F_{i+1/2} - F_{i-1/2}) = FtildeEnt_{i+1/2} - FtildeEnt_{i-1/2}`. -/
theorem dotProduct_stencilFlux_sub_prev {Ω : Set (Fin m → ℝ)} {p : ℕ}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    (hEC : IsEntropyConservativeFlux Ω f F w fEC) (wts : Fin p → ℝ)
    {u : ℤ → Fin m → ℝ} (hu : ∀ j : ℤ, u j ∈ Ω) (i : ℤ) :
    w (u i) ⬝ᵥ (stencilFlux fEC wts u i - stencilFlux fEC wts u (i - 1)) =
      tadmorEntropyFlux f F w fEC wts u i - tadmorEntropyFlux f F w fEC wts u (i - 1) := by
  rw [stencilFlux_sub_prev, tadmorEntropyFlux_def, tadmorEntropyFlux_def, stencilFlux_sub_prev,
    dotProduct_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [dotProduct_smul, smul_eq_mul, dotProduct_sub, smul_eq_mul]
  congr 1
  rw [dotProduct_left_fEC_eq hEC (hu i) (hu _), dotProduct_right_fEC_eq hEC (hu _) (hu i)]
  ring

/-- Semi-discrete 1D entropy equality at cell `i` for a LeFloch stencil semi-discretization
`u'(t, i) = -dx⁻¹ • (F_{i+1/2} - F_{i-1/2}) + s(t, i)` with `w(u) ⬝ᵥ s = 0`. -/
theorem hasDerivAt_entropy_1d_ec {Ω : Set (Fin m → ℝ)} {p : ℕ}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {S : (Fin m → ℝ) → ℝ} (hEC : IsEntropyConservativeFlux Ω f F w fEC)
    (wts : Fin p → ℝ) {u s : ℝ → ℤ → Fin m → ℝ} {t dx : ℝ} {i : ℤ}
    (hu_mem : ∀ j : ℤ, u t j ∈ Ω)
    (hS_diff : DifferentiableAt ℝ S (u t i))
    (hw_grad : ∀ v : Fin m → ℝ, fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v)
    (hode : HasDerivAt (fun τ ↦ u τ i)
      (-(dx⁻¹) • (stencilFlux fEC wts (u t) i - stencilFlux fEC wts (u t) (i - 1)) + s t i) t)
    (hs_orth : w (u t i) ⬝ᵥ s t i = 0) :
    HasDerivAt (fun τ ↦ S (u τ i))
      (-(dx⁻¹) * (tadmorEntropyFlux f F w fEC wts (u t) i -
        tadmorEntropyFlux f F w fEC wts (u t) (i - 1))) t := by
  have hcomp := hasDerivAt_comp_of_gradient hode hS_diff hw_grad
  have hval : w (u t i) ⬝ᵥ
      (-(dx⁻¹) • (stencilFlux fEC wts (u t) i - stencilFlux fEC wts (u t) (i - 1)) + s t i) =
      -(dx⁻¹) * (tadmorEntropyFlux f F w fEC wts (u t) i -
        tadmorEntropyFlux f F w fEC wts (u t) (i - 1)) := by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hs_orth, add_zero,
      dotProduct_stencilFlux_sub_prev hEC wts hu_mem i]
  rwa [← hval]

/-- Semi-discrete 1D periodic mass conservation over `Finset.Ico 0 N`. -/
theorem hasDerivAt_totalMass_1d_periodic {u : ℝ → ℤ → Fin m → ℝ}
    {F : ℝ → ℤ → Fin m → ℝ} {t dx : ℝ} (N : ℕ)
    (hper : ∀ τ, F τ (N - 1) = F τ (-1))
    (hode : ∀ i ∈ Finset.Ico (0 : ℤ) N,
      HasDerivAt (fun τ ↦ u τ i) (-(dx⁻¹) • (F t i - F t (i - 1))) t) :
    HasDerivAt (fun τ ↦ ∑ i ∈ Finset.Ico (0 : ℤ) N, u τ i) 0 t := by
  have hsum : HasDerivAt (fun τ ↦ ∑ i ∈ Finset.Ico (0 : ℤ) N, u τ i)
      (∑ i ∈ Finset.Ico (0 : ℤ) N, -(dx⁻¹) • (F t i - F t (i - 1))) t :=
    HasDerivAt.fun_sum fun i hi ↦ hode i hi
  have hzero : (∑ i ∈ Finset.Ico (0 : ℤ) N, -(dx⁻¹) • (F t i - F t (i - 1))) = 0 := by
    rw [← Finset.smul_sum, sum_stencil_sub_prev_periodic (F t) N (hper t), smul_zero]
  rwa [← hzero]

/-- Semi-discrete 1D periodic total entropy conservation over `Finset.Ico 0 N`. -/
theorem hasDerivAt_totalEntropy_1d_ec_periodic {Ω : Set (Fin m → ℝ)} {p : ℕ}
    {f : (Fin m → ℝ) → (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fEC : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {S : (Fin m → ℝ) → ℝ} (hEC : IsEntropyConservativeFlux Ω f F w fEC)
    (wts : Fin p → ℝ) {u s : ℝ → ℤ → Fin m → ℝ} {t dx : ℝ} (N : ℕ)
    (hu_mem : ∀ j : ℤ, u t j ∈ Ω)
    (hper : ∀ j : ℤ, u t (j + N) = u t j)
    (hS_diff : ∀ i ∈ Finset.Ico (0 : ℤ) N, DifferentiableAt ℝ S (u t i))
    (hw_grad : ∀ i ∈ Finset.Ico (0 : ℤ) N, ∀ v : Fin m → ℝ,
      fderiv ℝ S (u t i) v = w (u t i) ⬝ᵥ v)
    (hode : ∀ i ∈ Finset.Ico (0 : ℤ) N, HasDerivAt (fun τ ↦ u τ i)
      (-(dx⁻¹) • (stencilFlux fEC wts (u t) i - stencilFlux fEC wts (u t) (i - 1)) + s t i) t)
    (hs_orth : ∀ i ∈ Finset.Ico (0 : ℤ) N, w (u t i) ⬝ᵥ s t i = 0) :
    HasDerivAt (fun τ ↦ ∑ i ∈ Finset.Ico (0 : ℤ) N, S (u τ i)) 0 t := by
  have hcell : ∀ i ∈ Finset.Ico (0 : ℤ) N, HasDerivAt (fun τ ↦ S (u τ i))
      (-(dx⁻¹) * (tadmorEntropyFlux f F w fEC wts (u t) i -
        tadmorEntropyFlux f F w fEC wts (u t) (i - 1))) t := fun i hi ↦
    hasDerivAt_entropy_1d_ec hEC wts hu_mem (hS_diff i hi) (hw_grad i hi) (hode i hi)
      (hs_orth i hi)
  have hsum := HasDerivAt.fun_sum hcell
  have hFper : tadmorEntropyFlux f F w fEC wts (u t) (N - 1) =
      tadmorEntropyFlux f F w fEC wts (u t) (-1) := by
    rw [tadmorEntropyFlux_def, tadmorEntropyFlux_def, stencilFlux_def, stencilFlux_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    have h1 : (N : ℤ) - 1 - (s' : ℤ) = (-1 - (s' : ℤ)) + (N : ℤ) := by ring
    have h2 : (-1 - (s' : ℤ) + (N : ℤ)) + (r.1 + 1 : ℤ) =
        (-1 - (s' : ℤ) + (r.1 + 1 : ℤ)) + (N : ℤ) := by
      ring
    rw [h1, h2, hper, hper]
  have hzero : (∑ i ∈ Finset.Ico (0 : ℤ) N, -(dx⁻¹) *
      (tadmorEntropyFlux f F w fEC wts (u t) i -
        tadmorEntropyFlux f F w fEC wts (u t) (i - 1))) = 0 := by
    rw [← Finset.mul_sum, sum_stencil_sub_prev_periodic _ N hFper, mul_zero]
  rwa [← hzero]

/-- Semi-discrete 2D entropy equality at cell `(i, j)` for directional LeFloch EC fluxes. -/
theorem hasDerivAt_entropy_2d_ec {Ω : Set (Fin m → ℝ)} {px py : ℕ}
    {fx fy : (Fin m → ℝ) → (Fin m → ℝ)} {Fx Fy : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fECx fECy : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {S : (Fin m → ℝ) → ℝ}
    (hECx : IsEntropyConservativeFlux Ω fx Fx w fECx)
    (hECy : IsEntropyConservativeFlux Ω fy Fy w fECy)
    (wtsx : Fin px → ℝ) (wtsy : Fin py → ℝ)
    {u s : ℝ → ℤ → ℤ → Fin m → ℝ} {t dx dy : ℝ} {i j : ℤ}
    (hu_mem : ∀ a b : ℤ, u t a b ∈ Ω)
    (hS_diff : DifferentiableAt ℝ S (u t i j))
    (hw_grad : ∀ v : Fin m → ℝ, fderiv ℝ S (u t i j) v = w (u t i j) ⬝ᵥ v)
    (hode : HasDerivAt (fun τ ↦ u τ i j)
      (-(dx⁻¹) • (stencilFlux fECx wtsx (fun a ↦ u t a j) i -
          stencilFlux fECx wtsx (fun a ↦ u t a j) (i - 1)) -
        (dy⁻¹) • (stencilFlux fECy wtsy (u t i) j - stencilFlux fECy wtsy (u t i) (j - 1)) +
        s t i j) t)
    (hs_orth : w (u t i j) ⬝ᵥ s t i j = 0) :
    HasDerivAt (fun τ ↦ S (u τ i j))
      (-(dx⁻¹) * (tadmorEntropyFlux fx Fx w fECx wtsx (fun a ↦ u t a j) i -
          tadmorEntropyFlux fx Fx w fECx wtsx (fun a ↦ u t a j) (i - 1)) -
        (dy⁻¹) * (tadmorEntropyFlux fy Fy w fECy wtsy (u t i) j -
          tadmorEntropyFlux fy Fy w fECy wtsy (u t i) (j - 1))) t := by
  have hcomp := hasDerivAt_comp_of_gradient hode hS_diff hw_grad
  have hx := dotProduct_stencilFlux_sub_prev hECx wtsx (fun a ↦ hu_mem a j) i
  have hy := dotProduct_stencilFlux_sub_prev hECy wtsy (fun b ↦ hu_mem i b) j
  have hval : w (u t i j) ⬝ᵥ
      (-(dx⁻¹) • (stencilFlux fECx wtsx (fun a ↦ u t a j) i -
          stencilFlux fECx wtsx (fun a ↦ u t a j) (i - 1)) -
        (dy⁻¹) • (stencilFlux fECy wtsy (u t i) j - stencilFlux fECy wtsy (u t i) (j - 1)) +
        s t i j) =
      -(dx⁻¹) * (tadmorEntropyFlux fx Fx w fECx wtsx (fun a ↦ u t a j) i -
          tadmorEntropyFlux fx Fx w fECx wtsx (fun a ↦ u t a j) (i - 1)) -
        (dy⁻¹) * (tadmorEntropyFlux fy Fy w fECy wtsy (u t i) j -
          tadmorEntropyFlux fy Fy w fECy wtsy (u t i) (j - 1)) := by
    rw [dotProduct_add, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hs_orth, add_zero, hx, hy]
  rwa [← hval]

/-- Semi-discrete 2D periodic total mass conservation over `Finset.Ico 0 Nx ×ˢ Finset.Ico 0 Ny`. -/
theorem hasDerivAt_totalMass_2d_periodic {u : ℝ → ℤ → ℤ → Fin m → ℝ}
    {Fx Fy : ℝ → ℤ → ℤ → Fin m → ℝ} {t dx dy : ℝ} (Nx Ny : ℕ)
    (hperx : ∀ τ j, Fx τ (Nx - 1) j = Fx τ (-1) j)
    (hpery : ∀ τ i, Fy τ i (Ny - 1) = Fy τ i (-1))
    (hode : ∀ i ∈ Finset.Ico (0 : ℤ) Nx, ∀ j ∈ Finset.Ico (0 : ℤ) Ny,
      HasDerivAt (fun τ ↦ u τ i j)
        (-(dx⁻¹) • (Fx t i j - Fx t (i - 1) j) - (dy⁻¹) • (Fy t i j - Fy t i (j - 1))) t) :
    HasDerivAt (fun τ ↦ ∑ i ∈ Finset.Ico (0 : ℤ) Nx, ∑ j ∈ Finset.Ico (0 : ℤ) Ny, u τ i j)
      0 t := by
  have hsum : HasDerivAt
      (fun τ ↦ ∑ i ∈ Finset.Ico (0 : ℤ) Nx, ∑ j ∈ Finset.Ico (0 : ℤ) Ny, u τ i j)
      (∑ i ∈ Finset.Ico (0 : ℤ) Nx, ∑ j ∈ Finset.Ico (0 : ℤ) Ny,
        (-(dx⁻¹) • (Fx t i j - Fx t (i - 1) j) - (dy⁻¹) • (Fy t i j - Fy t i (j - 1)))) t :=
    HasDerivAt.fun_sum fun i hi ↦ HasDerivAt.fun_sum fun j hj ↦ hode i hi j hj
  have hzero :
      (∑ i ∈ Finset.Ico (0 : ℤ) Nx, ∑ j ∈ Finset.Ico (0 : ℤ) Ny,
        (-(dx⁻¹) • (Fx t i j - Fx t (i - 1) j) - (dy⁻¹) • (Fy t i j - Fy t i (j - 1)))) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    have hx : (∑ i ∈ Finset.Ico (0 : ℤ) Nx, ∑ j ∈ Finset.Ico (0 : ℤ) Ny,
        -(dx⁻¹) • (Fx t i j - Fx t (i - 1) j)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.smul_sum, sum_stencil_sub_prev_periodic (fun a ↦ Fx t a j) Nx (hperx t j),
        smul_zero]
    have hy : (∑ i ∈ Finset.Ico (0 : ℤ) Nx, ∑ j ∈ Finset.Ico (0 : ℤ) Ny,
        (dy⁻¹) • (Fy t i j - Fy t i (j - 1))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.smul_sum, sum_stencil_sub_prev_periodic (Fy t i) Ny (hpery t i), smul_zero]
    rw [hx, hy, sub_zero]
  rwa [← hzero]

/-- Semi-discrete 2D periodic total entropy conservation over
`Finset.Ico 0 Nx ×ˢ Finset.Ico 0 Ny`. -/
theorem hasDerivAt_totalEntropy_2d_ec_periodic {Ω : Set (Fin m → ℝ)} {px py : ℕ}
    {fx fy : (Fin m → ℝ) → (Fin m → ℝ)} {Fx Fy : (Fin m → ℝ) → ℝ}
    {w : (Fin m → ℝ) → (Fin m → ℝ)}
    {fECx fECy : (Fin m → ℝ) → (Fin m → ℝ) → (Fin m → ℝ)}
    {S : (Fin m → ℝ) → ℝ}
    (hECx : IsEntropyConservativeFlux Ω fx Fx w fECx)
    (hECy : IsEntropyConservativeFlux Ω fy Fy w fECy)
    (wtsx : Fin px → ℝ) (wtsy : Fin py → ℝ)
    {u s : ℝ → ℤ → ℤ → Fin m → ℝ} {t dx dy : ℝ} (Nx Ny : ℕ)
    (hu_mem : ∀ a b : ℤ, u t a b ∈ Ω)
    (hperx : ∀ a b : ℤ, u t (a + Nx) b = u t a b)
    (hpery : ∀ a b : ℤ, u t a (b + Ny) = u t a b)
    (hS_diff : ∀ i ∈ Finset.Ico (0 : ℤ) Nx, ∀ j ∈ Finset.Ico (0 : ℤ) Ny,
      DifferentiableAt ℝ S (u t i j))
    (hw_grad : ∀ i ∈ Finset.Ico (0 : ℤ) Nx, ∀ j ∈ Finset.Ico (0 : ℤ) Ny, ∀ v : Fin m → ℝ,
      fderiv ℝ S (u t i j) v = w (u t i j) ⬝ᵥ v)
    (hode : ∀ i ∈ Finset.Ico (0 : ℤ) Nx, ∀ j ∈ Finset.Ico (0 : ℤ) Ny,
      HasDerivAt (fun τ ↦ u τ i j)
        (-(dx⁻¹) • (stencilFlux fECx wtsx (fun a ↦ u t a j) i -
            stencilFlux fECx wtsx (fun a ↦ u t a j) (i - 1)) -
          (dy⁻¹) • (stencilFlux fECy wtsy (u t i) j - stencilFlux fECy wtsy (u t i) (j - 1)) +
          s t i j) t)
    (hs_orth : ∀ i ∈ Finset.Ico (0 : ℤ) Nx, ∀ j ∈ Finset.Ico (0 : ℤ) Ny,
      w (u t i j) ⬝ᵥ s t i j = 0) :
    HasDerivAt (fun τ ↦ ∑ i ∈ Finset.Ico (0 : ℤ) Nx, ∑ j ∈ Finset.Ico (0 : ℤ) Ny, S (u τ i j))
      0 t := by
  have hcell : ∀ i ∈ Finset.Ico (0 : ℤ) Nx, ∀ j ∈ Finset.Ico (0 : ℤ) Ny,
      HasDerivAt (fun τ ↦ S (u τ i j))
        (-(dx⁻¹) * (tadmorEntropyFlux fx Fx w fECx wtsx (fun a ↦ u t a j) i -
            tadmorEntropyFlux fx Fx w fECx wtsx (fun a ↦ u t a j) (i - 1)) -
          (dy⁻¹) * (tadmorEntropyFlux fy Fy w fECy wtsy (u t i) j -
            tadmorEntropyFlux fy Fy w fECy wtsy (u t i) (j - 1))) t := fun i hi j hj ↦
    hasDerivAt_entropy_2d_ec hECx hECy wtsx wtsy hu_mem (hS_diff i hi j hj) (hw_grad i hi j hj)
      (hode i hi j hj) (hs_orth i hi j hj)
  have hsum := HasDerivAt.fun_sum fun i hi ↦ HasDerivAt.fun_sum fun j hj ↦ hcell i hi j hj
  have hFxper : ∀ j : ℤ,
      tadmorEntropyFlux fx Fx w fECx wtsx (fun a ↦ u t a j) (Nx - 1) =
        tadmorEntropyFlux fx Fx w fECx wtsx (fun a ↦ u t a j) (-1) := fun j ↦ by
    rw [tadmorEntropyFlux_def, tadmorEntropyFlux_def, stencilFlux_def, stencilFlux_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    have h1 : (Nx : ℤ) - 1 - (s' : ℤ) = (-1 - (s' : ℤ)) + (Nx : ℤ) := by ring
    have h2 : (-1 - (s' : ℤ) + (Nx : ℤ)) + (r.1 + 1 : ℤ) =
        (-1 - (s' : ℤ) + (r.1 + 1 : ℤ)) + (Nx : ℤ) := by ring
    rw [h1, h2, hperx, hperx]
  have hFyper : ∀ i : ℤ,
      tadmorEntropyFlux fy Fy w fECy wtsy (u t i) (Ny - 1) =
        tadmorEntropyFlux fy Fy w fECy wtsy (u t i) (-1) := fun i ↦ by
    rw [tadmorEntropyFlux_def, tadmorEntropyFlux_def, stencilFlux_def, stencilFlux_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    have h1 : (Ny : ℤ) - 1 - (s' : ℤ) = (-1 - (s' : ℤ)) + (Ny : ℤ) := by ring
    have h2 : (-1 - (s' : ℤ) + (Ny : ℤ)) + (r.1 + 1 : ℤ) =
        (-1 - (s' : ℤ) + (r.1 + 1 : ℤ)) + (Ny : ℤ) := by ring
    rw [h1, h2, hpery, hpery]
  have hzero :
      (∑ i ∈ Finset.Ico (0 : ℤ) Nx, ∑ j ∈ Finset.Ico (0 : ℤ) Ny,
        (-(dx⁻¹) * (tadmorEntropyFlux fx Fx w fECx wtsx (fun a ↦ u t a j) i -
            tadmorEntropyFlux fx Fx w fECx wtsx (fun a ↦ u t a j) (i - 1)) -
          (dy⁻¹) * (tadmorEntropyFlux fy Fy w fECy wtsy (u t i) j -
            tadmorEntropyFlux fy Fy w fECy wtsy (u t i) (j - 1)))) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    have hx : (∑ i ∈ Finset.Ico (0 : ℤ) Nx, ∑ j ∈ Finset.Ico (0 : ℤ) Ny,
        -(dx⁻¹) * (tadmorEntropyFlux fx Fx w fECx wtsx (fun a ↦ u t a j) i -
          tadmorEntropyFlux fx Fx w fECx wtsx (fun a ↦ u t a j) (i - 1))) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.mul_sum, sum_stencil_sub_prev_periodic _ Nx (hFxper j), mul_zero]
    have hy : (∑ i ∈ Finset.Ico (0 : ℤ) Nx, ∑ j ∈ Finset.Ico (0 : ℤ) Ny,
        (dy⁻¹) * (tadmorEntropyFlux fy Fy w fECy wtsy (u t i) j -
          tadmorEntropyFlux fy Fy w fECy wtsy (u t i) (j - 1))) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.mul_sum, sum_stencil_sub_prev_periodic _ Ny (hFyper i), mul_zero]
    rw [hx, hy, sub_zero]
  rwa [← hzero]

end EntropyConservation

/-! ### 3. Fourth-Order Consistency of LeFloch Stencils -/

section FourthOrderConsistency

private lemma contDiffAt_center_of_contDiffOn_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {x₀ R : ℝ} (hR : 0 < R)
    (hg : ContDiffOn ℝ 5 g (Icc (x₀ - R) (x₀ + R))) :
    ContDiffAt ℝ 5 g x₀ :=
  hg.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))

private lemma taylor4_symm_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {x₀ R : ℝ} (hR : 0 < R)
    (hg : ContDiffOn ℝ 5 g (Icc (x₀ - R) (x₀ + R))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {δ : ℝ}, 0 ≤ δ → δ ≤ R →
      ‖(2 : ℝ)⁻¹ • (g (x₀ + δ) - g (x₀ - δ)) -
          (δ • iteratedDeriv 1 g x₀ + (δ ^ 3 / 6) • iteratedDeriv 3 g x₀)‖ ≤
        (M / 2) * δ ^ 5 := by
  have hgAt := contDiffAt_center_of_contDiffOn_Icc hR hg
  let gPos : ℝ → E := fun t ↦ g (t + x₀)
  let gNeg : ℝ → E := fun t ↦ g (-t + x₀)
  have hgPos : ContDiffOn ℝ 5 gPos (Icc 0 R) :=
    hg.comp (contDiff_id.add contDiff_const).contDiffOn fun t ht ↦
      ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have hgNeg : ContDiffOn ℝ 5 gNeg (Icc 0 R) :=
    hg.comp (contDiff_id.neg.add contDiff_const).contDiffOn fun t ht ↦
      ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  obtain ⟨Cp, hCp⟩ := exists_taylor_mean_remainder_bound (n := 4) hgPos
  obtain ⟨Cm, hCm⟩ := exists_taylor_mean_remainder_bound (n := 4) hgNeg
  let M : ℝ := max (Cp + Cm) 0
  refine ⟨M, le_max_right _ _, fun {δ} hδ0 hδR ↦ ?_⟩
  have hRp := hCp δ ⟨hδ0, hδR⟩
  have hRm := hCm δ ⟨hδ0, hδR⟩
  simp only [sub_zero] at hRp hRm
  have hgPosAt : ContDiffAt ℝ 5 gPos 0 :=
    (by simpa using hgAt : ContDiffAt ℝ 5 g (0 + x₀)).comp 0
      (contDiff_id.add contDiff_const).contDiffAt
  have hgNegAt : ContDiffAt ℝ 5 gNeg 0 :=
    (by simpa using hgAt : ContDiffAt ℝ 5 g (-0 + x₀)).comp 0
      (contDiff_id.neg.add contDiff_const).contDiffAt
  have hu : UniqueDiffOn ℝ (Icc (0 : ℝ) R) := uniqueDiffOn_Icc hR
  have h0_mem : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hR.le⟩
  have hdPos : ∀ k : ℕ, k ≤ 4 →
      iteratedDerivWithin k gPos (Icc 0 R) 0 = iteratedDeriv k g x₀ := fun k hk ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hgPosAt.of_le (by norm_cast; omega)) h0_mem]
    change iteratedDeriv k (fun t ↦ g (t + x₀)) 0 = iteratedDeriv k g x₀
    rw [iteratedDeriv_comp_add_const k g x₀]
    dsimp only
    rw [zero_add]
  have hdNeg : ∀ k : ℕ, k ≤ 4 →
      iteratedDerivWithin k gNeg (Icc 0 R) 0 = (-1 : ℝ) ^ k • iteratedDeriv k g x₀ := fun k hk ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hgNegAt.of_le (by norm_cast; omega)) h0_mem]
    change iteratedDeriv k (fun t ↦ g (-t + x₀)) 0 = (-1 : ℝ) ^ k • iteratedDeriv k g x₀
    have heq : (fun t ↦ g (-t + x₀)) = fun t ↦ (fun z ↦ g (z + x₀)) (-t) := rfl
    rw [heq, iteratedDeriv_comp_neg k (fun z ↦ g (z + x₀)) 0, neg_zero,
      iteratedDeriv_comp_add_const k g x₀]
    dsimp only
    rw [zero_add]
  have htaylorSub :
      taylorWithinEval gPos 4 (Icc 0 R) 0 δ - taylorWithinEval gNeg 4 (Icc 0 R) 0 δ =
        (2 * δ) • iteratedDeriv 1 g x₀ + (δ ^ 3 / 3) • iteratedDeriv 3 g x₀ := by
    rw [taylor_within_apply, taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, sub_zero]
    rw [hdPos 0 (by omega), hdPos 1 (by omega), hdPos 2 (by omega), hdPos 3 (by omega),
      hdPos 4 (by omega), hdNeg 0 (by omega), hdNeg 1 (by omega), hdNeg 2 (by omega),
      hdNeg 3 (by omega), hdNeg 4 (by omega)]
    norm_num [Nat.factorial]
    module
  have hnorm :
      ‖g (x₀ + δ) - g (x₀ - δ) -
          ((2 * δ) • iteratedDeriv 1 g x₀ + (δ ^ 3 / 3) • iteratedDeriv 3 g x₀)‖ ≤
        M * δ ^ 5 := by
    have hsplit :
        g (x₀ + δ) - g (x₀ - δ) -
            ((2 * δ) • iteratedDeriv 1 g x₀ + (δ ^ 3 / 3) • iteratedDeriv 3 g x₀) =
          (gPos δ - taylorWithinEval gPos 4 (Icc 0 R) 0 δ) -
            (gNeg δ - taylorWithinEval gNeg 4 (Icc 0 R) 0 δ) := by
      rw [← htaylorSub]
      change g (x₀ + δ) - g (x₀ - δ) - _ = g (δ + x₀) - _ - (g (-δ + x₀) - _)
      rw [add_comm δ x₀, sub_eq_neg_add x₀ δ]
      abel
    rw [hsplit]
    calc
      ‖(gPos δ - taylorWithinEval gPos 4 (Icc 0 R) 0 δ) -
          (gNeg δ - taylorWithinEval gNeg 4 (Icc 0 R) 0 δ)‖
        ≤ ‖gPos δ - taylorWithinEval gPos 4 (Icc 0 R) 0 δ‖ +
            ‖gNeg δ - taylorWithinEval gNeg 4 (Icc 0 R) 0 δ‖ := norm_sub_le _ _
      _ ≤ Cp * δ ^ 5 + Cm * δ ^ 5 := add_le_add hRp hRm
      _ = (Cp + Cm) * δ ^ 5 := by ring
      _ ≤ M * δ ^ 5 := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hδ0 5)
  have hhalf :
      (2 : ℝ)⁻¹ • (g (x₀ + δ) - g (x₀ - δ)) -
          (δ • iteratedDeriv 1 g x₀ + (δ ^ 3 / 6) • iteratedDeriv 3 g x₀) =
        (2 : ℝ)⁻¹ • (g (x₀ + δ) - g (x₀ - δ) -
          ((2 * δ) • iteratedDeriv 1 g x₀ + (δ ^ 3 / 3) • iteratedDeriv 3 g x₀)) := by
    module
  rw [hhalf, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  nlinarith [norm_nonneg (g (x₀ + δ) - g (x₀ - δ) -
    ((2 * δ) • iteratedDeriv 1 g x₀ + (δ ^ 3 / 3) • iteratedDeriv 3 g x₀))]

/-- Explicit 4th-order $O(h^4)$ Taylor consistency for any `IsLeFlochFourthWeights` stencil built
from a consistent symmetric two-point flux `fNum` smooth along `u` around `x₀`. -/
theorem stencilFlux_fourthOrder_consistency {E β : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup β] [NormedSpace ℝ β]
    {Ω : Set E} {f : E → β} {fNum : E → E → β} {u : ℝ → E} {p : ℕ} {wts : Fin p → ℝ}
    {x₀ R : ℝ} (hR : 0 < R) (hcons : IsConsistentFlux Ω f fNum) (hsym : IsSymmetricFlux Ω fNum)
    (hw : IsLeFlochFourthWeights wts) (hΩ : Ω ∈ 𝓝 (u x₀))
    (hu_mem : ∀ x ∈ Icc (x₀ - R) (x₀ + R), u x ∈ Ω) (hu_diff : DifferentiableAt ℝ u x₀)
    (hfNum_diff : DifferentiableAt ℝ (Function.uncurry fNum) (u x₀, u x₀))
    (hg_smooth : ContDiffOn ℝ 5 (fun y ↦ fNum (u x₀) (u y)) (Icc (x₀ - R) (x₀ + R))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, 0 < h → (p : ℝ) * h ≤ R →
      ‖h⁻¹ • (stencilFlux fNum wts (fun j ↦ u (x₀ + (j : ℝ) * h)) 0 -
          stencilFlux fNum wts (fun j ↦ u (x₀ + (j : ℝ) * h)) (-1)) -
          deriv (fun y ↦ f (u y)) x₀‖ ≤ C * h ^ 4 := by
  let g : ℝ → β := fun y ↦ (2 : ℝ) • fNum (u x₀) (u y)
  have hg : ContDiffOn ℝ 5 g (Icc (x₀ - R) (x₀ + R)) := hg_smooth.const_smul (2 : ℝ)
  have hg_deriv : HasDerivAt g (fderiv ℝ f (u x₀) (deriv u x₀)) x₀ :=
    hasDerivAt_two_smul_flux_right_of_isConsistent_isSymmetric hu_diff.hasDerivAt hΩ hcons hsym
      hfNum_diff.hasFDerivAt
  have hf_deriv : HasDerivAt (fun y ↦ f (u y)) (fderiv ℝ f (u x₀) (deriv u x₀)) x₀ :=
    hasDerivAt_flux_comp_of_isConsistent_isSymmetric hu_diff.hasDerivAt hΩ hcons hsym
      hfNum_diff.hasFDerivAt
  have hd1 : iteratedDeriv 1 g x₀ = deriv (fun y ↦ f (u y)) x₀ := by
    rw [iteratedDeriv_one, hg_deriv.deriv, hf_deriv.deriv]
  obtain ⟨M, hM, hu_node⟩ := taylor4_symm_diff hR hg
  simp_rw [hd1] at hu_node
  let C : ℝ := (M / 2) * ∑ r : Fin p, |wts r| * ((r : ℝ) + 1) ^ 5
  have hC : 0 ≤ C := mul_nonneg (div_nonneg hM (by norm_num))
    (Finset.sum_nonneg fun r _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg (by positivity) 5))
  refine ⟨C, hC, fun {h} hh hph ↦ ?_⟩
  have hflux :
      stencilFlux fNum wts (fun j ↦ u (x₀ + (j : ℝ) * h)) 0 -
          stencilFlux fNum wts (fun j ↦ u (x₀ + (j : ℝ) * h)) (-1) =
        ∑ r : Fin p,
          wts r • (2 : ℝ)⁻¹ • (g (x₀ + ((r : ℝ) + 1) * h) - g (x₀ - ((r : ℝ) + 1) * h)) := by
    rw [show (-1 : ℤ) = 0 - 1 by norm_num, stencilFlux_sub_prev]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    have hmemM : u (x₀ - ((r : ℝ) + 1) * h) ∈ Ω := by
      have hr : ((r : ℝ) + 1) ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt r.isLt
      have hδR : ((r : ℝ) + 1) * h ≤ R := (mul_le_mul_of_nonneg_right hr hh.le).trans hph
      have hδ0 : 0 ≤ ((r : ℝ) + 1) * h := by positivity
      exact hu_mem _ ⟨by linarith, by linarith⟩
    have hmem0 : u x₀ ∈ Ω := hu_mem _ ⟨by linarith, by linarith⟩
    have hsym_r : fNum (u (x₀ - ((r : ℝ) + 1) * h)) (u x₀) =
        fNum (u x₀) (u (x₀ - ((r : ℝ) + 1) * h)) :=
      hsym.apply hmemM hmem0
    have hzero_p : (0 : ℤ) + (r.1 + 1 : ℕ) = (r.1 + 1 : ℤ) := by omega
    have hzero_m : (0 : ℤ) - (r.1 + 1 : ℕ) = -((r.1 + 1 : ℤ)) := by omega
    simp only [Int.cast_zero, zero_mul, add_zero, hzero_p, hzero_m, Int.cast_neg, Int.cast_add,
      Int.cast_natCast, Int.cast_one, neg_mul, ← sub_eq_add_neg]
    rw [hsym_r]
    change fNum (u x₀) (u (x₀ + ((r : ℝ) + 1) * h)) - fNum (u x₀) (u (x₀ - ((r : ℝ) + 1) * h)) =
      (2 : ℝ)⁻¹ • ((2 : ℝ) • fNum (u x₀) (u (x₀ + ((r : ℝ) + 1) * h)) -
        (2 : ℝ) • fNum (u x₀) (u (x₀ - ((r : ℝ) + 1) * h)))
    module
  have h1 : (∑ r : Fin p, (wts r * (((r : ℝ) + 1) * h)) • deriv (fun y ↦ f (u y)) x₀) =
      h • deriv (fun y ↦ f (u y)) x₀ := by
    rw [← Finset.sum_smul]
    congr 1
    calc
      ∑ r : Fin p, wts r * (((r : ℝ) + 1) * h)
        = (∑ r : Fin p, ((r : ℝ) + 1) * wts r) * h := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      _ = 1 * h := by
            have hw1 : ∑ r : Fin p, ((r : ℝ) + 1) * wts r = 1 := hw.1
            rw [hw1]
      _ = h := one_mul h
  have h3 : (∑ r : Fin p, (wts r * ((((r : ℝ) + 1) * h) ^ 3 / 6)) • iteratedDeriv 3 g x₀) = 0 := by
    rw [← Finset.sum_smul]
    have hs0 : ∑ r : Fin p, wts r * ((((r : ℝ) + 1) * h) ^ 3 / 6) = 0 := by
      calc
        ∑ r : Fin p, wts r * ((((r : ℝ) + 1) * h) ^ 3 / 6)
          = (∑ r : Fin p, ((r : ℝ) + 1) ^ 3 * wts r) * (h ^ 3 / 6) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
        _ = 0 * (h ^ 3 / 6) := by rw [hw.2]
        _ = 0 := zero_mul _
    rw [hs0, zero_smul]
  have hsum_err :
      h⁻¹ • (stencilFlux fNum wts (fun j ↦ u (x₀ + (j : ℝ) * h)) 0 -
          stencilFlux fNum wts (fun j ↦ u (x₀ + (j : ℝ) * h)) (-1)) -
          deriv (fun y ↦ f (u y)) x₀ =
        h⁻¹ • ∑ r : Fin p, wts r •
          ((2 : ℝ)⁻¹ • (g (x₀ + ((r : ℝ) + 1) * h) - g (x₀ - ((r : ℝ) + 1) * h)) -
            ((((r : ℝ) + 1) * h) • deriv (fun y ↦ f (u y)) x₀ +
              ((((r : ℝ) + 1) * h) ^ 3 / 6) • iteratedDeriv 3 g x₀)) := by
    rw [hflux]
    simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_smul]
    rw [h1, h3, smul_zero, add_zero, smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
  rw [hsum_err, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
  have hterm_bound :
      ‖∑ r : Fin p, wts r •
          ((2 : ℝ)⁻¹ • (g (x₀ + ((r : ℝ) + 1) * h) - g (x₀ - ((r : ℝ) + 1) * h)) -
            ((((r : ℝ) + 1) * h) • deriv (fun y ↦ f (u y)) x₀ +
              ((((r : ℝ) + 1) * h) ^ 3 / 6) • iteratedDeriv 3 g x₀))‖ ≤
        (M / 2 * ∑ r : Fin p, |wts r| * ((r : ℝ) + 1) ^ 5) * h ^ 5 := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ r : Fin p, ‖wts r •
          ((2 : ℝ)⁻¹ • (g (x₀ + ((r : ℝ) + 1) * h) - g (x₀ - ((r : ℝ) + 1) * h)) -
            ((((r : ℝ) + 1) * h) • deriv (fun y ↦ f (u y)) x₀ +
              ((((r : ℝ) + 1) * h) ^ 3 / 6) • iteratedDeriv 3 g x₀))‖
        ≤ ∑ r : Fin p, |wts r| * ((M / 2) * (((r : ℝ) + 1) * h) ^ 5) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
            have hδ0 : 0 ≤ ((r : ℝ) + 1) * h := by positivity
            have hδR : ((r : ℝ) + 1) * h ≤ R := by
              have hr : ((r : ℝ) + 1) ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt r.isLt
              exact (mul_le_mul_of_nonneg_right hr hh.le).trans hph
            exact mul_le_mul_of_nonneg_left (hu_node hδ0 hδR) (abs_nonneg _)
      _ = (M / 2 * ∑ r : Fin p, |wts r| * ((r : ℝ) + 1) ^ 5) * h ^ 5 := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ ↦ by ring
  calc
    h⁻¹ * ‖∑ r : Fin p, wts r •
        ((2 : ℝ)⁻¹ • (g (x₀ + ((r : ℝ) + 1) * h) - g (x₀ - ((r : ℝ) + 1) * h)) -
          ((((r : ℝ) + 1) * h) • deriv (fun y ↦ f (u y)) x₀ +
            ((((r : ℝ) + 1) * h) ^ 3 / 6) • iteratedDeriv 3 g x₀))‖
      ≤ h⁻¹ * ((M / 2 * ∑ r : Fin p, |wts r| * ((r : ℝ) + 1) ^ 5) * h ^ 5) :=
          mul_le_mul_of_nonneg_left hterm_bound (inv_nonneg.mpr hh.le)
    _ = C * h ^ 4 := by
          dsimp only [C]
          field_simp [hh.ne']

/-- Explicit 4th-order Taylor consistency specialized to `leflochFourthFlux`. -/
theorem leflochFourthFlux_fourthOrder_consistency {E β : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup β] [NormedSpace ℝ β]
    {Ω : Set E} {f : E → β} {fNum : E → E → β} {u : ℝ → E}
    {x₀ R : ℝ} (hR : 0 < R) (hcons : IsConsistentFlux Ω f fNum) (hsym : IsSymmetricFlux Ω fNum)
    (hΩ : Ω ∈ 𝓝 (u x₀)) (hu_mem : ∀ x ∈ Icc (x₀ - R) (x₀ + R), u x ∈ Ω)
    (hu_diff : DifferentiableAt ℝ u x₀)
    (hfNum_diff : DifferentiableAt ℝ (Function.uncurry fNum) (u x₀, u x₀))
    (hg_smooth : ContDiffOn ℝ 5 (fun y ↦ fNum (u x₀) (u y)) (Icc (x₀ - R) (x₀ + R))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ}, 0 < h → 2 * h ≤ R →
      ‖h⁻¹ • (leflochFourthFlux fNum (fun j ↦ u (x₀ + (j : ℝ) * h)) 0 -
          leflochFourthFlux fNum (fun j ↦ u (x₀ + (j : ℝ) * h)) (-1)) -
          deriv (fun y ↦ f (u y)) x₀‖ ≤ C * h ^ 4 := by
  simpa only [leflochFourthFlux_eq, Nat.cast_ofNat] using
    stencilFlux_fourthOrder_consistency hR hcons hsym isLeFlochFourthWeights_leflochFourthWeights
      hΩ hu_mem hu_diff hfNum_diff hg_smooth

end FourthOrderConsistency

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive Burgers witness: the 4th-order LeFloch EC flux satisfies `tadmorEntropyFlux`
cell conservation along Burgers' square entropy and yields zero periodic total entropy rate. -/
theorem burgers_leflochFourth_entropy_witness (u : ℝ → ℤ → Fin 1 → ℝ) (t dx : ℝ) (N : ℕ)
    (hper : ∀ j : ℤ, u t (j + N) = u t j)
    (hode : ∀ i ∈ Finset.Ico (0 : ℤ) N, HasDerivAt (fun τ ↦ u τ i)
      (-(dx⁻¹) • (leflochFourthFlux burgersECFlux (u t) i -
        leflochFourthFlux burgersECFlux (u t) (i - 1))) t) :
    HasDerivAt (fun τ ↦ ∑ i ∈ Finset.Ico (0 : ℤ) N, burgersEntropy (u τ i)) 0 t := by
  have hode' : ∀ i ∈ Finset.Ico (0 : ℤ) N, HasDerivAt (fun τ ↦ u τ i)
      (-(dx⁻¹) • (stencilFlux burgersECFlux leflochFourthWeights (u t) i -
        stencilFlux burgersECFlux leflochFourthWeights (u t) (i - 1)) + 0) t :=
    fun i hi ↦ by
      simpa only [leflochFourthFlux_eq, add_zero] using hode i hi
  exact hasDerivAt_totalEntropy_1d_ec_periodic isEntropyConservativeFlux_burgersECFlux
    leflochFourthWeights (s := fun _ _ _ ↦ 0) (dx := dx) N (fun _ ↦ trivial) hper
    (fun _ _ ↦ (hasFDerivAt_burgersEntropy _).differentiableAt)
    (fun i _ v ↦ fderiv_burgersEntropy (u t i) v) hode' (fun _ _ ↦ by simp)

/-- Negative sharpness witness: replacing `-1/6` by `+1/6` breaks `IsLeFlochFourthWeights`. -/
theorem not_isLeFlochFourthWeights_plusSixth :
    ¬ IsLeFlochFourthWeights (![4 / 3, 1 / 6] : Fin 2 → ℝ) := by
  intro h
  have h1 := h.1
  rw [isLeFlochSecondWeights_iff, Fin.sum_univ_two] at h1
  norm_num at h1

end Witnesses

end NumericalAnalysis.SummationByParts

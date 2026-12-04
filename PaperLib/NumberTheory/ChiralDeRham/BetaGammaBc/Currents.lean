module

public import PaperLib.NumberTheory.ChiralDeRham.BetaGammaBc.Pairing

/-!
# MSV Composite Currents, Derivation Brackets, and Square-Zero Chiral Differential

This module constructs the Malikov–Schechtman–Vaintrob (MSV) normal-ordered composite currents and
proves characteristic-free nilpotency of the chiral de Rham differential for any finite-rank
`βγ`–`bc` ghost pairing over an arbitrary commutative ring `R`:
1. **MSV composite currents and zero modes**: for `[Fintype ι]`, the fermion number current
   `chiralFermionCurrent`, odd chiral de Rham differential current `chiralDifferentialCurrent` and
   zero mode `chiralDifferential`, odd homotopy current `chiralHomotopyCurrent` and zero mode
   `chiralHomotopyZero`, and topological Virasoro current `chiralVirasoroCurrent` and conformal
   weight operator `chiralConformalWeight`.
2. **Generator derivation brackets**: uniform finite truncation cutoffs on any state vector yield
   `[d_ch, b^i[[n]]] = ψ^i[[n]]`, `{d_ch, ψ^i[[n]]}_+ = 0`, `{d_ch, φ_i[[n]]}_+ = a_i[[n]]`, and
   `[d_ch, a_i[[n]]] = 0`.
3. **Characteristic-free nilpotency (`d_ch ^ 2 = 0`)**: `chiralDifferential_sq` holds over any
   commutative ring `R`, including characteristic `2`.

## Main declarations

- `VertexOperator.chiralFermionCurrent`, `VertexOperator.chiralDifferentialCurrent`,
  `VertexOperator.chiralDifferential`, `VertexOperator.chiralHomotopyCurrent`,
  `VertexOperator.chiralHomotopyZero`, `VertexOperator.chiralVirasoroCurrent`,
  `VertexOperator.chiralConformalWeight`: composite MSV normal-ordered currents and zero modes.
- `VertexOperator.comm_chiralDifferential_b`, `VertexOperator.anticomm_chiralDifferential_ψ`,
  `VertexOperator.anticomm_chiralDifferential_φ`, `VertexOperator.comm_chiralDifferential_a`,
  `VertexOperator.chiralDifferential_sq`: generator derivation brackets and `d_ch ^ 2 = 0`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped VertexOperator

namespace VertexOperator

/-! ### Finite mode truncation cutoffs -/

section FiniteCutoffs
variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Finite ι]

private theorem exists_uniform_cutoff (F : ι → VertexOperator R V) (w : V) :
    ∃ M : ℕ, ∀ (j : ι) (k : ℕ), M ≤ k → ((F j)[[(k : ℤ)]]) w = 0 := by
  cases nonempty_fintype ι
  choose N hN using fun j : ι ↦ (F j).exists_forall_ncoeff_apply_eq_zero w
  refine ⟨univ.sup N, fun j k hk ↦ hN j k ?_⟩
  have hj : N j ≤ univ.sup N := le_sup (mem_univ j)
  omega

private theorem exists_joint_cutoff (a ψ : ι → VertexOperator R V) (v w : V) (B : ℕ) :
    ∃ M : ℕ, B ≤ M ∧
      (∀ (j : ι) (k : ℕ), M ≤ k → ((a j)[[(k : ℤ)]]) v = 0) ∧
      (∀ (j : ι) (k : ℕ), M ≤ k → ((ψ j)[[(k : ℤ)]]) v = 0) ∧
      (∀ (j : ι) (k : ℕ), M ≤ k → ((a j)[[(k : ℤ)]]) w = 0) ∧
      (∀ (j : ι) (k : ℕ), M ≤ k → ((ψ j)[[(k : ℤ)]]) w = 0) := by
  obtain ⟨M₁, h₁⟩ := exists_uniform_cutoff a v
  obtain ⟨M₂, h₂⟩ := exists_uniform_cutoff ψ v
  obtain ⟨M₃, h₃⟩ := exists_uniform_cutoff a w
  obtain ⟨M₄, h₄⟩ := exists_uniform_cutoff ψ w
  exact ⟨max B (max (max M₁ M₂) (max M₃ M₄)), le_max_left _ _,
    fun j k hk ↦ h₁ j k (by omega), fun j k hk ↦ h₂ j k (by omega),
    fun j k hk ↦ h₃ j k (by omega), fun j k hk ↦ h₄ j k (by omega)⟩

end FiniteCutoffs

/-! ### MSV composite currents, derivation brackets, and `d_ch ^ 2 = 0` -/

section MSVCurrents
variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Fintype ι]

/-- Malikov–Schechtman–Vaintrob fermion number current
`J(z) = ∑ i : ι, :φ_i(z) ψ^i(z):_s` over a finite index type `ι`. -/
def chiralFermionCurrent (φ ψ : ι → VertexOperator R V) : VertexOperator R V :=
  ∑ i : ι, superNormalOrder 1 1 (φ i) (ψ i)

/-- Definitional unfolding of `VertexOperator.chiralFermionCurrent`. -/
theorem chiralFermionCurrent_def (φ ψ : ι → VertexOperator R V) :
    chiralFermionCurrent φ ψ = ∑ i : ι, superNormalOrder 1 1 (φ i) (ψ i) := rfl

/-- The `n`-th mode of `chiralFermionCurrent φ ψ` expands as a finite sum of odd-odd
super-normal-ordered mode coefficients. -/
@[simp, grind =] theorem ncoeff_chiralFermionCurrent (φ ψ : ι → VertexOperator R V) (n : ℤ) :
    (chiralFermionCurrent φ ψ)[[n]] = ∑ i : ι, superNormalOrderCoeff 1 1 (φ i) (ψ i) n := by
  simp [chiralFermionCurrent]

/-- Malikov–Schechtman–Vaintrob odd chiral de Rham differential current
`Q(z) = ∑ i : ι, :a_i(z) ψ^i(z):` over a finite index type `ι`. -/
def chiralDifferentialCurrent (a ψ : ι → VertexOperator R V) : VertexOperator R V :=
  ∑ i : ι, normalOrder (a i) (ψ i)

/-- Definitional unfolding of `VertexOperator.chiralDifferentialCurrent`. -/
theorem chiralDifferentialCurrent_def (a ψ : ι → VertexOperator R V) :
    chiralDifferentialCurrent a ψ = ∑ i : ι, normalOrder (a i) (ψ i) := rfl

/-- Super-normal-ordering presentation of `chiralDifferentialCurrent` at parities `(0, 1)`. -/
theorem chiralDifferentialCurrent_eq_sum_superNormalOrder (a ψ : ι → VertexOperator R V) :
    chiralDifferentialCurrent a ψ = ∑ i : ι, superNormalOrder 0 1 (a i) (ψ i) := by
  simp [chiralDifferentialCurrent]

/-- The `n`-th mode of `chiralDifferentialCurrent a ψ` expands as a finite sum of normal-ordered
mode coefficients. -/
@[simp, grind =] theorem ncoeff_chiralDifferentialCurrent (a ψ : ι → VertexOperator R V) (n : ℤ) :
    (chiralDifferentialCurrent a ψ)[[n]] = ∑ i : ι, normalOrderCoeff (a i) (ψ i) n := by
  simp [chiralDifferentialCurrent]

/-- The chiral de Rham differential `d_ch = Q[[0]] = (chiralDifferentialCurrent a ψ)[[0]]`. -/
def chiralDifferential (a ψ : ι → VertexOperator R V) : Module.End R V :=
  (chiralDifferentialCurrent a ψ)[[0]]

/-- Definitional unfolding of `VertexOperator.chiralDifferential`. -/
theorem chiralDifferential_def (a ψ : ι → VertexOperator R V) :
    chiralDifferential a ψ = (chiralDifferentialCurrent a ψ)[[0]] := rfl

/-- Sum presentation of the chiral de Rham differential `chiralDifferential a ψ` in terms of
mode-`0` normal-ordered coefficients. -/
@[simp, grind =] theorem chiralDifferential_eq_sum (a ψ : ι → VertexOperator R V) :
    chiralDifferential a ψ = ∑ i : ι, normalOrderCoeff (a i) (ψ i) 0 := by simp [chiralDifferential]

/-- Malikov–Schechtman–Vaintrob odd homotopy current `G(z) = ∑ i : ι, :φ_i(z) ∂_z b^i(z):`. -/
def chiralHomotopyCurrent (b φ : ι → VertexOperator R V) : VertexOperator R V :=
  ∑ i : ι, normalOrder (φ i) (derivative (b i))

/-- Definitional unfolding of `VertexOperator.chiralHomotopyCurrent`. -/
theorem chiralHomotopyCurrent_def (b φ : ι → VertexOperator R V) :
    chiralHomotopyCurrent b φ = ∑ i : ι, normalOrder (φ i) (derivative (b i)) := rfl

/-- Super-normal-ordering presentation of `chiralHomotopyCurrent` at parities `(1, 0)`. -/
theorem chiralHomotopyCurrent_eq_sum_superNormalOrder (b φ : ι → VertexOperator R V) :
    chiralHomotopyCurrent b φ = ∑ i : ι, superNormalOrder 1 0 (φ i) (derivative (b i)) := by
  simp [chiralHomotopyCurrent]

/-- The `n`-th mode of `chiralHomotopyCurrent b φ` expands as a finite sum of normal-ordered
mode coefficients. -/
@[simp, grind =] theorem ncoeff_chiralHomotopyCurrent (b φ : ι → VertexOperator R V) (n : ℤ) :
    (chiralHomotopyCurrent b φ)[[n]] = ∑ i : ι, normalOrderCoeff (φ i) (derivative (b i)) n := by
  simp [chiralHomotopyCurrent]

/-- The zero-mode homotopy operator `G_0 = G[[1]] = (chiralHomotopyCurrent b φ)[[1]]`. -/
def chiralHomotopyZero (b φ : ι → VertexOperator R V) : Module.End R V :=
  (chiralHomotopyCurrent b φ)[[1]]

/-- Definitional unfolding of `VertexOperator.chiralHomotopyZero`. -/
theorem chiralHomotopyZero_def (b φ : ι → VertexOperator R V) :
    chiralHomotopyZero b φ = (chiralHomotopyCurrent b φ)[[1]] := rfl

/-- Sum presentation of the zero-mode homotopy operator `chiralHomotopyZero b φ` in terms of
mode-`1` normal-ordered coefficients. -/
@[simp, grind =] theorem chiralHomotopyZero_eq_sum (b φ : ι → VertexOperator R V) :
    chiralHomotopyZero b φ = ∑ i : ι, normalOrderCoeff (φ i) (derivative (b i)) 1 := by
  simp [chiralHomotopyZero]

/-- Malikov–Schechtman–Vaintrob topological Virasoro current
`L(z) = ∑ i : ι, (:a_i(z) ∂_z b^i(z): - :φ_i(z) ∂_z ψ^i(z):_s)` over a finite index type `ι`. -/
def chiralVirasoroCurrent (a b φ ψ : ι → VertexOperator R V) : VertexOperator R V :=
  ∑ i : ι, (normalOrder (a i) (derivative (b i)) -
    superNormalOrder 1 1 (φ i) (derivative (ψ i)))

/-- Definitional unfolding of `VertexOperator.chiralVirasoroCurrent`. -/
theorem chiralVirasoroCurrent_def (a b φ ψ : ι → VertexOperator R V) :
    chiralVirasoroCurrent a b φ ψ =
      ∑ i : ι, (normalOrder (a i) (derivative (b i)) -
        superNormalOrder 1 1 (φ i) (derivative (ψ i))) := rfl

/-- The `n`-th mode of `chiralVirasoroCurrent a b φ ψ` expands as a finite sum of differences of
bosonic and fermionic normal-ordered mode coefficients. -/
@[simp, grind =] theorem ncoeff_chiralVirasoroCurrent (a b φ ψ : ι → VertexOperator R V) (n : ℤ) :
    (chiralVirasoroCurrent a b φ ψ)[[n]] =
      ∑ i : ι, (normalOrderCoeff (a i) (derivative (b i)) n -
        superNormalOrderCoeff 1 1 (φ i) (derivative (ψ i)) n) := by
  simp [chiralVirasoroCurrent]

/-- The conformal weight operator `L_0 = L[[1]] = (chiralVirasoroCurrent a b φ ψ)[[1]]`. -/
def chiralConformalWeight (a b φ ψ : ι → VertexOperator R V) : Module.End R V :=
  (chiralVirasoroCurrent a b φ ψ)[[1]]

/-- Definitional unfolding of `VertexOperator.chiralConformalWeight`. -/
theorem chiralConformalWeight_def (a b φ ψ : ι → VertexOperator R V) :
    chiralConformalWeight a b φ ψ = (chiralVirasoroCurrent a b φ ψ)[[1]] := rfl

/-- Sum presentation of the conformal weight operator `chiralConformalWeight a b φ ψ` in terms of
mode-`1` normal-ordered coefficients. -/
@[simp, grind =] theorem chiralConformalWeight_eq_sum (a b φ ψ : ι → VertexOperator R V) :
    chiralConformalWeight a b φ ψ =
      ∑ i : ι, (normalOrderCoeff (a i) (derivative (b i)) 1 -
        superNormalOrderCoeff 1 1 (φ i) (derivative (ψ i)) 1) := by
  simp [chiralConformalWeight]

section DifferentialAlgebra
variable {a b φ ψ : ι → VertexOperator R V} [IsBetaGammaBcPairing a b φ ψ]

omit [Fintype ι] in
include b φ ψ in
private theorem mul_a_a_comm (i j : ι) (m n : ℤ) :
    (a i)[[m]] * (a j)[[n]] = (a j)[[n]] * (a i)[[m]] :=
  sub_eq_zero.mp (IsBetaGammaBcPairing.comm_a_a (b := b) (φ := φ) (ψ := ψ) i j m n)

omit [Fintype ι] in
include b ψ in
private theorem mul_a_φ_comm (i j : ι) (m n : ℤ) :
    (a i)[[m]] * (φ j)[[n]] = (φ j)[[n]] * (a i)[[m]] :=
  sub_eq_zero.mp (IsBetaGammaBcPairing.comm_a_φ (b := b) (ψ := ψ) i j m n)

omit [Fintype ι] in
include b φ in
private theorem mul_a_ψ_comm (i j : ι) (m n : ℤ) :
    (a i)[[m]] * (ψ j)[[n]] = (ψ j)[[n]] * (a i)[[m]] :=
  sub_eq_zero.mp (IsBetaGammaBcPairing.comm_a_ψ (b := b) (φ := φ) i j m n)

omit [Fintype ι] in
include a φ in
private theorem mul_b_ψ_comm (i j : ι) (m n : ℤ) :
    (b i)[[m]] * (ψ j)[[n]] = (ψ j)[[n]] * (b i)[[m]] :=
  sub_eq_zero.mp (IsBetaGammaBcPairing.comm_b_ψ (a := a) (φ := φ) i j m n)

private def chiralDiffTrunc (a ψ : ι → VertexOperator R V) (M : ℕ) : Module.End R V :=
  ∑ j : ι,
    ((∑ k ∈ range M, (a j)[[-(k : ℤ) - 1]] * (ψ j)[[(k : ℤ)]]) +
      ∑ k ∈ range M, (a j)[[(k : ℤ)]] * (ψ j)[[-(k : ℤ) - 1]])

include b φ in
private theorem chiralDifferential_apply_eq_trunc (w : V) {M : ℕ}
    (ha : ∀ (j : ι) (k : ℕ), M ≤ k → ((a j)[[(k : ℤ)]]) w = 0)
    (hψ : ∀ (j : ι) (k : ℕ), M ≤ k → ((ψ j)[[(k : ℤ)]]) w = 0) :
    chiralDifferential a ψ w = chiralDiffTrunc a ψ M w := by
  simp only [chiralDifferential_eq_sum, chiralDiffTrunc, LinearMap.sum_apply, LinearMap.add_apply]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [normalOrderCoeff_eq_sum (a j) (ψ j) 0 w
    (fun k hk ↦ by simpa only [zero_add] using hψ j k hk) (ha j)]
  congr 1
  · refine sum_congr rfl fun k _ ↦ ?_
    simp only [mul_apply_eq_comp, zero_add]
  · refine sum_congr rfl fun k _ ↦ ?_
    have hc := LinearMap.congr_fun (mul_a_ψ_comm (a := a) (b := b) (φ := φ) (ψ := ψ)
      j j (k : ℤ) (-(k : ℤ) - 1)) w
    simpa only [mul_apply_eq_comp, zero_sub] using hc.symm

private theorem chiralDiffTrunc_comm {M : ℕ} {X : Module.End R V}
    (hterm : ∀ (j : ι) (r : ℤ),
      ((a j)[[r]] * (ψ j)[[-r - 1]]) * X - X * ((a j)[[r]] * (ψ j)[[-r - 1]]) =
        ((a j)[[r]] * X - X * (a j)[[r]]) * (ψ j)[[-r - 1]]) :
    chiralDiffTrunc a ψ M * X - X * chiralDiffTrunc a ψ M =
      ∑ j : ι,
        ((∑ k ∈ range M,
            ((a j)[[-(k : ℤ) - 1]] * X - X * (a j)[[-(k : ℤ) - 1]]) * (ψ j)[[(k : ℤ)]]) +
          ∑ k ∈ range M,
            ((a j)[[(k : ℤ)]] * X - X * (a j)[[(k : ℤ)]]) * (ψ j)[[-(k : ℤ) - 1]]) := by
  simp only [chiralDiffTrunc, sum_mul, mul_sum, add_mul, mul_add, ← sum_sub_distrib,
    add_sub_add_comm]
  refine sum_congr rfl fun j _ ↦ congrArg₂ _ (sum_congr rfl fun k _ ↦ ?_)
    (sum_congr rfl fun k _ ↦ ?_)
  · simpa using hterm j (-(k : ℤ) - 1)
  · exact hterm j (k : ℤ)

private theorem chiralDiffTrunc_anticomm {M : ℕ} {X : Module.End R V} {F : ι → ℤ → Module.End R V}
    (hterm : ∀ (j : ι) (r : ℤ),
      ((a j)[[r]] * (ψ j)[[-r - 1]]) * X + X * ((a j)[[r]] * (ψ j)[[-r - 1]]) = F j r) :
    chiralDiffTrunc a ψ M * X + X * chiralDiffTrunc a ψ M =
      ∑ j : ι,
        ((∑ k ∈ range M, F j (-(k : ℤ) - 1)) + ∑ k ∈ range M, F j (k : ℤ)) := by
  simp only [chiralDiffTrunc, sum_mul, mul_sum, add_mul, mul_add, ← sum_add_distrib,
    add_add_add_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ congrArg₂ _ ?_ (hterm j (k : ℤ))
  simpa using hterm j (-(k : ℤ) - 1)

private theorem sum_range_mode_delta {A : Type*} [AddCommMonoid A] (f : ℤ → A) (n : ℤ) {M : ℕ}
    (hBM : n.natAbs + 1 ≤ M) :
    (∑ k ∈ range M, if -(k : ℤ) - 1 + n = -1 then f (k : ℤ) else 0) +
      (∑ k ∈ range M, if (k : ℤ) + n = -1 then f (-(k : ℤ) - 1) else 0) = f n := by
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have hmM : m < M := by omega
    rw [sum_eq_single m (fun k _ hk ↦ ite_eq_right (by omega))
      (fun h ↦ absurd (mem_range.mpr hmM) h), ite_eq_left (by omega),
      sum_eq_zero fun k _ ↦ ite_eq_right (by omega), add_zero]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n - 1 by omega)
    obtain rfl : n = -(m : ℤ) - 1 := by omega
    have hmM : m < M := by omega
    rw [sum_eq_zero fun k _ ↦ ite_eq_right (by omega), zero_add,
      sum_eq_single m (fun k _ hk ↦ ite_eq_right (by omega))
        (fun h ↦ absurd (mem_range.mpr hmM) h), ite_eq_left (by omega)]

include b φ in
/-- `[d_ch, b^i[[n]]] = ψ^i[[n]]`: the chiral de Rham differential maps bosonic coordinate modes
`b^i[[n]]` to fermionic differential modes `ψ^i[[n]]`. -/
theorem comm_chiralDifferential_b (i : ι) (n : ℤ) :
    chiralDifferential a ψ * (b i)[[n]] - (b i)[[n]] * chiralDifferential a ψ = (ψ i)[[n]] := by
  classical
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨M, hBM, hav, hψv, haw, hψw⟩ := exists_joint_cutoff a ψ
    v (((b i)[[n]]) v) (n.natAbs + 1)
  have hv := chiralDifferential_apply_eq_trunc (a := a) (b := b) (φ := φ) (ψ := ψ) v hav hψv
  have hw := chiralDifferential_apply_eq_trunc (a := a) (b := b) (φ := φ) (ψ := ψ)
    (((b i)[[n]]) v) haw hψw
  have hterm (j : ι) (r : ℤ) :
      ((a j)[[r]] * (ψ j)[[-r - 1]]) * (b i)[[n]] -
        (b i)[[n]] * ((a j)[[r]] * (ψ j)[[-r - 1]]) =
      ((a j)[[r]] * (b i)[[n]] - (b i)[[n]] * (a j)[[r]]) * (ψ j)[[-r - 1]] := by
    rw [sub_mul, mul_assoc ((a j)[[r]]),
      ← mul_b_ψ_comm (a := a) (b := b) (φ := φ) (ψ := ψ) i j n (-r - 1),
      ← mul_assoc ((a j)[[r]]), ← mul_assoc ((b i)[[n]])]
  suffices chiralDiffTrunc a ψ M * (b i)[[n]] - (b i)[[n]] * chiralDiffTrunc a ψ M = (ψ i)[[n]] by
    simpa only [LinearMap.sub_apply, mul_apply_eq_comp, hv, hw] using LinearMap.congr_fun this v
  rw [chiralDiffTrunc_comm hterm, sum_eq_single i (fun j _ hji ↦ ?_) (by simp)]
  · simp only [IsBetaGammaBcPairing.comm_a_b_same (φ := φ) (ψ := ψ), ite_mul, one_mul, zero_mul]
    exact sum_range_mode_delta (fun r ↦ (ψ i)[[r]]) n hBM
  · simp [IsBetaGammaBcPairing.comm_a_b_ne (φ := φ) (ψ := ψ) hji]

include b φ in
/-- `{d_ch, ψ^i[[n]]}_+ = 0`: the chiral de Rham differential anticommutes with every fermionic
differential mode `ψ^i[[n]]`. -/
theorem anticomm_chiralDifferential_ψ (i : ι) (n : ℤ) :
    chiralDifferential a ψ * (ψ i)[[n]] + (ψ i)[[n]] * chiralDifferential a ψ = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨M, _, hav, hψv, haw, hψw⟩ := exists_joint_cutoff a ψ
    v (((ψ i)[[n]]) v) 0
  have hv := chiralDifferential_apply_eq_trunc (a := a) (b := b) (φ := φ) (ψ := ψ) v hav hψv
  have hw := chiralDifferential_apply_eq_trunc (a := a) (b := b) (φ := φ) (ψ := ψ)
    (((ψ i)[[n]]) v) haw hψw
  have hterm (j : ι) (r : ℤ) :
      ((a j)[[r]] * (ψ j)[[-r - 1]]) * (ψ i)[[n]] +
        (ψ i)[[n]] * ((a j)[[r]] * (ψ j)[[-r - 1]]) = 0 := by
    rw [← mul_assoc ((ψ i)[[n]]), ← mul_a_ψ_comm (a := a) (b := b) (φ := φ) (ψ := ψ) j i r n,
      mul_assoc, mul_assoc, ← mul_add,
      IsBetaGammaBcPairing.anticomm_ψ_ψ (a := a) (b := b) (φ := φ) j i (-r - 1) n, mul_zero]
  suffices chiralDiffTrunc a ψ M * (ψ i)[[n]] + (ψ i)[[n]] * chiralDiffTrunc a ψ M = 0 by
    simpa only [LinearMap.add_apply, LinearMap.zero_apply, mul_apply_eq_comp, hv, hw] using
      LinearMap.congr_fun this v
  rw [chiralDiffTrunc_anticomm (F := fun _ _ ↦ 0) hterm]
  simp

include b in
/-- `{d_ch, φ_i[[n]]}_+ = a_i[[n]]`: the chiral de Rham differential maps fermionic contraction
modes `φ_i[[n]]` to bosonic momentum modes `a_i[[n]]`. -/
theorem anticomm_chiralDifferential_φ (i : ι) (n : ℤ) :
    chiralDifferential a ψ * (φ i)[[n]] + (φ i)[[n]] * chiralDifferential a ψ = (a i)[[n]] := by
  classical
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨M, hBM, hav, hψv, haw, hψw⟩ := exists_joint_cutoff a ψ
    v (((φ i)[[n]]) v) (n.natAbs + 1)
  have hv := chiralDifferential_apply_eq_trunc (a := a) (b := b) (φ := φ) (ψ := ψ) v hav hψv
  have hw := chiralDifferential_apply_eq_trunc (a := a) (b := b) (φ := φ) (ψ := ψ)
    (((φ i)[[n]]) v) haw hψw
  have hterm (j : ι) (r : ℤ) :
      ((a j)[[r]] * (ψ j)[[-r - 1]]) * (φ i)[[n]] +
        (φ i)[[n]] * ((a j)[[r]] * (ψ j)[[-r - 1]]) =
      (a j)[[r]] * ((φ i)[[n]] * (ψ j)[[-r - 1]] + (ψ j)[[-r - 1]] * (φ i)[[n]]) := by
    rw [← mul_assoc ((φ i)[[n]]), ← mul_a_φ_comm (a := a) (b := b) (φ := φ) (ψ := ψ) j i r n,
      mul_assoc, mul_assoc, ← mul_add, add_comm ((ψ j)[[-r - 1]] * (φ i)[[n]])]
  suffices chiralDiffTrunc a ψ M * (φ i)[[n]] + (φ i)[[n]] * chiralDiffTrunc a ψ M = (a i)[[n]] by
    simpa only [LinearMap.add_apply, mul_apply_eq_comp, hv, hw] using LinearMap.congr_fun this v
  rw [chiralDiffTrunc_anticomm hterm, sum_eq_single i (fun j _ hji ↦ ?_) (by simp)]
  · simp only [IsBetaGammaBcPairing.anticomm_φ_ψ_same (a := a) (b := b), mul_ite, mul_one, mul_zero]
    rw [add_comm]
    convert sum_range_mode_delta (fun r ↦ (a i)[[r]]) n hBM using 2
    · exact sum_congr rfl fun _ _ ↦
        ite_congr (propext ⟨by omega, by omega⟩) (fun _ ↦ rfl) fun _ ↦ rfl
    · exact sum_congr rfl fun _ _ ↦
        ite_congr (propext ⟨by omega, by omega⟩) (fun _ ↦ rfl) fun _ ↦ rfl
  · simp [IsBetaGammaBcPairing.anticomm_φ_ψ_ne (a := a) (b := b) hji.symm]

include b φ in
/-- `[d_ch, a_i[[n]]] = 0`: the chiral de Rham differential commutes with every bosonic momentum
mode `a_i[[n]]`. -/
theorem comm_chiralDifferential_a (i : ι) (n : ℤ) :
    chiralDifferential a ψ * (a i)[[n]] - (a i)[[n]] * chiralDifferential a ψ = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨M, _, hav, hψv, haw, hψw⟩ := exists_joint_cutoff a ψ
    v (((a i)[[n]]) v) 0
  have hv := chiralDifferential_apply_eq_trunc (a := a) (b := b) (φ := φ) (ψ := ψ) v hav hψv
  have hw := chiralDifferential_apply_eq_trunc (a := a) (b := b) (φ := φ) (ψ := ψ)
    (((a i)[[n]]) v) haw hψw
  have hterm (j : ι) (r : ℤ) :
      ((a j)[[r]] * (ψ j)[[-r - 1]]) * (a i)[[n]] -
        (a i)[[n]] * ((a j)[[r]] * (ψ j)[[-r - 1]]) =
      ((a j)[[r]] * (a i)[[n]] - (a i)[[n]] * (a j)[[r]]) * (ψ j)[[-r - 1]] := by
    rw [sub_mul, mul_assoc ((a j)[[r]]),
      ← mul_a_ψ_comm (a := a) (b := b) (φ := φ) (ψ := ψ) i j n (-r - 1),
      ← mul_assoc ((a j)[[r]]), ← mul_assoc ((a i)[[n]])]
  suffices chiralDiffTrunc a ψ M * (a i)[[n]] - (a i)[[n]] * chiralDiffTrunc a ψ M = 0 by
    simpa only [LinearMap.sub_apply, LinearMap.zero_apply, mul_apply_eq_comp, hv, hw] using
      LinearMap.congr_fun this v
  rw [chiralDiffTrunc_comm hterm]
  simp [IsBetaGammaBcPairing.comm_a_a (b := b) (φ := φ) (ψ := ψ)]

private theorem sum_sq_eq_zero_of_anticomm {A α : Type*} [Ring A] (s : Finset α) (f : α → A)
    (hsq : ∀ x ∈ s, f x * f x = 0) (hanti : ∀ x ∈ s, ∀ y ∈ s, f x * f y + f y * f x = 0) :
    (∑ x ∈ s, f x) * (∑ x ∈ s, f x) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hxs ih =>
    rw [sum_insert hxs, add_mul, mul_add, mul_add, hsq x (mem_insert_self x s), zero_add,
      ih (fun y hy ↦ hsq y (mem_insert_of_mem hy))
        (fun y hy z hz ↦ hanti y (mem_insert_of_mem hy) z (mem_insert_of_mem hz)),
      add_zero, mul_sum, sum_mul, ← sum_add_distrib]
    exact sum_eq_zero fun y hy ↦ hanti x (mem_insert_self x s) y (mem_insert_of_mem hy)

include b φ in
/-- **Square-zero chiral de Rham differential (`d_ch ^ 2 = 0`).** Over any commutative ring `R`
(including characteristic `2`) and finite index type `ι`,
`chiralDifferential a ψ * chiralDifferential a ψ = 0`. -/
theorem chiralDifferential_sq :
    chiralDifferential a ψ * chiralDifferential a ψ = 0 := by
  refine LinearMap.ext fun v ↦ ?_
  obtain ⟨M₁, ha₁⟩ := exists_uniform_cutoff a v
  obtain ⟨M₂, hψ₁⟩ := exists_uniform_cutoff ψ v
  let M := max M₁ M₂
  have hav (j : ι) (k : ℕ) (hk : M ≤ k) : ((a j)[[(k : ℤ)]]) v = 0 := ha₁ j k (by omega)
  have hψv (j : ι) (k : ℕ) (hk : M ≤ k) : ((ψ j)[[(k : ℤ)]]) v = 0 := hψ₁ j k (by omega)
  have haw (j : ι) (k : ℕ) (hk : M ≤ k) : ((a j)[[(k : ℤ)]]) (chiralDifferential a ψ v) = 0 := by
    have hc := LinearMap.congr_fun
      (comm_chiralDifferential_a (a := a) (b := b) (φ := φ) (ψ := ψ) j k) v
    simpa [mul_apply_eq_comp, hav j k hk] using hc.symm
  have hψw (j : ι) (k : ℕ) (hk : M ≤ k) : ((ψ j)[[(k : ℤ)]]) (chiralDifferential a ψ v) = 0 := by
    have hc := LinearMap.congr_fun
      (anticomm_chiralDifferential_ψ (a := a) (b := b) (φ := φ) (ψ := ψ) j k) v
    simpa [mul_apply_eq_comp, hψv j k hk] using hc
  have hv := chiralDifferential_apply_eq_trunc (a := a) (b := b) (φ := φ) (ψ := ψ) v hav hψv
  have hw := chiralDifferential_apply_eq_trunc (a := a) (b := b) (φ := φ) (ψ := ψ)
    (chiralDifferential a ψ v) haw hψw
  let T : ι × (ℕ ⊕ ℕ) → Module.End R V := fun p ↦
    match p.2 with
    | Sum.inl k => (a p.1)[[-(k : ℤ) - 1]] * (ψ p.1)[[(k : ℤ)]]
    | Sum.inr k => (a p.1)[[(k : ℤ)]] * (ψ p.1)[[-(k : ℤ) - 1]]
  have hmode : ∀ (j : ι) (r : ℤ),
      ((a j)[[r]] * (ψ j)[[-r - 1]]) * ((a j)[[r]] * (ψ j)[[-r - 1]]) = 0 := fun j r ↦ by
    rw [mul_assoc, ← mul_assoc ((ψ j)[[-r - 1]]),
      ← mul_a_ψ_comm (a := a) (b := b) (φ := φ) (ψ := ψ) j j r (-r - 1),
      mul_assoc ((a j)[[r]]), IsBetaGammaBcPairing.ψ_sq (a := a) (b := b) (φ := φ) j (-r - 1),
      mul_zero, mul_zero]
  have hfactor : ∀ (j₁ : ι) (r₁ : ℤ) (j₂ : ι) (r₂ : ℤ),
      ((a j₁)[[r₁]] * (ψ j₁)[[-r₁ - 1]]) * ((a j₂)[[r₂]] * (ψ j₂)[[-r₂ - 1]]) =
        ((a j₁)[[r₁]] * (a j₂)[[r₂]]) * ((ψ j₁)[[-r₁ - 1]] * (ψ j₂)[[-r₂ - 1]]) := by
    intro j₁ r₁ j₂ r₂
    rw [mul_assoc, ← mul_assoc ((ψ j₁)[[-r₁ - 1]]),
      ← mul_a_ψ_comm (a := a) (b := b) (φ := φ) (ψ := ψ) j₂ j₁ r₂ (-r₁ - 1),
      mul_assoc, mul_assoc]
  have hanti_mode : ∀ (j₁ : ι) (r₁ : ℤ) (j₂ : ι) (r₂ : ℤ),
      ((a j₁)[[r₁]] * (ψ j₁)[[-r₁ - 1]]) * ((a j₂)[[r₂]] * (ψ j₂)[[-r₂ - 1]]) +
        ((a j₂)[[r₂]] * (ψ j₂)[[-r₂ - 1]]) * ((a j₁)[[r₁]] * (ψ j₁)[[-r₁ - 1]]) = 0 := by
    intro j₁ r₁ j₂ r₂
    rw [hfactor j₁ r₁ j₂ r₂, hfactor j₂ r₂ j₁ r₁,
      mul_a_a_comm (a := a) (b := b) (φ := φ) (ψ := ψ) j₂ j₁ r₂ r₁, ← mul_add,
      IsBetaGammaBcPairing.anticomm_ψ_ψ (a := a) (b := b) (φ := φ) j₁ j₂ (-r₁ - 1) (-r₂ - 1),
      mul_zero]
  let S := (univ : Finset ι) ×ˢ ((range M).disjSum (range M))
  have hsum_eq : ∑ p ∈ S, T p = chiralDiffTrunc a ψ M := by
    simp only [S, chiralDiffTrunc, sum_product, sum_disjSum, T]
  have hsqS : (chiralDiffTrunc a ψ M) * (chiralDiffTrunc a ψ M) = 0 := by
    rw [← hsum_eq]
    refine sum_sq_eq_zero_of_anticomm S T (fun p _ ↦ ?_) (fun p _ q _ ↦ ?_)
    · rcases p with ⟨j, k | k⟩
      · simpa [T] using hmode j (-(k : ℤ) - 1)
      · simpa [T] using hmode j (k : ℤ)
    · rcases p with ⟨j₁, k₁ | k₁⟩ <;> rcases q with ⟨j₂, k₂ | k₂⟩
      · simpa [T] using hanti_mode j₁ (-(k₁ : ℤ) - 1) j₂ (-(k₂ : ℤ) - 1)
      · simpa [T] using hanti_mode j₁ (-(k₁ : ℤ) - 1) j₂ (k₂ : ℤ)
      · simpa [T] using hanti_mode j₁ (k₁ : ℤ) j₂ (-(k₂ : ℤ) - 1)
      · simpa [T] using hanti_mode j₁ (k₁ : ℤ) j₂ (k₂ : ℤ)
  rw [mul_apply_eq_comp, hw, hv, ← mul_apply_eq_comp, hsqS]

end DifferentialAlgebra
end MSVCurrents

end VertexOperator

module

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.LinearAlgebra.QuantumInformation.AntiperiodicFermions
import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.BogoliubovPair
import PaperLib.LinearAlgebra.QuantumInformation.JordanWignerExt
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Periodic Transverse-Field Ising Chain and Pfeuty's Exact Ground State

This module defines the periodic transverse-field Ising model (TFIM) Hamiltonian $H_L(g)$, the
global spin-flip parity operator $P_L = \prod_{j=0}^{L-1} \sigma_j^z$, the cyclic lattice shift
operator $T_L$, and Pfeuty's exact even-parity ground-state energy formula on `QubitSpace L`.

It proves self-adjointness, $[H_L(g), P_L] = 0$, $[H_L(g), T_L] = 0$, $[P_L, T_L] = 0$,
proves Pfeuty's (1970) even-parity ground-state diagonalization via the Jordan–Wigner
transformation, antiperiodic discrete Fourier modes, and two-mode Bogoliubov diagonalization,
and provides low-dimensional witnesses:
1. `QuantumInformation.tfim_two_site_even_ground_state`: exact $L = 2$ diagonalization in the
   even-parity sector $\mathrm{span}\{|00\rangle, |11\rangle\}$ for all $g \in \mathbb{R}$;
2. `QuantumInformation.tfim_three_site_even_sector_below_formula` and
   `QuantumInformation.tfim_two_site_odd_sector_gap`: sharpness witnesses showing that dropping
   either `Even L` or the even-parity constraint falsifies the ground-energy identity.

## Main declarations

- `QuantumInformation.tfimPeriodicHamiltonian`: periodic TFIM Hamiltonian
  $H_L(g) = -\sum_{j=0}^{L-1} \sigma_j^x \sigma_{j+1}^x - g \sum_{j=0}^{L-1} \sigma_j^z$.
- `QuantumInformation.tfimParityOp`: global parity operator $P_L = \prod_{j=0}^{L-1} \sigma_j^z$.
- `QuantumInformation.tfimShiftOp`: cyclic lattice translation operator $T_L$ on `QubitSpace L`.
- `QuantumInformation.tfimEvenGroundEnergy`: Pfeuty even-parity ground-state energy
  $-2 \sum_{n=0}^{L/2 - 1} \sqrt{1 + g^2 - 2g \cos((2n+1)\pi/L)}$.
- `QuantumInformation.pfeuty_periodic_tfim_even_ground_state_all`: Pfeuty's (1970) even-parity
  ground-state theorem on all of $\mathbb{R}$.
- `QuantumInformation.pfeuty_periodic_tfim_even_ground_state`: restriction to $g > 0$.
- `QuantumInformation.tfim_two_site_even_ground_state`,
  `QuantumInformation.tfim_three_site_even_sector_below_formula`,
  `QuantumInformation.tfim_two_site_odd_sector_gap`: base-case and sharpness witnesses.
-/

public section

open scoped InnerProductSpace ComplexOrder

namespace QuantumInformation

/-! ### 1. Cyclic lattice shifts, parity, and periodic TFIM Hamiltonian -/

section Definitions

/-- Cyclic successor site `(j + 1) mod L` on `Fin L`. -/
@[expose]
def tfimNextSite {L : ℕ} (j : Fin L) : Fin L :=
  ⟨(j.1 + 1) % L, Nat.mod_lt _ j.pos⟩

/-- Definitional unfolding of `tfimNextSite`. -/
theorem tfimNextSite_def {L : ℕ} (j : Fin L) :
    tfimNextSite j = ⟨(j.1 + 1) % L, Nat.mod_lt _ j.pos⟩ :=
  rfl

/-- Cyclic predecessor site `(j + L - 1) mod L` on `Fin L`. -/
@[expose]
def tfimPrevSite {L : ℕ} (j : Fin L) : Fin L :=
  ⟨(j.1 + (L - 1)) % L, Nat.mod_lt _ j.pos⟩

/-- Definitional unfolding of `tfimPrevSite`. -/
theorem tfimPrevSite_def {L : ℕ} (j : Fin L) :
    tfimPrevSite j = ⟨(j.1 + (L - 1)) % L, Nat.mod_lt _ j.pos⟩ :=
  rfl

/-- Cyclic shift permutation `tfimNextSite` as an equivalence on `Fin L`. -/
@[expose]
def tfimShiftSiteEquiv (L : ℕ) : Equiv.Perm (Fin L) where
  toFun := tfimNextSite
  invFun := tfimPrevSite
  left_inv j := by
    ext
    simp only [tfimNextSite_def, tfimPrevSite_def]
    have hj : j.1 < L := j.isLt
    have hL : 1 ≤ L := j.pos
    rw [Nat.mod_add_mod, show j.1 + 1 + (L - 1) = j.1 + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  right_inv j := by
    ext
    simp only [tfimNextSite_def, tfimPrevSite_def]
    have hj : j.1 < L := j.isLt
    have hL : 1 ≤ L := j.pos
    rw [Nat.mod_add_mod, show j.1 + (L - 1) + 1 = j.1 + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- Forward evaluation of `tfimShiftSiteEquiv`. -/
@[simp]
theorem tfimShiftSiteEquiv_apply {L : ℕ} (j : Fin L) :
    tfimShiftSiteEquiv L j = tfimNextSite j :=
  rfl

/-- Inverse evaluation of `tfimShiftSiteEquiv`. -/
@[simp]
theorem tfimShiftSiteEquiv_symm_apply {L : ℕ} (j : Fin L) :
    (tfimShiftSiteEquiv L).symm j = tfimPrevSite j :=
  rfl

/-- Bitstring permutation induced by the cyclic site shift `tfimShiftSiteEquiv L`. -/
@[expose]
def tfimShiftConfigEquiv (L : ℕ) : Equiv.Perm (Fin L → Bool) :=
  Equiv.piCongrLeft' (fun _ ↦ Bool) (tfimShiftSiteEquiv L)

/-- Forward evaluation of `tfimShiftConfigEquiv`. -/
@[simp]
theorem tfimShiftConfigEquiv_apply {L : ℕ} (x : Fin L → Bool) (j : Fin L) :
    tfimShiftConfigEquiv L x j = x (tfimPrevSite j) :=
  rfl

/-- Inverse evaluation of `tfimShiftConfigEquiv`. -/
@[simp]
theorem tfimShiftConfigEquiv_symm_apply {L : ℕ} (x : Fin L → Bool) (j : Fin L) :
    (tfimShiftConfigEquiv L).symm x j = x (tfimNextSite j) := by
  simp [tfimShiftConfigEquiv]

/-- Cyclic lattice translation operator $T_L$ on `QubitSpace L`, mapping
$|x\rangle \mapsto |x \circ \mathrm{prev}\rangle$ (equivalently shifting site $j$ to $j + 1$). -/
@[expose]
def tfimShiftOp (L : ℕ) : QubitSpace L →ₗ[ℂ] QubitSpace L where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp ((tfimShiftConfigEquiv L).symm x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional action of `tfimShiftOp L`. -/
theorem tfimShiftOp_def (L : ℕ) (ψ : QubitSpace L) :
    tfimShiftOp L ψ = WithLp.toLp 2 (fun x ↦ ψ.ofLp ((tfimShiftConfigEquiv L).symm x)) :=
  rfl

/-- Coordinate evaluation of `tfimShiftOp L`. -/
@[simp, grind =]
theorem tfimShiftOp_apply (L : ℕ) (ψ : QubitSpace L) (x : Fin L → Bool) :
    (tfimShiftOp L ψ).ofLp x = ψ.ofLp ((tfimShiftConfigEquiv L).symm x) :=
  rfl

/-- Global spin-flip parity operator $P_L = \prod_{j=0}^{L-1} \sigma_j^z$ on `QubitSpace L`. -/
@[expose]
def tfimParityOp (L : ℕ) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  diagBasisOp (fun x ↦ ∏ j : Fin L, bitSpin (x j))

/-- Definitional action of `tfimParityOp L`. -/
theorem tfimParityOp_def (L : ℕ) :
    tfimParityOp L = diagBasisOp (fun x ↦ ∏ j : Fin L, bitSpin (x j)) :=
  rfl

/-- Coordinate evaluation of `tfimParityOp L`. -/
@[simp, grind =]
theorem tfimParityOp_apply (L : ℕ) (ψ : QubitSpace L) (x : Fin L → Bool) :
    (tfimParityOp L ψ).ofLp x = ((∏ j : Fin L, bitSpin (x j) : ℝ) : ℂ) * ψ.ofLp x :=
  rfl

/-- Periodic transverse-field Ising chain Hamiltonian on $L$ spin-$1/2$ sites:
$$H_L(g) = -\sum_{j=0}^{L-1} \sigma_j^x \sigma_{j+1}^x - g \sum_{j=0}^{L-1} \sigma_j^z$$
with periodic identification $\sigma_L^x = \sigma_0^x$. -/
@[expose]
noncomputable def tfimPeriodicHamiltonian (L : ℕ) (g : ℝ) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  -(∑ j : Fin L, pauliXOp j ∘ₗ pauliXOp (tfimNextSite j)) -
    (g : ℂ) • ∑ j : Fin L, pauliZOp j

/-- Definitional unfolding of `tfimPeriodicHamiltonian`. -/
theorem tfimPeriodicHamiltonian_def (L : ℕ) (g : ℝ) :
    tfimPeriodicHamiltonian L g =
      -(∑ j : Fin L, pauliXOp j ∘ₗ pauliXOp (tfimNextSite j)) -
        (g : ℂ) • ∑ j : Fin L, pauliZOp j :=
  rfl

/-- Action of `tfimPeriodicHamiltonian L g` on a state vector `ψ : QubitSpace L`. -/
theorem tfimPeriodicHamiltonian_apply (L : ℕ) (g : ℝ) (ψ : QubitSpace L) :
    tfimPeriodicHamiltonian L g ψ =
      -(∑ j : Fin L, pauliXOp j (pauliXOp (tfimNextSite j) ψ)) -
        (g : ℂ) • ∑ j : Fin L, pauliZOp j ψ := by
  simp [tfimPeriodicHamiltonian_def]

/-- Pfeuty's exact even-parity ground-state energy formula for the periodic TFIM on $L$ sites:
$$E_{0,L}(g) = -2 \sum_{n=0}^{L/2 - 1} \sqrt{1 + g^2 - 2g \cos\!\left(\frac{(2n+1)\pi}{L}\right)}.$$
-/
@[expose]
noncomputable def tfimEvenGroundEnergy (L : ℕ) (g : ℝ) : ℝ :=
  -2 * ∑ n ∈ Finset.range (L / 2),
    Real.sqrt (1 + g ^ 2 - 2 * g * Real.cos (((2 * (n : ℝ) + 1) * Real.pi) / L))

/-- Definitional unfolding of `tfimEvenGroundEnergy`. -/
theorem tfimEvenGroundEnergy_def (L : ℕ) (g : ℝ) :
    tfimEvenGroundEnergy L g =
      -2 * ∑ n ∈ Finset.range (L / 2),
        Real.sqrt (1 + g ^ 2 - 2 * g * Real.cos (((2 * (n : ℝ) + 1) * Real.pi) / L)) :=
  rfl

end Definitions

/-! ### 2. Basic operator symmetries and unitarity -/

section Symmetries

private lemma pauliZOp_isSymmetric (L : ℕ) (j : Fin L) :
    (pauliZOp j).IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, pauliZOp_apply, RCLike.inner_apply, starRingEnd_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

private lemma pauliXOp_isSymmetric (L : ℕ) (j : Fin L) :
    (pauliXOp j).IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, pauliXOp_apply, RCLike.inner_apply, starRingEnd_apply]
  exact Fintype.sum_equiv (bitFlipEquiv j) _ _ fun x ↦ by
    simp only [bitFlipEquiv_apply, bitFlip_bitFlip]

private lemma pauliXOp_commute {L : ℕ} (j k : Fin L) (ψ : QubitSpace L) :
    pauliXOp j (pauliXOp k ψ) = pauliXOp k (pauliXOp j ψ) := by
  ext x
  simp only [pauliXOp_apply]
  refine congrArg ψ.ofLp (funext fun i ↦ ?_)
  rcases eq_or_ne j k with rfl | hjk
  · rfl
  · by_cases hj : i = j <;> by_cases hk : i = k <;> simp [bitFlip_eval, hj, hk, hjk, hjk.symm]

/-- Every periodic TFIM Hamiltonian $H_L(g)$ is Hermitian (`LinearMap.IsSymmetric`). -/
theorem tfimPeriodicHamiltonian_isSymmetric (L : ℕ) (g : ℝ) :
    (tfimPeriodicHamiltonian L g).IsSymmetric := by
  intro ψ φ
  simp only [tfimPeriodicHamiltonian_apply, inner_sub_left, inner_sub_right, inner_neg_left,
    inner_neg_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_sum, sum_inner]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pauliXOp_isSymmetric L j, pauliXOp_isSymmetric L (tfimNextSite j), pauliXOp_commute]
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ pauliZOp_isSymmetric L j ψ φ

/-- The global parity operator satisfies $P_L^2 = \mathrm{id}$. -/
theorem tfimParityOp_mul_self (L : ℕ) :
    tfimParityOp L ∘ₗ tfimParityOp L = LinearMap.id := by
  ext ψ x
  simp only [LinearMap.comp_apply, tfimParityOp_apply, LinearMap.id_coe, id_eq, ← mul_assoc]
  have hprod : (∏ j : Fin L, bitSpin (x j)) * (∏ j : Fin L, bitSpin (x j)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦ by
      rw [← sq]
      exact bitSpin_sq (x j)
  norm_cast
  rw [hprod, Complex.ofReal_one, one_mul]

/-- The parity operator $P_L$ is Hermitian (`LinearMap.IsSymmetric`). -/
theorem tfimParityOp_isSymmetric (L : ℕ) :
    (tfimParityOp L).IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, tfimParityOp_apply, RCLike.inner_apply, starRingEnd_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

private lemma prod_bitSpin_bitFlip {L : ℕ} (j : Fin L) (x : Fin L → Bool) :
    (∏ k : Fin L, bitSpin (bitFlip j x k)) = -∏ k : Fin L, bitSpin (x k) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have h1 : bitSpin (bitFlip j x j) = -bitSpin (x j) := by
    rw [bitFlip_same]
    cases x j <;> simp
  have h2 : (∏ k ∈ Finset.univ.erase j, bitSpin (bitFlip j x k)) =
      ∏ k ∈ Finset.univ.erase j, bitSpin (x k) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [bitFlip_ne x (Finset.ne_of_mem_erase hk)]
  rw [h1, h2, neg_mul]

private lemma pauliXOp_pair_commute_parity {L : ℕ} (i j : Fin L) (ψ : QubitSpace L) :
    pauliXOp i (pauliXOp j (tfimParityOp L ψ)) =
      tfimParityOp L (pauliXOp i (pauliXOp j ψ)) := by
  ext x
  simp only [pauliXOp_apply, tfimParityOp_apply, prod_bitSpin_bitFlip, neg_neg]

private lemma pauliZOp_commute_parity {L : ℕ} (j : Fin L) (ψ : QubitSpace L) :
    pauliZOp j (tfimParityOp L ψ) = tfimParityOp L (pauliZOp j ψ) := by
  ext x
  simp only [pauliZOp_apply, tfimParityOp_apply]
  ring

/-- The periodic TFIM Hamiltonian commutes with global parity: $H_L(g) P_L = P_L H_L(g)$. -/
theorem tfimPeriodicHamiltonian_commute_parity (L : ℕ) (g : ℝ) :
    tfimPeriodicHamiltonian L g ∘ₗ tfimParityOp L =
      tfimParityOp L ∘ₗ tfimPeriodicHamiltonian L g := by
  ext1 ψ
  simp only [LinearMap.comp_apply, tfimPeriodicHamiltonian_apply, map_sub, map_neg, map_smul,
    map_sum]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ pauliXOp_pair_commute_parity j (tfimNextSite j) ψ
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ pauliZOp_commute_parity j ψ

/-- The cyclic translation operator $T_L$ preserves norms on `QubitSpace L`. -/
theorem tfimShiftOp_norm (L : ℕ) (ψ : QubitSpace L) :
    ‖tfimShiftOp L ψ‖ = ‖ψ‖ := by
  have hsq : ‖tfimShiftOp L ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, tfimShiftOp_apply]
    exact Fintype.sum_equiv (tfimShiftConfigEquiv L).symm _ _ fun _ ↦ rfl
  nlinarith [norm_nonneg (tfimShiftOp L ψ), norm_nonneg ψ]

/-- Conjugating `pauliZOp` by `tfimShiftOp` shifts the site index cyclically:
$\sigma_{j+1}^z T_L = T_L \sigma_j^z$. -/
theorem tfimShiftOp_comp_pauliZOp {L : ℕ} (j : Fin L) :
    pauliZOp (tfimNextSite j) ∘ₗ tfimShiftOp L = tfimShiftOp L ∘ₗ pauliZOp j := by
  ext ψ x
  simp only [LinearMap.comp_apply, pauliZOp_apply, tfimShiftOp_apply,
    tfimShiftConfigEquiv_symm_apply]

private lemma tfimNextSite_injective {L : ℕ} : Function.Injective (@tfimNextSite L) :=
  (tfimShiftSiteEquiv L).injective

private lemma tfimShiftConfigEquiv_symm_bitFlip {L : ℕ} (j : Fin L) (x : Fin L → Bool) :
    (tfimShiftConfigEquiv L).symm (bitFlip (tfimNextSite j) x) =
      bitFlip j ((tfimShiftConfigEquiv L).symm x) := by
  ext k
  simp only [tfimShiftConfigEquiv_symm_apply, bitFlip_eval, tfimNextSite_injective.eq_iff]

/-- Conjugating `pauliXOp` by `tfimShiftOp` shifts the site index cyclically:
$\sigma_{j+1}^x T_L = T_L \sigma_j^x$. -/
theorem tfimShiftOp_comp_pauliXOp {L : ℕ} (j : Fin L) :
    pauliXOp (tfimNextSite j) ∘ₗ tfimShiftOp L = tfimShiftOp L ∘ₗ pauliXOp j := by
  ext ψ x
  simp only [LinearMap.comp_apply, pauliXOp_apply, tfimShiftOp_apply,
    tfimShiftConfigEquiv_symm_bitFlip]

/-- The cyclic translation operator commutes with $H_L(g)$: $H_L(g) T_L = T_L H_L(g)$. -/
theorem tfimShiftOp_commute_hamiltonian (L : ℕ) (g : ℝ) :
    tfimPeriodicHamiltonian L g ∘ₗ tfimShiftOp L =
      tfimShiftOp L ∘ₗ tfimPeriodicHamiltonian L g := by
  ext1 ψ
  simp only [LinearMap.comp_apply, tfimPeriodicHamiltonian_apply, map_sub, map_neg, map_smul,
    map_sum]
  have hX : ∀ j : Fin L,
      pauliXOp (tfimNextSite j) (pauliXOp (tfimNextSite (tfimNextSite j)) (tfimShiftOp L ψ)) =
        tfimShiftOp L (pauliXOp j (pauliXOp (tfimNextSite j) ψ)) := fun j ↦ by
    have h1 := congrArg (fun f : QubitSpace L →ₗ[ℂ] QubitSpace L ↦ f (pauliXOp (tfimNextSite j) ψ))
      (tfimShiftOp_comp_pauliXOp j)
    have h2 := congrArg (fun f : QubitSpace L →ₗ[ℂ] QubitSpace L ↦ f ψ)
      (tfimShiftOp_comp_pauliXOp (tfimNextSite j))
    dsimp only [LinearMap.comp_apply] at h1 h2
    rw [h2, ← h1]
  have hZ : ∀ j : Fin L,
      pauliZOp (tfimNextSite j) (tfimShiftOp L ψ) = tfimShiftOp L (pauliZOp j ψ) := fun j ↦ by
    have h1 := congrArg (fun f : QubitSpace L →ₗ[ℂ] QubitSpace L ↦ f ψ)
      (tfimShiftOp_comp_pauliZOp j)
    exact h1
  congr 1
  · congr 1
    calc
      ∑ j : Fin L, pauliXOp j (pauliXOp (tfimNextSite j) (tfimShiftOp L ψ))
          = ∑ j : Fin L,
              pauliXOp (tfimNextSite j)
                (pauliXOp (tfimNextSite (tfimNextSite j)) (tfimShiftOp L ψ)) :=
            (Fintype.sum_equiv (tfimShiftSiteEquiv L) _ _ fun _ ↦ rfl).symm
      _ = ∑ j : Fin L, tfimShiftOp L (pauliXOp j (pauliXOp (tfimNextSite j) ψ)) :=
            Finset.sum_congr rfl fun j _ ↦ hX j
  · congr 1
    calc
      ∑ j : Fin L, pauliZOp j (tfimShiftOp L ψ)
          = ∑ j : Fin L, pauliZOp (tfimNextSite j) (tfimShiftOp L ψ) :=
            (Fintype.sum_equiv (tfimShiftSiteEquiv L) _ _ fun _ ↦ rfl).symm
      _ = ∑ j : Fin L, tfimShiftOp L (pauliZOp j ψ) :=
            Finset.sum_congr rfl fun j _ ↦ hZ j

/-- The cyclic translation operator commutes with global parity: $P_L T_L = T_L P_L$. -/
theorem tfimShiftOp_commute_parity (L : ℕ) :
    tfimParityOp L ∘ₗ tfimShiftOp L = tfimShiftOp L ∘ₗ tfimParityOp L := by
  ext ψ x
  simp only [LinearMap.comp_apply, tfimParityOp_apply, tfimShiftOp_apply,
    tfimShiftConfigEquiv_symm_apply]
  congr 1
  norm_cast
  exact (Fintype.prod_equiv (tfimShiftSiteEquiv L) _ _ fun _ ↦ rfl).symm

end Symmetries

/-! ### 3. Pfeuty's exact even-parity ground state -/

section PfeutyProof

private lemma tfimParityOp_eq_jordanWignerStringOp (L : ℕ) :
    tfimParityOp L = jordanWignerStringOp L := by
  ext ψ x; simp only [tfimParityOp_apply, jordanWignerStringOp_apply]
  rw [Finset.filter_true_of_mem fun i _ ↦ i.2, Complex.ofReal_prod]

private lemma tfimParityOp_ket_true {L : ℕ} (hEven : Even L) :
    tfimParityOp L (ket (fun _ : Fin L ↦ true)) = ket (fun _ : Fin L ↦ true) := by
  rw [tfimParityOp_eq_jordanWignerStringOp, jordanWignerStringOp_ket_true, min_self]
  rcases hEven with ⟨k, rfl⟩; rw [← two_mul, pow_mul]; norm_num

private lemma tfimShiftOp_ket_true (L : ℕ) :
    tfimShiftOp L (ket (fun _ : Fin L ↦ true)) = ket (fun _ : Fin L ↦ true) := by
  ext x; simp only [tfimShiftOp_apply, ket_apply]; congr 1
  refine propext ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ funext fun j ↦ by simp [h]⟩
  have hnp : tfimNextSite (tfimPrevSite j) = j := (tfimShiftSiteEquiv L).right_inv j
  simpa [tfimShiftConfigEquiv_symm_apply, hnp] using congrFun h (tfimPrevSite j)

private lemma tfimPeriodicHamiltonian_eq_antiperiodic_of_even {L : ℕ} (hL : 2 ≤ L)
    (hEven : Even L) (g : ℝ) {φ : QubitSpace L} (hpar : tfimParityOp L φ = φ) :
    tfimPeriodicHamiltonian L g φ =
      (∑ n : Fin (L / 2),
        bogoliubovModeHamiltonian (antiperiodicMomentum L ⟨n.1, by omega⟩) g
          (antiperiodicAnnihilateOp L ⟨n.1, by omega⟩)
          (antiperiodicAnnihilateOp L (antiperiodicPartner ⟨n.1, by omega⟩))
          (antiperiodicCreateOp L ⟨n.1, by omega⟩)
          (antiperiodicCreateOp L (antiperiodicPartner ⟨n.1, by omega⟩))) φ := by
  have hblock := congrArg (fun T : QubitSpace L →ₗ[ℂ] QubitSpace L ↦ T φ)
    (sum_antiperiodic_fermion_hamiltonian_eq hL hEven g)
  have hrhs :
      (∑ n : Fin (L / 2),
        bogoliubovModeHamiltonian (antiperiodicMomentum L ⟨n.1, by omega⟩) g
          (antiperiodicAnnihilateOp L ⟨n.1, by omega⟩)
          (antiperiodicAnnihilateOp L (antiperiodicPartner ⟨n.1, by omega⟩))
          (antiperiodicCreateOp L ⟨n.1, by omega⟩)
          (antiperiodicCreateOp L (antiperiodicPartner ⟨n.1, by omega⟩))) φ =
      (-(∑ j : Fin L, antiperiodicBondSign j •
          ((diracCreateOp j - diracAnnihilateOp j) ∘ₗ
            (diracCreateOp ⟨(j.1 + 1) % L, Nat.mod_lt _ j.pos⟩ +
              diracAnnihilateOp ⟨(j.1 + 1) % L, Nat.mod_lt _ j.pos⟩))) -
        (g : ℂ) • ∑ j : Fin L,
          ((2 : ℂ) • (diracCreateOp j ∘ₗ diracAnnihilateOp j) - LinearMap.id)) φ := by
    simpa only [bogoliubovModeHamiltonian_def] using hblock.symm
  rw [hrhs, tfimPeriodicHamiltonian_apply, LinearMap.sub_apply, LinearMap.neg_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hferm :
        (diracCreateOp j - diracAnnihilateOp j) ∘ₗ
          (diracCreateOp (tfimNextSite j) + diracAnnihilateOp (tfimNextSite j)) =
        Complex.I • (majoranaBOp j ∘ₗ majoranaAOp (tfimNextSite j)) := by
      rw [diracCreateOp_sub_diracAnnihilateOp, diracCreateOp_add_diracAnnihilateOp,
        LinearMap.smul_comp]
    have hnext : (⟨(j.1 + 1) % L, Nat.mod_lt _ j.pos⟩ : Fin L) = tfimNextSite j := rfl
    rw [LinearMap.smul_apply, hnext, hferm, LinearMap.smul_apply, LinearMap.comp_apply, smul_smul]
    by_cases hj : j.1 + 1 < L
    · have hval : (tfimNextSite j).1 = j.1 + 1 := by simp [tfimNextSite_def, Nat.mod_eq_of_lt hj]
      simpa [antiperiodicBondSign_def, hj] using
        congrArg (fun T : QubitSpace L →ₗ[ℂ] QubitSpace L ↦ T φ)
          (pauliXOp_comp_pauliXOp_of_succ hval)
    · have hjEq : j = ⟨L - 1, by omega⟩ := by ext; dsimp; have := j.2; omega
      have hnext0 : tfimNextSite j = ⟨0, by omega⟩ := by
        ext; simp only [tfimNextSite_def, hjEq]
        rw [show L - 1 + 1 = L by omega, Nat.mod_self]
      have hXX := congrArg (fun T : QubitSpace L →ₗ[ℂ] QubitSpace L ↦ T φ)
        (pauliXOp_last_comp_zero_eq hL hEven)
      have hSφ : jordanWignerStringOp L φ = φ := by
        rw [← tfimParityOp_eq_jordanWignerStringOp]; exact hpar
      have hsign : antiperiodicBondSign j = -1 := by simp [antiperiodicBondSign_def, hj]
      rw [hsign, hnext0]
      simpa only [← hjEq, neg_one_mul, LinearMap.comp_apply, LinearMap.smul_apply, hSφ] using hXX
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hZ : pauliZOp j = (2 : ℂ) • (diracCreateOp j ∘ₗ diracAnnihilateOp j) - LinearMap.id := by
      rw [diracCreateOp_comp_diracAnnihilateOp, smul_smul]; norm_num
    exact congrArg (fun T : QubitSpace L →ₗ[ℂ] QubitSpace L ↦ T φ) hZ

private lemma isTwoModeCAR_antiperiodic {L : ℕ} (hL : 2 ≤ L) (hEven : Even L)
    (n : Fin (L / 2)) :
    IsTwoModeCAR
      (antiperiodicAnnihilateOp L ⟨n.1, by omega⟩)
      (antiperiodicAnnihilateOp L (antiperiodicPartner ⟨n.1, by omega⟩))
      (antiperiodicCreateOp L ⟨n.1, by omega⟩)
      (antiperiodicCreateOp L (antiperiodicPartner ⟨n.1, by omega⟩)) := by
  have hLpos : 0 < L := by omega
  set m : Fin L := ⟨n.1, by omega⟩
  have hne : antiperiodicPartner m ≠ m := antiperiodicPartner_ne_self_of_even hEven m
  refine ⟨inner_antiperiodicCreateOp_left m, inner_antiperiodicCreateOp_left _,
    antiperiodicAnnihilateOp_comp_self m, antiperiodicAnnihilateOp_comp_self _,
    antiperiodicCreateOp_comp_self m, antiperiodicCreateOp_comp_self _,
    anticommutatorOp_antiperiodicAnnihilateOp m _,
    anticommutatorOp_antiperiodicCreateOp m _, ?_, ?_, ?_, ?_⟩
  · simp [anticommutatorOp_antiperiodicAnnihilateOp_createOp hLpos, hne.symm]
  · simp [anticommutatorOp_antiperiodicAnnihilateOp_createOp hLpos, hne]
  · simp [anticommutatorOp_antiperiodicAnnihilateOp_createOp hLpos]
  · simp [anticommutatorOp_antiperiodicAnnihilateOp_createOp hLpos]

private lemma tfimEvenGroundEnergy_eq_sum_bogoliubov {L : ℕ} (hEven : Even L) (g : ℝ) :
    tfimEvenGroundEnergy L g =
      ∑ n : Fin (L / 2),
        (-2 * bogoliubovDispersion (antiperiodicMomentum L ⟨n.1, by omega⟩) g) := by
  rw [tfimEvenGroundEnergy_def, ← Finset.mul_sum, ← sum_sqrt_antiperiodicMomentum_cos_symm hEven g]
  simp only [bogoliubovDispersion_def]

private lemma comm_of_anticomm_pair {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A B C : V →ₗ[ℂ] V} (hAB : anticommutatorOp A B = 0) (hAC : anticommutatorOp A C = 0) :
    A ∘ₗ (B ∘ₗ C) = (B ∘ₗ C) ∘ₗ A := by
  have h1 : A ∘ₗ B = -(B ∘ₗ A) :=
    eq_neg_of_add_eq_zero_left (by simpa [anticommutatorOp_def] using hAB)
  have h2 : A ∘ₗ C = -(C ∘ₗ A) :=
    eq_neg_of_add_eq_zero_left (by simpa [anticommutatorOp_def] using hAC)
  rw [← LinearMap.comp_assoc, h1, LinearMap.neg_comp, LinearMap.comp_assoc, h2,
    LinearMap.comp_neg, neg_neg, LinearMap.comp_assoc]

private lemma comm_bogoliubovPairOp_of_comm_prod {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {A B C : H →ₗ[ℂ] H} (h : A ∘ₗ (B ∘ₗ C) = (B ∘ₗ C) ∘ₗ A) (u v : ℝ) :
    A ∘ₗ bogoliubovPairOp u v B C = bogoliubovPairOp u v B C ∘ₗ A := by
  rw [bogoliubovPairOp_def, LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_smul,
    LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_id,
    LinearMap.id_comp, h]

private lemma mode_pair_disjoint {L : ℕ} (hEven : Even L) {n n' : Fin (L / 2)} (hne : n ≠ n') :
    let m : Fin L := ⟨n.1, by omega⟩
    let m' : Fin L := ⟨n'.1, by omega⟩
    m ≠ m' ∧ m ≠ antiperiodicPartner m' ∧
      antiperiodicPartner m ≠ m' ∧ antiperiodicPartner m ≠ antiperiodicPartner m' := by
  rcases hEven with ⟨k, rfl⟩; have hn := n.2; have hn' := n'.2
  have hval : n.1 ≠ n'.1 := fun h ↦ hne (Fin.ext h)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;>
    have hv := congrArg Fin.val h <;> simp only [antiperiodicPartner_def] at hv <;> omega

private lemma antiperiodicAnnihilateOp_comm_pairOp {L : ℕ} (hL : 2 ≤ L)
    {a : Fin L} {n : Fin (L / 2)}
    (ha1 : a ≠ ⟨n.1, by omega⟩) (ha2 : a ≠ antiperiodicPartner ⟨n.1, by omega⟩) (u v : ℝ) :
    antiperiodicAnnihilateOp L a ∘ₗ
        bogoliubovPairOp u v (antiperiodicCreateOp L ⟨n.1, by omega⟩)
          (antiperiodicCreateOp L (antiperiodicPartner ⟨n.1, by omega⟩)) =
      bogoliubovPairOp u v (antiperiodicCreateOp L ⟨n.1, by omega⟩)
          (antiperiodicCreateOp L (antiperiodicPartner ⟨n.1, by omega⟩)) ∘ₗ
        antiperiodicAnnihilateOp L a := by
  have hLpos : 0 < L := by omega
  refine comm_bogoliubovPairOp_of_comm_prod (comm_of_anticomm_pair ?_ ?_) u v
  · simp [anticommutatorOp_antiperiodicAnnihilateOp_createOp hLpos, ha1]
  · simp [anticommutatorOp_antiperiodicAnnihilateOp_createOp hLpos, ha2]

private lemma bogoliubovModeHamiltonian_comm_pairOp {L : ℕ} (hL : 2 ≤ L) (hEven : Even L)
    (g : ℝ) {n n' : Fin (L / 2)} (hne : n ≠ n') (u v : ℝ) :
    bogoliubovModeHamiltonian (antiperiodicMomentum L ⟨n.1, by omega⟩) g
        (antiperiodicAnnihilateOp L ⟨n.1, by omega⟩)
        (antiperiodicAnnihilateOp L (antiperiodicPartner ⟨n.1, by omega⟩))
        (antiperiodicCreateOp L ⟨n.1, by omega⟩)
        (antiperiodicCreateOp L (antiperiodicPartner ⟨n.1, by omega⟩)) ∘ₗ
      bogoliubovPairOp u v (antiperiodicCreateOp L ⟨n'.1, by omega⟩)
        (antiperiodicCreateOp L (antiperiodicPartner ⟨n'.1, by omega⟩)) =
    bogoliubovPairOp u v (antiperiodicCreateOp L ⟨n'.1, by omega⟩)
        (antiperiodicCreateOp L (antiperiodicPartner ⟨n'.1, by omega⟩)) ∘ₗ
      bogoliubovModeHamiltonian (antiperiodicMomentum L ⟨n.1, by omega⟩) g
        (antiperiodicAnnihilateOp L ⟨n.1, by omega⟩)
        (antiperiodicAnnihilateOp L (antiperiodicPartner ⟨n.1, by omega⟩))
        (antiperiodicCreateOp L ⟨n.1, by omega⟩)
        (antiperiodicCreateOp L (antiperiodicPartner ⟨n.1, by omega⟩)) := by
  obtain ⟨h1, h2, h3, h4⟩ := mode_pair_disjoint hEven hne
  set P := bogoliubovPairOp u v (antiperiodicCreateOp L ⟨n'.1, by omega⟩)
    (antiperiodicCreateOp L (antiperiodicPartner ⟨n'.1, by omega⟩))
  have ha1 := antiperiodicAnnihilateOp_comm_pairOp hL h1 h2 u v
  have ha2 := antiperiodicAnnihilateOp_comm_pairOp hL h3 h4 u v
  have hc : ∀ a : Fin L, antiperiodicCreateOp L a ∘ₗ P = P ∘ₗ antiperiodicCreateOp L a := fun a ↦
    comm_bogoliubovPairOp_of_comm_prod (comm_of_anticomm_pair
      (anticommutatorOp_antiperiodicCreateOp a _) (anticommutatorOp_antiperiodicCreateOp a _)) u v
  have hcomp : ∀ {A B : QubitSpace L →ₗ[ℂ] QubitSpace L},
      A ∘ₗ P = P ∘ₗ A → B ∘ₗ P = P ∘ₗ B → (A ∘ₗ B) ∘ₗ P = P ∘ₗ (A ∘ₗ B) := fun hA hB ↦ by
    rw [LinearMap.comp_assoc, hB, ← LinearMap.comp_assoc, hA, LinearMap.comp_assoc]
  rw [bogoliubovModeHamiltonian_def]
  simp only [LinearMap.add_comp, LinearMap.comp_add, LinearMap.sub_comp, LinearMap.comp_sub,
    LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id,
    hcomp (hc _) ha1, hcomp (hc _) ha2, hcomp (hc _) (hc _), hcomp ha2 ha1]

private lemma tfimShiftOp_comp_pauliYOp {L : ℕ} (j : Fin L) :
    pauliYOp (tfimNextSite j) ∘ₗ tfimShiftOp L = tfimShiftOp L ∘ₗ pauliYOp j := by
  have hY : ∀ k : Fin L, pauliYOp k = (-Complex.I) • (pauliZOp k ∘ₗ pauliXOp k) := fun k ↦ by
    rw [pauliZOp_comp_pauliXOp_same, smul_smul]; norm_num
  rw [hY (tfimNextSite j), hY j, LinearMap.smul_comp, LinearMap.comp_smul]
  congr 1; rw [LinearMap.comp_assoc, tfimShiftOp_comp_pauliXOp, ← LinearMap.comp_assoc,
    tfimShiftOp_comp_pauliZOp, LinearMap.comp_assoc]

private lemma tfimShiftOp_comp_jordanWignerStringOp {L : ℕ} (hL : 0 < L) (j : Fin L) :
    tfimShiftOp L ∘ₗ jordanWignerStringOp j.1 =
      (pauliZOp ⟨0, hL⟩ ∘ₗ jordanWignerStringOp (j.1 + 1)) ∘ₗ tfimShiftOp L := by
  ext ψ x
  simp only [LinearMap.comp_apply, tfimShiftOp_apply, jordanWignerStringOp_apply, pauliZOp_apply,
    tfimShiftConfigEquiv_symm_apply]
  rw [← mul_assoc]; congr 1
  have h0mem : (⟨0, hL⟩ : Fin L) ∈ Finset.univ.filter (fun i : Fin L ↦ i.1 < j.1 + 1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Nat.zero_lt_succ _
  rw [← Finset.mul_prod_erase _ _ h0mem, ← mul_assoc, ← Complex.ofReal_mul,
    show bitSpin (x ⟨0, hL⟩) * bitSpin (x ⟨0, hL⟩) = 1 from bitSpin_mul_self _,
    Complex.ofReal_one, one_mul]
  refine Finset.prod_bij (fun i _ ↦ tfimNextSite i) ?_ (fun _ _ _ _ h ↦ tfimNextSite_injective h)
    ?_ (fun _ _ ↦ rfl)
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hlt : i.1 + 1 < L := by have := j.2; omega
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Fin.ext_iff,
      tfimNextSite_def, Nat.mod_eq_of_lt hlt]; omega
  · intro k hk; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      Fin.ext_iff] at hk
    refine ⟨⟨k.1 - 1, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
      by ext; simp only [tfimNextSite_def]; rw [show k.1 - 1 + 1 = k.1 by omega,
        Nat.mod_eq_of_lt k.2]⟩

private lemma tfimShiftOp_comp_diracCreateOp_lt {L : ℕ} (hL : 0 < L) {j : Fin L}
    (hj : j.1 + 1 < L) :
    tfimShiftOp L ∘ₗ diracCreateOp j =
      -((pauliZOp ⟨0, hL⟩ ∘ₗ diracCreateOp (tfimNextSite j)) ∘ₗ tfimShiftOp L) := by
  have hval : (tfimNextSite j).1 = j.1 + 1 := by simp [tfimNextSite_def, Nat.mod_eq_of_lt hj]
  have hM : ∀ (P : Fin L → QubitSpace L →ₗ[ℂ] QubitSpace L),
      P (tfimNextSite j) ∘ₗ tfimShiftOp L = tfimShiftOp L ∘ₗ P j →
      tfimShiftOp L ∘ₗ (((-1 : ℂ) ^ j.1) • (jordanWignerStringOp j.1 ∘ₗ P j)) =
        -((pauliZOp ⟨0, hL⟩ ∘ₗ (((-1 : ℂ) ^ (tfimNextSite j).1) •
          (jordanWignerStringOp (tfimNextSite j).1 ∘ₗ P (tfimNextSite j)))) ∘ₗ
            tfimShiftOp L) := fun P hP ↦ by
    rw [hval, pow_succ]; simp only [LinearMap.comp_smul, LinearMap.smul_comp]
    rw [← LinearMap.comp_assoc, tfimShiftOp_comp_jordanWignerStringOp hL j, LinearMap.comp_assoc,
      LinearMap.comp_assoc, ← hP]
    simp only [LinearMap.comp_assoc, mul_neg, mul_one, neg_smul, neg_neg]
  rw [diracCreateOp_def, diracCreateOp_def, majoranaAOp_def, majoranaAOp_def,
    majoranaBOp_def, majoranaBOp_def]
  simp only [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_add, LinearMap.add_comp,
    hM pauliXOp (tfimShiftOp_comp_pauliXOp j), hM pauliYOp (tfimShiftOp_comp_pauliYOp j), smul_neg]
  rw [← neg_add, smul_neg]

private lemma tfimShiftOp_comp_diracCreateOp_last {L : ℕ} (hL : 2 ≤ L) (hEven : Even L)
    {j : Fin L} (hj : ¬ j.1 + 1 < L) :
    tfimShiftOp L ∘ₗ diracCreateOp j =
      ((pauliZOp ⟨0, by omega⟩ ∘ₗ diracCreateOp (tfimNextSite j)) ∘ₗ jordanWignerStringOp L) ∘ₗ
        tfimShiftOp L := by
  have hLpos : 0 < L := by omega
  have hjval : j.1 + 1 = L := by have := j.2; omega
  have hnext : tfimNextSite j = ⟨0, hLpos⟩ := by
    ext; simp only [tfimNextSite_def, hjval, Nat.mod_self]
  have hodd : ((-1 : ℂ) ^ j.1) = -1 := by
    rcases hEven with ⟨k, rfl⟩
    rw [show j.1 = 2 * (k - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
  have hM : ∀ (P : Fin L → QubitSpace L →ₗ[ℂ] QubitSpace L),
      P (tfimNextSite j) ∘ₗ tfimShiftOp L = tfimShiftOp L ∘ₗ P j →
      jordanWignerStringOp L ∘ₗ P ⟨0, hLpos⟩ = -(P ⟨0, hLpos⟩ ∘ₗ jordanWignerStringOp L) →
      tfimShiftOp L ∘ₗ (((-1 : ℂ) ^ j.1) • (jordanWignerStringOp j.1 ∘ₗ P j)) =
        ((pauliZOp ⟨0, hLpos⟩ ∘ₗ (((-1 : ℂ) ^ (tfimNextSite j).1) •
          (jordanWignerStringOp (tfimNextSite j).1 ∘ₗ P (tfimNextSite j)))) ∘ₗ
            jordanWignerStringOp L) ∘ₗ tfimShiftOp L := fun P hP hSP ↦ by
    rw [hodd, neg_one_smul, LinearMap.comp_neg, ← LinearMap.comp_assoc,
      tfimShiftOp_comp_jordanWignerStringOp hLpos j, hjval, LinearMap.comp_assoc,
      LinearMap.comp_assoc, ← hP, hnext, pow_zero, one_smul, jordanWignerStringOp_zero,
      LinearMap.id_comp, ← LinearMap.comp_assoc (f := tfimShiftOp L), hSP]
    simp only [LinearMap.comp_neg, LinearMap.neg_comp, neg_neg, LinearMap.comp_assoc]
  rw [diracCreateOp_def, diracCreateOp_def, majoranaAOp_def, majoranaAOp_def,
    majoranaBOp_def, majoranaBOp_def]
  simp only [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_add, LinearMap.add_comp,
    hM pauliXOp (tfimShiftOp_comp_pauliXOp j) (jordanWignerStringOp_comp_pauliXOp_of_lt hLpos),
    hM pauliYOp (tfimShiftOp_comp_pauliYOp j) (jordanWignerStringOp_comp_pauliYOp_of_lt hLpos)]

private lemma pauliZOp_zero_comp_diracCreateOp_of_ne {L : ℕ} (hL : 0 < L) {k : Fin L}
    (hk : k ≠ ⟨0, hL⟩) :
    pauliZOp ⟨0, hL⟩ ∘ₗ diracCreateOp k = diracCreateOp k ∘ₗ pauliZOp ⟨0, hL⟩ := by
  have hZX := (commutatorOp_eq_zero_iff _ _).mp (commutatorOp_pauliZOp_pauliXOp_of_ne hk.symm)
  have hZY := ((commutatorOp_eq_zero_iff _ _).mp (commutatorOp_pauliYOp_pauliZOp_of_ne hk)).symm
  have hZS := (jordanWignerStringOp_comp_pauliZOp k.1 ⟨0, hL⟩).symm
  have hM : ∀ {P : QubitSpace L →ₗ[ℂ] QubitSpace L},
      pauliZOp ⟨0, hL⟩ ∘ₗ P = P ∘ₗ pauliZOp ⟨0, hL⟩ →
      pauliZOp ⟨0, hL⟩ ∘ₗ (((-1 : ℂ) ^ k.1) • (jordanWignerStringOp k.1 ∘ₗ P)) =
        (((-1 : ℂ) ^ k.1) • (jordanWignerStringOp k.1 ∘ₗ P)) ∘ₗ pauliZOp ⟨0, hL⟩ := fun hP ↦ by
    rw [LinearMap.comp_smul, LinearMap.smul_comp]; congr 1
    rw [← LinearMap.comp_assoc, hZS, LinearMap.comp_assoc, hP, LinearMap.comp_assoc]
  rw [diracCreateOp_def, majoranaAOp_def, majoranaBOp_def]
  simp only [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_add, LinearMap.add_comp,
    hM hZX, hM hZY]

private lemma pauliZOp_zero_comp_diracCreateOp_zero {L : ℕ} (hL : 0 < L) :
    pauliZOp ⟨0, hL⟩ ∘ₗ diracCreateOp ⟨0, hL⟩ = -(diracCreateOp ⟨0, hL⟩ ∘ₗ pauliZOp ⟨0, hL⟩) := by
  have hZX : pauliZOp ⟨0, hL⟩ ∘ₗ pauliXOp ⟨0, hL⟩ = -(pauliXOp ⟨0, hL⟩ ∘ₗ pauliZOp ⟨0, hL⟩) :=
    eq_neg_of_add_eq_zero_left
      (by simpa [anticommutatorOp_def] using anticommutatorOp_pauliZOp_pauliXOp_same ⟨0, hL⟩)
  have hZY : pauliZOp ⟨0, hL⟩ ∘ₗ pauliYOp ⟨0, hL⟩ = -(pauliYOp ⟨0, hL⟩ ∘ₗ pauliZOp ⟨0, hL⟩) :=
    eq_neg_of_add_eq_zero_right
      (by simpa [anticommutatorOp_def] using anticommutatorOp_pauliYOp_pauliZOp_same ⟨0, hL⟩)
  rw [diracCreateOp_def, majoranaAOp_def, majoranaBOp_def]
  simp only [pow_zero, one_smul, jordanWignerStringOp_zero, LinearMap.id_comp,
    LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.comp_add, LinearMap.add_comp,
    hZX, hZY, smul_neg]
  rw [← neg_add, smul_neg]

private lemma tfimShiftOp_diracCreateOp_pair {L : ℕ} (hL : 2 ≤ L) (hEven : Even L)
    (j l : Fin L) {φ : QubitSpace L} (hpar : tfimParityOp L φ = φ) :
    tfimShiftOp L (diracCreateOp j (diracCreateOp l φ)) =
      (antiperiodicBondSign j * antiperiodicBondSign l) •
        diracCreateOp (tfimNextSite j) (diracCreateOp (tfimNextSite l) (tfimShiftOp L φ)) := by
  have hLpos : 0 < L := by omega
  have hST : jordanWignerStringOp L (tfimShiftOp L φ) = tfimShiftOp L φ := by
    rw [← tfimParityOp_eq_jordanWignerStringOp]
    simpa [LinearMap.comp_apply, hpar] using
      LinearMap.congr_fun (tfimShiftOp_commute_parity L) φ
  have hZ2 := pauliZOp_apply_pauliZOp (⟨0, hLpos⟩ : Fin L)
  by_cases hj : j.1 + 1 < L <;> by_cases hl : l.1 + 1 < L
  · have hne : tfimNextSite j ≠ ⟨0, hLpos⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; simp [tfimNextSite_def, Nat.mod_eq_of_lt hj] at hv
    have h1 := LinearMap.congr_fun (tfimShiftOp_comp_diracCreateOp_lt hLpos hj) (diracCreateOp l φ)
    have h2 := LinearMap.congr_fun (tfimShiftOp_comp_diracCreateOp_lt hLpos hl) φ
    have hZ := LinearMap.congr_fun (pauliZOp_zero_comp_diracCreateOp_of_ne hLpos hne).symm
      (diracCreateOp (tfimNextSite l) (tfimShiftOp L φ))
    simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h1 h2 hZ
    rw [h1, h2, map_neg, map_neg, neg_neg, hZ, hZ2]
    simp only [antiperiodicBondSign_def, hj, hl, ↓reduceIte, mul_one, one_smul]
  · have hne : tfimNextSite j ≠ ⟨0, hLpos⟩ := fun h ↦ by
      have hv := congrArg Fin.val h; simp [tfimNextSite_def, Nat.mod_eq_of_lt hj] at hv
    have h1 := LinearMap.congr_fun (tfimShiftOp_comp_diracCreateOp_lt hLpos hj) (diracCreateOp l φ)
    have h2 := LinearMap.congr_fun (tfimShiftOp_comp_diracCreateOp_last hL hEven hl) φ
    have hZ := LinearMap.congr_fun (pauliZOp_zero_comp_diracCreateOp_of_ne hLpos hne).symm
      (diracCreateOp (tfimNextSite l) (tfimShiftOp L φ))
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, hST] at h1 h2 hZ
    rw [h1, h2, hZ, hZ2]
    simp only [antiperiodicBondSign_def, hj, hl, ↓reduceIte, one_mul, neg_one_smul]
  · have hnextj : tfimNextSite j = ⟨0, hLpos⟩ := by
      ext; simp only [tfimNextSite_def]; rw [show j.1 + 1 = L by omega, Nat.mod_self]
    have h1 := LinearMap.congr_fun (tfimShiftOp_comp_diracCreateOp_last hL hEven hj)
      (diracCreateOp l φ)
    have h2 := LinearMap.congr_fun (tfimShiftOp_comp_diracCreateOp_lt hLpos hl) φ
    have hSZ := LinearMap.congr_fun (jordanWignerStringOp_comp_pauliZOp L ⟨0, hLpos⟩)
      (diracCreateOp (tfimNextSite l) (tfimShiftOp L φ))
    have hSc := LinearMap.congr_fun (jordanWignerStringOp_comp_diracCreateOp (tfimNextSite l))
      (tfimShiftOp L φ)
    have hcomm := LinearMap.congr_fun (pauliZOp_zero_comp_diracCreateOp_zero hLpos)
      (diracCreateOp (tfimNextSite l) (tfimShiftOp L φ))
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, hST] at h1 h2 hSZ hSc hcomm
    have hZ0' : diracCreateOp ⟨0, hLpos⟩ (pauliZOp ⟨0, hLpos⟩
        (diracCreateOp (tfimNextSite l) (tfimShiftOp L φ))) =
        -(pauliZOp ⟨0, hLpos⟩ (diracCreateOp ⟨0, hLpos⟩
          (diracCreateOp (tfimNextSite l) (tfimShiftOp L φ)))) := by rw [hcomm, neg_neg]
    rw [h1, h2, map_neg, hSZ, hSc, map_neg, map_neg, map_neg, map_neg, map_neg, neg_neg, hnextj,
      hZ0', map_neg, hZ2]
    simp only [antiperiodicBondSign_def, hj, hl, ↓reduceIte, neg_mul, one_mul, neg_one_smul]
  · have hjl : j = l := by ext; omega
    subst hjl
    have h0a := LinearMap.congr_fun (diracCreateOp_comp_self j) φ
    have h0b := LinearMap.congr_fun (diracCreateOp_comp_self (tfimNextSite j)) (tfimShiftOp L φ)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0a h0b
    rw [h0a, h0b, map_zero, smul_zero]

private lemma tfimShiftOp_antiperiodicCreateOp_partner {L : ℕ} (hL : 2 ≤ L) (hEven : Even L)
    (m : Fin L) {φ : QubitSpace L} (hpar : tfimParityOp L φ = φ) :
    tfimShiftOp L (antiperiodicCreateOp L m
        (antiperiodicCreateOp L (antiperiodicPartner m) φ)) =
      antiperiodicCreateOp L m
        (antiperiodicCreateOp L (antiperiodicPartner m) (tfimShiftOp L φ)) := by
  set mp := antiperiodicPartner m
  have hexp : ∀ (a j : Fin L),
      antiperiodicBondSign j *
          Complex.exp (Complex.I * (antiperiodicMomentum L a : ℂ) * (j.1 : ℂ)) =
        Complex.exp (-Complex.I * (antiperiodicMomentum L a : ℂ)) *
          Complex.exp (Complex.I * (antiperiodicMomentum L a : ℂ) * ((tfimNextSite j).1 : ℂ)) := by
    intro a j
    have hs2 : antiperiodicBondSign j * antiperiodicBondSign j = 1 := by
      rw [antiperiodicBondSign_def]; split_ifs <;> norm_num
    have hshift : antiperiodicBondSign j *
        Complex.exp (Complex.I * (antiperiodicMomentum L a : ℂ) * ((tfimNextSite j).1 : ℂ)) =
        Complex.exp (Complex.I * (antiperiodicMomentum L a : ℂ)) *
          Complex.exp (Complex.I * (antiperiodicMomentum L a : ℂ) * (j.1 : ℂ)) :=
      antiperiodicBondSign_mul_exp a j
    have heinv : Complex.exp (-Complex.I * (antiperiodicMomentum L a : ℂ)) *
        Complex.exp (Complex.I * (antiperiodicMomentum L a : ℂ)) = 1 := by
      rw [← Complex.exp_add]; simp
    calc
      antiperiodicBondSign j * Complex.exp (Complex.I * (antiperiodicMomentum L a : ℂ) * (j.1 : ℂ))
          = Complex.exp (-Complex.I * (antiperiodicMomentum L a : ℂ)) *
              (antiperiodicBondSign j *
                (Complex.exp (Complex.I * (antiperiodicMomentum L a : ℂ)) *
                  Complex.exp (Complex.I * (antiperiodicMomentum L a : ℂ) * (j.1 : ℂ)))) := by
            linear_combination
              -antiperiodicBondSign j *
                Complex.exp (Complex.I * (antiperiodicMomentum L a : ℂ) * (j.1 : ℂ)) * heinv
      _ = Complex.exp (-Complex.I * (antiperiodicMomentum L a : ℂ)) *
            (antiperiodicBondSign j * (antiperiodicBondSign j *
              Complex.exp (Complex.I * (antiperiodicMomentum L a : ℂ) *
                ((tfimNextSite j).1 : ℂ)))) := by rw [hshift]
      _ = _ := by rw [← mul_assoc (antiperiodicBondSign j), hs2, one_mul]
  have hphase : Complex.exp (-Complex.I * (antiperiodicMomentum L m : ℂ)) *
      Complex.exp (-Complex.I * (antiperiodicMomentum L mp : ℂ)) = 1 := by
    rw [← Complex.exp_add, antiperiodicMomentum_partner,
      show -Complex.I * (antiperiodicMomentum L m : ℂ) +
        -Complex.I * ((2 * Real.pi - antiperiodicMomentum L m : ℝ) : ℂ) =
        -(2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  have hexpand : ∀ ξ : QubitSpace L,
      antiperiodicCreateOp L m (antiperiodicCreateOp L mp ξ) =
        ((Real.sqrt L : ℂ)⁻¹ * (Real.sqrt L : ℂ)⁻¹) •
          ∑ j : Fin L, ∑ l : Fin L,
            (Complex.exp (Complex.I * (antiperiodicMomentum L m : ℂ) * (j.1 : ℂ)) *
              Complex.exp (Complex.I * (antiperiodicMomentum L mp : ℂ) * (l.1 : ℂ))) •
              diracCreateOp j (diracCreateOp l ξ) := fun ξ ↦ by
    simp only [antiperiodicCreateOp_def, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
      map_sum, smul_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by
      congr 1; ring
  rw [hexpand φ, hexpand (tfimShiftOp L φ), map_smul, map_sum]
  congr 1
  simp_rw [map_sum, map_smul, tfimShiftOp_diracCreateOp_pair hL hEven _ _ hpar, smul_smul]
  have hterm : ∀ j l : Fin L,
      Complex.exp (Complex.I * (antiperiodicMomentum L m : ℂ) * (j.1 : ℂ)) *
        Complex.exp (Complex.I * (antiperiodicMomentum L mp : ℂ) * (l.1 : ℂ)) *
        (antiperiodicBondSign j * antiperiodicBondSign l) =
      Complex.exp (Complex.I * (antiperiodicMomentum L m : ℂ) * ((tfimNextSite j).1 : ℂ)) *
        Complex.exp (Complex.I * (antiperiodicMomentum L mp : ℂ) * ((tfimNextSite l).1 : ℂ)) := by
    intro j l
    calc
      _ = (antiperiodicBondSign j *
              Complex.exp (Complex.I * (antiperiodicMomentum L m : ℂ) * (j.1 : ℂ))) *
            (antiperiodicBondSign l *
              Complex.exp (Complex.I * (antiperiodicMomentum L mp : ℂ) * (l.1 : ℂ))) := by ring
      _ = (Complex.exp (-Complex.I * (antiperiodicMomentum L m : ℂ)) *
              Complex.exp (-Complex.I * (antiperiodicMomentum L mp : ℂ))) *
            (Complex.exp (Complex.I * (antiperiodicMomentum L m : ℂ) * ((tfimNextSite j).1 : ℂ)) *
              Complex.exp (Complex.I * (antiperiodicMomentum L mp : ℂ) *
                ((tfimNextSite l).1 : ℂ))) := by rw [hexp m j, hexp mp l]; ring
      _ = _ := by rw [hphase, one_mul]
  simp_rw [hterm]
  exact Fintype.sum_equiv (tfimShiftSiteEquiv L) _ _ fun _ ↦
    Fintype.sum_equiv (tfimShiftSiteEquiv L) _ _ fun _ ↦ rfl

private noncomputable def bcsPairOp (L : ℕ) (_hEven : Even L) (g : ℝ) (n : Fin (L / 2)) :
    QubitSpace L →ₗ[ℂ] QubitSpace L :=
  let m : Fin L := ⟨n.1, by omega⟩
  let k := antiperiodicMomentum L m
  bogoliubovPairOp (bogoliubovU k g) (bogoliubovV k g)
    (antiperiodicCreateOp L m) (antiperiodicCreateOp L (antiperiodicPartner m))

private noncomputable def bcsListState (L : ℕ) (hEven : Even L) (g : ℝ) :
    List (Fin (L / 2)) → QubitSpace L
  | [] => ket (fun _ : Fin L ↦ true)
  | n :: l => bcsPairOp L hEven g n (bcsListState L hEven g l)

private lemma differentiable_bcsListState (L : ℕ) (hEven : Even L) (l : List (Fin (L / 2))) :
    Differentiable ℝ (fun g ↦ bcsListState L hEven g l) := by
  induction l with
  | nil => exact differentiable_const _
  | cons n l ih =>
    intro g
    have hk := sin_antiperiodicMomentum_pos hEven n
    set m : Fin L := ⟨n.1, by omega⟩
    set k := antiperiodicMomentum L m
    have hfun : (fun t ↦ bcsListState L hEven t (n :: l)) =
        (fun t ↦ (bogoliubovU k t : ℂ) • bcsListState L hEven t l -
          (Complex.I * (bogoliubovV k t : ℂ)) •
            antiperiodicCreateOp L m (antiperiodicCreateOp L (antiperiodicPartner m)
              (bcsListState L hEven t l))) := funext fun t ↦ by
      simp only [bcsListState, bcsPairOp, bogoliubovPairOp_apply]; rfl
    rw [hfun]
    have hu : DifferentiableAt ℝ (fun t ↦ (bogoliubovU k t : ℂ)) g :=
      Complex.ofRealCLM.differentiableAt.comp g (differentiable_bogoliubovU hk g)
    have hv : DifferentiableAt ℝ (fun t ↦ Complex.I * (bogoliubovV k t : ℂ)) g :=
      (differentiableAt_const _).mul
        (Complex.ofRealCLM.differentiableAt.comp g (differentiable_bogoliubovV hk g))
    have hD : DifferentiableAt ℝ
        (fun t ↦ antiperiodicCreateOp L m (antiperiodicCreateOp L (antiperiodicPartner m)
          (bcsListState L hEven t l))) g :=
      (((antiperiodicCreateOp L m ∘ₗ
          antiperiodicCreateOp L (antiperiodicPartner m)).toContinuousLinearMap.restrictScalars
            ℝ).differentiableAt).comp g (ih g)
    exact (hu.smul (ih g)).sub (hv.smul hD)

private lemma tfimParityOp_bcsListState {L : ℕ} (hEven : Even L) (g : ℝ)
    (l : List (Fin (L / 2))) :
    tfimParityOp L (bcsListState L hEven g l) = bcsListState L hEven g l := by
  induction l with
  | nil => exact tfimParityOp_ket_true hEven
  | cons n l ih =>
    simp only [bcsListState, bcsPairOp]
    have hcomm : tfimParityOp L ∘ₗ
        bogoliubovPairOp (bogoliubovU (antiperiodicMomentum L ⟨n.1, by omega⟩) g)
          (bogoliubovV (antiperiodicMomentum L ⟨n.1, by omega⟩) g)
          (antiperiodicCreateOp L ⟨n.1, by omega⟩)
          (antiperiodicCreateOp L (antiperiodicPartner ⟨n.1, by omega⟩)) =
        bogoliubovPairOp (bogoliubovU (antiperiodicMomentum L ⟨n.1, by omega⟩) g)
          (bogoliubovV (antiperiodicMomentum L ⟨n.1, by omega⟩) g)
          (antiperiodicCreateOp L ⟨n.1, by omega⟩)
          (antiperiodicCreateOp L (antiperiodicPartner ⟨n.1, by omega⟩)) ∘ₗ
        tfimParityOp L := by
      rw [tfimParityOp_eq_jordanWignerStringOp]
      exact comm_bogoliubovPairOp_of_comm_prod
        (jordanWignerStringOp_comm_antiperiodicCreateOp_pair _ _) _ _
    simpa [LinearMap.comp_apply, ih] using LinearMap.congr_fun hcomm (bcsListState L hEven g l)

private lemma tfimShiftOp_bcsListState {L : ℕ} (hL : 2 ≤ L) (hEven : Even L) (g : ℝ)
    (l : List (Fin (L / 2))) :
    tfimShiftOp L (bcsListState L hEven g l) = bcsListState L hEven g l := by
  induction l with
  | nil => exact tfimShiftOp_ket_true L
  | cons n l ih =>
    simp only [bcsListState, bcsPairOp, bogoliubovPairOp_apply, map_sub, map_smul]
    rw [ih, tfimShiftOp_antiperiodicCreateOp_partner hL hEven _
      (tfimParityOp_bcsListState hEven g l), ih]

private lemma antiperiodicAnnihilateOp_bcsListState_of_not_mem {L : ℕ} (hL : 2 ≤ L)
    (hEven : Even L) (g : ℝ) (l : List (Fin (L / 2))) {n : Fin (L / 2)} (hn : n ∉ l) :
    antiperiodicAnnihilateOp L ⟨n.1, by omega⟩ (bcsListState L hEven g l) = 0 ∧
      antiperiodicAnnihilateOp L (antiperiodicPartner ⟨n.1, by omega⟩)
        (bcsListState L hEven g l) = 0 := by
  induction l with
  | nil =>
    exact ⟨antiperiodicAnnihilateOp_ket_true _, antiperiodicAnnihilateOp_ket_true _⟩
  | cons n₀ l ih =>
    have hne : n ≠ n₀ := fun h ↦ hn (by simp [h])
    obtain ⟨ih1, ih2⟩ := ih (fun h ↦ hn (by simp [h]))
    obtain ⟨h1, h2, h3, h4⟩ := mode_pair_disjoint hEven hne
    set k₀ := antiperiodicMomentum L ⟨n₀.1, by omega⟩
    have hc1 := LinearMap.congr_fun
      (antiperiodicAnnihilateOp_comm_pairOp hL h1 h2 (bogoliubovU k₀ g) (bogoliubovV k₀ g))
      (bcsListState L hEven g l)
    have hc2 := LinearMap.congr_fun
      (antiperiodicAnnihilateOp_comm_pairOp hL h3 h4 (bogoliubovU k₀ g) (bogoliubovV k₀ g))
      (bcsListState L hEven g l)
    simp only [bcsListState, bcsPairOp, LinearMap.comp_apply] at hc1 hc2 ⊢
    exact ⟨by rw [hc1, ih1, map_zero], by rw [hc2, ih2, map_zero]⟩

private lemma norm_bcsListState {L : ℕ} (hL : 2 ≤ L) (hEven : Even L) (g : ℝ)
    {l : List (Fin (L / 2))} (hl : l.Nodup) :
    ‖bcsListState L hEven g l‖ = 1 := by
  induction l with
  | nil => exact norm_ket _
  | cons n l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨hP, hM⟩ := antiperiodicAnnihilateOp_bcsListState_of_not_mem hL hEven g l hl.1
    simpa [bcsListState, bcsPairOp, ih hl.2] using
      norm_bogoliubovPairOp (isTwoModeCAR_antiperiodic hL hEven n)
        (bogoliubovU_sq_add_bogoliubovV_sq (sin_antiperiodicMomentum_pos hEven n) g) hP hM

private lemma bogoliubovModeHamiltonian_bcsListState_of_mem {L : ℕ} (hL : 2 ≤ L) (hEven : Even L)
    (g : ℝ) {l : List (Fin (L / 2))} (hl : l.Nodup) {n : Fin (L / 2)} (hn : n ∈ l) :
    bogoliubovModeHamiltonian (antiperiodicMomentum L ⟨n.1, by omega⟩) g
        (antiperiodicAnnihilateOp L ⟨n.1, by omega⟩)
        (antiperiodicAnnihilateOp L (antiperiodicPartner ⟨n.1, by omega⟩))
        (antiperiodicCreateOp L ⟨n.1, by omega⟩)
        (antiperiodicCreateOp L (antiperiodicPartner ⟨n.1, by omega⟩))
        (bcsListState L hEven g l) =
      ((-2 * bogoliubovDispersion (antiperiodicMomentum L ⟨n.1, by omega⟩) g : ℝ) : ℂ) •
        bcsListState L hEven g l := by
  induction l with
  | nil => cases hn
  | cons n₀ l ih =>
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.mp hn with rfl | hmem
    · obtain ⟨hP, hM⟩ := antiperiodicAnnihilateOp_bcsListState_of_not_mem hL hEven g l hl.1
      exact bogoliubovModeHamiltonian_pairOp_eigen (isTwoModeCAR_antiperiodic hL hEven n)
        (sin_antiperiodicMomentum_pos hEven n) g hP hM
    · have hne : n ≠ n₀ := fun h ↦ hl.1 (h ▸ hmem)
      set k₀ := antiperiodicMomentum L ⟨n₀.1, by omega⟩
      have hcomm := LinearMap.congr_fun
        (bogoliubovModeHamiltonian_comm_pairOp hL hEven g hne
          (bogoliubovU k₀ g) (bogoliubovV k₀ g))
        (bcsListState L hEven g l)
      simp only [bcsListState, bcsPairOp, LinearMap.comp_apply] at hcomm ⊢
      rw [hcomm, ih hl.2 hmem, map_smul]

/-- **Pfeuty's exact diagonalization of the periodic TFIM in the even-parity sector** on all of
$\mathbb{R}$ (P. Pfeuty, *The one-dimensional Ising model with a transverse field*, Ann. Phys.
**57** (1970), 79–90; see also E. Lieb, T. Schultz, and D. Mattis, *Two soluble models of an
antiferromagnetic chain*, Ann. Phys. **16** (1961), 407–466): for every even chain length
$L \ge 2$, there exists a globally differentiable branch
$g \mapsto \psi(g) \in \mathrm{QubitSpace}\,L$ on $\mathbb{R}$ such that, for every
$g \in \mathbb{R}$:
1. $\psi(g)$ is normalized ($\|\psi(g)\| = 1$);
2. $\psi(g)$ lies in the even-parity sector ($P_L \psi(g) = \psi(g)$);
3. $\psi(g)$ is translation-invariant ($T_L \psi(g) = \psi(g)$);
4. $\psi(g)$ is an eigenvector of $H_L(g)$ with exact eigenvalue
   $E_{0,L}(g) = -2 \sum_{n=0}^{L/2-1} \sqrt{1 + g^2 - 2g \cos((2n+1)\pi/L)}$, and $E_{0,L}(g)$
   minimizes $\langle \varphi, H_L(g) \varphi \rangle$ over all normalized even-parity states. -/
theorem pfeuty_periodic_tfim_even_ground_state_all {L : ℕ} (hL : 2 ≤ L) (hEven : Even L) :
    ∃ ψ : ℝ → QubitSpace L,
      Differentiable ℝ ψ ∧
      (∀ g : ℝ, IsNormalizedState (ψ g)) ∧
      (∀ g : ℝ, tfimParityOp L (ψ g) = ψ g) ∧
      (∀ g : ℝ, tfimShiftOp L (ψ g) = ψ g) ∧
      (∀ g : ℝ,
        tfimPeriodicHamiltonian L g (ψ g) = (tfimEvenGroundEnergy L g : ℂ) • ψ g ∧
        ∀ φ : QubitSpace L, IsNormalizedState φ → tfimParityOp L φ = φ →
          tfimEvenGroundEnergy L g ≤ expectationValue (tfimPeriodicHamiltonian L g) φ) := by
  let ψ : ℝ → QubitSpace L := fun g ↦ bcsListState L hEven g (List.finRange (L / 2))
  refine ⟨ψ, differentiable_bcsListState L hEven _, ?_, ?_, ?_, ?_⟩
  · intro g
    exact (isNormalizedState_iff (ψ g)).mpr
      (norm_bcsListState hL hEven g (List.nodup_finRange (L / 2)))
  · intro g
    exact tfimParityOp_bcsListState hEven g (List.finRange (L / 2))
  · intro g
    exact tfimShiftOp_bcsListState hL hEven g (List.finRange (L / 2))
  · intro g
    refine ⟨?_, ?_⟩
    · rw [tfimPeriodicHamiltonian_eq_antiperiodic_of_even hL hEven g
        (tfimParityOp_bcsListState hEven g _), LinearMap.sum_apply,
        Finset.sum_congr rfl fun n _ ↦
          bogoliubovModeHamiltonian_bcsListState_of_mem hL hEven g
            (List.nodup_finRange (L / 2)) (List.mem_finRange n),
        ← Finset.sum_smul, ← Complex.ofReal_sum, ← tfimEvenGroundEnergy_eq_sum_bogoliubov hEven g]
    · intro φ hnorm hpar
      rw [tfimEvenGroundEnergy_eq_sum_bogoliubov hEven g, expectationValue_apply,
        tfimPeriodicHamiltonian_eq_antiperiodic_of_even hL hEven g hpar, LinearMap.sum_apply,
        inner_sum, Complex.re_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hge := bogoliubovModeHamiltonian_expectation_ge
        (isTwoModeCAR_antiperiodic hL hEven n) (sin_antiperiodicMomentum_pos hEven n) g φ
      rw [expectationValue_apply, hnorm.norm_sq_eq_one, mul_one] at hge
      exact hge

/-- **Pfeuty's exact diagonalization of the periodic TFIM in the even-parity sector** restricted to
$g \in (0, \infty)$; immediate corollary of `pfeuty_periodic_tfim_even_ground_state_all`. -/
theorem pfeuty_periodic_tfim_even_ground_state :
    ∀ {L : ℕ}, 2 ≤ L → Even L →
      ∃ ψ : ℝ → QubitSpace L,
        DifferentiableOn ℝ ψ (Set.Ioi 0) ∧
        (∀ g : ℝ, 0 < g → IsNormalizedState (ψ g)) ∧
        (∀ g : ℝ, 0 < g → tfimParityOp L (ψ g) = ψ g) ∧
        (∀ g : ℝ, 0 < g → tfimShiftOp L (ψ g) = ψ g) ∧
        (∀ g : ℝ, 0 < g →
          tfimPeriodicHamiltonian L g (ψ g) = (tfimEvenGroundEnergy L g : ℂ) • ψ g ∧
          ∀ φ : QubitSpace L, IsNormalizedState φ → tfimParityOp L φ = φ →
            tfimEvenGroundEnergy L g ≤ expectationValue (tfimPeriodicHamiltonian L g) φ) := by
  intro L hL hEven
  obtain ⟨ψ, hdiff, hnorm, hpar, hshift, heig⟩ :=
    pfeuty_periodic_tfim_even_ground_state_all hL hEven
  exact ⟨ψ, hdiff.differentiableOn, fun g _ ↦ hnorm g, fun g _ ↦ hpar g,
    fun g _ ↦ hshift g, fun g _ ↦ heig g⟩

end PfeutyProof

/-! ### 4. Base-case and sharpness witnesses -/

section Witnesses

private noncomputable def twoSiteAngle (g : ℝ) : ℝ :=
  Real.pi / 4 - Real.arctan g / 2

private noncomputable def twoSiteState (g : ℝ) : QubitSpace 2 :=
  (Real.cos (twoSiteAngle g) : ℂ) • ket (fun _ : Fin 2 ↦ false) +
    (Real.sin (twoSiteAngle g) : ℂ) • ket (fun _ : Fin 2 ↦ true)

private lemma fin2_01_ne_false : (![false, true] : Fin 2 → Bool) ≠ fun _ ↦ false := by decide

private lemma fin2_01_ne_true : (![false, true] : Fin 2 → Bool) ≠ fun _ ↦ true := by decide

private lemma fin2_10_ne_false : (![true, false] : Fin 2 → Bool) ≠ fun _ ↦ false := by decide

private lemma fin2_10_ne_true : (![true, false] : Fin 2 → Bool) ≠ fun _ ↦ true := by decide

private lemma fin2_false_ne_true : (fun _ : Fin 2 ↦ false) ≠ fun _ ↦ true := by decide

private lemma twoSiteState_apply_false (g : ℝ) :
    (twoSiteState g).ofLp (fun _ : Fin 2 ↦ false) = Real.cos (twoSiteAngle g) := by
  simp [twoSiteState, fin2_false_ne_true]

private lemma twoSiteState_apply_true (g : ℝ) :
    (twoSiteState g).ofLp (fun _ : Fin 2 ↦ true) = Real.sin (twoSiteAngle g) := by
  simp [twoSiteState, fin2_false_ne_true.symm]

private lemma twoSiteState_apply_mixed (g : ℝ) {x : Fin 2 → Bool}
    (h0 : x ≠ fun _ ↦ false) (h1 : x ≠ fun _ ↦ true) :
    (twoSiteState g).ofLp x = 0 := by
  simp [twoSiteState, h0, h1]

private lemma fin2_bool_cases (x : Fin 2 → Bool) :
    x = (fun _ ↦ false) ∨ x = (fun _ ↦ true) ∨ x = ![false, true] ∨ x = ![true, false] := by
  cases hx0 : x 0 <;> cases hx1 : x 1
  · left; ext i; fin_cases i <;> simp [hx0, hx1]
  · right; right; left; ext i; fin_cases i <;> simp [hx0, hx1]
  · right; right; right; ext i; fin_cases i <;> simp [hx0, hx1]
  · right; left; ext i; fin_cases i <;> simp [hx0, hx1]

private lemma cos_two_twoSiteAngle (g : ℝ) :
    Real.cos (2 * twoSiteAngle g) = g / Real.sqrt (1 + g ^ 2) := by
  rw [show 2 * twoSiteAngle g = Real.pi / 2 - Real.arctan g by simp [twoSiteAngle]; ring,
    Real.cos_pi_div_two_sub, Real.sin_arctan]

private lemma sin_two_twoSiteAngle (g : ℝ) :
    Real.sin (2 * twoSiteAngle g) = 1 / Real.sqrt (1 + g ^ 2) := by
  rw [show 2 * twoSiteAngle g = Real.pi / 2 - Real.arctan g by simp [twoSiteAngle]; ring,
    Real.sin_pi_div_two_sub, Real.cos_arctan]

private lemma tfimEvenGroundEnergy_two (g : ℝ) :
    tfimEvenGroundEnergy 2 g = -2 * Real.sqrt (1 + g ^ 2) := by
  rw [tfimEvenGroundEnergy_def]
  simp [Finset.range_one]

private def fin2BoolEquiv : (Fin 2 → Bool) ≃ Bool × Bool where
  toFun x := (x 0, x 1)
  invFun p := ![p.1, p.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

private lemma sum_fin2_bool {α : Type*} [AddCommMonoid α] (f : (Fin 2 → Bool) → α) :
    (∑ x : Fin 2 → Bool, f x) =
      f (fun _ ↦ false) + f (fun _ ↦ true) + f ![false, true] + f ![true, false] := by
  have h1 : (∑ x : Fin 2 → Bool, f x) = ∑ p : Bool × Bool, f ![p.1, p.2] := by
    refine Fintype.sum_equiv fin2BoolEquiv f (fun p ↦ f ![p.1, p.2]) fun x ↦ ?_
    exact congrArg f (by ext i; fin_cases i <;> rfl)
  rw [h1, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  have hff : (![false, false] : Fin 2 → Bool) = fun _ ↦ false := by
    ext i; fin_cases i <;> rfl
  have htt : (![true, true] : Fin 2 → Bool) = fun _ ↦ true := by
    ext i; fin_cases i <;> rfl
  rw [hff, htt]
  abel

private lemma cos_twoSiteAngle_pos (g : ℝ) : 0 < Real.cos (twoSiteAngle g) := by
  apply Real.cos_pos_of_mem_Ioo
  have h1 := Real.neg_pi_div_two_lt_arctan g
  have h2 := Real.arctan_lt_pi_div_two g
  simp only [twoSiteAngle]
  constructor <;> linarith

private lemma sin_twoSiteAngle_pos (g : ℝ) : 0 < Real.sin (twoSiteAngle g) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · have h2 := Real.arctan_lt_pi_div_two g
    simp only [twoSiteAngle]; linarith
  · have h1 := Real.neg_pi_div_two_lt_arctan g
    simp only [twoSiteAngle]; linarith [Real.pi_pos]

private lemma twoSite_eigen_eq_left (g : ℝ) :
    -2 * Real.sin (twoSiteAngle g) - 2 * g * Real.cos (twoSiteAngle g) =
      -2 * Real.sqrt (1 + g ^ 2) * Real.cos (twoSiteAngle g) := by
  set θ := twoSiteAngle g
  have hc : 0 < Real.cos θ := cos_twoSiteAngle_pos g
  have hr : 0 < Real.sqrt (1 + g ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcos2 : Real.cos (2 * θ) = g / Real.sqrt (1 + g ^ 2) := cos_two_twoSiteAngle g
  have hsin2 : Real.sin (2 * θ) = 1 / Real.sqrt (1 + g ^ 2) := sin_two_twoSiteAngle g
  have h2c : 2 * Real.cos θ ^ 2 = 1 + Real.cos (2 * θ) := by
    rw [Real.cos_two_mul]; ring
  have h2sc : 2 * Real.sin θ * Real.cos θ = Real.sin (2 * θ) := (Real.sin_two_mul θ).symm
  have hmul : (Real.sin θ + g * Real.cos θ) * (2 * Real.cos θ) =
      (Real.sqrt (1 + g ^ 2) * Real.cos θ) * (2 * Real.cos θ) := by
    have hL : (Real.sin θ + g * Real.cos θ) * (2 * Real.cos θ) =
        2 * Real.sin θ * Real.cos θ + g * (2 * Real.cos θ ^ 2) := by ring
    have hR : (Real.sqrt (1 + g ^ 2) * Real.cos θ) * (2 * Real.cos θ) =
        Real.sqrt (1 + g ^ 2) * (2 * Real.cos θ ^ 2) := by ring
    rw [hL, hR, h2sc, h2c, hsin2, hcos2]
    have hsq : Real.sqrt (1 + g ^ 2) ^ 2 = 1 + g ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [hr.ne']
    nlinarith [hsq]
  have hlin := mul_right_cancel₀ (mul_ne_zero two_ne_zero hc.ne') hmul
  linarith

private lemma twoSite_eigen_eq_right (g : ℝ) :
    -2 * Real.cos (twoSiteAngle g) + 2 * g * Real.sin (twoSiteAngle g) =
      -2 * Real.sqrt (1 + g ^ 2) * Real.sin (twoSiteAngle g) := by
  set θ := twoSiteAngle g
  have hs : 0 < Real.sin θ := sin_twoSiteAngle_pos g
  have hr : 0 < Real.sqrt (1 + g ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hcos2 : Real.cos (2 * θ) = g / Real.sqrt (1 + g ^ 2) := cos_two_twoSiteAngle g
  have hsin2 : Real.sin (2 * θ) = 1 / Real.sqrt (1 + g ^ 2) := sin_two_twoSiteAngle g
  have h2s : 2 * Real.sin θ ^ 2 = 1 - Real.cos (2 * θ) := by
    rw [Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq θ]
  have h2sc : 2 * Real.sin θ * Real.cos θ = Real.sin (2 * θ) := (Real.sin_two_mul θ).symm
  have hmul : (Real.cos θ - g * Real.sin θ) * (2 * Real.sin θ) =
      (Real.sqrt (1 + g ^ 2) * Real.sin θ) * (2 * Real.sin θ) := by
    have hL : (Real.cos θ - g * Real.sin θ) * (2 * Real.sin θ) =
        2 * Real.sin θ * Real.cos θ - g * (2 * Real.sin θ ^ 2) := by ring
    have hR : (Real.sqrt (1 + g ^ 2) * Real.sin θ) * (2 * Real.sin θ) =
        Real.sqrt (1 + g ^ 2) * (2 * Real.sin θ ^ 2) := by ring
    rw [hL, hR, h2sc, h2s, hsin2, hcos2]
    have hsq : Real.sqrt (1 + g ^ 2) ^ 2 = 1 + g ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [hr.ne']
    nlinarith [hsq]
  have hlin := mul_right_cancel₀ (mul_ne_zero two_ne_zero hs.ne') hmul
  linarith

private lemma twoSite_hamiltonian_coord (g : ℝ) (φ : QubitSpace 2) :
    ((tfimPeriodicHamiltonian 2 g φ).ofLp (fun _ : Fin 2 ↦ false) =
      -2 * φ.ofLp (fun _ : Fin 2 ↦ true) - 2 * (g : ℂ) * φ.ofLp (fun _ : Fin 2 ↦ false)) ∧
    ((tfimPeriodicHamiltonian 2 g φ).ofLp (fun _ : Fin 2 ↦ true) =
      -2 * φ.ofLp (fun _ : Fin 2 ↦ false) + 2 * (g : ℂ) * φ.ofLp (fun _ : Fin 2 ↦ true)) ∧
    ((tfimPeriodicHamiltonian 2 g φ).ofLp ![false, true] =
      -2 * φ.ofLp ![true, false]) ∧
    ((tfimPeriodicHamiltonian 2 g φ).ofLp ![true, false] =
      -2 * φ.ofLp ![false, true]) := by
  have hn0 : tfimNextSite (0 : Fin 2) = 1 := by decide
  have hn1 : tfimNextSite (1 : Fin 2) = 0 := by decide
  have hbf0 : ∀ b : Bool,
      bitFlip 1 (bitFlip 0 (fun _ : Fin 2 ↦ b)) = fun _ : Fin 2 ↦ !b := by
    intro b; ext j; fin_cases j <;> simp [bitFlip_eval]
  have hbf1 : ∀ b : Bool,
      bitFlip 0 (bitFlip 1 (fun _ : Fin 2 ↦ b)) = fun _ : Fin 2 ↦ !b := by
    intro b; ext j; fin_cases j <;> simp [bitFlip_eval]
  have hbf01a : bitFlip 1 (bitFlip 0 ![false, true]) = ![true, false] := by
    ext j; fin_cases j <;> simp [bitFlip_eval]
  have hbf01b : bitFlip 0 (bitFlip 1 ![false, true]) = ![true, false] := by
    ext j; fin_cases j <;> simp [bitFlip_eval]
  have hbf10a : bitFlip 1 (bitFlip 0 ![true, false]) = ![false, true] := by
    ext j; fin_cases j <;> simp [bitFlip_eval]
  have hbf10b : bitFlip 0 (bitFlip 1 ![true, false]) = ![false, true] := by
    ext j; fin_cases j <;> simp [bitFlip_eval]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [tfimPeriodicHamiltonian_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul, Fin.sum_univ_two, PiLp.add_apply, pauliXOp_apply, pauliZOp_apply, hn0, hn1]
    rw [hbf0 false, hbf1 false]
    simp [bitSpin_false]
    ring
  · simp only [tfimPeriodicHamiltonian_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul, Fin.sum_univ_two, PiLp.add_apply, pauliXOp_apply, pauliZOp_apply, hn0, hn1]
    rw [hbf0 true, hbf1 true]
    simp [bitSpin_true]
    ring
  · simp only [tfimPeriodicHamiltonian_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul, Fin.sum_univ_two, PiLp.add_apply, pauliXOp_apply, pauliZOp_apply, hn0, hn1]
    rw [hbf01a, hbf01b]
    simp [bitSpin_false, bitSpin_true]
    ring
  · simp only [tfimPeriodicHamiltonian_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul, Fin.sum_univ_two, PiLp.add_apply, pauliXOp_apply, pauliZOp_apply, hn0, hn1]
    rw [hbf10a, hbf10b]
    simp [bitSpin_false, bitSpin_true]
    ring

/-- **Base-case witness ($L = 2$) under standard Lean axioms**: for `L = 2`, the even-parity
conclusion of `pfeuty_periodic_tfim_even_ground_state` holds unconditionally for all
$g \in \mathbb{R}$ with no extra axioms. -/
theorem tfim_two_site_even_ground_state :
    ∃ ψ : ℝ → QubitSpace 2,
      Differentiable ℝ ψ ∧
      (∀ g : ℝ, IsNormalizedState (ψ g)) ∧
      (∀ g : ℝ, tfimParityOp 2 (ψ g) = ψ g) ∧
      (∀ g : ℝ, tfimShiftOp 2 (ψ g) = ψ g) ∧
      (∀ g : ℝ,
        tfimPeriodicHamiltonian 2 g (ψ g) = (tfimEvenGroundEnergy 2 g : ℂ) • ψ g ∧
        ∀ φ : QubitSpace 2, IsNormalizedState φ → tfimParityOp 2 φ = φ →
          tfimEvenGroundEnergy 2 g ≤ expectationValue (tfimPeriodicHamiltonian 2 g) φ) := by
  refine ⟨twoSiteState, ?_, ?_, ?_, ?_, ?_⟩
  · intro g
    have hθ : DifferentiableAt ℝ twoSiteAngle g := by
      unfold twoSiteAngle
      exact ((differentiableAt_const _).sub ((Real.differentiableAt_arctan g).div_const 2))
    have hc : DifferentiableAt ℝ (fun t ↦ (Real.cos (twoSiteAngle t) : ℂ)) g :=
      Complex.ofRealCLM.differentiableAt.comp g (Real.differentiableAt_cos.comp g hθ)
    have hs : DifferentiableAt ℝ (fun t ↦ (Real.sin (twoSiteAngle t) : ℂ)) g :=
      Complex.ofRealCLM.differentiableAt.comp g (Real.differentiableAt_sin.comp g hθ)
    exact (hc.smul_const _).add (hs.smul_const _)
  · intro g
    rw [isNormalizedState_iff]
    have hsq : ‖twoSiteState g‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, sum_fin2_bool]
      rw [twoSiteState_apply_false, twoSiteState_apply_true,
        twoSiteState_apply_mixed g fin2_01_ne_false fin2_01_ne_true,
        twoSiteState_apply_mixed g fin2_10_ne_false fin2_10_ne_true]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]
    nlinarith [norm_nonneg (twoSiteState g)]
  · intro g
    ext x
    simp only [tfimParityOp_apply]
    rcases fin2_bool_cases x with rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp [twoSiteState_apply_mixed g fin2_01_ne_false fin2_01_ne_true]
    · simp [twoSiteState_apply_mixed g fin2_10_ne_false fin2_10_ne_true]
  · intro g
    ext x
    simp only [tfimShiftOp_apply]
    rcases fin2_bool_cases x with rfl | rfl | rfl | rfl
    · exact congrArg (twoSiteState g).ofLp
        (funext fun _ ↦ tfimShiftConfigEquiv_symm_apply _ _)
    · exact congrArg (twoSiteState g).ofLp
        (funext fun _ ↦ tfimShiftConfigEquiv_symm_apply _ _)
    · have hft : (tfimShiftConfigEquiv 2).symm ![false, true] = ![true, false] := by
        ext j; fin_cases j <;> simp [tfimShiftConfigEquiv_symm_apply, tfimNextSite_def]
      rw [hft, twoSiteState_apply_mixed g fin2_10_ne_false fin2_10_ne_true,
        twoSiteState_apply_mixed g fin2_01_ne_false fin2_01_ne_true]
    · have htf : (tfimShiftConfigEquiv 2).symm ![true, false] = ![false, true] := by
        ext j; fin_cases j <;> simp [tfimShiftConfigEquiv_symm_apply, tfimNextSite_def]
      rw [htf, twoSiteState_apply_mixed g fin2_01_ne_false fin2_01_ne_true,
        twoSiteState_apply_mixed g fin2_10_ne_false fin2_10_ne_true]
  · intro g
    refine ⟨?_, ?_⟩
    · rcases twoSite_hamiltonian_coord g (twoSiteState g) with ⟨hF, hT, h01, h10⟩
      ext x
      simp only [PiLp.smul_apply, smul_eq_mul, tfimEvenGroundEnergy_two]
      rcases fin2_bool_cases x with rfl | rfl | rfl | rfl
      · rw [hF, twoSiteState_apply_false, twoSiteState_apply_true]
        rw [show (-2 : ℂ) * (Real.sin (twoSiteAngle g) : ℂ) -
            2 * (g : ℂ) * (Real.cos (twoSiteAngle g) : ℂ) =
            ((-2 * Real.sin (twoSiteAngle g) - 2 * g * Real.cos (twoSiteAngle g) : ℝ) : ℂ) by
          push_cast; ring, twoSite_eigen_eq_left]
        push_cast; ring
      · rw [hT, twoSiteState_apply_false, twoSiteState_apply_true]
        rw [show (-2 : ℂ) * (Real.cos (twoSiteAngle g) : ℂ) +
            2 * (g : ℂ) * (Real.sin (twoSiteAngle g) : ℂ) =
            ((-2 * Real.cos (twoSiteAngle g) + 2 * g * Real.sin (twoSiteAngle g) : ℝ) : ℂ) by
          push_cast; ring, twoSite_eigen_eq_right]
        push_cast; ring
      · rw [h01, twoSiteState_apply_mixed g fin2_10_ne_false fin2_10_ne_true,
          twoSiteState_apply_mixed g fin2_01_ne_false fin2_01_ne_true]
        simp
      · rw [h10, twoSiteState_apply_mixed g fin2_01_ne_false fin2_01_ne_true,
          twoSiteState_apply_mixed g fin2_10_ne_false fin2_10_ne_true]
        simp
    · intro φ hnorm hpar
      have hφ01 : φ.ofLp ![false, true] = 0 := by
        have hv := congrArg (fun ξ : QubitSpace 2 ↦ ξ.ofLp ![false, true]) hpar
        simp only [tfimParityOp_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, bitSpin_false, bitSpin_true, mul_neg, mul_one,
          Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] at hv
        have hre := congrArg Complex.re hv
        have him := congrArg Complex.im hv
        simp only [Complex.neg_re, Complex.neg_im] at hre him
        exact Complex.ext (by rw [Complex.zero_re]; linarith) (by rw [Complex.zero_im]; linarith)
      have hφ10 : φ.ofLp ![true, false] = 0 := by
        have hv := congrArg (fun ξ : QubitSpace 2 ↦ ξ.ofLp ![true, false]) hpar
        simp only [tfimParityOp_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, bitSpin_false, bitSpin_true, one_mul, mul_one,
          Complex.ofReal_neg, Complex.ofReal_one, neg_mul] at hv
        have hre := congrArg Complex.re hv
        have him := congrArg Complex.im hv
        simp only [Complex.neg_re, Complex.neg_im] at hre him
        exact Complex.ext (by rw [Complex.zero_re]; linarith) (by rw [Complex.zero_im]; linarith)
      set a : ℂ := φ.ofLp (fun _ ↦ false)
      set b : ℂ := φ.ofLp (fun _ ↦ true)
      have hnorm_sq : a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2 = 1 := by
        have h1 : ‖φ‖ ^ 2 = 1 := by rw [(isNormalizedState_iff φ).mp hnorm, one_pow]
        rw [PiLp.norm_sq_eq_of_L2, sum_fin2_bool, hφ01, hφ10] at h1
        have ha : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have hb : ‖b‖ ^ 2 = b.re ^ 2 + b.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          add_zero] at h1
        change ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 at h1
        linarith
      rcases twoSite_hamiltonian_coord g φ with ⟨hF, hT, _, _⟩
      have hexp : expectationValue (tfimPeriodicHamiltonian 2 g) φ =
          -2 * g * (a.re ^ 2 + a.im ^ 2 - b.re ^ 2 - b.im ^ 2) -
            4 * (a.re * b.re + a.im * b.im) := by
        rw [expectationValue_apply, PiLp.inner_apply, sum_fin2_bool]
        simp only [RCLike.inner_apply, starRingEnd_apply]
        change (((tfimPeriodicHamiltonian 2 g φ).ofLp (fun _ ↦ false) * star a +
          (tfimPeriodicHamiltonian 2 g φ).ofLp (fun _ ↦ true) * star b) +
          (tfimPeriodicHamiltonian 2 g φ).ofLp ![false, true] * star (φ.ofLp ![false, true]) +
          (tfimPeriodicHamiltonian 2 g φ).ofLp ![true, false] * star (φ.ofLp ![true, false])).re = _
        rw [hφ01, hφ10, hF, hT]
        dsimp only [a, b]
        simp only [star_zero, mul_zero, add_zero, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.sub_re,
          Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.re_ofNat, Complex.im_ofNat]
        ring
      have hsq_le : expectationValue (tfimPeriodicHamiltonian 2 g) φ ^ 2 ≤ 4 * (1 + g ^ 2) := by
        rw [hexp]
        have hsq1 : (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) ^ 2 = 1 := by
          rw [hnorm_sq, one_pow]
        have hid : 4 * (1 + g ^ 2) * (a.re ^ 2 + a.im ^ 2 + b.re ^ 2 + b.im ^ 2) ^ 2 -
            (-2 * g * (a.re ^ 2 + a.im ^ 2 - b.re ^ 2 - b.im ^ 2) -
              4 * (a.re * b.re + a.im * b.im)) ^ 2 =
            (2 * (a.re ^ 2 + a.im ^ 2 - b.re ^ 2 - b.im ^ 2) -
              4 * g * (a.re * b.re + a.im * b.im)) ^ 2 +
              16 * (1 + g ^ 2) * (a.re * b.im - a.im * b.re) ^ 2 := by ring
        have hpos : 0 ≤ (2 * (a.re ^ 2 + a.im ^ 2 - b.re ^ 2 - b.im ^ 2) -
            4 * g * (a.re * b.re + a.im * b.im)) ^ 2 +
            16 * (1 + g ^ 2) * (a.re * b.im - a.im * b.re) ^ 2 := by positivity
        nlinarith [hsq1, hid, hpos]
      rw [tfimEvenGroundEnergy_two]
      have hsqrt_nonneg : 0 ≤ Real.sqrt (1 + g ^ 2) := Real.sqrt_nonneg _
      have hsqrt_sq : Real.sqrt (1 + g ^ 2) ^ 2 = 1 + g ^ 2 := Real.sq_sqrt (by positivity)
      nlinarith

/-- **Sharpness witness (dropping `Even L`)**: for the odd chain length `L = 3` at `g = 1`, the
normalized even-parity state $|000\rangle$ has expectation value $-3$, strictly below
`tfimEvenGroundEnergy 3 1 = -2`. -/
theorem tfim_three_site_even_sector_below_formula :
    ∃ φ : QubitSpace 3,
      IsNormalizedState φ ∧
      tfimParityOp 3 φ = φ ∧
      expectationValue (tfimPeriodicHamiltonian 3 1) φ < tfimEvenGroundEnergy 3 1 := by
  refine ⟨ket (fun _ : Fin 3 ↦ false), ?_, ?_, ?_⟩
  · simp [isNormalizedState_iff, ket_def]
  · ext x
    simp only [tfimParityOp_apply, ket_apply]
    split_ifs with hx
    · subst hx; simp
    · simp
  · have hE : tfimEvenGroundEnergy 3 1 = -2 := by
      rw [tfimEvenGroundEnergy_def]
      norm_num [Finset.range_one]
    have hexp :
        expectationValue (tfimPeriodicHamiltonian 3 1) (ket (fun _ : Fin 3 ↦ false)) = -3 := by
      rw [expectationValue_apply, tfimPeriodicHamiltonian_apply]
      simp only [inner_sub_right, inner_neg_right, inner_smul_right, inner_sum, Complex.ofReal_one,
        one_mul, Complex.sub_re, Complex.neg_re, Complex.re_sum]
      have hX : ∀ j : Fin 3,
          ⟪ket (fun _ : Fin 3 ↦ false),
            pauliXOp j (pauliXOp (tfimNextSite j) (ket (fun _ : Fin 3 ↦ false)))⟫_ℂ = 0 := by
        intro j
        rw [inner_ket_left, pauliXOp_apply, pauliXOp_apply, ket_apply]
        have hne : bitFlip (tfimNextSite j) (bitFlip j (fun _ : Fin 3 ↦ false)) ≠
            fun _ : Fin 3 ↦ false := by
          intro h
          have hj_ne : j ≠ tfimNextSite j := by
            fin_cases j <;> decide
          have hv := congrFun h j
          simp [bitFlip_eval, hj_ne] at hv
        simp [hne]
      have hZ : ∀ j : Fin 3,
          ⟪ket (fun _ : Fin 3 ↦ false), pauliZOp j (ket (fun _ : Fin 3 ↦ false))⟫_ℂ = 1 := by
        intro j
        rw [inner_ket_left, pauliZOp_apply, ket_apply]
        simp
      simp [hX, hZ]
    linarith

/-- **Sharpness witness (dropping even parity)**: at `L = 2` and `g = 1`, the odd-parity state
$\frac{1}{\sqrt{2}}(|01\rangle + |10\rangle)$ is a normalized eigenstate of $H_2(1)$ with energy
$-2$, strictly exceeding `tfimEvenGroundEnergy 2 1 = -2\sqrt{2}`. -/
theorem tfim_two_site_odd_sector_gap :
    ∃ φ : QubitSpace 2,
      IsNormalizedState φ ∧
      tfimParityOp 2 φ = -φ ∧
      tfimPeriodicHamiltonian 2 1 φ = (-2 : ℂ) • φ ∧
      tfimEvenGroundEnergy 2 1 < expectationValue (tfimPeriodicHamiltonian 2 1) φ := by
  let invR2 : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  let φ : QubitSpace 2 := invR2 • ket ![false, true] + invR2 • ket ![true, false]
  have hnorm : IsNormalizedState φ := by
    rw [isNormalizedState_iff]
    have hsq : ‖φ‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, sum_fin2_bool]
      have h01_10 : ![false, true] ≠ ![true, false] := by decide
      have hsum :
          ‖φ.ofLp (fun _ ↦ false)‖ ^ 2 + ‖φ.ofLp (fun _ ↦ true)‖ ^ 2 +
            ‖φ.ofLp ![false, true]‖ ^ 2 + ‖φ.ofLp ![true, false]‖ ^ 2 = 1 := by
        simp only [φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply,
          fin2_01_ne_false.symm, fin2_10_ne_false.symm, fin2_01_ne_true.symm,
          fin2_10_ne_true.symm, h01_10, h01_10.symm, ↓reduceIte, mul_zero, add_zero, mul_one,
          zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        have hinv : ‖invR2‖ ^ 2 = 1 / 2 := by
          simp only [invR2, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        rw [hinv]
        norm_num
      exact hsum
    nlinarith [norm_nonneg φ]
  have heig : tfimPeriodicHamiltonian 2 1 φ = (-2 : ℂ) • φ := by
    rcases twoSite_hamiltonian_coord 1 φ with ⟨hF, hT, h01, h10⟩
    have h01_10 : ![false, true] ≠ ![true, false] := by decide
    ext x
    rcases fin2_bool_cases x with rfl | rfl | rfl | rfl
    · rw [hF]
      simp [φ, fin2_01_ne_false.symm, fin2_10_ne_false.symm,
        fin2_01_ne_true.symm, fin2_10_ne_true.symm]
    · rw [hT]
      simp [φ, fin2_01_ne_false.symm, fin2_10_ne_false.symm,
        fin2_01_ne_true.symm, fin2_10_ne_true.symm]
    · rw [h01]
      simp [φ, h01_10, h01_10.symm]
    · rw [h10]
      simp [φ, h01_10, h01_10.symm]
  refine ⟨φ, hnorm, ?_, heig, ?_⟩
  · ext x
    simp only [tfimParityOp_apply, PiLp.neg_apply]
    rcases fin2_bool_cases x with rfl | rfl | rfl | rfl
    · simp [φ, fin2_01_ne_false.symm, fin2_10_ne_false.symm]
    · simp [φ, fin2_01_ne_true.symm, fin2_10_ne_true.symm]
    · simp [φ, Fin.prod_univ_two]
    · simp [φ, Fin.prod_univ_two]
  · rw [expectationValue_apply, heig, inner_smul_right, inner_self_eq_norm_sq_to_K,
      (isNormalizedState_iff φ).mp hnorm]
    simp only [one_pow, Complex.coe_algebraMap, Complex.ofReal_one, mul_one, Complex.neg_re,
      Complex.re_ofNat]
    rw [tfimEvenGroundEnergy_two, show (1 : ℝ) + 1 ^ 2 = 2 by norm_num]
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith

end Witnesses

end QuantumInformation

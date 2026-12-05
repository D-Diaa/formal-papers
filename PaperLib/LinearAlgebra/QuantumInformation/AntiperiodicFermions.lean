module

public import PaperLib.LinearAlgebra.QuantumInformation.JordanWignerExt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Algebra.Field.GeomSum

/-!
# Antiperiodic Fermionic Fourier Modes and Quadratic Chain Hamiltonians

Discrete Fourier transform for Jordan–Wigner Dirac fermions on `QubitSpace L` with antiperiodic
(Neveu–Schwarz) boundary conditions: momenta $k_m = (2m + 1)\pi / L$, reflection partners
$\bar{m} = L - 1 - m$, bond signs, trigonometric symmetries, DFT orthogonality, momentum-space
canonical anticommutation relations, boundary bond factorization, fermion-parity commutation, and
the Bogoliubov–de Gennes block decomposition of the quadratic chain Hamiltonian. Proved under
standard Lean axioms.
-/

public section

open scoped InnerProductSpace

namespace QuantumInformation

/-- The $m$-th antiperiodic (half-integer) lattice momentum $k_m = (2m + 1)\pi / L$. -/
noncomputable def antiperiodicMomentum (L : ℕ) (m : Fin L) : ℝ :=
  ((2 * (m.1 : ℝ) + 1) * Real.pi) / L

/-- Definitional expansion of `antiperiodicMomentum`. -/
lemma antiperiodicMomentum_def (L : ℕ) (m : Fin L) :
    antiperiodicMomentum L m = ((2 * (m.1 : ℝ) + 1) * Real.pi) / L := by
  dsimp only [antiperiodicMomentum]

/-- The reflection partner $\bar{m} = L - 1 - m$ pairing $k_m$ with $2\pi - k_m$. -/
def antiperiodicPartner {L : ℕ} (m : Fin L) : Fin L := ⟨L - 1 - m.1, by omega⟩

/-- Definitional expansion of `antiperiodicPartner`. -/
lemma antiperiodicPartner_def {L : ℕ} (m : Fin L) :
    antiperiodicPartner m = ⟨L - 1 - m.1, by omega⟩ := by dsimp only [antiperiodicPartner]

/-- `antiperiodicPartner` is an involution on `Fin L`. -/
@[simp] theorem antiperiodicPartner_partner {L : ℕ} (m : Fin L) :
    antiperiodicPartner (antiperiodicPartner m) = m := by
  ext; simp only [antiperiodicPartner_def]; omega

/-- For even chain length $L$, no antiperiodic mode index equals its own partner. -/
theorem antiperiodicPartner_ne_self_of_even {L : ℕ} (hEven : Even L) (m : Fin L) :
    antiperiodicPartner m ≠ m := by
  rcases hEven with ⟨k, rfl⟩
  intro h; have hv := congrArg Fin.val h; simp only [antiperiodicPartner_def] at hv; omega

/-- The antiperiodic bond sign: $+1$ on interior bonds $j + 1 < L$ and $-1$ on the boundary bond. -/
def antiperiodicBondSign {L : ℕ} (j : Fin L) : ℂ := if j.1 + 1 < L then 1 else -1

/-- Definitional expansion of `antiperiodicBondSign`. -/
lemma antiperiodicBondSign_def {L : ℕ} (j : Fin L) :
    antiperiodicBondSign j = if j.1 + 1 < L then 1 else -1 := by dsimp only [antiperiodicBondSign]

/-- Partner momenta satisfy $k_{\bar{m}} = 2\pi - k_m$. -/
theorem antiperiodicMomentum_partner {L : ℕ} (m : Fin L) :
    antiperiodicMomentum L (antiperiodicPartner m) = 2 * Real.pi - antiperiodicMomentum L m := by
  have hm := m.2; rw [antiperiodicMomentum_def, antiperiodicMomentum_def, antiperiodicPartner_def]
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  field_simp [hL]; ring

/-- Every mode in the lower half $0 \le n < L / 2$ has momentum strictly inside $(0, \pi)$. -/
theorem antiperiodicMomentum_mem_Ioo_of_lt_half {L : ℕ} (hEven : Even L) (n : Fin (L / 2)) :
    antiperiodicMomentum L ⟨n.1, by omega⟩ ∈ Set.Ioo 0 Real.pi := by
  rcases hEven with ⟨k, rfl⟩; have hn := n.2; rw [antiperiodicMomentum_def]
  have hkpos : (0 : ℝ) < (k + k : ℕ) := by exact_mod_cast (by omega : 0 < k + k)
  have hlt : (2 * (n.1 : ℝ) + 1) < ((k + k : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 2 * n.1 + 1 < k + k)
  exact ⟨div_pos (mul_pos (by positivity) Real.pi_pos) hkpos,
    (div_lt_iff₀ hkpos).mpr (by nlinarith [Real.pi_pos])⟩

/-- Every lower-half antiperiodic mode has strictly positive sine. -/
theorem sin_antiperiodicMomentum_pos {L : ℕ} (hEven : Even L) (n : Fin (L / 2)) :
    0 < Real.sin (antiperiodicMomentum L ⟨n.1, by omega⟩) :=
  let h := antiperiodicMomentum_mem_Ioo_of_lt_half hEven n
  Real.sin_pos_of_pos_of_lt_pi h.1 h.2

/-- Cosines of partner momenta are equal. -/
theorem cos_antiperiodicMomentum_partner {L : ℕ} (m : Fin L) :
    Real.cos (antiperiodicMomentum L (antiperiodicPartner m)) =
      Real.cos (antiperiodicMomentum L m) := by
  rw [antiperiodicMomentum_partner, Real.cos_two_pi_sub]

/-- Sines of partner momenta are opposite. -/
theorem sin_antiperiodicMomentum_partner {L : ℕ} (m : Fin L) :
    Real.sin (antiperiodicMomentum L (antiperiodicPartner m)) =
      -Real.sin (antiperiodicMomentum L m) := by
  rw [antiperiodicMomentum_partner, Real.sin_two_pi_sub]

private lemma antiperiodicMomentum_rev_half {L : ℕ} (hEven : Even L) (n : Fin (L / 2)) :
    antiperiodicMomentum L ⟨(Fin.rev n).1, by omega⟩ =
      Real.pi - antiperiodicMomentum L ⟨n.1, by omega⟩ := by
  rcases hEven with ⟨k, rfl⟩; have hn := n.2
  rw [antiperiodicMomentum_def, antiperiodicMomentum_def]; dsimp only
  rw [show (Fin.rev n).1 = k - 1 - n.1 by simp only [Fin.val_rev]; omega]
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one, Nat.cast_add]
  field_simp [hk]; ring

/-- The half-Brillouin-zone sum of $\cos k_n$ vanishes for every even $L$. -/
theorem sum_cos_antiperiodicMomentum_half {L : ℕ} (hEven : Even L) :
    ∑ n : Fin (L / 2), Real.cos (antiperiodicMomentum L ⟨n.1, by omega⟩) = 0 := by
  have hsymm : ∑ n : Fin (L / 2), Real.cos (antiperiodicMomentum L ⟨n.1, by omega⟩) =
      -(∑ n : Fin (L / 2), Real.cos (antiperiodicMomentum L ⟨n.1, by omega⟩)) := by
    conv_lhs => rw [← Equiv.sum_comp Fin.revPerm]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [Fin.revPerm_apply, antiperiodicMomentum_rev_half hEven n, Real.cos_pi_sub]
  linarith

/-- Reversing the half-Brillouin-zone index flips the sign of $\cos k_n$ inside the Bogoliubov
dispersion sum. -/
theorem sum_sqrt_antiperiodicMomentum_cos_symm {L : ℕ} (hEven : Even L) (g : ℝ) :
    ∑ n : Fin (L / 2),
        Real.sqrt (1 + g ^ 2 + 2 * g * Real.cos (antiperiodicMomentum L ⟨n.1, by omega⟩)) =
      ∑ n ∈ Finset.range (L / 2),
        Real.sqrt (1 + g ^ 2 - 2 * g * Real.cos (((2 * (n : ℝ) + 1) * Real.pi) / L)) := by
  rw [← Equiv.sum_comp Fin.revPerm, ← Fin.sum_univ_eq_sum_range (fun n : ℕ ↦
    Real.sqrt (1 + g ^ 2 - 2 * g * Real.cos (((2 * (n : ℝ) + 1) * Real.pi) / L))) (L / 2)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Fin.revPerm_apply, antiperiodicMomentum_rev_half hEven n, Real.cos_pi_sub,
    antiperiodicMomentum_def]; ring_nf

/-- Antiperiodic phase quantization: $e^{i k_m L} = -1$. -/
theorem exp_antiperiodicMomentum_mul_nat {L : ℕ} (m : Fin L) :
    Complex.exp (Complex.I * (antiperiodicMomentum L m : ℂ) * (L : ℂ)) = -1 := by
  have hm := m.2; have hL : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show Complex.I * (antiperiodicMomentum L m : ℂ) * (L : ℂ) =
      (m.1 : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by
      rw [antiperiodicMomentum_def]; push_cast; field_simp [hL],
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

/-- Antiperiodic bond shift for positive-frequency exponentials. -/
theorem antiperiodicBondSign_mul_exp {L : ℕ} (m j : Fin L) :
    antiperiodicBondSign j *
        Complex.exp (Complex.I * (antiperiodicMomentum L m : ℂ) * (((j.1 + 1) % L : ℕ) : ℂ)) =
      Complex.exp (Complex.I * (antiperiodicMomentum L m : ℂ)) *
        Complex.exp (Complex.I * (antiperiodicMomentum L m : ℂ) * (j.1 : ℂ)) := by
  rw [antiperiodicBondSign_def]; split_ifs with hj
  · rw [one_mul, Nat.mod_eq_of_lt hj, ← Complex.exp_add]; congr 1; push_cast; ring
  · have hjL : j.1 + 1 = L := by omega
    rw [hjL, Nat.mod_self, Nat.cast_zero, mul_zero, Complex.exp_zero, mul_one, ← Complex.exp_add]
    have hL : (L : ℂ) = (j.1 : ℂ) + 1 := by exact_mod_cast hjL.symm
    rw [show Complex.I * (antiperiodicMomentum L m : ℂ) +
        Complex.I * (antiperiodicMomentum L m : ℂ) * (j.1 : ℂ) =
        Complex.I * (antiperiodicMomentum L m : ℂ) * (L : ℂ) by rw [hL]; ring,
      exp_antiperiodicMomentum_mul_nat]

private lemma conj_antiperiodicBondSign {L : ℕ} (j : Fin L) :
    (starRingEnd ℂ) (antiperiodicBondSign j) = antiperiodicBondSign j := by
  rw [antiperiodicBondSign_def]; split_ifs <;> simp only [map_one, map_neg]

/-- Antiperiodic bond shift for negative-frequency exponentials. -/
theorem antiperiodicBondSign_mul_exp_neg {L : ℕ} (m j : Fin L) :
    antiperiodicBondSign j *
        Complex.exp (-Complex.I * (antiperiodicMomentum L m : ℂ) * (((j.1 + 1) % L : ℕ) : ℂ)) =
      Complex.exp (-Complex.I * (antiperiodicMomentum L m : ℂ)) *
        Complex.exp (-Complex.I * (antiperiodicMomentum L m : ℂ) * (j.1 : ℂ)) := by
  have h := congrArg (starRingEnd ℂ) (antiperiodicBondSign_mul_exp m j)
  simp only [map_mul, conj_antiperiodicBondSign, ← Complex.exp_conj, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_natCast] at h; exact h

private lemma sum_exp_two_pi_div (L : ℕ) (hL : 0 < L) (a : ℤ) :
    ((L : ℂ)⁻¹) * ∑ j : Fin L,
        Complex.exp (Complex.I * ((2 * Real.pi * (a : ℝ) / L : ℝ) : ℂ) * (j.1 : ℂ)) =
      if (L : ℤ) ∣ a then 1 else 0 := by
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  set z : ℂ := Complex.exp (Complex.I * ((2 * Real.pi * (a : ℝ) / L : ℝ) : ℂ))
  have hsum : ∑ j : Fin L, Complex.exp (Complex.I * ((2 * Real.pi * (a : ℝ) / L : ℝ) : ℂ) *
      (j.1 : ℂ)) = ∑ j ∈ Finset.range L, z ^ j :=
    (Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      Complex.exp (Complex.I * ((2 * Real.pi * (a : ℝ) / L : ℝ) : ℂ) * (j : ℂ))) L).trans
      (Finset.sum_congr rfl fun j _ ↦ by simp only [z, ← Complex.exp_nat_mul]; congr 1; ring)
  rw [hsum]; split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    have hz1 : z = 1 := by
      change Complex.exp _ = 1
      rw [show Complex.I * ((2 * Real.pi * (((L : ℤ) * q : ℤ) : ℝ) / L : ℝ) : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hLc],
        Complex.exp_int_mul_two_pi_mul_I]
    simp [hz1, hLc]
  · have hz_ne : z ≠ 1 := fun hz1 ↦ by
      rw [Complex.exp_eq_one_iff] at hz1; rcases hz1 with ⟨q, hq⟩; push_cast at hq
      have hmul := congrArg (· * (L : ℂ)) hq; field_simp [hLc] at hmul
      exact hdvd ⟨q, by exact_mod_cast hmul⟩
    have hzL : z ^ L = 1 := by
      rw [← Complex.exp_nat_mul, show (L : ℂ) * (Complex.I * ((2 * Real.pi * (a : ℝ) / L : ℝ) : ℂ))
          = (a : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hLc],
        Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hz_ne, hzL, sub_self, zero_div, mul_zero]

private lemma dvd_sub_fin_iff {L : ℕ} (a b : Fin L) :
    ((L : ℤ) ∣ (a.1 : ℤ) - (b.1 : ℤ)) ↔ a = b := by
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ by subst h; simp⟩
  have := a.2; have := b.2; have hq0 : q = 0 := by nlinarith
  subst hq0; ext; omega

/-- Discrete Fourier orthogonality of antiperiodic modes. -/
theorem antiperiodicDFT_orthogonality {L : ℕ} (hL : 0 < L) (m m' : Fin L) :
    ((L : ℂ)⁻¹) * ∑ j : Fin L, Complex.exp (Complex.I *
        ((antiperiodicMomentum L m - antiperiodicMomentum L m' : ℝ) : ℂ) * (j.1 : ℂ)) =
      if m = m' then 1 else 0 := by
  rw [show antiperiodicMomentum L m - antiperiodicMomentum L m' =
      2 * Real.pi * (((m.1 : ℤ) - (m'.1 : ℤ) : ℤ) : ℝ) / L by
      rw [antiperiodicMomentum_def, antiperiodicMomentum_def]; push_cast; ring,
    sum_exp_two_pi_div L hL ((m.1 : ℤ) - (m'.1 : ℤ)), if_congr (dvd_sub_fin_iff m m') rfl rfl]

/-- Pairwise Fourier orthogonality coupling each mode $m$ uniquely to its partner $\bar{m}$. -/
theorem antiperiodicDFT_pair_orthogonality {L : ℕ} (hL : 0 < L) (m m' : Fin L) :
    ((L : ℂ)⁻¹) * ∑ j : Fin L, Complex.exp (Complex.I *
        ((antiperiodicMomentum L m + antiperiodicMomentum L m' : ℝ) : ℂ) * (j.1 : ℂ)) =
      if m' = antiperiodicPartner m then 1 else 0 := by
  rw [show antiperiodicMomentum L m + antiperiodicMomentum L m' =
      2 * Real.pi * (((m.1 : ℤ) + (m'.1 : ℤ) + 1 : ℤ) : ℝ) / L by
      rw [antiperiodicMomentum_def, antiperiodicMomentum_def]; push_cast; ring,
    sum_exp_two_pi_div L hL ((m.1 : ℤ) + (m'.1 : ℤ) + 1)]
  congr 1; refine propext ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ ?_⟩
  · have := m.2; have := m'.2; have hq1 : q = 1 := by nlinarith
    subst hq1; ext; simp only [antiperiodicPartner_def]; omega
  · subst h; refine ⟨1, ?_⟩; simp only [antiperiodicPartner_def]; have := m.2; omega

/-- Inverse discrete Fourier orthogonality summed over all antiperiodic momenta. -/
theorem antiperiodicDFT_inv_orthogonality {L : ℕ} (hL : 0 < L) (j l : Fin L) :
    ((L : ℂ)⁻¹) * ∑ m : Fin L,
        Complex.exp (Complex.I * (antiperiodicMomentum L m : ℂ) * ((j.1 : ℂ) - (l.1 : ℂ))) =
      if j = l then 1 else 0 := by
  set c : ℂ := Complex.exp (Complex.I * ((Real.pi / L : ℝ) : ℂ) * ((j.1 : ℂ) - (l.1 : ℂ)))
  have hf : ∀ m : Fin L,
      Complex.exp (Complex.I * (antiperiodicMomentum L m : ℂ) * ((j.1 : ℂ) - (l.1 : ℂ))) =
        c * Complex.exp (Complex.I *
          ((2 * Real.pi * (((j.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ) / L : ℝ) : ℂ) * (m.1 : ℂ)) :=
    fun m ↦ by rw [← Complex.exp_add]; congr 1; rw [antiperiodicMomentum_def]; push_cast; ring
  simp_rw [hf, ← Finset.mul_sum]
  rw [mul_left_comm, sum_exp_two_pi_div L hL ((j.1 : ℤ) - (l.1 : ℤ)),
    if_congr (dvd_sub_fin_iff j l) rfl rfl]
  split_ifs with hjl <;> [ (subst hjl; simp [c]); simp ]

/-- The sum of $e^{-i k_m}$ over all antiperiodic modes vanishes for $L \ge 2$. -/
theorem sum_exp_neg_antiperiodicMomentum {L : ℕ} (hL : 2 ≤ L) :
    ∑ m : Fin L, Complex.exp (-Complex.I * (antiperiodicMomentum L m : ℂ)) = 0 := by
  have hLpos : 0 < L := by omega
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hLpos.ne'
  have hf : ∀ m : Fin L, Complex.exp (-Complex.I * (antiperiodicMomentum L m : ℂ)) =
      Complex.exp (-Complex.I * ((Real.pi / L : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * ((-1 : ℤ) : ℝ) / L : ℝ) : ℂ) * (m.1 : ℂ)) :=
    fun m ↦ by rw [← Complex.exp_add]; congr 1; rw [antiperiodicMomentum_def]; push_cast; ring
  simp_rw [hf, ← Finset.mul_sum]
  have hsum0 := sum_exp_two_pi_div L hLpos (-1)
  have hndvd : ¬((L : ℤ) ∣ (-1 : ℤ)) := fun ⟨q, hq⟩ ↦ by
    have hd : (L : ℤ) ∣ (1 : ℤ) := ⟨-q, by linarith⟩
    have := Int.le_of_dvd (by norm_num) hd; omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd)] at hsum0
  rw [(mul_eq_zero.mp hsum0).resolve_left (inv_ne_zero hLc), mul_zero]

/-- Momentum-space fermionic annihilation operator
$\tilde{c}_m = L^{-1/2} \sum_j e^{-i k_m j} c_j$. -/
noncomputable def antiperiodicAnnihilateOp (L : ℕ) (m : Fin L) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  ((Real.sqrt L : ℂ)⁻¹) • ∑ j : Fin L,
    Complex.exp (-Complex.I * (antiperiodicMomentum L m : ℂ) * (j.1 : ℂ)) • diracAnnihilateOp j

/-- Definitional expansion of `antiperiodicAnnihilateOp`. -/
lemma antiperiodicAnnihilateOp_def (L : ℕ) (m : Fin L) :
    antiperiodicAnnihilateOp L m = ((Real.sqrt L : ℂ)⁻¹) • ∑ j : Fin L,
      Complex.exp (-Complex.I * (antiperiodicMomentum L m : ℂ) * (j.1 : ℂ)) •
        diracAnnihilateOp j := by dsimp only [antiperiodicAnnihilateOp]

/-- Momentum-space fermionic creation operator
$\tilde{c}_m^\dagger = L^{-1/2} \sum_j e^{i k_m j} c_j^\dagger$. -/
noncomputable def antiperiodicCreateOp (L : ℕ) (m : Fin L) : QubitSpace L →ₗ[ℂ] QubitSpace L :=
  ((Real.sqrt L : ℂ)⁻¹) • ∑ j : Fin L,
    Complex.exp (Complex.I * (antiperiodicMomentum L m : ℂ) * (j.1 : ℂ)) • diracCreateOp j

/-- Definitional expansion of `antiperiodicCreateOp`. -/
lemma antiperiodicCreateOp_def (L : ℕ) (m : Fin L) :
    antiperiodicCreateOp L m = ((Real.sqrt L : ℂ)⁻¹) • ∑ j : Fin L,
      Complex.exp (Complex.I * (antiperiodicMomentum L m : ℂ) * (j.1 : ℂ)) •
        diracCreateOp j := by dsimp only [antiperiodicCreateOp]

private lemma inv_sqrt_mul_inv_sqrt (L : ℕ) :
    ((Real.sqrt L : ℂ)⁻¹) * ((Real.sqrt L : ℂ)⁻¹) = (L : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg L),
    Complex.ofReal_natCast]

/-- `antiperiodicCreateOp L m` is the Hilbert-space adjoint of `antiperiodicAnnihilateOp L m`. -/
theorem inner_antiperiodicCreateOp_left {L : ℕ} (m : Fin L) (ψ φ : QubitSpace L) :
    ⟪antiperiodicCreateOp L m ψ, φ⟫_ℂ = ⟪ψ, antiperiodicAnnihilateOp L m φ⟫_ℂ := by
  rw [antiperiodicCreateOp_def, antiperiodicAnnihilateOp_def]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, inner_smul_left, inner_smul_right,
    sum_inner, inner_sum, map_inv₀, Complex.conj_ofReal]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_diracCreateOp_left]; congr 1; rw [← Complex.exp_conj]; simp

/-- `antiperiodicAnnihilateOp L m` is the Hilbert-space adjoint of `antiperiodicCreateOp L m`. -/
theorem inner_antiperiodicAnnihilateOp_left {L : ℕ} (m : Fin L) (ψ φ : QubitSpace L) :
    ⟪antiperiodicAnnihilateOp L m ψ, φ⟫_ℂ = ⟪ψ, antiperiodicCreateOp L m φ⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_antiperiodicCreateOp_left, inner_conj_symm]

private lemma anticommutatorOp_sum_left {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (s : Finset ι) (f : ι → V →ₗ[ℂ] V) (B : V →ₗ[ℂ] V) :
    anticommutatorOp (∑ i ∈ s, f i) B = ∑ i ∈ s, anticommutatorOp (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [anticommutatorOp_def]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, anticommutatorOp_add_left, ih, Finset.sum_insert ha]

private lemma anticommutatorOp_sum_right {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (A : V →ₗ[ℂ] V) (s : Finset ι) (g : ι → V →ₗ[ℂ] V) :
    anticommutatorOp A (∑ i ∈ s, g i) = ∑ i ∈ s, anticommutatorOp A (g i) := by
  rw [anticommutatorOp_comm, anticommutatorOp_sum_left]
  exact Finset.sum_congr rfl fun _ _ ↦ anticommutatorOp_comm _ _

/-- Momentum-space annihilation operators anticommute: $\{\tilde{c}_m, \tilde{c}_{m'}\} = 0$. -/
theorem anticommutatorOp_antiperiodicAnnihilateOp {L : ℕ} (m m' : Fin L) :
    anticommutatorOp (antiperiodicAnnihilateOp L m) (antiperiodicAnnihilateOp L m') = 0 := by
  rw [antiperiodicAnnihilateOp_def, antiperiodicAnnihilateOp_def, anticommutatorOp_smul_left,
    anticommutatorOp_smul_right, anticommutatorOp_sum_left]
  simp only [anticommutatorOp_sum_right, anticommutatorOp_smul_left, anticommutatorOp_smul_right,
    anticommutatorOp_diracAnnihilateOp, smul_zero, Finset.sum_const_zero]

/-- Momentum-space creation operators anticommute:
$\{\tilde{c}_m^\dagger, \tilde{c}_{m'}^\dagger\} = 0$. -/
theorem anticommutatorOp_antiperiodicCreateOp {L : ℕ} (m m' : Fin L) :
    anticommutatorOp (antiperiodicCreateOp L m) (antiperiodicCreateOp L m') = 0 := by
  rw [antiperiodicCreateOp_def, antiperiodicCreateOp_def, anticommutatorOp_smul_left,
    anticommutatorOp_smul_right, anticommutatorOp_sum_left]
  simp only [anticommutatorOp_sum_right, anticommutatorOp_smul_left, anticommutatorOp_smul_right,
    anticommutatorOp_diracCreateOp, smul_zero, Finset.sum_const_zero]

/-- Canonical anticommutation relation
$\{\tilde{c}_m, \tilde{c}_{m'}^\dagger\} = \delta_{mm'} I$. -/
theorem anticommutatorOp_antiperiodicAnnihilateOp_createOp {L : ℕ} (hL : 0 < L) (m m' : Fin L) :
    anticommutatorOp (antiperiodicAnnihilateOp L m) (antiperiodicCreateOp L m') =
      if m = m' then LinearMap.id else 0 := by
  rw [antiperiodicAnnihilateOp_def, antiperiodicCreateOp_def, anticommutatorOp_smul_left,
    anticommutatorOp_smul_right, smul_smul, inv_sqrt_mul_inv_sqrt, anticommutatorOp_sum_left]
  simp_rw [anticommutatorOp_sum_right, anticommutatorOp_smul_left, anticommutatorOp_smul_right,
    anticommutatorOp_diracAnnihilateOp_diracCreateOp, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, smul_smul, ← Finset.sum_smul, smul_smul]
  rw [show ∑ j : Fin L, Complex.exp (-Complex.I * (antiperiodicMomentum L m : ℂ) * (j.1 : ℂ)) *
        Complex.exp (Complex.I * (antiperiodicMomentum L m' : ℂ) * (j.1 : ℂ)) =
      ∑ j : Fin L, Complex.exp (Complex.I *
        ((antiperiodicMomentum L m' - antiperiodicMomentum L m : ℝ) : ℂ) * (j.1 : ℂ)) from
      Finset.sum_congr rfl fun j _ ↦ by rw [← Complex.exp_add]; congr 1; push_cast; ring,
    antiperiodicDFT_orthogonality hL m' m]
  by_cases h : m = m' <;> simp [h, eq_comm]

private lemma comp_self_of_anticomm {V : Type*} [AddCommGroup V] [Module ℂ V] {A : V →ₗ[ℂ] V}
    (h : anticommutatorOp A A = 0) : A ∘ₗ A = 0 := by
  rw [anticommutatorOp_self] at h
  exact (smul_eq_zero.mp (show (2 : ℂ) • (A ∘ₗ A) = 0 by simpa [two_smul] using h)).resolve_left
    (by norm_num)

/-- Momentum-space annihilation operators are nilpotent: $\tilde{c}_m^2 = 0$. -/
theorem antiperiodicAnnihilateOp_comp_self {L : ℕ} (m : Fin L) :
    antiperiodicAnnihilateOp L m ∘ₗ antiperiodicAnnihilateOp L m = 0 :=
  comp_self_of_anticomm (anticommutatorOp_antiperiodicAnnihilateOp m m)

/-- Momentum-space creation operators are nilpotent: $(\tilde{c}_m^\dagger)^2 = 0$. -/
theorem antiperiodicCreateOp_comp_self {L : ℕ} (m : Fin L) :
    antiperiodicCreateOp L m ∘ₗ antiperiodicCreateOp L m = 0 :=
  comp_self_of_anticomm (anticommutatorOp_antiperiodicCreateOp m m)

/-- Every momentum-space annihilation operator annihilates the Fock vacuum $|\mathbf{1}\rangle$. -/
theorem antiperiodicAnnihilateOp_ket_true {L : ℕ} (m : Fin L) :
    antiperiodicAnnihilateOp L m (ket (fun _ : Fin L ↦ true)) = 0 := by
  rw [antiperiodicAnnihilateOp_def]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, diracAnnihilateOp_ket_true, smul_zero,
    Finset.sum_const_zero]

private lemma fourier_inv_reconstruct {L : ℕ} (hL : 0 < L) (s : ℂ) (hs : s = 1 ∨ s = -1)
    (A : Fin L → QubitSpace L →ₗ[ℂ] QubitSpace L) (j : Fin L) :
    ((Real.sqrt L : ℂ)⁻¹) • ∑ m : Fin L,
        Complex.exp (s * Complex.I * (antiperiodicMomentum L m : ℂ) * (j.1 : ℂ)) •
          (((Real.sqrt L : ℂ)⁻¹) • ∑ l : Fin L,
            Complex.exp (-s * Complex.I * (antiperiodicMomentum L m : ℂ) * (l.1 : ℂ)) • A l) =
      A j := by
  simp_rw [smul_comm _ ((Real.sqrt L : ℂ)⁻¹), ← Finset.smul_sum, smul_smul, inv_sqrt_mul_inv_sqrt,
    Finset.smul_sum]; rw [Finset.sum_comm]; simp_rw [← Finset.smul_sum]; rw [Finset.smul_sum]
  have hterm : ∀ l : Fin L, ((L : ℂ)⁻¹) • ∑ m : Fin L,
      Complex.exp (s * Complex.I * (antiperiodicMomentum L m : ℂ) * (j.1 : ℂ)) •
        Complex.exp (-s * Complex.I * (antiperiodicMomentum L m : ℂ) * (l.1 : ℂ)) • A l =
      (if j = l then (1 : ℂ) else 0) • A l := fun l ↦ by
    rcases hs with rfl | rfl
    · rw [← antiperiodicDFT_inv_orthogonality hL j l, ← smul_smul, Finset.sum_smul]; congr 1
      exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_smul, ← Complex.exp_add]; congr 2; ring
    · rw [if_congr eq_comm rfl rfl, ← antiperiodicDFT_inv_orthogonality hL l j, ← smul_smul,
        Finset.sum_smul]; congr 1
      exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_smul, ← Complex.exp_add]; congr 2; ring
  simp_rw [hterm, ite_smul, one_smul, zero_smul]; simp

/-- Inverse Fourier reconstruction of the site annihilation operator $c_j$. -/
theorem diracAnnihilateOp_eq_sum_antiperiodic {L : ℕ} (hL : 0 < L) (j : Fin L) :
    diracAnnihilateOp j = ((Real.sqrt L : ℂ)⁻¹) • ∑ m : Fin L,
      Complex.exp (Complex.I * (antiperiodicMomentum L m : ℂ) * (j.1 : ℂ)) •
        antiperiodicAnnihilateOp L m := by
  simpa only [antiperiodicAnnihilateOp_def, one_mul, neg_mul] using
    (fourier_inv_reconstruct hL 1 (Or.inl rfl) diracAnnihilateOp j).symm

/-- Inverse Fourier reconstruction of the site creation operator $c_j^\dagger$. -/
theorem diracCreateOp_eq_sum_antiperiodic {L : ℕ} (hL : 0 < L) (j : Fin L) :
    diracCreateOp j = ((Real.sqrt L : ℂ)⁻¹) • ∑ m : Fin L,
      Complex.exp (-Complex.I * (antiperiodicMomentum L m : ℂ) * (j.1 : ℂ)) •
        antiperiodicCreateOp L m := by
  simpa only [antiperiodicCreateOp_def, neg_neg, one_mul, neg_mul] using
    (fourier_inv_reconstruct hL (-1) (Or.inr rfl) diracCreateOp j).symm

private lemma comp_sum {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (A : V →ₗ[ℂ] V) (s : Finset ι) (f : ι → V →ₗ[ℂ] V) :
    A ∘ₗ (∑ i ∈ s, f i) = ∑ i ∈ s, (A ∘ₗ f i) := by
  ext ψ; simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]

private lemma sum_comp {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (s : Finset ι) (f : ι → V →ₗ[ℂ] V) (B : V →ₗ[ℂ] V) :
    (∑ i ∈ s, f i) ∘ₗ B = ∑ i ∈ s, (f i ∘ₗ B) := by
  ext ψ; simp only [LinearMap.comp_apply, LinearMap.sum_apply]

/-- Boundary bond factorization $X_{L-1} X_0 = -i\, b_{L-1} a_0 S_L$ for even $L \ge 2$. -/
theorem pauliXOp_last_comp_zero_eq {L : ℕ} (hL : 2 ≤ L) (hEven : Even L) :
    pauliXOp (⟨L - 1, by omega⟩ : Fin L) ∘ₗ pauliXOp ⟨0, by omega⟩ =
      (-Complex.I) • ((majoranaBOp ⟨L - 1, by omega⟩ ∘ₗ majoranaAOp ⟨0, by omega⟩) ∘ₗ
        jordanWignerStringOp L) := by
  set last : Fin L := ⟨L - 1, by omega⟩; set zero : Fin L := ⟨0, by omega⟩
  have hne : zero ≠ last := fun h ↦ by have := congrArg Fin.val h; dsimp [zero, last] at this; omega
  have hodd : ((-1 : ℂ) ^ (L - 1)) = -1 := by
    rcases hEven with ⟨k, rfl⟩
    rw [show k + k - 1 = 2 * (k - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
  have ha0 : majoranaAOp zero = pauliXOp zero := by
    rw [majoranaAOp_def]; dsimp only [zero]
    rw [pow_zero, one_smul, jordanWignerStringOp_zero, LinearMap.id_comp]
  have hbL : majoranaBOp last = -(jordanWignerStringOp (L - 1) ∘ₗ pauliYOp last) := by
    rw [majoranaBOp_def]; dsimp only [last]; rw [hodd, neg_one_smul]
  have hSL : jordanWignerStringOp (N := L) L = jordanWignerStringOp (L - 1) ∘ₗ pauliZOp last := by
    simpa only [show L - 1 + 1 = L by omega] using
      jordanWignerStringOp_succ (N := L) (k := L - 1) (by omega)
  have hXS : pauliXOp zero ∘ₗ jordanWignerStringOp (L - 1) =
      -(jordanWignerStringOp (L - 1) ∘ₗ pauliXOp zero) := by
    rw [jordanWignerStringOp_comp_pauliXOp_of_lt (by dsimp [zero]; omega), neg_neg]
  have hYS : pauliYOp last ∘ₗ jordanWignerStringOp (L - 1) =
      jordanWignerStringOp (L - 1) ∘ₗ pauliYOp last :=
    (jordanWignerStringOp_comp_pauliYOp_of_le (le_refl (L - 1))).symm
  have hXZ := (commutatorOp_eq_zero_iff _ _).mp (commutatorOp_pauliXOp_pauliZOp_of_ne hne)
  rw [ha0, hbL, hSL]
  have hmid : ((-(jordanWignerStringOp (L - 1) ∘ₗ pauliYOp last)) ∘ₗ pauliXOp zero) ∘ₗ
      (jordanWignerStringOp (L - 1) ∘ₗ pauliZOp last) =
      ((jordanWignerStringOp (L - 1) ∘ₗ jordanWignerStringOp (L - 1)) ∘ₗ
        (pauliYOp last ∘ₗ pauliZOp last)) ∘ₗ pauliXOp zero := by
    calc _ = -(jordanWignerStringOp (L - 1) ∘ₗ (pauliYOp last ∘ₗ
            ((pauliXOp zero ∘ₗ jordanWignerStringOp (L - 1)) ∘ₗ pauliZOp last))) := by
          simp only [LinearMap.neg_comp, LinearMap.comp_assoc]
      _ = jordanWignerStringOp (L - 1) ∘ₗ ((pauliYOp last ∘ₗ jordanWignerStringOp (L - 1)) ∘ₗ
            (pauliXOp zero ∘ₗ pauliZOp last)) := by
          rw [hXS, LinearMap.neg_comp, LinearMap.comp_neg, LinearMap.comp_neg, neg_neg,
            LinearMap.comp_assoc, LinearMap.comp_assoc]
      _ = _ := by rw [hYS, hXZ]; simp only [LinearMap.comp_assoc]
  rw [hmid, jordanWignerStringOp_comp_self, LinearMap.id_comp, pauliYOp_comp_pauliZOp_same,
    LinearMap.smul_comp, smul_smul]; norm_num

private lemma jordanWignerStringOp_comm {L : ℕ} (k l : ℕ) :
    jordanWignerStringOp (N := L) k ∘ₗ jordanWignerStringOp l =
      jordanWignerStringOp l ∘ₗ jordanWignerStringOp k := by
  ext ψ x; simp only [LinearMap.comp_apply, jordanWignerStringOp_apply]; ring

/-- The total fermion-parity string $S_L$ anticommutes with every site creation operator. -/
theorem jordanWignerStringOp_comp_diracCreateOp {L : ℕ} (j : Fin L) :
    jordanWignerStringOp L ∘ₗ diracCreateOp j = -(diracCreateOp j ∘ₗ jordanWignerStringOp L) := by
  have ha : jordanWignerStringOp L ∘ₗ majoranaAOp j =
      -(majoranaAOp j ∘ₗ jordanWignerStringOp L) := by
    rw [majoranaAOp_def, LinearMap.comp_smul, LinearMap.smul_comp, ← smul_neg]; congr 1
    rw [← LinearMap.comp_assoc, jordanWignerStringOp_comm, LinearMap.comp_assoc,
      jordanWignerStringOp_comp_pauliXOp_of_lt j.2, LinearMap.comp_neg, LinearMap.comp_assoc]
  have hb : jordanWignerStringOp L ∘ₗ majoranaBOp j =
      -(majoranaBOp j ∘ₗ jordanWignerStringOp L) := by
    rw [majoranaBOp_def, LinearMap.comp_smul, LinearMap.smul_comp, ← smul_neg]; congr 1
    rw [← LinearMap.comp_assoc, jordanWignerStringOp_comm, LinearMap.comp_assoc,
      jordanWignerStringOp_comp_pauliYOp_of_lt j.2, LinearMap.comp_neg, LinearMap.comp_assoc]
  rw [diracCreateOp_def, LinearMap.comp_smul, LinearMap.smul_comp, ← smul_neg, LinearMap.comp_add,
    LinearMap.add_comp, LinearMap.comp_smul, LinearMap.smul_comp, ha, hb, smul_neg, neg_add]

/-- The total fermion-parity string $S_L$ commutes with any pair of momentum-space creation
operators. -/
theorem jordanWignerStringOp_comm_antiperiodicCreateOp_pair {L : ℕ} (m m' : Fin L) :
    jordanWignerStringOp L ∘ₗ (antiperiodicCreateOp L m ∘ₗ antiperiodicCreateOp L m') =
      (antiperiodicCreateOp L m ∘ₗ antiperiodicCreateOp L m') ∘ₗ jordanWignerStringOp L := by
  have h1 : ∀ k : Fin L, jordanWignerStringOp L ∘ₗ antiperiodicCreateOp L k =
      -(antiperiodicCreateOp L k ∘ₗ jordanWignerStringOp L) := fun k ↦ by
    rw [antiperiodicCreateOp_def, LinearMap.comp_smul, LinearMap.smul_comp, ← smul_neg,
      comp_sum, sum_comp, ← Finset.sum_neg_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [LinearMap.comp_smul, LinearMap.smul_comp, jordanWignerStringOp_comp_diracCreateOp,
        smul_neg]
  rw [← LinearMap.comp_assoc, h1, LinearMap.neg_comp, LinearMap.comp_assoc, h1, LinearMap.comp_neg,
    neg_neg, LinearMap.comp_assoc]

private lemma sum_fin_eq_sum_half_add_partner {α : Type*} [AddCommMonoid α]
    {L : ℕ} (hEven : Even L) (f : Fin L → α) : ∑ m : Fin L, f m =
      ∑ n : Fin (L / 2), (f ⟨n.1, by omega⟩ + f (antiperiodicPartner ⟨n.1, by omega⟩)) := by
  rcases hEven with ⟨k, rfl⟩
  let e : Fin ((k + k) / 2) ⊕ Fin ((k + k) / 2) ≃ Fin (k + k) :=
    { toFun := Sum.elim (fun n ↦ ⟨n.1, by omega⟩) (fun n ↦ antiperiodicPartner ⟨n.1, by omega⟩)
      invFun := fun m ↦ if h : m.1 < (k + k) / 2 then Sum.inl ⟨m.1, h⟩
        else Sum.inr ⟨k + k - 1 - m.1, by have := m.2; omega⟩
      left_inv := fun s ↦ by
        cases s with
        | inl n => simp [n.2]
        | inr n =>
          have hn := n.2; have hnot : ¬ (k + k - 1 - n.1 < (k + k) / 2) := by omega
          simp only [Sum.elim_inr, antiperiodicPartner_def, hnot, ↓reduceDIte, Sum.inr.injEq]
          ext; dsimp; omega
      right_inv := fun m ↦ by
        dsimp only; split_ifs with h
        · rfl
        · ext; simp only [Sum.elim_inr, antiperiodicPartner_def]; have := m.2; omega }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, ← Finset.sum_add_distrib]; rfl

private lemma sum_bilin_diag {L : ℕ} (w : Fin L → ℂ) (f₁ f₂ : Fin L → Fin L → ℂ)
    (A B : Fin L → QubitSpace L →ₗ[ℂ] QubitSpace L) (π : Fin L → Fin L) (c : Fin L → ℂ)
    (hcol : ∀ m m', ((L : ℂ)⁻¹) * ∑ j : Fin L, w j * (f₁ j m * f₂ j m') =
      if m' = π m then c m else 0) :
    ∑ j : Fin L, w j • ((((Real.sqrt L : ℂ)⁻¹) • ∑ m : Fin L, f₁ j m • A m) ∘ₗ
          (((Real.sqrt L : ℂ)⁻¹) • ∑ m' : Fin L, f₂ j m' • B m')) =
      ∑ m : Fin L, c m • (A m ∘ₗ B (π m)) := by
  have hexp : ∀ j : Fin L, w j • ((((Real.sqrt L : ℂ)⁻¹) • ∑ m : Fin L, f₁ j m • A m) ∘ₗ
      (((Real.sqrt L : ℂ)⁻¹) • ∑ m' : Fin L, f₂ j m' • B m')) = ∑ m : Fin L, ∑ m' : Fin L,
        (((L : ℂ)⁻¹) * (w j * (f₁ j m * f₂ j m'))) • (A m ∘ₗ B m') := fun j ↦ by
    rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul ((Real.sqrt L : ℂ)⁻¹),
      inv_sqrt_mul_inv_sqrt, smul_comm, sum_comp, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [comp_sum, Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun m' _ ↦ by
      rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, smul_smul, smul_smul]; congr 1; ring
  simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Finset.mul_sum, hcol, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private lemma exp_I_partner {L : ℕ} (m : Fin L) :
    Complex.exp (Complex.I * (antiperiodicMomentum L (antiperiodicPartner m) : ℂ)) =
      Complex.exp (-Complex.I * (antiperiodicMomentum L m : ℂ)) := by
  rw [antiperiodicMomentum_partner]; push_cast
  rw [show Complex.I * (2 * (Real.pi : ℂ) - (antiperiodicMomentum L m : ℂ)) =
      2 * Real.pi * Complex.I - Complex.I * (antiperiodicMomentum L m : ℂ) by ring,
    Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div, ← Complex.exp_neg, neg_mul]

private lemma exp_neg_I_partner {L : ℕ} (m : Fin L) :
    Complex.exp (-Complex.I * (antiperiodicMomentum L (antiperiodicPartner m) : ℂ)) =
      Complex.exp (Complex.I * (antiperiodicMomentum L m : ℂ)) := by
  have h := congrArg (starRingEnd ℂ) (exp_I_partner m)
  simp only [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, map_neg,
    neg_neg] at h; exact h

private lemma bond_dft {L : ℕ} (hL : 0 < L) (b : Bool) (m m' : Fin L) :
    ((L : ℂ)⁻¹) * ∑ j : Fin L, antiperiodicBondSign j *
        (Complex.exp ((if b then Complex.I else -Complex.I) * (antiperiodicMomentum L m : ℂ) *
          (j.1 : ℂ)) * Complex.exp (Complex.I * (antiperiodicMomentum L m' : ℂ) *
            (((j.1 + 1) % L : ℕ) : ℂ))) =
      if m' = (if b then antiperiodicPartner m else m) then
        Complex.exp ((if b then -Complex.I else Complex.I) * (antiperiodicMomentum L m : ℂ))
      else 0 := by
  have hs : ∀ j : Fin L, antiperiodicBondSign j *
      (Complex.exp ((if b then Complex.I else -Complex.I) * (antiperiodicMomentum L m : ℂ) *
        (j.1 : ℂ)) * Complex.exp (Complex.I * (antiperiodicMomentum L m' : ℂ) *
          (((j.1 + 1) % L : ℕ) : ℂ))) =
      Complex.exp (Complex.I * (antiperiodicMomentum L m' : ℂ)) * Complex.exp (Complex.I *
        ((if b then antiperiodicMomentum L m + antiperiodicMomentum L m'
          else antiperiodicMomentum L m' - antiperiodicMomentum L m : ℝ) : ℂ) * (j.1 : ℂ)) :=
    fun j ↦ by rw [mul_left_comm (antiperiodicBondSign j), antiperiodicBondSign_mul_exp,
      mul_left_comm, ← Complex.exp_add]; congr 2; cases b <;> simp <;> ring
  simp_rw [hs, ← Finset.mul_sum]; rw [mul_left_comm]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [antiperiodicDFT_orthogonality hL m' m]
    split_ifs with h <;> simp [h]
  · simp only [↓reduceIte]; rw [antiperiodicDFT_pair_orthogonality hL m m']
    split_ifs with h <;> simp [h, exp_I_partner]

private lemma bond_dft_conj {L : ℕ} (hL : 0 < L) (b : Bool) (m m' : Fin L) :
    ((L : ℂ)⁻¹) * ∑ j : Fin L, antiperiodicBondSign j *
        (Complex.exp ((if b then -Complex.I else Complex.I) * (antiperiodicMomentum L m : ℂ) *
          (j.1 : ℂ)) * Complex.exp (-Complex.I * (antiperiodicMomentum L m' : ℂ) *
            (((j.1 + 1) % L : ℕ) : ℂ))) =
      if m' = (if b then antiperiodicPartner m else m) then
        Complex.exp ((if b then Complex.I else -Complex.I) * (antiperiodicMomentum L m : ℂ))
      else 0 := by
  have h := congrArg (starRingEnd ℂ) (bond_dft hL b m m')
  cases b
  · by_cases h' : m' = m <;> simp only [Bool.false_eq_true, ↓reduceIte, h', map_mul, map_inv₀,
      Complex.conj_natCast, map_sum, conj_antiperiodicBondSign, ← Complex.exp_conj, Complex.conj_I,
      Complex.conj_ofReal, map_neg, neg_mul, neg_neg, map_zero] at h ⊢ <;> exact h
  · by_cases h' : m' = antiperiodicPartner m <;> simp only [↓reduceIte, h', map_mul, map_inv₀,
      Complex.conj_natCast, map_sum, conj_antiperiodicBondSign, ← Complex.exp_conj, Complex.conj_I,
      Complex.conj_ofReal, map_neg, neg_mul, neg_neg, map_zero] at h ⊢ <;> exact h

/-- Momentum-space Bogoliubov–de Gennes block decomposition of the quadratic antiperiodic
fermionic chain Hamiltonian for even $L \ge 2$. -/
theorem sum_antiperiodic_fermion_hamiltonian_eq {L : ℕ} (hL : 2 ≤ L) (hEven : Even L) (g : ℝ) :
    -(∑ j : Fin L, antiperiodicBondSign j •
        ((diracCreateOp j - diracAnnihilateOp j) ∘ₗ
          (diracCreateOp ⟨(j.1 + 1) % L, Nat.mod_lt _ j.pos⟩ +
            diracAnnihilateOp ⟨(j.1 + 1) % L, Nat.mod_lt _ j.pos⟩))) -
      (g : ℂ) • ∑ j : Fin L, ((2 : ℂ) • (diracCreateOp j ∘ₗ diracAnnihilateOp j) - LinearMap.id) =
      ∑ n : Fin (L / 2),
        (((-2 * (g + Real.cos (antiperiodicMomentum L ⟨n.1, by omega⟩)) : ℝ) : ℂ) •
          (antiperiodicCreateOp L ⟨n.1, by omega⟩ ∘ₗ antiperiodicAnnihilateOp L ⟨n.1, by omega⟩ +
            antiperiodicCreateOp L (antiperiodicPartner ⟨n.1, by omega⟩) ∘ₗ
              antiperiodicAnnihilateOp L (antiperiodicPartner ⟨n.1, by omega⟩) - LinearMap.id) -
          (2 * Complex.I * (Real.sin (antiperiodicMomentum L ⟨n.1, by omega⟩) : ℂ)) •
            (antiperiodicCreateOp L ⟨n.1, by omega⟩ ∘ₗ
              antiperiodicCreateOp L (antiperiodicPartner ⟨n.1, by omega⟩)) +
          (2 * Complex.I * (Real.sin (antiperiodicMomentum L ⟨n.1, by omega⟩) : ℂ)) •
            (antiperiodicAnnihilateOp L (antiperiodicPartner ⟨n.1, by omega⟩) ∘ₗ
              antiperiodicAnnihilateOp L ⟨n.1, by omega⟩)) := by
  have hLpos : 0 < L := by omega
  have hnum : ∑ j : Fin L, diracCreateOp j ∘ₗ diracAnnihilateOp j =
      ∑ m : Fin L, antiperiodicCreateOp L m ∘ₗ antiperiodicAnnihilateOp L m := by
    rw [show ∑ j : Fin L, diracCreateOp j ∘ₗ diracAnnihilateOp j =
        ∑ j : Fin L, (1 : ℂ) • (diracCreateOp j ∘ₗ diracAnnihilateOp j) by simp]
    simp_rw [diracCreateOp_eq_sum_antiperiodic hLpos, diracAnnihilateOp_eq_sum_antiperiodic hLpos]
    refine (sum_bilin_diag (fun _ ↦ 1) _ _ _ _ (fun m ↦ m) (fun _ ↦ 1) ?_).trans (by simp)
    intro m m'; rw [← antiperiodicDFT_orthogonality hLpos m' m]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have hcc : ∑ j : Fin L, antiperiodicBondSign j • (diracCreateOp j ∘ₗ
      diracCreateOp ⟨(j.1 + 1) % L, Nat.mod_lt _ j.pos⟩) = ∑ m : Fin L,
        Complex.exp (Complex.I * (antiperiodicMomentum L m : ℂ)) •
          (antiperiodicCreateOp L m ∘ₗ antiperiodicCreateOp L (antiperiodicPartner m)) := by
    simp_rw [diracCreateOp_eq_sum_antiperiodic hLpos]
    exact sum_bilin_diag _ _ _ _ _ antiperiodicPartner _ fun m m' ↦ by
      simpa only [↓reduceIte] using bond_dft_conj hLpos true m m'
  have hca : ∑ j : Fin L, antiperiodicBondSign j • (diracCreateOp j ∘ₗ
      diracAnnihilateOp ⟨(j.1 + 1) % L, Nat.mod_lt _ j.pos⟩) = ∑ m : Fin L,
        Complex.exp (Complex.I * (antiperiodicMomentum L m : ℂ)) •
          (antiperiodicCreateOp L m ∘ₗ antiperiodicAnnihilateOp L m) := by
    simp_rw [diracCreateOp_eq_sum_antiperiodic hLpos, diracAnnihilateOp_eq_sum_antiperiodic hLpos]
    exact sum_bilin_diag _ _ _ _ _ (fun m ↦ m) _ fun m m' ↦ by
      simpa only [Bool.false_eq_true, ↓reduceIte] using bond_dft hLpos false m m'
  have hac : ∑ j : Fin L, antiperiodicBondSign j • (diracAnnihilateOp j ∘ₗ
      diracCreateOp ⟨(j.1 + 1) % L, Nat.mod_lt _ j.pos⟩) = -(∑ m : Fin L,
        Complex.exp (-Complex.I * (antiperiodicMomentum L m : ℂ)) •
          (antiperiodicCreateOp L m ∘ₗ antiperiodicAnnihilateOp L m)) := by
    simp_rw [diracAnnihilateOp_eq_sum_antiperiodic hLpos, diracCreateOp_eq_sum_antiperiodic hLpos]
    rw [sum_bilin_diag _ _ _ _ _ (fun m ↦ m) _ fun m m' ↦ by
      simpa only [Bool.false_eq_true, ↓reduceIte] using bond_dft_conj hLpos false m m']
    have hcar : ∀ m : Fin L, antiperiodicAnnihilateOp L m ∘ₗ antiperiodicCreateOp L m =
        LinearMap.id - antiperiodicCreateOp L m ∘ₗ antiperiodicAnnihilateOp L m := fun m ↦
      eq_sub_of_add_eq (by simpa [anticommutatorOp_def] using
        anticommutatorOp_antiperiodicAnnihilateOp_createOp hLpos m m)
    simp_rw [hcar, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
      sum_exp_neg_antiperiodicMomentum hL, zero_smul, zero_sub]
  have haa : ∑ j : Fin L, antiperiodicBondSign j • (diracAnnihilateOp j ∘ₗ
      diracAnnihilateOp ⟨(j.1 + 1) % L, Nat.mod_lt _ j.pos⟩) = ∑ m : Fin L,
        Complex.exp (-Complex.I * (antiperiodicMomentum L m : ℂ)) •
          (antiperiodicAnnihilateOp L m ∘ₗ antiperiodicAnnihilateOp L (antiperiodicPartner m)) := by
    simp_rw [diracAnnihilateOp_eq_sum_antiperiodic hLpos]
    exact sum_bilin_diag _ _ _ _ _ antiperiodicPartner _ fun m m' ↦ by
      simpa only [↓reduceIte] using bond_dft hLpos true m m'
  have hid : (g : ℂ) • ∑ _j : Fin L, (LinearMap.id : QubitSpace L →ₗ[ℂ] QubitSpace L) =
      ∑ n : Fin (L / 2), (2 * ((g : ℂ) + (Real.cos (antiperiodicMomentum L ⟨n.1, by omega⟩) : ℂ))) •
        (LinearMap.id : QubitSpace L →ₗ[ℂ] QubitSpace L) := by
    have hcos0 : ∑ n : Fin (L / 2), (Real.cos (antiperiodicMomentum L ⟨n.1, by omega⟩) : ℂ) = 0 :=
      by exact_mod_cast sum_cos_antiperiodicMomentum_half hEven
    simp only [mul_add, add_smul, Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.mul_sum,
      hcos0, mul_zero, zero_smul, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1; rcases hEven with ⟨k, rfl⟩; rw [show (k + k) / 2 = k by omega]; push_cast; ring
  simp only [LinearMap.sub_comp, LinearMap.comp_add, smul_sub, smul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [hcc, hca, hac, haa, hnum, smul_smul, Finset.smul_sum, hid]
  simp only [sub_neg_eq_add]; simp_rw [sum_fin_eq_sum_half_add_partner hEven]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  set m : Fin L := ⟨n.1, by omega⟩; set mp := antiperiodicPartner m
  set θ := antiperiodicMomentum L m
  have he1 : Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I :=
    by rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have he2 : Complex.exp (-Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I :=
    by rw [show -Complex.I * (θ : ℂ) = (-(θ : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  have hcc_a : antiperiodicCreateOp L mp ∘ₗ antiperiodicCreateOp L m =
      -(antiperiodicCreateOp L m ∘ₗ antiperiodicCreateOp L mp) := eq_neg_of_add_eq_zero_left
    (by simpa [anticommutatorOp_def] using anticommutatorOp_antiperiodicCreateOp mp m)
  have haa_a : antiperiodicAnnihilateOp L m ∘ₗ antiperiodicAnnihilateOp L mp =
      -(antiperiodicAnnihilateOp L mp ∘ₗ antiperiodicAnnihilateOp L m) := eq_neg_of_add_eq_zero_left
    (by simpa [anticommutatorOp_def] using anticommutatorOp_antiperiodicAnnihilateOp m mp)
  rw [antiperiodicPartner_partner m, exp_I_partner m, exp_neg_I_partner m, hcc_a, haa_a, he1, he2]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_add]
  module

end QuantumInformation

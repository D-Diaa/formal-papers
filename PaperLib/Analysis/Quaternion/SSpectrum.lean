module

public import PaperLib.Analysis.Quaternion.AxialSphere

/-!
# Quaternionic Quadratic $S$-Pencils, $S$-Spectrum, and $S$-Resolvent Equations

This module develops the Colombo--Sabadini--Struppa theory of quadratic $S$-pencils, reciprocal
$S$-pencils, the $S$-spectrum, left and right $S$-resolvent operators, and the Chebyshev--Neumann
series on unital $\mathbb{R}$-algebras and complete normed $\mathbb{R}$-algebras:

1. **Quadratic and reciprocal $S$-pencils and $S$-spectrum**: $Q_r(A)$, $P_p(A)$, their inversion
   relation $Q_r(A) = \|r\|^2 P_{r^{-1}}(A)$ ($r \neq 0$), $\rho_S(A)$, and $\sigma_S(A)$.
2. **Axial symmetry, real spectral slice, and quaternionic scalars**: invariance along $[r]$ and
   under $\mathbb{R}$-algebra isomorphisms, $\sigma_S(A) \cap \mathbb{R} = \sigma_{\mathbb{R}}(A)$,
   $\sigma_S(c \cdot 1_B) = \{c\}$, and $\sigma_S(s) = [s]$ in $\mathbb{H}$ with
   $\sigma_S(\mathbf{i}) = \mathbb{S}$ and $\sigma_{\mathbb{R}}(\mathbf{i}) = \emptyset$.
3. **Left and right $S$-resolvents**: unique solutions $S_L^{-1}(r, A)$ and $S_R^{-1}(s, A)$ of the
   left and right $S$-resolvent equations and the mixed $S$-resolvent identity.
4. **Chebyshev--Neumann series and topology**: recurrence and growth bound for $c_n(p)$,
   $P_p(A)^{-1} = \sum_{n=0}^\infty c_n(p) A^n$ ($\|p\|\|A\| < 1$), openness of $\rho_S(A)$, and
   compactness of $\sigma_S(A)$.

## Main declarations

- `Quaternion.sQuadraticPencil`, `Quaternion.sReciprocalPencil`: pencils $Q_r(A)$ and $P_p(A)$.
- `Quaternion.sResolventSet`, `Quaternion.sSpectrum`: $\rho_S(A)$ and $\sigma_S(A)$.
- `Quaternion.coe_real_mem_sSpectrum_iff`: real slice bridge $\sigma_S(A) \cap \mathbb{R} =
  \sigma_{\mathbb{R}}(A)$.
- `Quaternion.sSpectrum_quaternion`, `Quaternion.sSpectrum_imI`: $\sigma_S(s) = [s]$ and
  $\sigma_S(\mathbf{i}) = \mathbb{S}$ in $\mathbb{H}$.
- `Quaternion.sResolventLeft`, `Quaternion.sResolventRight`: $S_L^{-1}(r, A)$ and $S_R^{-1}(r, A)$.
- `Quaternion.existsUnique_left_sResolvent_equation`,
  `Quaternion.existsUnique_right_sResolvent_equation`,
  `Quaternion.sResolventRight_mul_sResolventLeft_sub_smul`: $S$-resolvent equations.
- `Quaternion.sChebyshevQuat`, `Quaternion.sChebyshevCoeff`,
  `Quaternion.ringInverse_sReciprocalPencil_eq_tsum`: Chebyshev--Neumann expansion of $P_p(A)^{-1}$.
- `Quaternion.isOpen_sResolventSet`, `Quaternion.isClosed_sSpectrum`,
  `Quaternion.isCompact_sSpectrum`: openness of $\rho_S(A)$ and compactness of $\sigma_S(A)$.
-/

@[expose] public section

open Filter Topology
open scoped Quaternion RealInnerProductSpace

namespace Quaternion

/-! ### 1. Quadratic and reciprocal $S$-pencils and the $S$-spectrum -/

section PencilsAndSpectrum

variable {B : Type*} [Ring B] [Algebra ℝ B]

/-- The quadratic $S$-pencil $Q_r(A) = A^2 - (2\,\mathrm{Re}(r)) \cdot A + \|r\|^2 \cdot 1_B$ of an
element $A$ in a unital $\mathbb{R}$-algebra $B$ at $r \in \mathbb{H}$. -/
noncomputable def sQuadraticPencil (r : ℍ) (A : B) : B :=
  A ^ 2 - (2 * r.re) • A + (‖r‖ ^ 2) • (1 : B)

/-- Definitional unfolding of `Quaternion.sQuadraticPencil`. -/
theorem sQuadraticPencil_def (r : ℍ) (A : B) :
    sQuadraticPencil r A = A ^ 2 - (2 * r.re) • A + (‖r‖ ^ 2) • (1 : B) := rfl

/-- At $r = 0$, the quadratic $S$-pencil reduces to $Q_0(A) = A^2$. -/
@[simp, grind =]
theorem sQuadraticPencil_zero (A : B) : sQuadraticPencil 0 A = A ^ 2 := by
  simp [sQuadraticPencil_def]

/-- Every element $A \in B$ commutes with its quadratic $S$-pencil $Q_r(A)$. -/
theorem sQuadraticPencil_commute_self (r : ℍ) (A : B) : Commute A (sQuadraticPencil r A) := by
  rw [sQuadraticPencil_def]
  exact (((Commute.refl A).pow_right 2).sub_right
    ((Commute.refl A).smul_right (2 * r.re))).add_right ((Commute.one_right A).smul_right (‖r‖ ^ 2))

/-- The reciprocal $S$-pencil $P_p(A) = \|p\|^2 \cdot A^2 - (2\,\mathrm{Re}(p)) \cdot A + 1_B$ of
an element $A$ in a unital $\mathbb{R}$-algebra $B$ at $p \in \mathbb{H}$. -/
noncomputable def sReciprocalPencil (p : ℍ) (A : B) : B :=
  (‖p‖ ^ 2) • A ^ 2 - (2 * p.re) • A + 1

/-- Definitional unfolding of `Quaternion.sReciprocalPencil`. -/
theorem sReciprocalPencil_def (p : ℍ) (A : B) :
    sReciprocalPencil p A = (‖p‖ ^ 2) • A ^ 2 - (2 * p.re) • A + 1 := rfl

/-- At $p = 0$, the reciprocal $S$-pencil reduces to $P_0(A) = 1_B$. -/
@[simp, grind =]
theorem sReciprocalPencil_zero (A : B) : sReciprocalPencil 0 A = 1 := by
  simp [sReciprocalPencil_def]

/-- Every element $A \in B$ commutes with its reciprocal $S$-pencil $P_p(A)$. -/
theorem sReciprocalPencil_commute_self (p : ℍ) (A : B) : Commute A (sReciprocalPencil p A) := by
  rw [sReciprocalPencil_def]
  exact ((((Commute.refl A).pow_right 2).smul_right (‖p‖ ^ 2)).sub_right
    ((Commute.refl A).smul_right (2 * p.re))).add_right (Commute.one_right A)

/-- For $r \in \mathbb{H} \setminus \{0\}$, $Q_r(A) = \|r\|^2 \cdot P_{r^{-1}}(A)$. -/
theorem sQuadraticPencil_eq_norm_sq_smul_sReciprocalPencil_inv {r : ℍ} (hr : r ≠ 0) (A : B) :
    sQuadraticPencil r A = (‖r‖ ^ 2) • sReciprocalPencil r⁻¹ A := by
  have hsq : ‖r‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hr)
  have hre : (r⁻¹).re = (‖r‖ ^ 2)⁻¹ * r.re := by
    rw [inv_def, normSq_eq_norm_mul_self, ← sq, re_smul, re_star, smul_eq_mul]
  rw [sQuadraticPencil_def, sReciprocalPencil_def, smul_add, smul_sub, smul_smul, smul_smul,
    norm_inv, inv_pow, mul_inv_cancel₀ hsq, one_smul, hre]
  have hmid : ‖r‖ ^ 2 * (2 * ((‖r‖ ^ 2)⁻¹ * r.re)) = 2 * r.re := by
    calc ‖r‖ ^ 2 * (2 * ((‖r‖ ^ 2)⁻¹ * r.re))
        = 2 * (‖r‖ ^ 2 * (‖r‖ ^ 2)⁻¹) * r.re := by ring
      _ = 2 * r.re := by rw [mul_inv_cancel₀ hsq, mul_one]
  rw [hmid]

end PencilsAndSpectrum

section SpectrumDefs

/-- The $S$-resolvent set $\rho_S(A) = \{r \in \mathbb{H} \mid Q_r(A) \text{ is a unit in } B\}$. -/
def sResolventSet (B : Type*) [Ring B] [Algebra ℝ B] (A : B) : Set ℍ :=
  {r : ℍ | IsUnit (sQuadraticPencil r A)}

/-- Definitional unfolding of `Quaternion.sResolventSet`. -/
theorem sResolventSet_def (B : Type*) [Ring B] [Algebra ℝ B] (A : B) :
    sResolventSet B A = {r : ℍ | IsUnit (sQuadraticPencil r A)} := rfl

/-- The $S$-spectrum $\sigma_S(A) = \mathbb{H} \setminus \rho_S(A)$ of $A \in B$. -/
def sSpectrum (B : Type*) [Ring B] [Algebra ℝ B] (A : B) : Set ℍ := (sResolventSet B A)ᶜ

/-- Definitional unfolding of `Quaternion.sSpectrum`. -/
theorem sSpectrum_def (B : Type*) [Ring B] [Algebra ℝ B] (A : B) :
    sSpectrum B A = (sResolventSet B A)ᶜ := rfl

variable {B : Type*} [Ring B] [Algebra ℝ B]

/-- Membership in $\rho_S(A)$: $r \in \rho_S(A)$ iff $Q_r(A)$ is a unit in $B$. -/
@[simp, grind =]
theorem mem_sResolventSet_iff {r : ℍ} {A : B} :
    r ∈ sResolventSet B A ↔ IsUnit (sQuadraticPencil r A) := Iff.rfl

/-- Membership in $\sigma_S(A)$: $r \in \sigma_S(A)$ iff $Q_r(A)$ is not a unit in $B$. -/
@[simp, grind =]
theorem mem_sSpectrum_iff {r : ℍ} {A : B} :
    r ∈ sSpectrum B A ↔ ¬ IsUnit (sQuadraticPencil r A) := Iff.rfl

/-- The complement of the $S$-resolvent set is the $S$-spectrum. -/
theorem compl_sResolventSet (A : B) : (sResolventSet B A)ᶜ = sSpectrum B A := rfl

/-- The complement of the $S$-spectrum is the $S$-resolvent set. -/
theorem compl_sSpectrum (A : B) : (sSpectrum B A)ᶜ = sResolventSet B A := compl_compl _

private lemma commute_ringInverse_sQuadraticPencil {r : ℍ} {A : B} (hr : r ∈ sResolventSet B A) :
    Commute A (Ring.inverse (sQuadraticPencil r A)) := by
  have hQ : IsUnit (sQuadraticPencil r A) := mem_sResolventSet_iff.mp hr
  have hcomm := (sQuadraticPencil_commute_self r A).eq
  change A * Ring.inverse (sQuadraticPencil r A) = Ring.inverse (sQuadraticPencil r A) * A
  calc A * Ring.inverse (sQuadraticPencil r A)
      = (Ring.inverse (sQuadraticPencil r A) * sQuadraticPencil r A) *
          (A * Ring.inverse (sQuadraticPencil r A)) := by
          rw [Ring.inverse_mul_cancel _ hQ, one_mul]
    _ = Ring.inverse (sQuadraticPencil r A) * (sQuadraticPencil r A * A) *
          Ring.inverse (sQuadraticPencil r A) := by simp only [mul_assoc]
    _ = Ring.inverse (sQuadraticPencil r A) * A *
          (sQuadraticPencil r A * Ring.inverse (sQuadraticPencil r A)) := by
          rw [← hcomm]; simp only [mul_assoc]
    _ = Ring.inverse (sQuadraticPencil r A) * A := by rw [Ring.mul_inverse_cancel _ hQ, mul_one]

end SpectrumDefs

/-! ### 2. Axial symmetry, real spectral slice, and quaternionic scalar $S$-spectra -/

section AxialSymmetryAndBridge

variable {B : Type*} [Ring B] [Algebra ℝ B]

/-- The quadratic $S$-pencil $Q_r(A)$ is constant on every axial $2$-sphere $[p]$. -/
theorem sQuadraticPencil_eq_of_mem_sAxialSphere {p q : ℍ} (h : q ∈ sAxialSphere p) (A : B) :
    sQuadraticPencil q A = sQuadraticPencil p A := by
  obtain ⟨hre, hnorm⟩ := mem_sAxialSphere_iff.mp h
  rw [sQuadraticPencil_def, sQuadraticPencil_def, hre, hnorm]

/-- The quadratic $S$-pencil is invariant under conjugation: $Q_{\bar{r}}(A) = Q_r(A)$. -/
@[simp, grind =]
theorem sQuadraticPencil_star (r : ℍ) (A : B) :
    sQuadraticPencil (star r) A = sQuadraticPencil r A :=
  sQuadraticPencil_eq_of_mem_sAxialSphere (star_mem_sAxialSphere r) A

/-- Conjugating $r \in \mathbb{H}$ by any unit $u \in \mathbb{H}^\times$ preserves $Q_r(A)$. -/
theorem sQuadraticPencil_conj_unit (u : ℍˣ) (r : ℍ) (A : B) :
    sQuadraticPencil ((u : ℍ) * r * ↑u⁻¹) A = sQuadraticPencil r A :=
  sQuadraticPencil_eq_of_mem_sAxialSphere (mem_sAxialSphere_iff_exists_isUnit_conj.mpr ⟨u, rfl⟩) A

/-- Conjugating $r \in \mathbb{H}$ by any nonzero quaternion $u \neq 0$ preserves $Q_r(A)$. -/
theorem sQuadraticPencil_conj_of_ne_zero {u : ℍ} (hu : u ≠ 0) (r : ℍ) (A : B) :
    sQuadraticPencil (u * r * u⁻¹) A = sQuadraticPencil r A := by
  simpa [Units.val_inv_eq_inv_val] using sQuadraticPencil_conj_unit (Units.mk0 u hu) r A

/-- The $S$-resolvent set $\rho_S(A)$ is axially symmetric in $\mathbb{H}$. -/
theorem isAxiallySymmetric_sResolventSet (A : B) : IsAxiallySymmetric (sResolventSet B A) :=
  isAxiallySymmetric_iff.mpr fun _ hp _ hq ↦ by
    simpa [sQuadraticPencil_eq_of_mem_sAxialSphere hq A] using hp

/-- The $S$-spectrum $\sigma_S(A)$ is axially symmetric in $\mathbb{H}$. -/
theorem isAxiallySymmetric_sSpectrum (A : B) : IsAxiallySymmetric (sSpectrum B A) := by
  rw [sSpectrum_def]; exact (isAxiallySymmetric_sResolventSet A).compl

/-- An axial $2$-sphere $[r]$ is contained in $\sigma_S(A)$ if and only if $r \in \sigma_S(A)$. -/
theorem sAxialSphere_subset_sSpectrum_iff {r : ℍ} {A : B} :
    sAxialSphere r ⊆ sSpectrum B A ↔ r ∈ sSpectrum B A :=
  ⟨fun h ↦ h (self_mem_sAxialSphere r),
    fun hr ↦ isAxiallySymmetric_iff.mp (isAxiallySymmetric_sSpectrum A) r hr⟩

/-- An axial $2$-sphere $[r]$ is contained in $\rho_S(A)$ if and only if $r \in \rho_S(A)$. -/
theorem sAxialSphere_subset_sResolventSet_iff {r : ℍ} {A : B} :
    sAxialSphere r ⊆ sResolventSet B A ↔ r ∈ sResolventSet B A :=
  ⟨fun h ↦ h (self_mem_sAxialSphere r),
    fun hr ↦ isAxiallySymmetric_iff.mp (isAxiallySymmetric_sResolventSet A) r hr⟩

/-- Quaternionic conjugation preserves membership in $\sigma_S(A)$. -/
@[grind =]
theorem star_mem_sSpectrum_iff {r : ℍ} {A : B} : star r ∈ sSpectrum B A ↔ r ∈ sSpectrum B A := by
  simp

/-- Quaternionic conjugation preserves membership in $\rho_S(A)$. -/
@[grind =]
theorem star_mem_sResolventSet_iff {r : ℍ} {A : B} :
    star r ∈ sResolventSet B A ↔ r ∈ sResolventSet B A := by simp

section AlgHomInvariance

variable {B' : Type*} [Ring B'] [Algebra ℝ B']

/-- Unital $\mathbb{R}$-algebra homomorphisms intertwine the quadratic $S$-pencil. -/
theorem map_sQuadraticPencil {F : Type*} [FunLike F B B'] [AlgHomClass F ℝ B B']
    (Φ : F) (r : ℍ) (A : B) : Φ (sQuadraticPencil r A) = sQuadraticPencil r (Φ A) := by
  simp [sQuadraticPencil_def, map_pow]

/-- Unital $\mathbb{R}$-algebra homomorphisms intertwine the reciprocal $S$-pencil. -/
theorem map_sReciprocalPencil {F : Type*} [FunLike F B B'] [AlgHomClass F ℝ B B']
    (Φ : F) (p : ℍ) (A : B) : Φ (sReciprocalPencil p A) = sReciprocalPencil p (Φ A) := by
  simp [sReciprocalPencil_def, map_pow]

/-- Unital $\mathbb{R}$-algebra equivalences preserve the $S$-resolvent set. -/
@[simp, grind =]
theorem sResolventSet_algEquiv {F : Type*} [EquivLike F B B'] [AlgEquivClass F ℝ B B']
    (Φ : F) (A : B) : sResolventSet B' (Φ A) = sResolventSet B A := by
  let e : B ≃ₐ[ℝ] B' := AlgEquiv.ofClass Φ
  have he : e A = Φ A := rfl
  ext r
  simp only [mem_sResolventSet_iff, ← he]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := h.map e.symm; rwa [map_sQuadraticPencil e.symm, e.symm_apply_apply] at h'
  · have h' := h.map e; rwa [map_sQuadraticPencil e] at h'

/-- Unital $\mathbb{R}$-algebra equivalences preserve the $S$-spectrum. -/
@[simp, grind =]
theorem sSpectrum_algEquiv {F : Type*} [EquivLike F B B'] [AlgEquivClass F ℝ B B']
    (Φ : F) (A : B) : sSpectrum B' (Φ A) = sSpectrum B A := by
  rw [sSpectrum_def, sSpectrum_def, sResolventSet_algEquiv]

end AlgHomInvariance

/-- At any real scalar $t \in \mathbb{R} \subseteq \mathbb{H}$, $Q_t(A) = (A - t \cdot 1_B)^2$. -/
theorem sQuadraticPencil_coe_real (t : ℝ) (A : B) :
    sQuadraticPencil (t : ℍ) A = (A - t • (1 : B)) ^ 2 := by
  have hnorm : ‖(t : ℍ)‖ ^ 2 = t ^ 2 := by rw [norm_coe, Real.norm_eq_abs, sq_abs]
  rw [sQuadraticPencil_def, re_coe, hnorm, sq, sq, sq, sub_mul, mul_sub, mul_sub, mul_smul_comm,
    mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul, mul_one, one_mul, mul_one, two_mul,
    add_smul]
  abel

/-- Real slice bridge: $(t : \mathbb{H}) \in \rho_S(A) \iff t \notin \sigma_{\mathbb{R}}(A)$. -/
theorem coe_real_mem_sResolventSet_iff (t : ℝ) (A : B) :
    (t : ℍ) ∈ sResolventSet B A ↔ t ∉ spectrum ℝ A := by
  have hneg : A - t • (1 : B) = -(algebraMap ℝ B t - A) := by
    rw [Algebra.algebraMap_eq_smul_one, neg_sub]
  rw [mem_sResolventSet_iff, sQuadraticPencil_coe_real, sq, (Commute.refl _).isUnit_mul_iff,
    and_self, hneg, IsUnit.neg_iff, spectrum.notMem_iff]

/-- Real slice bridge: $(t : \mathbb{H}) \in \sigma_S(A) \iff t \in \sigma_{\mathbb{R}}(A)$. -/
theorem coe_real_mem_sSpectrum_iff (t : ℝ) (A : B) :
    (t : ℍ) ∈ sSpectrum B A ↔ t ∈ spectrum ℝ A := by
  simpa [sSpectrum_def] using (coe_real_mem_sResolventSet_iff t A).not

/-- For any $c \in \mathbb{R}$ and $r \in \mathbb{H}$,
$Q_r(\mathrm{algebraMap}_{\mathbb{R}, B}(c)) = \|r - c\|^2 \cdot 1_B$. -/
theorem sQuadraticPencil_algebraMap_real (c : ℝ) (r : ℍ) :
    sQuadraticPencil r (algebraMap ℝ B c) = (‖r - (c : ℍ)‖ ^ 2) • (1 : B) := by
  have hinner : ⟪r, (c : ℍ)⟫ = r.re * c := by
    rw [inner_def, star_coe, mul_coe_eq_smul, re_smul, smul_eq_mul, mul_comm]
  have hnorm : ‖r - (c : ℍ)‖ ^ 2 = c ^ 2 - 2 * r.re * c + ‖r‖ ^ 2 := by
    rw [norm_sub_sq_real, hinner, norm_coe, Real.norm_eq_abs, sq_abs]; ring
  rw [sQuadraticPencil_def, ← map_pow, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, smul_smul, hnorm, add_smul, sub_smul]

section NontrivialRealScalars
variable [Nontrivial B]

/-- In a nontrivial unital $\mathbb{R}$-algebra $B$, $\sigma_S(c \cdot 1_B) = \{c\}$. -/
@[simp, grind =]
theorem sSpectrum_algebraMap_real (c : ℝ) : sSpectrum B (algebraMap ℝ B c) = {(c : ℍ)} := by
  ext r
  rw [mem_sSpectrum_iff, sQuadraticPencil_algebraMap_real, ← Algebra.algebraMap_eq_smul_one,
    Set.mem_singleton_iff]
  have hunit : IsUnit (algebraMap ℝ B (‖r - (c : ℍ)‖ ^ 2)) ↔ ‖r - (c : ℍ)‖ ^ 2 ≠ 0 := by
    refine ⟨fun hu h0 ↦ ?_, fun hne ↦ (IsUnit.mk0 _ hne).map (algebraMap ℝ B)⟩
    rw [h0, map_zero] at hu; exact not_isUnit_zero hu
  rw [hunit, not_not, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- In a nontrivial unital $\mathbb{R}$-algebra $B$, $\sigma_S(0) = \{0\}$. -/
@[simp, grind =]
theorem sSpectrum_zero : sSpectrum B (0 : B) = {0} := by
  simpa using sSpectrum_algebraMap_real (B := B) 0

end NontrivialRealScalars
end AxialSymmetryAndBridge

section QuaternionScalars

/-- Characteristic quadratic identity $s^2 - 2\,\mathrm{Re}(s)\,s + \|s\|^2 = 0$ on $\mathbb{H}$. -/
theorem sq_sub_two_re_smul_add_norm_sq (s : ℍ) :
    s ^ 2 - (2 * s.re) • s + (‖s‖ ^ 2) • (1 : ℍ) = 0 := by
  have hnsq : ‖s‖ ^ 2 = s.re ^ 2 + s.imI ^ 2 + s.imJ ^ 2 + s.imK ^ 2 := by
    rw [sq, ← normSq_eq_norm_mul_self, normSq_def']
  rw [hnsq, sq]
  ext
  · simp only [re_add, re_sub, re_mul, re_smul, re_one, re_zero, smul_eq_mul]; ring
  · simp only [imI_add, imI_sub, imI_mul, imI_smul, imI_one, imI_zero, smul_eq_mul]; ring
  · simp only [imJ_add, imJ_sub, imJ_mul, imJ_smul, imJ_one, imJ_zero, smul_eq_mul]; ring
  · simp only [imK_add, imK_sub, imK_mul, imK_smul, imK_one, imK_zero, smul_eq_mul]; ring

/-- Every quaternion $s \in \mathbb{H}$ satisfies $Q_s(s) = 0$. -/
@[simp, grind =]
theorem sQuadraticPencil_self (s : ℍ) : sQuadraticPencil s s = 0 :=
  sq_sub_two_re_smul_add_norm_sq s

/-- Linearized formula $Q_r(s) = 2(\mathrm{Re}(s) - \mathrm{Re}(r)) s + (\|r\|^2 - \|s\|^2)$. -/
theorem sQuadraticPencil_quaternion_eq (r s : ℍ) :
    sQuadraticPencil r s = (2 * (s.re - r.re)) • s + (‖r‖ ^ 2 - ‖s‖ ^ 2) • (1 : ℍ) := by
  calc sQuadraticPencil r s
      = sQuadraticPencil r s - (s ^ 2 - (2 * s.re) • s + (‖s‖ ^ 2) • (1 : ℍ)) := by
          rw [sq_sub_two_re_smul_add_norm_sq, sub_zero]
    _ = (2 * (s.re - r.re)) • s + (‖r‖ ^ 2 - ‖s‖ ^ 2) • (1 : ℍ) := by
          rw [sQuadraticPencil_def, mul_sub, sub_smul, sub_smul]; abel

/-- In $B = \mathbb{H}$, $Q_r(s) = 0$ if and only if $r \in [s]$. -/
theorem sQuadraticPencil_quaternion_eq_zero_iff {r s : ℍ} :
    sQuadraticPencil r s = 0 ↔ r ∈ sAxialSphere s := by
  constructor
  · intro h0
    by_cases him : s.im = 0
    · have hs : s = algebraMap ℝ ℍ s.re := by simpa [him] using (re_add_im s).symm
      rw [hs, sQuadraticPencil_algebraMap_real] at h0
      have hsq : ‖r - (s.re : ℍ)‖ ^ 2 = 0 := by simpa using congrArg QuaternionAlgebra.re h0
      have hr : r = s := by
        rw [hs]; exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      exact hr ▸ self_mem_sAxialSphere s
    · have hlin := h0
      rw [sQuadraticPencil_quaternion_eq] at hlin
      have him0 : (2 * (s.re - r.re)) • s.im = 0 := by
        have h1 := congrArg QuaternionAlgebra.im hlin
        rwa [QuaternionAlgebra.im_add, QuaternionAlgebra.im_smul, QuaternionAlgebra.im_smul,
          QuaternionAlgebra.im_one, smul_zero, add_zero, QuaternionAlgebra.im_zero] at h1
      have hre : r.re = s.re := by
        rcases smul_eq_zero.mp him0 with hscalar | hcontra
        · linarith
        · exact (him hcontra).elim
      have hnorm_sq : ‖r‖ ^ 2 = ‖s‖ ^ 2 := by
        rw [hre, sub_self, mul_zero, zero_smul, zero_add] at hlin
        have : ‖r‖ ^ 2 - ‖s‖ ^ 2 = 0 := by simpa using congrArg QuaternionAlgebra.re hlin
        linarith
      have hnorm : ‖r‖ = ‖s‖ := by
        rw [← abs_of_nonneg (norm_nonneg r), ← Real.sqrt_sq_eq_abs, hnorm_sq,
          Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg s)]
      exact mem_sAxialSphere_iff.mpr ⟨hre, hnorm⟩
  · intro hr
    rw [sQuadraticPencil_eq_of_mem_sAxialSphere hr s, sQuadraticPencil_self]

/-- For every $s \in \mathbb{H}$, $\sigma_S(s) = [s]$ in $\mathbb{H}$. -/
@[simp, grind =]
theorem sSpectrum_quaternion (s : ℍ) : sSpectrum ℍ s = sAxialSphere s := by
  ext r
  rw [mem_sSpectrum_iff, isUnit_iff_ne_zero, not_not, sQuadraticPencil_quaternion_eq_zero_iff]

/-- For every $s \in \mathbb{H}$, $\rho_S(s) = \mathbb{H} \setminus [s]$ in $\mathbb{H}$. -/
@[simp, grind =]
theorem sResolventSet_quaternion (s : ℍ) : sResolventSet ℍ s = (sAxialSphere s)ᶜ :=
  (compl_sSpectrum s).symm.trans (congrArg compl (sSpectrum_quaternion s))

/-- Formula $Q_r(\mathbf{i}) = (\|r\|^2 - 1) - 2\,\mathrm{Re}(r)\,\mathbf{i}$ in $\mathbb{H}$. -/
theorem sQuadraticPencil_imI (r : ℍ) :
    sQuadraticPencil r (⟨0, 1, 0, 0⟩ : ℍ) =
      (‖r‖ ^ 2 - 1) • (1 : ℍ) - (2 * r.re) • (⟨0, 1, 0, 0⟩ : ℍ) := by
  have hI := imI_mem_imaginaryUnitSphere
  rw [sQuadraticPencil_quaternion_eq, re_eq_zero_of_mem_imaginaryUnitSphere hI,
    norm_eq_one_of_mem_imaginaryUnitSphere hI, zero_sub, mul_neg, neg_smul, one_pow]
  abel

/-- In $\mathbb{H}$, $\sigma_S(\mathbf{i}) = \mathbb{S}$. -/
theorem sSpectrum_imI : sSpectrum ℍ (⟨0, 1, 0, 0⟩ : ℍ) = imaginaryUnitSphere :=
  (sSpectrum_quaternion _).trans sAxialSphere_imI_eq_imaginaryUnitSphere

/-- Active witness: $\mathbf{i} \in \sigma_S(\mathbf{i})$. -/
theorem imI_mem_sSpectrum_imI : (⟨0, 1, 0, 0⟩ : ℍ) ∈ sSpectrum ℍ (⟨0, 1, 0, 0⟩ : ℍ) :=
  sSpectrum_imI.symm ▸ imI_mem_imaginaryUnitSphere

/-- Active witness: $-\mathbf{i} \in \sigma_S(\mathbf{i})$. -/
theorem neg_imI_mem_sSpectrum_imI : -(⟨0, 1, 0, 0⟩ : ℍ) ∈ sSpectrum ℍ (⟨0, 1, 0, 0⟩ : ℍ) := by
  rw [sSpectrum_imI, neg_mem_imaginaryUnitSphere_iff]; exact imI_mem_imaginaryUnitSphere

/-- Non-tautology witness: $0 \notin \sigma_S(\mathbf{i})$. -/
theorem zero_notMem_sSpectrum_imI : (0 : ℍ) ∉ sSpectrum ℍ (⟨0, 1, 0, 0⟩ : ℍ) :=
  sSpectrum_imI.symm ▸ zero_notMem_imaginaryUnitSphere

/-- Classical real spectrum emptiness: $\sigma_{\mathbb{R}}(\mathbf{i}) = \emptyset$. -/
theorem spectrum_real_imI_eq_empty : spectrum ℝ (⟨0, 1, 0, 0⟩ : ℍ) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ ?_
  have htS : (t : ℍ) ∈ imaginaryUnitSphere := by
    rw [← sSpectrum_imI, coe_real_mem_sSpectrum_iff]; exact ht
  obtain ⟨hre, hnorm⟩ := mem_imaginaryUnitSphere_iff.mp htS
  rw [re_coe] at hre; subst hre; simp at hnorm

end QuaternionScalars

/-! ### 3. Left and right $S$-resolvent operators and mixed resolvent identity -/

section SResolventDefs

variable {B : Type*} [Ring B] [Algebra ℝ B] [Module ℍ B]

/-- The left $S$-resolvent operator $S_L^{-1}(r, A) = -Q_r(A)^{-1} (A - \bar{r} \cdot 1_B)$,
totalized by $0$ outside $\rho_S(A)$ via `Ring.inverse`. -/
noncomputable def sResolventLeft (r : ℍ) (A : B) : B :=
  -Ring.inverse (sQuadraticPencil r A) * (A - star r • (1 : B))

/-- Definitional unfolding of `Quaternion.sResolventLeft`. -/
theorem sResolventLeft_def (r : ℍ) (A : B) :
    sResolventLeft r A = -Ring.inverse (sQuadraticPencil r A) * (A - star r • (1 : B)) := rfl

/-- The right $S$-resolvent operator $S_R^{-1}(r, A) = -(A - \bar{r} \cdot 1_B) Q_r(A)^{-1}$,
totalized by $0$ outside $\rho_S(A)$ via `Ring.inverse`. -/
noncomputable def sResolventRight (r : ℍ) (A : B) : B :=
  -(A - star r • (1 : B)) * Ring.inverse (sQuadraticPencil r A)

/-- Definitional unfolding of `Quaternion.sResolventRight`. -/
theorem sResolventRight_def (r : ℍ) (A : B) :
    sResolventRight r A = -(A - star r • (1 : B)) * Ring.inverse (sQuadraticPencil r A) := rfl

/-- For $r \in \sigma_S(A)$, the totalized left $S$-resolvent vanishes. -/
theorem sResolventLeft_eq_zero_of_mem_sSpectrum {r : ℍ} {A : B} (hr : r ∈ sSpectrum B A) :
    sResolventLeft r A = 0 := by
  rw [sResolventLeft_def, Ring.inverse_non_unit _ (mem_sSpectrum_iff.mp hr), neg_zero, zero_mul]

/-- For $r \in \sigma_S(A)$, the totalized right $S$-resolvent vanishes. -/
theorem sResolventRight_eq_zero_of_mem_sSpectrum {r : ℍ} {A : B} (hr : r ∈ sSpectrum B A) :
    sResolventRight r A = 0 := by
  rw [sResolventRight_def, Ring.inverse_non_unit _ (mem_sSpectrum_iff.mp hr), mul_zero]

end SResolventDefs

section SResolventQuaternion

/-- In $B = \mathbb{H}$, $S_L^{-1}(r, q) = -Q_r(q)^{-1} (q - \bar{r})$. -/
theorem sResolventLeft_quaternion (r q : ℍ) :
    sResolventLeft r q = -(sQuadraticPencil r q)⁻¹ * (q - star r) := by
  rw [sResolventLeft_def, Ring.inverse_eq_inv', smul_eq_mul, mul_one]

/-- In $B = \mathbb{H}$, $S_R^{-1}(r, q) = -(q - \bar{r}) Q_r(q)^{-1}$. -/
theorem sResolventRight_quaternion (r q : ℍ) :
    sResolventRight r q = -(q - star r) * (sQuadraticPencil r q)⁻¹ := by
  rw [sResolventRight_def, Ring.inverse_eq_inv', smul_eq_mul, mul_one]

end SResolventQuaternion

section SResolventEquations

private lemma smul_one_mul_eq_smul {B : Type*} [Ring B] [Module ℍ B] [IsScalarTower ℍ B B]
    (q : ℍ) (x : B) : (q • (1 : B)) * x = q • x := by rw [smul_mul_assoc, one_mul]

private lemma smul_one_mul_smul_one {B : Type*} [Ring B] [Module ℍ B] [IsScalarTower ℍ B B]
    (q₁ q₂ : ℍ) : (q₁ • (1 : B)) * (q₂ • (1 : B)) = (q₁ * q₂) • (1 : B) := by
  rw [smul_one_mul_eq_smul, mul_smul]

private lemma coe_real_smul_eq_smul {B : Type*} [Ring B] [Algebra ℝ B] [Module ℍ B]
    [IsScalarTower ℝ ℍ B] (c : ℝ) (x : B) : (c : ℍ) • x = c • x := by
  rw [← mul_one (c : ℍ), coe_mul_eq_smul, smul_assoc, one_smul]

private lemma add_star_smul_eq {B : Type*} [Ring B] [Algebra ℝ B] [Module ℍ B]
    [IsScalarTower ℝ ℍ B] (q : ℍ) (x : B) : (q + star q) • x = (2 * q.re) • x := by
  have hq : q + star q = ((2 * q.re : ℝ) : ℍ) := by ext <;> simp [two_mul]
  rw [hq, coe_real_smul_eq_smul]

private lemma star_mul_self_smul_eq {B : Type*} [Ring B] [Algebra ℝ B] [Module ℍ B]
    [IsScalarTower ℝ ℍ B] (q : ℍ) (x : B) : (star q * q) • x = (‖q‖ ^ 2) • x := by
  have hq : star q * q = ((‖q‖ ^ 2 : ℝ) : ℍ) := by
    rw [star_mul_self, normSq_eq_norm_mul_self, sq]
  rw [hq, coe_real_smul_eq_smul]

private lemma self_mul_star_smul_eq {B : Type*} [Ring B] [Algebra ℝ B] [Module ℍ B]
    [IsScalarTower ℝ ℍ B] (q : ℍ) (x : B) : (q * star q) • x = (‖q‖ ^ 2) • x := by
  have hq : q * star q = ((‖q‖ ^ 2 : ℝ) : ℍ) := by
    rw [self_mul_star, normSq_eq_norm_mul_self, sq]
  rw [hq, coe_real_smul_eq_smul]

variable {B : Type*} [Ring B] [Algebra ℝ B] [Module ℍ B] [IsScalarTower ℝ ℍ B]
  [IsScalarTower ℍ B B]

private lemma left_factor_sQuadraticPencil (r : ℍ) (A : B) :
    (A - star r • (1 : B)) * (r • (1 : B)) - A * (A - star r • (1 : B)) =
      -sQuadraticPencil r A := by
  have hsum : A * (r • (1 : B)) + A * (star r • (1 : B)) = (2 * r.re) • A := by
    rw [← mul_add, ← add_smul, add_star_smul_eq, mul_smul_comm, mul_one]
  calc (A - star r • (1 : B)) * (r • (1 : B)) - A * (A - star r • (1 : B))
      = (A * (r • (1 : B)) + A * (star r • (1 : B))) -
          (star r • (1 : B)) * (r • (1 : B)) - A ^ 2 := by rw [sub_mul, mul_sub, sq]; abel
    _ = (2 * r.re) • A - (‖r‖ ^ 2) • (1 : B) - A ^ 2 := by
          rw [hsum, smul_one_mul_smul_one, star_mul_self_smul_eq]
    _ = -sQuadraticPencil r A := by rw [sQuadraticPencil_def]; abel

private lemma right_factor_sQuadraticPencil (s : ℍ) (A : B) :
    s • (A - star s • (1 : B)) - (A - star s • (1 : B)) * A = -sQuadraticPencil s A := by
  have hsum : (s • (1 : B)) * A + (star s • (1 : B)) * A = (2 * s.re) • A := by
    rw [← add_mul, ← add_smul, add_star_smul_eq, smul_mul_assoc, one_mul]
  calc s • (A - star s • (1 : B)) - (A - star s • (1 : B)) * A
      = (s • (1 : B)) * (A - star s • (1 : B)) - (A - star s • (1 : B)) * A := by
          rw [smul_one_mul_eq_smul]
    _ = ((s • (1 : B)) * A + (star s • (1 : B)) * A) -
          (s • (1 : B)) * (star s • (1 : B)) - A ^ 2 := by rw [mul_sub, sub_mul, sq]; abel
    _ = (2 * s.re) • A - (‖s‖ ^ 2) • (1 : B) - A ^ 2 := by
          rw [hsum, smul_one_mul_smul_one, self_mul_star_smul_eq]
    _ = -sQuadraticPencil s A := by rw [sQuadraticPencil_def]; abel

/-- For $r \in \rho_S(A)$, $S_L^{-1}(r, A)$ satisfies the left $S$-resolvent equation
$S_L^{-1}(r, A)(r \cdot 1_B) - A S_L^{-1}(r, A) = 1_B$. -/
theorem sResolventLeft_mul_sub_mul_sResolventLeft {r : ℍ} {A : B} (hr : r ∈ sResolventSet B A) :
    sResolventLeft r A * (r • (1 : B)) - A * sResolventLeft r A = 1 := by
  have hQ : IsUnit (sQuadraticPencil r A) := mem_sResolventSet_iff.mp hr
  have hcomm := (commute_ringInverse_sQuadraticPencil hr).eq
  rw [sResolventLeft_def]
  calc (-Ring.inverse (sQuadraticPencil r A) * (A - star r • (1 : B))) * (r • (1 : B)) -
        A * (-Ring.inverse (sQuadraticPencil r A) * (A - star r • (1 : B)))
      = -Ring.inverse (sQuadraticPencil r A) * ((A - star r • (1 : B)) * (r • (1 : B))) -
          (-(A * Ring.inverse (sQuadraticPencil r A)) * (A - star r • (1 : B))) := by
          simp only [neg_mul, mul_neg, mul_assoc]
    _ = -Ring.inverse (sQuadraticPencil r A) *
          ((A - star r • (1 : B)) * (r • (1 : B)) - A * (A - star r • (1 : B))) := by
          rw [hcomm]; simp only [neg_mul, mul_sub, mul_assoc, sub_neg_eq_add]
    _ = Ring.inverse (sQuadraticPencil r A) * sQuadraticPencil r A := by
          rw [left_factor_sQuadraticPencil, mul_neg, neg_mul, neg_neg]
    _ = 1 := Ring.inverse_mul_cancel _ hQ

/-- Uniqueness of the left $S$-resolvent: for $r \in \rho_S(A)$, any $X \in B$ satisfying
$X (r \cdot 1_B) - A X = 1_B$ equals $S_L^{-1}(r, A)$. -/
theorem eq_sResolventLeft_of_mul_sub_mul_eq_one {r : ℍ} {A : B} (hr : r ∈ sResolventSet B A)
    {X : B} (hX : X * (r • (1 : B)) - A * X = 1) : X = sResolventLeft r A := by
  have hQ : IsUnit (sQuadraticPencil r A) := mem_sResolventSet_iff.mp hr
  have hXr : X * (r • (1 : B)) = 1 + A * X := sub_eq_iff_eq_add.mp hX
  have h1 : (‖r‖ ^ 2) • X = star r • (1 : B) + A * X * (star r • (1 : B)) := by
    have := congrArg (· * (star r • (1 : B))) hXr
    simpa only [mul_assoc, smul_one_mul_smul_one, self_mul_star_smul_eq, mul_smul_comm, mul_one,
      add_mul, one_mul] using this
  have h2 : A ^ 2 * X = A * X * (r • (1 : B)) - A := by
    have := congrArg (A * ·) hXr
    rw [mul_add, mul_one, ← mul_assoc A X, ← mul_assoc A A X, ← sq] at this
    exact eq_sub_of_add_eq' this.symm
  have hmid : (2 * r.re) • (A * X) = A * X * (r • (1 : B)) + A * X * (star r • (1 : B)) := by
    rw [← mul_add, ← add_smul, add_star_smul_eq, mul_smul_comm, mul_one]
  have hQX : sQuadraticPencil r A * X = -(A - star r • (1 : B)) := by
    rw [sQuadraticPencil_def, add_mul, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, h1, h2,
      hmid]; abel
  calc X = Ring.inverse (sQuadraticPencil r A) * (sQuadraticPencil r A * X) := by
          rw [← mul_assoc, Ring.inverse_mul_cancel _ hQ, one_mul]
    _ = sResolventLeft r A := by rw [hQX, sResolventLeft_def, mul_neg, neg_mul]

/-- For $r \in \rho_S(A)$, $X (r \cdot 1_B) - A X = 1_B \iff X = S_L^{-1}(r, A)$. -/
theorem mul_sub_mul_eq_one_iff_eq_sResolventLeft {r : ℍ} {A : B} (hr : r ∈ sResolventSet B A)
    {X : B} : X * (r • (1 : B)) - A * X = 1 ↔ X = sResolventLeft r A :=
  ⟨eq_sResolventLeft_of_mul_sub_mul_eq_one hr,
    fun h ↦ h ▸ sResolventLeft_mul_sub_mul_sResolventLeft hr⟩

/-- For $r \in \rho_S(A)$, there exists a unique $X \in B$ with $X (r \cdot 1_B) - A X = 1_B$. -/
theorem existsUnique_left_sResolvent_equation {r : ℍ} {A : B} (hr : r ∈ sResolventSet B A) :
    ∃! X : B, X * (r • (1 : B)) - A * X = 1 :=
  ⟨sResolventLeft r A, sResolventLeft_mul_sub_mul_sResolventLeft hr,
    fun _ hX ↦ eq_sResolventLeft_of_mul_sub_mul_eq_one hr hX⟩

/-- For $s \in \rho_S(A)$, $S_R^{-1}(s, A)$ satisfies the right $S$-resolvent equation
$s \cdot S_R^{-1}(s, A) - S_R^{-1}(s, A) A = 1_B$. -/
theorem smul_sResolventRight_sub_sResolventRight_mul {s : ℍ} {A : B} (hs : s ∈ sResolventSet B A) :
    s • sResolventRight s A - sResolventRight s A * A = 1 := by
  have hQ : IsUnit (sQuadraticPencil s A) := mem_sResolventSet_iff.mp hs
  have hcomm := (commute_ringInverse_sQuadraticPencil hs).symm.eq
  rw [sResolventRight_def]
  calc s • (-(A - star s • (1 : B)) * Ring.inverse (sQuadraticPencil s A)) -
        (-(A - star s • (1 : B)) * Ring.inverse (sQuadraticPencil s A)) * A
      = -(s • (A - star s • (1 : B))) * Ring.inverse (sQuadraticPencil s A) -
          (-(A - star s • (1 : B)) * (Ring.inverse (sQuadraticPencil s A) * A)) := by
          rw [← smul_mul_assoc, smul_neg, mul_assoc]
    _ = -(s • (A - star s • (1 : B)) - (A - star s • (1 : B)) * A) *
          Ring.inverse (sQuadraticPencil s A) := by
          rw [hcomm]; simp only [neg_mul, sub_mul, mul_assoc, sub_neg_eq_add]; abel
    _ = sQuadraticPencil s A * Ring.inverse (sQuadraticPencil s A) := by
          rw [right_factor_sQuadraticPencil, neg_neg]
    _ = 1 := Ring.mul_inverse_cancel _ hQ

/-- Uniqueness of the right $S$-resolvent: for $s \in \rho_S(A)$, any $Y \in B$ satisfying
$s \cdot Y - Y A = 1_B$ equals $S_R^{-1}(s, A)$. -/
theorem eq_sResolventRight_of_smul_sub_mul_eq_one {s : ℍ} {A : B} (hs : s ∈ sResolventSet B A)
    {Y : B} (hY : s • Y - Y * A = 1) : Y = sResolventRight s A := by
  have hQ : IsUnit (sQuadraticPencil s A) := mem_sResolventSet_iff.mp hs
  have hYs : (s • (1 : B)) * Y = 1 + Y * A := by
    rw [smul_one_mul_eq_smul]; exact sub_eq_iff_eq_add.mp hY
  have h1 : (‖s‖ ^ 2) • Y = star s • (1 : B) + (star s • (1 : B)) * Y * A := by
    have := congrArg ((star s • (1 : B)) * ·) hYs
    rw [← mul_assoc, smul_one_mul_smul_one, star_mul_self_smul_eq, smul_mul_assoc, one_mul,
      mul_add, mul_one, ← mul_assoc] at this
    exact this
  have h2 : Y * A ^ 2 = (s • (1 : B)) * Y * A - A := by
    have := congrArg (· * A) hYs
    rw [add_mul, one_mul, mul_assoc Y A A, ← sq] at this
    exact eq_sub_of_add_eq' this.symm
  have hmid : (2 * s.re) • (Y * A) = (s • (1 : B)) * Y * A + (star s • (1 : B)) * Y * A := by
    rw [← add_mul, ← add_mul, ← add_smul, add_star_smul_eq, smul_mul_assoc, one_mul,
      smul_mul_assoc]
  have hYQ : Y * sQuadraticPencil s A = -(A - star s • (1 : B)) := by
    rw [sQuadraticPencil_def, mul_add, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, h1, h2,
      hmid]; abel
  calc Y = (Y * sQuadraticPencil s A) * Ring.inverse (sQuadraticPencil s A) := by
          rw [mul_assoc, Ring.mul_inverse_cancel _ hQ, mul_one]
    _ = sResolventRight s A := by rw [hYQ, sResolventRight_def]

/-- For $s \in \rho_S(A)$, $s \cdot Y - Y A = 1_B \iff Y = S_R^{-1}(s, A)$. -/
theorem smul_sub_mul_eq_one_iff_eq_sResolventRight {s : ℍ} {A : B} (hs : s ∈ sResolventSet B A)
    {Y : B} : s • Y - Y * A = 1 ↔ Y = sResolventRight s A :=
  ⟨eq_sResolventRight_of_smul_sub_mul_eq_one hs,
    fun h ↦ h ▸ smul_sResolventRight_sub_sResolventRight_mul hs⟩

/-- For $s \in \rho_S(A)$, there exists a unique $Y \in B$ with $s \cdot Y - Y A = 1_B$. -/
theorem existsUnique_right_sResolvent_equation {s : ℍ} {A : B} (hs : s ∈ sResolventSet B A) :
    ∃! Y : B, s • Y - Y * A = 1 :=
  ⟨sResolventRight s A, smul_sResolventRight_sub_sResolventRight_mul hs,
    fun _ hY ↦ eq_sResolventRight_of_smul_sub_mul_eq_one hs hY⟩

/-- **Colombo--Sabadini--Struppa mixed $S$-resolvent equation**: for all $r, s \in \rho_S(A)$,
$S_R^{-1}(s, A) S_L^{-1}(r, A) (r \cdot 1_B) - s \cdot (S_R^{-1}(s, A) S_L^{-1}(r, A))
= S_R^{-1}(s, A) - S_L^{-1}(r, A)$. -/
theorem sResolventRight_mul_sResolventLeft_sub_smul {r s : ℍ} {A : B}
    (hr : r ∈ sResolventSet B A) (hs : s ∈ sResolventSet B A) :
    sResolventRight s A * sResolventLeft r A * (r • (1 : B)) -
      s • (sResolventRight s A * sResolventLeft r A) =
      sResolventRight s A - sResolventLeft r A := by
  have hL : sResolventLeft r A * (r • (1 : B)) = 1 + A * sResolventLeft r A :=
    sub_eq_iff_eq_add.mp (sResolventLeft_mul_sub_mul_sResolventLeft hr)
  have hR : s • sResolventRight s A = 1 + sResolventRight s A * A :=
    sub_eq_iff_eq_add.mp (smul_sResolventRight_sub_sResolventRight_mul hs)
  calc sResolventRight s A * sResolventLeft r A * (r • (1 : B)) -
        s • (sResolventRight s A * sResolventLeft r A)
      = sResolventRight s A * (1 + A * sResolventLeft r A) -
          (1 + sResolventRight s A * A) * sResolventLeft r A := by
          rw [mul_assoc, ← smul_mul_assoc, hL, hR]
    _ = sResolventRight s A - sResolventLeft r A := by
          simp only [mul_add, add_mul, mul_one, one_mul, mul_assoc]; abel

end SResolventEquations

/-! ### 4. Chebyshev--Neumann series, openness of $\rho_S(A)$, and compactness of $\sigma_S(A)$ -/

section ChebyshevCoefficients

/-- Symmetric quaternionic Chebyshev sum $C_n(p) = \sum_{k=0}^n p^k \bar{p}^{\,n-k}$. -/
noncomputable def sChebyshevQuat (n : ℕ) (p : ℍ) : ℍ :=
  ∑ k ∈ Finset.range (n + 1), p ^ k * (star p) ^ (n - k)

/-- Definitional unfolding of `Quaternion.sChebyshevQuat`. -/
theorem sChebyshevQuat_def (n : ℕ) (p : ℍ) :
    sChebyshevQuat n p = ∑ k ∈ Finset.range (n + 1), p ^ k * (star p) ^ (n - k) := rfl

/-- Real Chebyshev coefficient $c_n(p) = \mathrm{Re}(C_n(p)) \in \mathbb{R}$. -/
noncomputable def sChebyshevCoeff (n : ℕ) (p : ℍ) : ℝ := (sChebyshevQuat n p).re

/-- Definitional unfolding of `Quaternion.sChebyshevCoeff`. -/
theorem sChebyshevCoeff_def (n : ℕ) (p : ℍ) : sChebyshevCoeff n p = (sChebyshevQuat n p).re := rfl

/-- Zeroth quaternionic Chebyshev element: $C_0(p) = 1$. -/
@[simp, grind =]
theorem sChebyshevQuat_zero (p : ℍ) : sChebyshevQuat 0 p = 1 := by simp [sChebyshevQuat_def]

/-- Zeroth real Chebyshev coefficient: $c_0(p) = 1$. -/
@[simp, grind =]
theorem sChebyshevCoeff_zero (p : ℍ) : sChebyshevCoeff 0 p = 1 := by simp [sChebyshevCoeff_def]

/-- First quaternionic Chebyshev element: $C_1(p) = 2\,\mathrm{Re}(p)$. -/
theorem sChebyshevQuat_one (p : ℍ) : sChebyshevQuat 1 p = ((2 * p.re : ℝ) : ℍ) := by
  rw [sChebyshevQuat_def, Finset.sum_range_succ, Finset.sum_range_one]
  ext <;> simp [two_mul]

/-- First real Chebyshev coefficient: $c_1(p) = 2\,\mathrm{Re}(p)$. -/
theorem sChebyshevCoeff_one (p : ℍ) : sChebyshevCoeff 1 p = 2 * p.re :=
  by rw [sChebyshevCoeff_def, sChebyshevQuat_one, re_coe]

private lemma commute_self_star (p : ℍ) : Commute p (star p) := by
  have hstar : star p = algebraMap ℝ ℍ (2 * p.re) - p := by ext <;> simp [two_mul]
  rw [hstar]
  exact Commute.sub_right (Algebra.commutes (2 * p.re) p).symm (Commute.refl p)

/-- Each quaternionic Chebyshev sum $C_n(p)$ is invariant under conjugation. -/
theorem star_sChebyshevQuat (n : ℕ) (p : ℍ) : star (sChebyshevQuat n p) = sChebyshevQuat n p := by
  rw [sChebyshevQuat_def, star_sum]
  have hswap : ∑ x ∈ Finset.range (n + 1), star (p ^ x * (star p) ^ (n - x)) =
      ∑ x ∈ Finset.range (n + 1), p ^ (n - x) * (star p) ^ (n - (n - x)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [star_mul, star_pow, star_pow, star_star, Nat.sub_sub_self hkn]
  rw [hswap]
  simpa using Finset.sum_range_reflect (fun k ↦ p ^ k * (star p) ^ (n - k)) (n + 1)

/-- Every quaternionic Chebyshev sum $C_n(p)$ has zero imaginary part. -/
theorem im_sChebyshevQuat (n : ℕ) (p : ℍ) : (sChebyshevQuat n p).im = 0 := by
  have h := star_sChebyshevQuat n p
  ext
  · simp
  · have := congrArg QuaternionAlgebra.imI h; simp at this ⊢; linarith
  · have := congrArg QuaternionAlgebra.imJ h; simp at this ⊢; linarith
  · have := congrArg QuaternionAlgebra.imK h; simp at this ⊢; linarith

/-- Every quaternionic Chebyshev sum $C_n(p)$ equals the real scalar $c_n(p)$ in $\mathbb{H}$. -/
theorem coe_sChebyshevCoeff (n : ℕ) (p : ℍ) :
    (sChebyshevCoeff n p : ℍ) = sChebyshevQuat n p := by
  simpa [sChebyshevCoeff_def, im_sChebyshevQuat n p] using re_add_im (sChebyshevQuat n p)

/-- Recurrence $C_{n+2}(p) = (2\,\mathrm{Re}(p)) \cdot C_{n+1}(p) - \|p\|^2 \cdot C_n(p)$. -/
theorem sChebyshevQuat_add_two (n : ℕ) (p : ℍ) :
    sChebyshevQuat (n + 2) p =
      (2 * p.re) • sChebyshevQuat (n + 1) p - (‖p‖ ^ 2) • sChebyshevQuat n p := by
  have h2re : ((2 * p.re : ℝ) : ℍ) = p + star p := by ext <;> simp [two_mul]
  have hnsq : ((‖p‖ ^ 2 : ℝ) : ℍ) = p * star p := by
    rw [self_mul_star, normSq_eq_norm_mul_self, sq]
  have hpC : p * sChebyshevQuat (n + 1) p =
      (∑ k ∈ Finset.range (n + 1), p ^ (k + 1) * (star p) ^ (n + 1 - k)) + p ^ (n + 2) := by
    rw [sChebyshevQuat_def, Finset.mul_sum, Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [← mul_assoc, ← pow_succ']
    · simp [pow_succ']
  have hpsC : (p * star p) * sChebyshevQuat n p =
      ∑ k ∈ Finset.range (n + 1), p ^ (k + 1) * (star p) ^ (n + 1 - k) := by
    rw [sChebyshevQuat_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : n + 1 - k = n - k + 1 := by have := Finset.mem_range.mp hk; omega
    calc (p * star p) * (p ^ k * (star p) ^ (n - k))
        = p * (star p * p ^ k) * (star p) ^ (n - k) := by simp only [mul_assoc]
      _ = (p * p ^ k) * (star p * (star p) ^ (n - k)) := by
          rw [((commute_self_star p).symm.pow_right k).eq]; simp only [mul_assoc]
      _ = p ^ (k + 1) * (star p) ^ (n + 1 - k) := by rw [← pow_succ', ← pow_succ', hkn]
  have hsC : star p * sChebyshevQuat (n + 1) p =
      ∑ k ∈ Finset.range (n + 2), p ^ k * (star p) ^ (n + 2 - k) := by
    rw [sChebyshevQuat_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : n + 2 - k = n + 1 - k + 1 := by have := Finset.mem_range.mp hk; omega
    rw [← mul_assoc, ((commute_self_star p).symm.pow_right k).eq, mul_assoc, ← pow_succ', hkn]
  rw [← coe_mul_eq_smul, ← coe_mul_eq_smul, h2re, hnsq, add_mul, hpC, hsC, hpsC,
    sChebyshevQuat_def, Finset.sum_range_succ]
  simp only [Nat.sub_self, pow_zero, mul_one]; abel

/-- Three-term recurrence $c_{n+2}(p) = 2\,\mathrm{Re}(p)\,c_{n+1}(p) - \|p\|^2 c_n(p)$. -/
theorem sChebyshevCoeff_add_two (n : ℕ) (p : ℍ) :
    sChebyshevCoeff (n + 2) p =
      2 * p.re * sChebyshevCoeff (n + 1) p - ‖p‖ ^ 2 * sChebyshevCoeff n p := by
  simpa [sChebyshevCoeff_def] using congrArg QuaternionAlgebra.re (sChebyshevQuat_add_two n p)

/-- Growth bound $|c_n(p)| \le (n + 1) \|p\|^n$ on the real Chebyshev coefficients. -/
theorem abs_sChebyshevCoeff_le (n : ℕ) (p : ℍ) :
    |sChebyshevCoeff n p| ≤ (n + 1 : ℝ) * ‖p‖ ^ n := by
  calc |sChebyshevCoeff n p|
      = ‖(sChebyshevCoeff n p : ℍ)‖ := by rw [norm_coe, Real.norm_eq_abs]
    _ = ‖sChebyshevQuat n p‖ := by rw [coe_sChebyshevCoeff]
    _ ≤ ∑ k ∈ Finset.range (n + 1), ‖p ^ k * (star p) ^ (n - k)‖ := norm_sum_le _ _
    _ = ∑ _k ∈ Finset.range (n + 1), ‖p‖ ^ n := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkn : k + (n - k) = n :=
            Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
          rw [norm_mul, norm_pow, norm_pow, norm_star, ← pow_add, hkn]
    _ = (n + 1 : ℝ) * ‖p‖ ^ n := by simp [Finset.sum_const, nsmul_eq_mul]

end ChebyshevCoefficients

section NormedAlgebraContinuity
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]

/-- In any normed $\mathbb{R}$-algebra $B$, $r \mapsto Q_r(A)$ is continuous on $\mathbb{H}$. -/
@[continuity, fun_prop]
theorem continuous_sQuadraticPencil (A : B) : Continuous (fun r : ℍ ↦ sQuadraticPencil r A) := by
  have h1 : Continuous (fun r : ℍ ↦ (2 * r.re) • A) :=
    (continuous_const.mul continuous_re).smul continuous_const
  have h2 : Continuous (fun r : ℍ ↦ (‖r‖ ^ 2) • (1 : B)) :=
    (continuous_norm.pow 2).smul continuous_const
  exact (continuous_const.sub h1).add h2

end NormedAlgebraContinuity

section CompleteNormedAlgebra

private lemma sReciprocalPencil_mul_sum_range {B : Type*} [Ring B] [Algebra ℝ B]
    (p : ℍ) (A : B) (N : ℕ) :
    sReciprocalPencil p A * (∑ n ∈ Finset.range (N + 1), sChebyshevCoeff n p • A ^ n) =
      1 - sChebyshevCoeff (N + 1) p • A ^ (N + 1) +
        (‖p‖ ^ 2 * sChebyshevCoeff N p) • A ^ (N + 2) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_one, sChebyshevCoeff_zero, sChebyshevCoeff_one, pow_zero, one_smul,
      mul_one, pow_one, mul_one, sReciprocalPencil_def]; abel
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hterm : sReciprocalPencil p A * (sChebyshevCoeff (N + 1) p • A ^ (N + 1)) =
        sChebyshevCoeff (N + 1) p • A ^ (N + 1) -
          (2 * p.re * sChebyshevCoeff (N + 1) p) • A ^ (N + 2) +
          (‖p‖ ^ 2 * sChebyshevCoeff (N + 1) p) • A ^ (N + 3) := by
      rw [sReciprocalPencil_def, add_mul, sub_mul, one_mul, mul_smul_comm, mul_smul_comm,
        smul_mul_assoc, smul_mul_assoc, smul_smul, smul_smul, ← pow_add, ← pow_succ']
      have h2 : 2 + (N + 1) = N + 3 := by omega
      rw [h2, mul_comm (sChebyshevCoeff (N + 1) p), mul_comm (sChebyshevCoeff (N + 1) p)]; abel
    rw [hterm]
    have hrec : (‖p‖ ^ 2 * sChebyshevCoeff N p) • A ^ (N + 2) -
        (2 * p.re * sChebyshevCoeff (N + 1) p) • A ^ (N + 2) =
        -(sChebyshevCoeff (N + 2) p • A ^ (N + 2)) := by
      rw [← sub_smul, sChebyshevCoeff_add_two, ← neg_smul]; congr 1; ring
    calc (1 - sChebyshevCoeff (N + 1) p • A ^ (N + 1) +
            (‖p‖ ^ 2 * sChebyshevCoeff N p) • A ^ (N + 2)) +
          (sChebyshevCoeff (N + 1) p • A ^ (N + 1) -
            (2 * p.re * sChebyshevCoeff (N + 1) p) • A ^ (N + 2) +
            (‖p‖ ^ 2 * sChebyshevCoeff (N + 1) p) • A ^ (N + 3))
        = 1 + ((‖p‖ ^ 2 * sChebyshevCoeff N p) • A ^ (N + 2) -
            (2 * p.re * sChebyshevCoeff (N + 1) p) • A ^ (N + 2)) +
            (‖p‖ ^ 2 * sChebyshevCoeff (N + 1) p) • A ^ (N + 3) := by abel
      _ = 1 - sChebyshevCoeff (N + 2) p • A ^ (N + 2) +
            (‖p‖ ^ 2 * sChebyshevCoeff (N + 1) p) • A ^ (N + 3) := by rw [hrec, sub_eq_add_neg]

variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]

/-- In a complete normed $\mathbb{R}$-algebra $B$, whenever $\|p\| \|A\| < 1$, the
Chebyshev--Neumann series $\sum_{n=0}^\infty c_n(p) A^n$ converges absolutely in $B$. -/
theorem summable_sChebyshevCoeff_smul_pow {p : ℍ} {A : B} (h : ‖p‖ * ‖A‖ < 1) :
    Summable (fun n : ℕ ↦ sChebyshevCoeff n p • A ^ n) := by
  set θ : ℝ := ‖p‖ * ‖A‖
  have hθ0 : 0 ≤ θ := mul_nonneg (norm_nonneg p) (norm_nonneg A)
  have hθnorm : ‖θ‖ < 1 := by rwa [Real.norm_of_nonneg hθ0]
  have hmaj : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * θ ^ n) := by
    have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * θ ^ n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hθnorm
    simpa [add_mul] using h1.add (summable_geometric_of_lt_one hθ0 h)
  refine Summable.of_norm_bounded_eventually_nat hmaj ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  calc ‖sChebyshevCoeff n p • A ^ n‖
      ≤ ‖sChebyshevCoeff n p‖ * ‖A ^ n‖ := norm_smul_le _ _
    _ = |sChebyshevCoeff n p| * ‖A ^ n‖ := by rw [Real.norm_eq_abs]
    _ ≤ ((n : ℝ) + 1) * ‖p‖ ^ n * ‖A‖ ^ n :=
          mul_le_mul (abs_sChebyshevCoeff_le n p) (norm_pow_le' A hn) (norm_nonneg _)
            (by positivity)
    _ = ((n : ℝ) + 1) * θ ^ n := by rw [mul_assoc, ← mul_pow]

/-- Left Chebyshev--Neumann inverse identity: for $\|p\| \|A\| < 1$,
$P_p(A) \sum_{n=0}^\infty c_n(p) A^n = 1_B$. -/
theorem sReciprocalPencil_mul_tsum_sChebyshevCoeff {p : ℍ} {A : B} (h : ‖p‖ * ‖A‖ < 1) :
    sReciprocalPencil p A * (∑' n : ℕ, sChebyshevCoeff n p • A ^ n) = 1 := by
  have hsum := summable_sChebyshevCoeff_smul_pow h
  have hzero : Tendsto (fun n : ℕ ↦ sChebyshevCoeff n p • A ^ n) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  have hzero1 : Tendsto (fun N : ℕ ↦ sChebyshevCoeff (N + 1) p • A ^ (N + 1)) atTop (𝓝 0) :=
    hzero.comp (tendsto_add_atTop_nat 1)
  have hzero2 : Tendsto (fun N : ℕ ↦ (‖p‖ ^ 2 * sChebyshevCoeff N p) • A ^ (N + 2))
      atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ (‖p‖ ^ 2 * sChebyshevCoeff N p) • A ^ (N + 2)) =
        fun N ↦ (‖p‖ ^ 2) • ((sChebyshevCoeff N p • A ^ N) * A ^ 2) := by
      ext N; rw [smul_mul_assoc, smul_smul, pow_add]
    rw [heq]; simpa using (hzero.mul_const (A ^ 2)).const_smul (‖p‖ ^ 2)
  let F : ℕ → B := fun N ↦
    sReciprocalPencil p A * (∑ n ∈ Finset.range (N + 1), sChebyshevCoeff n p • A ^ n)
  have hlhs : Tendsto F atTop
      (𝓝 (sReciprocalPencil p A * (∑' n : ℕ, sChebyshevCoeff n p • A ^ n))) :=
    ((hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)).const_mul (sReciprocalPencil p A)
  have hrhs : Tendsto F atTop (𝓝 1) := by
    simp_rw [F, sReciprocalPencil_mul_sum_range]
    simpa using (tendsto_const_nhds.sub hzero1).add hzero2
  exact tendsto_nhds_unique hlhs hrhs

/-- Right Chebyshev--Neumann inverse identity: for $\|p\| \|A\| < 1$,
$\bigl(\sum_{n=0}^\infty c_n(p) A^n\bigr) P_p(A) = 1_B$. -/
theorem tsum_sChebyshevCoeff_mul_sReciprocalPencil {p : ℍ} {A : B} (h : ‖p‖ * ‖A‖ < 1) :
    (∑' n : ℕ, sChebyshevCoeff n p • A ^ n) * sReciprocalPencil p A = 1 := by
  have hsum := summable_sChebyshevCoeff_smul_pow h
  have hcomm_part : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, sChebyshevCoeff n p • A ^ n) * sReciprocalPencil p A =
        sReciprocalPencil p A * (∑ n ∈ Finset.range N, sChebyshevCoeff n p • A ^ n) :=
    fun _ ↦ (Commute.sum_left _ _ _ fun n _ ↦
      ((sReciprocalPencil_commute_self p A).pow_left n).smul_left (sChebyshevCoeff n p)).eq
  have hlhs : Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.range N, sChebyshevCoeff n p • A ^ n) * sReciprocalPencil p A)
      atTop (𝓝 ((∑' n : ℕ, sChebyshevCoeff n p • A ^ n) * sReciprocalPencil p A)) :=
    hsum.hasSum.tendsto_sum_nat.mul_const (sReciprocalPencil p A)
  have hrhs : Tendsto
      (fun N : ℕ ↦ (∑ n ∈ Finset.range N, sChebyshevCoeff n p • A ^ n) * sReciprocalPencil p A)
      atTop (𝓝 (sReciprocalPencil p A * (∑' n : ℕ, sChebyshevCoeff n p • A ^ n))) := by
    simp_rw [hcomm_part]; exact hsum.hasSum.tendsto_sum_nat.const_mul (sReciprocalPencil p A)
  rw [tendsto_nhds_unique hlhs hrhs, sReciprocalPencil_mul_tsum_sChebyshevCoeff h]

/-- For $\|p\| \|A\| < 1$, the reciprocal $S$-pencil $P_p(A)$ is invertible in $B$. -/
theorem isUnit_sReciprocalPencil_of_norm_mul_lt_one {p : ℍ} {A : B} (h : ‖p‖ * ‖A‖ < 1) :
    IsUnit (sReciprocalPencil p A) :=
  ⟨⟨sReciprocalPencil p A, ∑' n : ℕ, sChebyshevCoeff n p • A ^ n,
    sReciprocalPencil_mul_tsum_sChebyshevCoeff h,
    tsum_sChebyshevCoeff_mul_sReciprocalPencil h⟩, rfl⟩

/-- For $\|p\| \|A\| < 1$, $P_p(A)^{-1} = \sum_{n=0}^\infty c_n(p) A^n$ in $B$. -/
theorem ringInverse_sReciprocalPencil_eq_tsum {p : ℍ} {A : B} (h : ‖p‖ * ‖A‖ < 1) :
    Ring.inverse (sReciprocalPencil p A) = ∑' n : ℕ, sChebyshevCoeff n p • A ^ n := by
  let u : Bˣ := ⟨sReciprocalPencil p A, ∑' n : ℕ, sChebyshevCoeff n p • A ^ n,
    sReciprocalPencil_mul_tsum_sChebyshevCoeff h,
    tsum_sChebyshevCoeff_mul_sReciprocalPencil h⟩
  exact Ring.inverse_unit u

/-- Every $r \in \mathbb{H}$ with $\|A\| < \|r\|$ belongs to $\rho_S(A)$. -/
theorem mem_sResolventSet_of_norm_lt {r : ℍ} {A : B} (h : ‖A‖ < ‖r‖) : r ∈ sResolventSet B A := by
  have hrpos : 0 < ‖r‖ := (norm_nonneg A).trans_lt h
  have hr0 : r ≠ 0 := norm_pos_iff.mp hrpos
  have hinv : ‖r⁻¹‖ * ‖A‖ < 1 := by rwa [norm_inv, inv_mul_lt_iff₀ hrpos, mul_one]
  have hunitP : IsUnit (sReciprocalPencil r⁻¹ A) := isUnit_sReciprocalPencil_of_norm_mul_lt_one hinv
  have hsq : ‖r‖ ^ 2 ≠ 0 := pow_ne_zero 2 hrpos.ne'
  rw [mem_sResolventSet_iff, sQuadraticPencil_eq_norm_sq_smul_sReciprocalPencil_inv hr0 A]
  exact hunitP.smul (Units.mk0 (‖r‖ ^ 2) hsq)

/-- Every $S$-spectral value $r \in \sigma_S(A)$ satisfies $\|r\| \le \|A\|$. -/
theorem norm_le_of_mem_sSpectrum {r : ℍ} {A : B} (hr : r ∈ sSpectrum B A) : ‖r‖ ≤ ‖A‖ :=
  le_of_not_gt fun hlt ↦ mem_sSpectrum_iff.mp hr (mem_sResolventSet_iff.mp
    (mem_sResolventSet_of_norm_lt hlt))

/-- Every $S$-spectrum $\sigma_S(A)$ lies in $\overline{B}_{\mathbb{H}}(0, \|A\|)$. -/
theorem sSpectrum_subset_closedBall (A : B) : sSpectrum B A ⊆ Metric.closedBall 0 ‖A‖ :=
  fun _ hr ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using norm_le_of_mem_sSpectrum hr

/-- In a complete normed $\mathbb{R}$-algebra $B$, $\rho_S(A)$ is open in $\mathbb{H}$. -/
theorem isOpen_sResolventSet (A : B) : IsOpen (sResolventSet B A) :=
  Units.isOpen.preimage (continuous_sQuadraticPencil A)

/-- In a complete normed $\mathbb{R}$-algebra $B$, $\sigma_S(A)$ is closed in $\mathbb{H}$. -/
theorem isClosed_sSpectrum (A : B) : IsClosed (sSpectrum B A) :=
  (isOpen_sResolventSet A).isClosed_compl

/-- In a complete normed $\mathbb{R}$-algebra $B$, $\sigma_S(A)$ is compact in $\mathbb{H}$. -/
theorem isCompact_sSpectrum (A : B) : IsCompact (sSpectrum B A) :=
  (isCompact_closedBall (0 : ℍ) ‖A‖).of_isClosed_subset (isClosed_sSpectrum A)
    (sSpectrum_subset_closedBall A)

end CompleteNormedAlgebra

end Quaternion

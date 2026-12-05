module

public import PaperLib.Algebra.Bialgebra.LaurentBorel

/-!
# Graded Laurent Quantum $\mathfrak{sl}_2$ Borel Models and Paired Systems

This module formalizes one-dimensional graded Laurent quantum $\mathfrak{sl}_2$ Borel models and
paired systems over commutative semirings, proves their transport invariance and PBW structure
formulas, constructs canonical positive and negative Borel bialgebra isomorphisms, establishes
closed-form PBW basis pairings and Drinfeld double commutation equivariance, and realizes scaled
rational Laurent Borel Hopf models over $\mathbb{Q}$.

## Main declarations

- `IsPosQuantumSl2BorelModel`, `IsNegQuantumSl2BorelModel`, `IsPairedQuantumSl2BorelSystem`:
  graded Laurent quantum $\mathfrak{sl}_2$ Borel models and paired systems.
- `IsPosBraidedSkewPrimitive.units_zpow_mul_pow`, `IsPosQuantumSl2BorelModel.basis_mul_basis`,
  `IsPosQuantumSl2BorelModel.comul_basis`, `IsNegBraidedSkewPrimitive.pow_mul_units_zpow`,
  `IsNegQuantumSl2BorelModel.basis_mul_basis`, `IsNegQuantumSl2BorelModel.comul_basis`:
  integer-exponent $q^2$-commutation and PBW basis product, coproduct, and counit formulas.
- `posQuantumSl2BorelBialgEquiv`, `posQuantumSl2BorelBialgEquiv_unique`,
  `negQuantumSl2BorelBialgEquiv`, `negQuantumSl2BorelBialgEquiv_unique`: canonical positive and
  negative Laurent Borel $k$-bialgebra isomorphisms and PBW-basis uniqueness.
- `IsPairedQuantumSl2BorelSystem.cartanPairUnit`, `IsPairedQuantumSl2BorelSystem.pair_basis`,
  `IsPairedQuantumSl2BorelSystem.forall_pair_basis_eq_iff`,
  `congr_drinfeldCommTerm_of_forall_pair_basis_eq`: Cartan pairing unit, closed-form PBW basis
  pairings, generator-agreement criterion, and Drinfeld double commutation equivariance.
- `scaledPosRatLaurentBorelBasis`, `scaledNegRatLaurentBorelBasis`,
  `isPairedQuantumSl2BorelSystem_scaledRatLaurentBorel`,
  `congr_drinfeldCommTerm_scaledRatLaurentBorel`: scaled rational Laurent Borel realizations.
-/

public section

open scoped TensorProduct

namespace Bialgebra

/-! ### 1. Graded Laurent quantum $\mathfrak{sl}_2$ Borel models and paired systems -/

section Definitions

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A] [Semiring B] [Bialgebra k B]

/-- A positive one-dimensional graded Laurent quantum $\mathfrak{sl}_2$ Borel model on $A$ with
parameter $q \in k^\times$ consists of $\kappa \in A^\times$, $b_+ \in A$, and a $k$-basis
$(e_{n, m})$ of $A$ such that $(\kappa, b_+)$ is positive $q$-braided skew-primitive and
$e_{n, m} = b_+^n \kappa^m$ for all $(n, m) \in \mathbb{N} \times \mathbb{Z}$. -/
@[expose]
def IsPosQuantumSl2BorelModel (q : kˣ) (κ : Aˣ) (bPos : A) (e : Module.Basis (ℕ × ℤ) k A) : Prop :=
  IsPosBraidedSkewPrimitive (q : k) (κ : A) bPos ∧
    ∀ nm : ℕ × ℤ, e nm = bPos ^ nm.1 * ((κ ^ nm.2 : Aˣ) : A)

/-- Definitional unfolding of `Bialgebra.IsPosQuantumSl2BorelModel`. -/
theorem isPosQuantumSl2BorelModel_def (q : kˣ) (κ : Aˣ) (bPos : A) (e : Module.Basis (ℕ × ℤ) k A) :
    IsPosQuantumSl2BorelModel q κ bPos e = (IsPosBraidedSkewPrimitive (q : k) (κ : A) bPos ∧
      ∀ nm : ℕ × ℤ, e nm = bPos ^ nm.1 * ((κ ^ nm.2 : Aˣ) : A)) := rfl

/-- Characterization of `Bialgebra.IsPosQuantumSl2BorelModel` by its generator and basis axioms. -/
theorem isPosQuantumSl2BorelModel_iff (q : kˣ) (κ : Aˣ) (bPos : A)
    (e : Module.Basis (ℕ × ℤ) k A) : IsPosQuantumSl2BorelModel q κ bPos e ↔
      IsPosBraidedSkewPrimitive (q : k) (κ : A) bPos ∧
        ∀ nm : ℕ × ℤ, e nm = bPos ^ nm.1 * ((κ ^ nm.2 : Aˣ) : A) := Iff.rfl

/-- Positive $q$-braided skew-primitive generator pair of a positive Laurent Borel model. -/
theorem IsPosQuantumSl2BorelModel.isPosBraidedSkewPrimitive {q : kˣ} {κ : Aˣ} {bPos : A}
    {e : Module.Basis (ℕ × ℤ) k A} (h : IsPosQuantumSl2BorelModel q κ bPos e) :
    IsPosBraidedSkewPrimitive (q : k) (κ : A) bPos := h.1

/-- Ordered PBW monomial factorization $e_{n, m} = b_+^n \kappa^m$ in a positive Borel model. -/
theorem IsPosQuantumSl2BorelModel.basis_eq {q : kˣ} {κ : Aˣ} {bPos : A}
    {e : Module.Basis (ℕ × ℤ) k A} (h : IsPosQuantumSl2BorelModel q κ bPos e) (n : ℕ) (m : ℤ) :
    e (n, m) = bPos ^ n * ((κ ^ m : Aˣ) : A) := h.2 (n, m)

/-- A negative one-dimensional graded Laurent quantum $\mathfrak{sl}_2$ Borel model on $B$ with
parameter $q \in k^\times$ consists of $\lambda \in B^\times$, $b_- \in B$, and a $k$-basis
$(f_{n, m})$ of $B$ such that $(\lambda, b_-)$ is negative $q$-braided skew-primitive and
$f_{n, m} = \lambda^m b_-^n$ for all $(n, m) \in \mathbb{N} \times \mathbb{Z}$. -/
@[expose]
def IsNegQuantumSl2BorelModel (q : kˣ) (lam : Bˣ) (bNeg : B)
    (f : Module.Basis (ℕ × ℤ) k B) : Prop :=
  IsNegBraidedSkewPrimitive (q : k) (lam : B) bNeg ∧
    ∀ nm : ℕ × ℤ, f nm = ((lam ^ nm.2 : Bˣ) : B) * bNeg ^ nm.1

/-- Definitional unfolding of `Bialgebra.IsNegQuantumSl2BorelModel`. -/
theorem isNegQuantumSl2BorelModel_def (q : kˣ) (lam : Bˣ) (bNeg : B)
    (f : Module.Basis (ℕ × ℤ) k B) : IsNegQuantumSl2BorelModel q lam bNeg f =
      (IsNegBraidedSkewPrimitive (q : k) (lam : B) bNeg ∧
        ∀ nm : ℕ × ℤ, f nm = ((lam ^ nm.2 : Bˣ) : B) * bNeg ^ nm.1) := rfl

/-- Characterization of `Bialgebra.IsNegQuantumSl2BorelModel` by its generator and basis axioms. -/
theorem isNegQuantumSl2BorelModel_iff (q : kˣ) (lam : Bˣ) (bNeg : B)
    (f : Module.Basis (ℕ × ℤ) k B) : IsNegQuantumSl2BorelModel q lam bNeg f ↔
      IsNegBraidedSkewPrimitive (q : k) (lam : B) bNeg ∧
        ∀ nm : ℕ × ℤ, f nm = ((lam ^ nm.2 : Bˣ) : B) * bNeg ^ nm.1 := Iff.rfl

/-- Negative $q$-braided skew-primitive generator pair of a negative Laurent Borel model. -/
theorem IsNegQuantumSl2BorelModel.isNegBraidedSkewPrimitive {q : kˣ} {lam : Bˣ} {bNeg : B}
    {f : Module.Basis (ℕ × ℤ) k B} (h : IsNegQuantumSl2BorelModel q lam bNeg f) :
    IsNegBraidedSkewPrimitive (q : k) (lam : B) bNeg := h.1

/-- Ordered PBW monomial factorization $f_{n, m} = \lambda^m b_-^n$ in a negative Borel model. -/
theorem IsNegQuantumSl2BorelModel.basis_eq {q : kˣ} {lam : Bˣ} {bNeg : B}
    {f : Module.Basis (ℕ × ℤ) k B} (h : IsNegQuantumSl2BorelModel q lam bNeg f) (n : ℕ) (m : ℤ) :
    f (n, m) = ((lam ^ m : Bˣ) : B) * bNeg ^ n := h.2 (n, m)

/-- A Laurent one-dimensional graded paired quantum $\mathfrak{sl}_2$ system with parameter
$q \in k^\times$ under $P : A \to_k B \to_k k$ consists of a positive Laurent Borel model on $A$,
a negative Laurent Borel model on $B$, and a paired generator tuple $(\kappa, b_+, \lambda, b_-)$
with $P(b_+, b_-) \neq 0$. -/
@[expose]
def IsPairedQuantumSl2BorelSystem (P : A →ₗ[k] B →ₗ[k] k) (q : kˣ)
    (κ : Aˣ) (bPos : A) (e : Module.Basis (ℕ × ℤ) k A)
    (lam : Bˣ) (bNeg : B) (f : Module.Basis (ℕ × ℤ) k B) : Prop :=
  IsPosQuantumSl2BorelModel q κ bPos e ∧ IsNegQuantumSl2BorelModel q lam bNeg f ∧
    IsPairedQuantumSl2SkewPrimitive P (q : k) (κ : A) bPos (lam : B) bNeg ∧ P bPos bNeg ≠ 0

/-- Definitional unfolding of `Bialgebra.IsPairedQuantumSl2BorelSystem`. -/
theorem isPairedQuantumSl2BorelSystem_def (P : A →ₗ[k] B →ₗ[k] k) (q : kˣ) (κ : Aˣ) (bPos : A)
    (e : Module.Basis (ℕ × ℤ) k A) (lam : Bˣ) (bNeg : B) (f : Module.Basis (ℕ × ℤ) k B) :
    IsPairedQuantumSl2BorelSystem P q κ bPos e lam bNeg f =
      (IsPosQuantumSl2BorelModel q κ bPos e ∧ IsNegQuantumSl2BorelModel q lam bNeg f ∧
        IsPairedQuantumSl2SkewPrimitive P (q : k) (κ : A) bPos (lam : B) bNeg ∧
        P bPos bNeg ≠ 0) := rfl

/-- Characterization of `Bialgebra.IsPairedQuantumSl2BorelSystem` by its defining components. -/
@[grind =] theorem isPairedQuantumSl2BorelSystem_iff (P : A →ₗ[k] B →ₗ[k] k) (q : kˣ)
    (κ : Aˣ) (bPos : A) (e : Module.Basis (ℕ × ℤ) k A) (lam : Bˣ) (bNeg : B)
    (f : Module.Basis (ℕ × ℤ) k B) : IsPairedQuantumSl2BorelSystem P q κ bPos e lam bNeg f ↔
      IsPosQuantumSl2BorelModel q κ bPos e ∧ IsNegQuantumSl2BorelModel q lam bNeg f ∧
        IsPairedQuantumSl2SkewPrimitive P (q : k) (κ : A) bPos (lam : B) bNeg ∧
        P bPos bNeg ≠ 0 := Iff.rfl

variable {P : A →ₗ[k] B →ₗ[k] k} {q : kˣ} {κ : Aˣ} {bPos : A} {e : Module.Basis (ℕ × ℤ) k A}
  {lam : Bˣ} {bNeg : B} {f : Module.Basis (ℕ × ℤ) k B}

/-- Positive Laurent Borel model of a paired quantum $\mathfrak{sl}_2$ Borel system. -/
theorem IsPairedQuantumSl2BorelSystem.isPosQuantumSl2BorelModel
    (h : IsPairedQuantumSl2BorelSystem P q κ bPos e lam bNeg f) :
    IsPosQuantumSl2BorelModel q κ bPos e := h.1

/-- Negative Laurent Borel model of a paired quantum $\mathfrak{sl}_2$ Borel system. -/
theorem IsPairedQuantumSl2BorelSystem.isNegQuantumSl2BorelModel
    (h : IsPairedQuantumSl2BorelSystem P q κ bPos e lam bNeg f) :
    IsNegQuantumSl2BorelModel q lam bNeg f := h.2.1

/-- Paired skew-primitive generator tuple of a paired quantum $\mathfrak{sl}_2$ Borel system. -/
theorem IsPairedQuantumSl2BorelSystem.isPairedQuantumSl2SkewPrimitive
    (h : IsPairedQuantumSl2BorelSystem P q κ bPos e lam bNeg f) :
    IsPairedQuantumSl2SkewPrimitive P (q : k) (κ : A) bPos (lam : B) bNeg := h.2.2.1

/-- Nonvanishing generator pairing $P(b_+, b_-) \neq 0$ in a paired Laurent Borel system. -/
theorem IsPairedQuantumSl2BorelSystem.pair_ne_zero
    (h : IsPairedQuantumSl2BorelSystem P q κ bPos e lam bNeg f) : P bPos bNeg ≠ 0 := h.2.2.2

end Definitions

/-! ### 2. Transport invariance and PBW structure formulas -/

section TransportInvariance

variable {k A A' B B' : Type*} [CommSemiring k]
  [Semiring A] [Bialgebra k A] [Semiring A'] [Bialgebra k A']
  [Semiring B] [Bialgebra k B] [Semiring B'] [Bialgebra k B']

/-- Transport of a positive Laurent Borel model along a $k$-bialgebra equivalence. -/
theorem IsPosQuantumSl2BorelModel.map_bialgEquiv {q : kˣ} {κ : Aˣ} {bPos : A}
    {e : Module.Basis (ℕ × ℤ) k A} (h : IsPosQuantumSl2BorelModel q κ bPos e)
    (eA : A ≃ₐc[k] A') :
    IsPosQuantumSl2BorelModel q (Units.map eA.toAlgEquiv.toMulEquiv.toMonoidHom κ) (eA bPos)
      (e.map eA.toAlgEquiv.toLinearEquiv) := by
  refine ⟨h.isPosBraidedSkewPrimitive.map_bialgHom (eA : A →ₐc[k] A'), fun ⟨n, m⟩ ↦ ?_⟩
  have hz : (((Units.map eA.toAlgEquiv.toMulEquiv.toMonoidHom κ) ^ m : A'ˣ) : A') =
      eA ((κ ^ m : Aˣ) : A) := by rw [← map_zpow]; rfl
  rw [Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply, BialgEquiv.coe_toAlgEquiv,
    h.basis_eq n m, map_mul, map_pow, hz]

/-- Positive Laurent Borel models are preserved and reflected by $k$-bialgebra equivalences. -/
@[grind =] theorem isPosQuantumSl2BorelModel_map_iff (eA : A ≃ₐc[k] A') (q : kˣ) (κ : Aˣ)
    (bPos : A) (e : Module.Basis (ℕ × ℤ) k A) :
    IsPosQuantumSl2BorelModel q (Units.map eA.toAlgEquiv.toMulEquiv.toMonoidHom κ) (eA bPos)
        (e.map eA.toAlgEquiv.toLinearEquiv) ↔ IsPosQuantumSl2BorelModel q κ bPos e := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_bialgEquiv eA⟩
  have h' := h.map_bialgEquiv eA.symm
  have hu : Units.map eA.symm.toAlgEquiv.toMulEquiv.toMonoidHom
      (Units.map eA.toAlgEquiv.toMulEquiv.toMonoidHom κ) = κ := by ext; simp
  have he : (e.map eA.toAlgEquiv.toLinearEquiv).map eA.symm.toAlgEquiv.toLinearEquiv = e := by
    ext nm; simp
  rwa [hu, eA.symm_apply_apply, he] at h'

/-- Transport of a negative Laurent Borel model along a $k$-bialgebra equivalence. -/
theorem IsNegQuantumSl2BorelModel.map_bialgEquiv {q : kˣ} {lam : Bˣ} {bNeg : B}
    {f : Module.Basis (ℕ × ℤ) k B} (h : IsNegQuantumSl2BorelModel q lam bNeg f)
    (eB : B ≃ₐc[k] B') :
    IsNegQuantumSl2BorelModel q (Units.map eB.toAlgEquiv.toMulEquiv.toMonoidHom lam) (eB bNeg)
      (f.map eB.toAlgEquiv.toLinearEquiv) := by
  refine ⟨h.isNegBraidedSkewPrimitive.map_bialgHom (eB : B →ₐc[k] B'), fun ⟨n, m⟩ ↦ ?_⟩
  have hz : (((Units.map eB.toAlgEquiv.toMulEquiv.toMonoidHom lam) ^ m : B'ˣ) : B') =
      eB ((lam ^ m : Bˣ) : B) := by rw [← map_zpow]; rfl
  rw [Module.Basis.map_apply, AlgEquiv.toLinearEquiv_apply, BialgEquiv.coe_toAlgEquiv,
    h.basis_eq n m, map_mul, map_pow, hz]

/-- Negative Laurent Borel models are preserved and reflected by $k$-bialgebra equivalences. -/
@[grind =] theorem isNegQuantumSl2BorelModel_map_iff (eB : B ≃ₐc[k] B') (q : kˣ) (lam : Bˣ)
    (bNeg : B) (f : Module.Basis (ℕ × ℤ) k B) :
    IsNegQuantumSl2BorelModel q (Units.map eB.toAlgEquiv.toMulEquiv.toMonoidHom lam) (eB bNeg)
        (f.map eB.toAlgEquiv.toLinearEquiv) ↔ IsNegQuantumSl2BorelModel q lam bNeg f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_bialgEquiv eB⟩
  have h' := h.map_bialgEquiv eB.symm
  have hu : Units.map eB.symm.toAlgEquiv.toMulEquiv.toMonoidHom
      (Units.map eB.toAlgEquiv.toMulEquiv.toMonoidHom lam) = lam := by ext; simp
  have hf : (f.map eB.toAlgEquiv.toLinearEquiv).map eB.symm.toAlgEquiv.toLinearEquiv = f := by
    ext nm; simp
  rwa [hu, eB.symm_apply_apply, hf] at h'

/-- Paired Laurent quantum $\mathfrak{sl}_2$ systems are preserved and reflected under pullback
along $k$-bialgebra equivalences $(e_A, e_B)$. -/
theorem isPairedQuantumSl2BorelSystem_comp_iff (eA : A ≃ₐc[k] A') (eB : B ≃ₐc[k] B')
    (P' : A' →ₗ[k] B' →ₗ[k] k) (q : kˣ) (κ : Aˣ) (bPos : A) (e : Module.Basis (ℕ × ℤ) k A)
    (lam : Bˣ) (bNeg : B) (f : Module.Basis (ℕ × ℤ) k B) :
    IsPairedQuantumSl2BorelSystem
        ((P'.comp (eA : A →ₐc[k] A').toAlgHom.toLinearMap).compl₂
          (eB : B →ₐc[k] B').toAlgHom.toLinearMap) q κ bPos e lam bNeg f ↔
      IsPairedQuantumSl2BorelSystem P' q
        (Units.map eA.toAlgEquiv.toMulEquiv.toMonoidHom κ) (eA bPos)
        (e.map eA.toAlgEquiv.toLinearEquiv)
        (Units.map eB.toAlgEquiv.toMulEquiv.toMonoidHom lam) (eB bNeg)
        (f.map eB.toAlgEquiv.toLinearEquiv) := by
  rw [isPairedQuantumSl2BorelSystem_iff, isPairedQuantumSl2BorelSystem_iff,
    ← isPosQuantumSl2BorelModel_map_iff eA, ← isNegQuantumSl2BorelModel_map_iff eB,
    isPairedQuantumSl2SkewPrimitive_comp_iff eA eB P']
  rfl

end TransportInvariance

section PBWStructureFormulas

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A] [Semiring B] [Bialgebra k B]

private lemma inv_unit_comm_of_comm {M : Type*} [Semiring M] [Algebra k M]
    (u : Mˣ) (x : M) (w : kˣ) (h : (u : M) * x = (w : k) • (x * (u : M))) :
    (↑u⁻¹ : M) * x = (↑w⁻¹ : k) • (x * (↑u⁻¹ : M)) := by
  have hconj : x * (↑u⁻¹ : M) = (w : k) • ((↑u⁻¹ : M) * x) := by
    calc x * (↑u⁻¹ : M)
        = ((↑u⁻¹ : M) * (u : M)) * x * (↑u⁻¹ : M) := by rw [Units.inv_mul, one_mul]
      _ = (↑u⁻¹ : M) * ((u : M) * x) * (↑u⁻¹ : M) := by simp only [mul_assoc]
      _ = (w : k) • ((↑u⁻¹ : M) * x * ((u : M) * (↑u⁻¹ : M))) := by
            rw [h, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
      _ = (w : k) • ((↑u⁻¹ : M) * x) := by rw [Units.mul_inv, mul_one]
  rw [hconj, smul_smul, Units.inv_mul, one_smul]

private lemma comm_inv_unit_of_comm {M : Type*} [Semiring M] [Algebra k M]
    (u : Mˣ) (x : M) (w : kˣ) (h : x * (u : M) = (w : k) • ((u : M) * x)) :
    x * (↑u⁻¹ : M) = (↑w⁻¹ : k) • ((↑u⁻¹ : M) * x) := by
  have h' : (u : M) * x = (↑w⁻¹ : k) • (x * (u : M)) := by
    rw [h, smul_smul, Units.inv_mul, one_smul]
  have hi := inv_unit_comm_of_comm u x w⁻¹ h'
  rw [inv_inv] at hi; rw [hi, smul_smul, Units.inv_mul, one_smul]

/-- Integer-exponent commutation rule $\kappa^m b_+^n = (q^2)^{m n} \cdot (b_+^n \kappa^m)$ for
$q \in k^\times$ and $\kappa \in A^\times$. -/
theorem IsPosBraidedSkewPrimitive.units_zpow_mul_pow {q : kˣ} {κ : Aˣ} {bPos : A}
    (h : IsPosBraidedSkewPrimitive (q : k) (κ : A) bPos) (m : ℤ) (n : ℕ) :
    ((κ ^ m : Aˣ) : A) * bPos ^ n =
      (((q ^ 2) ^ (m * (n : ℤ)) : kˣ) : k) • (bPos ^ n * ((κ ^ m : Aˣ) : A)) := by
  cases m with
  | ofNat r =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, ← Int.natCast_mul,
      zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact h.pow_mul_pow r n
  | negSucc r =>
    let s : ℕ := r + 1
    rw [Int.negSucc_eq r]
    change (↑((κ ^ (s : ℤ))⁻¹) : A) * bPos ^ n = _
    have hs : ((κ ^ (s : ℤ) : Aˣ) : A) * bPos ^ n =
        (((q ^ 2) ^ ((s : ℤ) * (n : ℤ)) : kˣ) : k) • (bPos ^ n * ((κ ^ (s : ℤ) : Aˣ) : A)) := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, ← Int.natCast_mul, zpow_natCast,
        Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      exact h.pow_mul_pow s n
    have hwq : (((q ^ 2) ^ (-(r + 1 : ℤ) * (n : ℤ)) : kˣ) : k) =
        (↑(((q ^ 2) ^ ((s : ℤ) * (n : ℤ)))⁻¹) : k) := by
      change (((q ^ 2) ^ (-(s : ℤ) * (n : ℤ)) : kˣ) : k) = _; rw [neg_mul, zpow_neg]
    rw [hwq]
    exact inv_unit_comm_of_comm (κ ^ (s : ℤ)) (bPos ^ n) ((q ^ 2) ^ ((s : ℤ) * (n : ℤ))) hs

section PosFormulas

variable {q : kˣ} {κ : Aˣ} {bPos : A} {e : Module.Basis (ℕ × ℤ) k A}

/-- Unit basis identity $e_{0, 0} = 1$ in a positive Laurent Borel model. -/
theorem IsPosQuantumSl2BorelModel.basis_zero_zero (h : IsPosQuantumSl2BorelModel q κ bPos e) :
    e (0, 0) = 1 := by simp [h.basis_eq 0 0]

/-- Raising generator basis identity $e_{1, 0} = b_+$ in a positive Laurent Borel model. -/
theorem IsPosQuantumSl2BorelModel.basis_one_zero (h : IsPosQuantumSl2BorelModel q κ bPos e) :
    e (1, 0) = bPos := by simp [h.basis_eq 1 0]

/-- Cartan generator basis identity $e_{0, 1} = \kappa$ in a positive Laurent Borel model. -/
theorem IsPosQuantumSl2BorelModel.basis_zero_one (h : IsPosQuantumSl2BorelModel q κ bPos e) :
    e (0, 1) = (κ : A) := by simp [h.basis_eq 0 1]

/-- Cartan Laurent monomial identity $e_{0, m} = \kappa^m$ in a positive Laurent Borel model. -/
theorem IsPosQuantumSl2BorelModel.basis_zero_zpow (h : IsPosQuantumSl2BorelModel q κ bPos e)
    (m : ℤ) : e (0, m) = ((κ ^ m : Aˣ) : A) := by simp [h.basis_eq 0 m]

/-- PBW basis multiplication rule
$e_{n, m} e_{n', m'} = (q^2)^{m n'} \cdot e_{n + n', m + m'}$ in a positive Laurent Borel model. -/
theorem IsPosQuantumSl2BorelModel.basis_mul_basis (h : IsPosQuantumSl2BorelModel q κ bPos e)
    (n n' : ℕ) (m m' : ℤ) :
    e (n, m) * e (n', m') = (((q ^ 2) ^ (m * (n' : ℤ)) : kˣ) : k) • e (n + n', m + m') := by
  rw [h.basis_eq n m, h.basis_eq n' m', h.basis_eq (n + n') (m + m')]
  calc (bPos ^ n * ↑(κ ^ m)) * (bPos ^ n' * ↑(κ ^ m'))
      = bPos ^ n * ((↑(κ ^ m) * bPos ^ n') * ↑(κ ^ m')) := by simp only [mul_assoc]
    _ = (((q ^ 2) ^ (m * (n' : ℤ)) : kˣ) : k) • (bPos ^ (n + n') * ↑(κ ^ (m + m'))) := by
          rw [h.isPosBraidedSkewPrimitive.units_zpow_mul_pow m n', smul_mul_assoc, mul_smul_comm]
          simp only [pow_add, zpow_add, Units.val_mul, mul_assoc]

/-- PBW basis coproduct formula
$\Delta(e_{n, m}) = \sum_{j=0}^n \binom{n}{j}_{q^2} \cdot (e_{j, n - j + m} \otimes e_{n - j, m})$
in a positive Laurent Borel model. -/
theorem IsPosQuantumSl2BorelModel.comul_basis (h : IsPosQuantumSl2BorelModel q κ bPos e)
    (n : ℕ) (m : ℤ) :
    Coalgebra.comul (R := k) (e (n, m)) =
      ∑ j ∈ Finset.range (n + 1),
        qBinom ((q : k) ^ 2) n j • (e (j, ((n - j : ℕ) : ℤ) + m) ⊗ₜ[k] e (n - j, m)) := by
  rw [h.basis_eq n m, Bialgebra.comul_mul, h.isPosBraidedSkewPrimitive.comul_pow_right n,
    h.isPosBraidedSkewPrimitive.isGroupLikeElem.comul_units_zpow m, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, mul_assoc (bPos ^ j),
    ← Units.val_pow_eq_pow_val κ (n - j), ← zpow_natCast κ (n - j), ← Units.val_mul, ← zpow_add,
    ← h.basis_eq j (((n - j : ℕ) : ℤ) + m), ← h.basis_eq (n - j) m]

/-- PBW basis counit formula $\varepsilon(e_{n, m}) = \delta_{n, 0}$ in a positive model. -/
theorem IsPosQuantumSl2BorelModel.counit_basis (h : IsPosQuantumSl2BorelModel q κ bPos e)
    (n : ℕ) (m : ℤ) : Coalgebra.counit (R := k) (e (n, m)) = if n = 0 then 1 else 0 := by
  rw [h.basis_eq n m, Bialgebra.counit_mul, h.isPosBraidedSkewPrimitive.counit_pow_right n,
    h.isPosBraidedSkewPrimitive.isGroupLikeElem.counit_units_zpow m, mul_one]

end PosFormulas

/-- Integer-exponent commutation rule $b_-^n \lambda^m = (q^2)^{n m} \cdot (\lambda^m b_-^n)$ for
$q \in k^\times$ and $\lambda \in B^\times$. -/
theorem IsNegBraidedSkewPrimitive.pow_mul_units_zpow {q : kˣ} {lam : Bˣ} {bNeg : B}
    (h : IsNegBraidedSkewPrimitive (q : k) (lam : B) bNeg) (n : ℕ) (m : ℤ) :
    bNeg ^ n * ((lam ^ m : Bˣ) : B) =
      (((q ^ 2) ^ ((n : ℤ) * m) : kˣ) : k) • (((lam ^ m : Bˣ) : B) * bNeg ^ n) := by
  cases m with
  | ofNat r =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, ← Int.natCast_mul,
      zpow_natCast, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact h.pow_mul_pow n r
  | negSucc r =>
    let s : ℕ := r + 1
    rw [Int.negSucc_eq r]
    change bNeg ^ n * (↑((lam ^ (s : ℤ))⁻¹) : B) = _
    have hs : bNeg ^ n * ((lam ^ (s : ℤ) : Bˣ) : B) =
        (((q ^ 2) ^ ((n : ℤ) * (s : ℤ)) : kˣ) : k) • (((lam ^ (s : ℤ) : Bˣ) : B) * bNeg ^ n) := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, ← Int.natCast_mul, zpow_natCast,
        Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
      exact h.pow_mul_pow n s
    have hwq : (((q ^ 2) ^ ((n : ℤ) * -(r + 1 : ℤ)) : kˣ) : k) =
        (↑(((q ^ 2) ^ ((n : ℤ) * (s : ℤ)))⁻¹) : k) := by
      change (((q ^ 2) ^ ((n : ℤ) * -(s : ℤ)) : kˣ) : k) = _; rw [mul_neg, zpow_neg]
    rw [hwq]
    exact comm_inv_unit_of_comm (lam ^ (s : ℤ)) (bNeg ^ n) ((q ^ 2) ^ ((n : ℤ) * (s : ℤ))) hs

section NegFormulas

variable {q : kˣ} {lam : Bˣ} {bNeg : B} {f : Module.Basis (ℕ × ℤ) k B}

/-- Unit basis identity $f_{0, 0} = 1$ in a negative Laurent Borel model. -/
theorem IsNegQuantumSl2BorelModel.basis_zero_zero (h : IsNegQuantumSl2BorelModel q lam bNeg f) :
    f (0, 0) = 1 := by simp [h.basis_eq 0 0]

/-- Lowering generator basis identity $f_{1, 0} = b_-$ in a negative Laurent Borel model. -/
theorem IsNegQuantumSl2BorelModel.basis_one_zero (h : IsNegQuantumSl2BorelModel q lam bNeg f) :
    f (1, 0) = bNeg := by simp [h.basis_eq 1 0]

/-- Cartan generator basis identity $f_{0, 1} = \lambda$ in a negative Laurent Borel model. -/
theorem IsNegQuantumSl2BorelModel.basis_zero_one (h : IsNegQuantumSl2BorelModel q lam bNeg f) :
    f (0, 1) = (lam : B) := by simp [h.basis_eq 0 1]

/-- Cartan Laurent monomial identity $f_{0, m} = \lambda^m$ in a negative Laurent Borel model. -/
theorem IsNegQuantumSl2BorelModel.basis_zero_zpow (h : IsNegQuantumSl2BorelModel q lam bNeg f)
    (m : ℤ) : f (0, m) = ((lam ^ m : Bˣ) : B) := by simp [h.basis_eq 0 m]

/-- PBW basis multiplication rule
$f_{n, m} f_{n', m'} = (q^2)^{n m'} \cdot f_{n + n', m + m'}$ in a negative Laurent Borel model. -/
theorem IsNegQuantumSl2BorelModel.basis_mul_basis (h : IsNegQuantumSl2BorelModel q lam bNeg f)
    (n n' : ℕ) (m m' : ℤ) :
    f (n, m) * f (n', m') = (((q ^ 2) ^ ((n : ℤ) * m') : kˣ) : k) • f (n + n', m + m') := by
  rw [h.basis_eq n m, h.basis_eq n' m', h.basis_eq (n + n') (m + m')]
  calc (↑(lam ^ m) * bNeg ^ n) * (↑(lam ^ m') * bNeg ^ n')
      = ↑(lam ^ m) * ((bNeg ^ n * ↑(lam ^ m')) * bNeg ^ n') := by simp only [mul_assoc]
    _ = (((q ^ 2) ^ ((n : ℤ) * m') : kˣ) : k) • (↑(lam ^ (m + m')) * bNeg ^ (n + n')) := by
          rw [h.isNegBraidedSkewPrimitive.pow_mul_units_zpow n m', smul_mul_assoc, mul_smul_comm]
          simp only [pow_add, zpow_add, Units.val_mul, mul_assoc]

/-- PBW basis coproduct formula
$\Delta(f_{n, m}) = \sum_{j=0}^n \binom{n}{j}_{q^2} \cdot (f_{j, m} \otimes f_{n - j, m + j})$
in a negative Laurent Borel model. -/
theorem IsNegQuantumSl2BorelModel.comul_basis (h : IsNegQuantumSl2BorelModel q lam bNeg f)
    (n : ℕ) (m : ℤ) :
    Coalgebra.comul (R := k) (f (n, m)) =
      ∑ j ∈ Finset.range (n + 1),
        qBinom ((q : k) ^ 2) n j • (f (j, m) ⊗ₜ[k] f (n - j, m + (j : ℤ))) := by
  rw [h.basis_eq n m, Bialgebra.comul_mul,
    h.isNegBraidedSkewPrimitive.isGroupLikeElem.comul_units_zpow m,
    h.isNegBraidedSkewPrimitive.comul_pow_right n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, ← mul_assoc ((lam ^ m : Bˣ) : B),
    ← Units.val_pow_eq_pow_val lam j, ← zpow_natCast lam j, ← Units.val_mul, ← zpow_add,
    ← h.basis_eq j m, ← h.basis_eq (n - j) (m + (j : ℤ))]

/-- PBW basis counit formula $\varepsilon(f_{n, m}) = \delta_{n, 0}$ in a negative model. -/
theorem IsNegQuantumSl2BorelModel.counit_basis (h : IsNegQuantumSl2BorelModel q lam bNeg f)
    (n : ℕ) (m : ℤ) : Coalgebra.counit (R := k) (f (n, m)) = if n = 0 then 1 else 0 := by
  rw [h.basis_eq n m, Bialgebra.counit_mul,
    h.isNegBraidedSkewPrimitive.isGroupLikeElem.counit_units_zpow m,
    h.isNegBraidedSkewPrimitive.counit_pow_right n, one_mul]

end NegFormulas

end PBWStructureFormulas

/-! ### 3. Canonical Laurent Borel bialgebra isomorphisms -/

section CanonicalBialgEquiv

/-- A $k$-linear equivalence preserving products on a $k$-basis preserves all products. -/
theorem linearEquiv_map_mul_of_basis {k R₁ R₂ ι : Type*} [CommSemiring k]
    [Semiring R₁] [Algebra k R₁] [Semiring R₂] [Algebra k R₂]
    (b : Module.Basis ι k R₁) (L : R₁ ≃ₗ[k] R₂)
    (hmul : ∀ i j : ι, L (b i * b j) = L (b i) * L (b j)) (x y : R₁) :
    L (x * y) = L x * L y := by
  let M₁ : R₁ →ₗ[k] R₁ →ₗ[k] R₂ :=
    { toFun u := L.toLinearMap.comp (LinearMap.mul k R₁ u)
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  let M₂ : R₁ →ₗ[k] R₁ →ₗ[k] R₂ :=
    { toFun u := (LinearMap.mul k R₂ (L u)).comp L.toLinearMap
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  have hM : M₁ = M₂ := b.ext fun i ↦ b.ext fun j ↦ hmul i j
  exact LinearMap.congr_fun (LinearMap.congr_fun hM x) y

variable {k A₁ A₂ A₃ B₁ B₂ B₃ : Type*} [CommSemiring k]
  [Semiring A₁] [Bialgebra k A₁] [Semiring A₂] [Bialgebra k A₂] [Semiring A₃] [Bialgebra k A₃]
  [Semiring B₁] [Bialgebra k B₁] [Semiring B₂] [Bialgebra k B₂] [Semiring B₃] [Bialgebra k B₃]
  {q : kˣ} {κ₁ : A₁ˣ} {bPos₁ : A₁} {e₁ : Module.Basis (ℕ × ℤ) k A₁}
  {κ₂ : A₂ˣ} {bPos₂ : A₂} {e₂ : Module.Basis (ℕ × ℤ) k A₂}
  {κ₃ : A₃ˣ} {bPos₃ : A₃} {e₃ : Module.Basis (ℕ × ℤ) k A₃}
  {lam₁ : B₁ˣ} {bNeg₁ : B₁} {f₁ : Module.Basis (ℕ × ℤ) k B₁}
  {lam₂ : B₂ˣ} {bNeg₂ : B₂} {f₂ : Module.Basis (ℕ × ℤ) k B₂}
  {lam₃ : B₃ˣ} {bNeg₃ : B₃} {f₃ : Module.Basis (ℕ × ℤ) k B₃}

/-- Canonical positive Laurent Borel $k$-bialgebra isomorphism $\Phi^{\ge} : A_1
\simeq_{\mathrm{bialg}} A_2$ sending $e_{n, m}^{(1)} \mapsto e_{n, m}^{(2)}$. -/
@[expose]
noncomputable def posQuantumSl2BorelBialgEquiv (h₁ : IsPosQuantumSl2BorelModel q κ₁ bPos₁ e₁)
    (h₂ : IsPosQuantumSl2BorelModel q κ₂ bPos₂ e₂) : A₁ ≃ₐc[k] A₂ :=
  let L : A₁ ≃ₗ[k] A₂ := e₁.equiv e₂ (Equiv.refl (ℕ × ℤ))
  { L with
    counit_comp := e₁.ext fun ⟨n, m⟩ ↦ by simp [L, h₁.counit_basis n m, h₂.counit_basis n m]
    map_comp_comul := e₁.ext fun ⟨n, m⟩ ↦ by simp [L, h₁.comul_basis n m, h₂.comul_basis n m]
    map_mul' := linearEquiv_map_mul_of_basis e₁ L fun ⟨n, m⟩ ⟨n', m'⟩ ↦ by
      simp [L, h₁.basis_mul_basis n n' m m', h₂.basis_mul_basis n n' m m'] }

/-- Definitional underlying $k$-linear equivalence of `posQuantumSl2BorelBialgEquiv`. -/
theorem posQuantumSl2BorelBialgEquiv_def (h₁ : IsPosQuantumSl2BorelModel q κ₁ bPos₁ e₁)
    (h₂ : IsPosQuantumSl2BorelModel q κ₂ bPos₂ e₂) :
    (posQuantumSl2BorelBialgEquiv h₁ h₂).toAlgEquiv.toLinearEquiv =
      e₁.equiv e₂ (Equiv.refl (ℕ × ℤ)) := rfl

/-- The isomorphism `posQuantumSl2BorelBialgEquiv h₁ h₂` maps the PBW basis `e₁` to `e₂`. -/
@[simp, grind =] theorem posQuantumSl2BorelBialgEquiv_basis
    (h₁ : IsPosQuantumSl2BorelModel q κ₁ bPos₁ e₁) (h₂ : IsPosQuantumSl2BorelModel q κ₂ bPos₂ e₂)
    (nm : ℕ × ℤ) : posQuantumSl2BorelBialgEquiv h₁ h₂ (e₁ nm) = e₂ nm := by
  change e₁.equiv e₂ (Equiv.refl (ℕ × ℤ)) (e₁ nm) = e₂ nm; simp

/-- `posQuantumSl2BorelBialgEquiv` maps the raising generator $b_{+, 1}$ to $b_{+, 2}$. -/
theorem posQuantumSl2BorelBialgEquiv_bPos (h₁ : IsPosQuantumSl2BorelModel q κ₁ bPos₁ e₁)
    (h₂ : IsPosQuantumSl2BorelModel q κ₂ bPos₂ e₂) :
    posQuantumSl2BorelBialgEquiv h₁ h₂ bPos₁ = bPos₂ :=
  (congrArg (posQuantumSl2BorelBialgEquiv h₁ h₂) h₁.basis_one_zero.symm).trans
    (by rw [posQuantumSl2BorelBialgEquiv_basis, h₂.basis_one_zero])

/-- `posQuantumSl2BorelBialgEquiv` maps $\kappa_1^m$ to $\kappa_2^m$ for all $m \in \mathbb{Z}$. -/
theorem posQuantumSl2BorelBialgEquiv_kappa_zpow (h₁ : IsPosQuantumSl2BorelModel q κ₁ bPos₁ e₁)
    (h₂ : IsPosQuantumSl2BorelModel q κ₂ bPos₂ e₂) (m : ℤ) :
    posQuantumSl2BorelBialgEquiv h₁ h₂ ((κ₁ ^ m : A₁ˣ) : A₁) = ((κ₂ ^ m : A₂ˣ) : A₂) :=
  (congrArg (posQuantumSl2BorelBialgEquiv h₁ h₂) (h₁.basis_zero_zpow m).symm).trans
    (by rw [posQuantumSl2BorelBialgEquiv_basis, h₂.basis_zero_zpow m])

/-- Any $k$-linear map $A_1 \to_k A_2$ sending $e_{n, m}^{(1)} \mapsto e_{n, m}^{(2)}$ coincides
with the underlying linear map of `posQuantumSl2BorelBialgEquiv h₁ h₂`. -/
theorem posQuantumSl2BorelBialgEquiv_toLinearMap_unique
    (h₁ : IsPosQuantumSl2BorelModel q κ₁ bPos₁ e₁) (h₂ : IsPosQuantumSl2BorelModel q κ₂ bPos₂ e₂)
    {g : A₁ →ₗ[k] A₂} (hg : ∀ nm : ℕ × ℤ, g (e₁ nm) = e₂ nm) :
    g = (posQuantumSl2BorelBialgEquiv h₁ h₂ : A₁ →ₐc[k] A₂).toAlgHom.toLinearMap :=
  e₁.ext fun nm ↦ (hg nm).trans (posQuantumSl2BorelBialgEquiv_basis h₁ h₂ nm).symm

/-- Uniqueness of $\Phi^{\ge}$: any $k$-bialgebra equivalence $\Phi : A_1 \simeq_{\mathrm{bialg}}
A_2$ sending $e_{n, m}^{(1)} \mapsto e_{n, m}^{(2)}$ equals `posQuantumSl2BorelBialgEquiv h₁ h₂`. -/
theorem posQuantumSl2BorelBialgEquiv_unique (h₁ : IsPosQuantumSl2BorelModel q κ₁ bPos₁ e₁)
    (h₂ : IsPosQuantumSl2BorelModel q κ₂ bPos₂ e₂) {Φ : A₁ ≃ₐc[k] A₂}
    (hΦ : ∀ nm : ℕ × ℤ, Φ (e₁ nm) = e₂ nm) : Φ = posQuantumSl2BorelBialgEquiv h₁ h₂ :=
  DFunLike.ext _ _ <| LinearMap.congr_fun <|
    posQuantumSl2BorelBialgEquiv_toLinearMap_unique h₁ h₂ hΦ

/-- The canonical positive Borel isomorphism from a model to itself is `BialgEquiv.refl k A₁`. -/
@[simp, grind =] theorem posQuantumSl2BorelBialgEquiv_refl
    (h₁ : IsPosQuantumSl2BorelModel q κ₁ bPos₁ e₁) :
    posQuantumSl2BorelBialgEquiv h₁ h₁ = BialgEquiv.refl k A₁ := by
  refine DFunLike.ext _ _ (LinearMap.congr_fun <| e₁.ext fun nm ↦ ?_)
  change posQuantumSl2BorelBialgEquiv h₁ h₁ (e₁ nm) = e₁ nm; simp

/-- Inverting `posQuantumSl2BorelBialgEquiv h₁ h₂` yields `posQuantumSl2BorelBialgEquiv h₂ h₁`. -/
@[simp, grind =] theorem posQuantumSl2BorelBialgEquiv_symm
    (h₁ : IsPosQuantumSl2BorelModel q κ₁ bPos₁ e₁) (h₂ : IsPosQuantumSl2BorelModel q κ₂ bPos₂ e₂) :
    (posQuantumSl2BorelBialgEquiv h₁ h₂).symm = posQuantumSl2BorelBialgEquiv h₂ h₁ := by
  refine DFunLike.ext _ _ (LinearMap.congr_fun <| e₂.ext fun nm ↦ ?_)
  change (posQuantumSl2BorelBialgEquiv h₁ h₂).symm (e₂ nm) =
    posQuantumSl2BorelBialgEquiv h₂ h₁ (e₂ nm)
  rw [posQuantumSl2BorelBialgEquiv_basis, ← posQuantumSl2BorelBialgEquiv_basis h₁ h₂ nm,
    BialgEquiv.symm_apply_apply]

/-- Composing canonical positive Borel isomorphisms `h₁ → h₂` and `h₂ → h₃` yields the
canonical isomorphism `h₁ → h₃`. -/
@[simp, grind =] theorem posQuantumSl2BorelBialgEquiv_trans
    (h₁ : IsPosQuantumSl2BorelModel q κ₁ bPos₁ e₁) (h₂ : IsPosQuantumSl2BorelModel q κ₂ bPos₂ e₂)
    (h₃ : IsPosQuantumSl2BorelModel q κ₃ bPos₃ e₃) :
    (posQuantumSl2BorelBialgEquiv h₁ h₂).trans (posQuantumSl2BorelBialgEquiv h₂ h₃) =
      posQuantumSl2BorelBialgEquiv h₁ h₃ := by
  refine DFunLike.ext _ _ (LinearMap.congr_fun <| e₁.ext fun nm ↦ ?_)
  change posQuantumSl2BorelBialgEquiv h₂ h₃ (posQuantumSl2BorelBialgEquiv h₁ h₂ (e₁ nm)) =
    posQuantumSl2BorelBialgEquiv h₁ h₃ (e₁ nm); simp

/-- Canonical negative Laurent Borel $k$-bialgebra isomorphism $\Phi^{\le} : B_1
\simeq_{\mathrm{bialg}} B_2$ sending $f_{n, m}^{(1)} \mapsto f_{n, m}^{(2)}$. -/
@[expose]
noncomputable def negQuantumSl2BorelBialgEquiv (h₁ : IsNegQuantumSl2BorelModel q lam₁ bNeg₁ f₁)
    (h₂ : IsNegQuantumSl2BorelModel q lam₂ bNeg₂ f₂) : B₁ ≃ₐc[k] B₂ :=
  let L : B₁ ≃ₗ[k] B₂ := f₁.equiv f₂ (Equiv.refl (ℕ × ℤ))
  { L with
    counit_comp := f₁.ext fun ⟨n, m⟩ ↦ by simp [L, h₁.counit_basis n m, h₂.counit_basis n m]
    map_comp_comul := f₁.ext fun ⟨n, m⟩ ↦ by simp [L, h₁.comul_basis n m, h₂.comul_basis n m]
    map_mul' := linearEquiv_map_mul_of_basis f₁ L fun ⟨n, m⟩ ⟨n', m'⟩ ↦ by
      simp [L, h₁.basis_mul_basis n n' m m', h₂.basis_mul_basis n n' m m'] }

/-- Definitional underlying $k$-linear equivalence of `negQuantumSl2BorelBialgEquiv`. -/
theorem negQuantumSl2BorelBialgEquiv_def (h₁ : IsNegQuantumSl2BorelModel q lam₁ bNeg₁ f₁)
    (h₂ : IsNegQuantumSl2BorelModel q lam₂ bNeg₂ f₂) :
    (negQuantumSl2BorelBialgEquiv h₁ h₂).toAlgEquiv.toLinearEquiv =
      f₁.equiv f₂ (Equiv.refl (ℕ × ℤ)) := rfl

/-- The isomorphism `negQuantumSl2BorelBialgEquiv h₁ h₂` maps the PBW basis `f₁` to `f₂`. -/
@[simp, grind =] theorem negQuantumSl2BorelBialgEquiv_basis
    (h₁ : IsNegQuantumSl2BorelModel q lam₁ bNeg₁ f₁)
    (h₂ : IsNegQuantumSl2BorelModel q lam₂ bNeg₂ f₂) (nm : ℕ × ℤ) :
    negQuantumSl2BorelBialgEquiv h₁ h₂ (f₁ nm) = f₂ nm := by
  change f₁.equiv f₂ (Equiv.refl (ℕ × ℤ)) (f₁ nm) = f₂ nm; simp

/-- `negQuantumSl2BorelBialgEquiv` maps the lowering generator $b_{-, 1}$ to $b_{-, 2}$. -/
theorem negQuantumSl2BorelBialgEquiv_bNeg (h₁ : IsNegQuantumSl2BorelModel q lam₁ bNeg₁ f₁)
    (h₂ : IsNegQuantumSl2BorelModel q lam₂ bNeg₂ f₂) :
    negQuantumSl2BorelBialgEquiv h₁ h₂ bNeg₁ = bNeg₂ :=
  (congrArg (negQuantumSl2BorelBialgEquiv h₁ h₂) h₁.basis_one_zero.symm).trans
    (by rw [negQuantumSl2BorelBialgEquiv_basis, h₂.basis_one_zero])

/-- `negQuantumSl2BorelBialgEquiv` maps $\lambda_1^m$ to $\lambda_2^m$ for $m \in \mathbb{Z}$. -/
theorem negQuantumSl2BorelBialgEquiv_lam_zpow (h₁ : IsNegQuantumSl2BorelModel q lam₁ bNeg₁ f₁)
    (h₂ : IsNegQuantumSl2BorelModel q lam₂ bNeg₂ f₂) (m : ℤ) :
    negQuantumSl2BorelBialgEquiv h₁ h₂ ((lam₁ ^ m : B₁ˣ) : B₁) = ((lam₂ ^ m : B₂ˣ) : B₂) :=
  (congrArg (negQuantumSl2BorelBialgEquiv h₁ h₂) (h₁.basis_zero_zpow m).symm).trans
    (by rw [negQuantumSl2BorelBialgEquiv_basis, h₂.basis_zero_zpow m])

/-- Any $k$-linear map $B_1 \to_k B_2$ sending $f_{n, m}^{(1)} \mapsto f_{n, m}^{(2)}$ coincides
with the underlying linear map of `negQuantumSl2BorelBialgEquiv h₁ h₂`. -/
theorem negQuantumSl2BorelBialgEquiv_toLinearMap_unique
    (h₁ : IsNegQuantumSl2BorelModel q lam₁ bNeg₁ f₁)
    (h₂ : IsNegQuantumSl2BorelModel q lam₂ bNeg₂ f₂) {g : B₁ →ₗ[k] B₂}
    (hg : ∀ nm : ℕ × ℤ, g (f₁ nm) = f₂ nm) :
    g = (negQuantumSl2BorelBialgEquiv h₁ h₂ : B₁ →ₐc[k] B₂).toAlgHom.toLinearMap :=
  f₁.ext fun nm ↦ (hg nm).trans (negQuantumSl2BorelBialgEquiv_basis h₁ h₂ nm).symm

/-- Uniqueness of $\Phi^{\le}$: any $k$-bialgebra equivalence $\Phi : B_1 \simeq_{\mathrm{bialg}}
B_2$ sending $f_{n, m}^{(1)} \mapsto f_{n, m}^{(2)}$ equals `negQuantumSl2BorelBialgEquiv h₁ h₂`. -/
theorem negQuantumSl2BorelBialgEquiv_unique (h₁ : IsNegQuantumSl2BorelModel q lam₁ bNeg₁ f₁)
    (h₂ : IsNegQuantumSl2BorelModel q lam₂ bNeg₂ f₂) {Φ : B₁ ≃ₐc[k] B₂}
    (hΦ : ∀ nm : ℕ × ℤ, Φ (f₁ nm) = f₂ nm) : Φ = negQuantumSl2BorelBialgEquiv h₁ h₂ :=
  DFunLike.ext _ _ <| LinearMap.congr_fun <|
    negQuantumSl2BorelBialgEquiv_toLinearMap_unique h₁ h₂ hΦ

/-- The canonical negative Borel isomorphism from a model to itself is `BialgEquiv.refl k B₁`. -/
@[simp, grind =] theorem negQuantumSl2BorelBialgEquiv_refl
    (h₁ : IsNegQuantumSl2BorelModel q lam₁ bNeg₁ f₁) :
    negQuantumSl2BorelBialgEquiv h₁ h₁ = BialgEquiv.refl k B₁ := by
  refine DFunLike.ext _ _ (LinearMap.congr_fun <| f₁.ext fun nm ↦ ?_)
  change negQuantumSl2BorelBialgEquiv h₁ h₁ (f₁ nm) = f₁ nm; simp

/-- Inverting `negQuantumSl2BorelBialgEquiv h₁ h₂` yields `negQuantumSl2BorelBialgEquiv h₂ h₁`. -/
@[simp, grind =] theorem negQuantumSl2BorelBialgEquiv_symm
    (h₁ : IsNegQuantumSl2BorelModel q lam₁ bNeg₁ f₁)
    (h₂ : IsNegQuantumSl2BorelModel q lam₂ bNeg₂ f₂) :
    (negQuantumSl2BorelBialgEquiv h₁ h₂).symm = negQuantumSl2BorelBialgEquiv h₂ h₁ := by
  refine DFunLike.ext _ _ (LinearMap.congr_fun <| f₂.ext fun nm ↦ ?_)
  change (negQuantumSl2BorelBialgEquiv h₁ h₂).symm (f₂ nm) =
    negQuantumSl2BorelBialgEquiv h₂ h₁ (f₂ nm)
  rw [negQuantumSl2BorelBialgEquiv_basis, ← negQuantumSl2BorelBialgEquiv_basis h₁ h₂ nm,
    BialgEquiv.symm_apply_apply]

/-- Composing canonical negative Borel isomorphisms `h₁ → h₂` and `h₂ → h₃` yields the
canonical isomorphism `h₁ → h₃`. -/
@[simp, grind =] theorem negQuantumSl2BorelBialgEquiv_trans
    (h₁ : IsNegQuantumSl2BorelModel q lam₁ bNeg₁ f₁)
    (h₂ : IsNegQuantumSl2BorelModel q lam₂ bNeg₂ f₂)
    (h₃ : IsNegQuantumSl2BorelModel q lam₃ bNeg₃ f₃) :
    (negQuantumSl2BorelBialgEquiv h₁ h₂).trans (negQuantumSl2BorelBialgEquiv h₂ h₃) =
      negQuantumSl2BorelBialgEquiv h₁ h₃ := by
  refine DFunLike.ext _ _ (LinearMap.congr_fun <| f₁.ext fun nm ↦ ?_)
  change negQuantumSl2BorelBialgEquiv h₂ h₃ (negQuantumSl2BorelBialgEquiv h₁ h₂ (f₁ nm)) =
    negQuantumSl2BorelBialgEquiv h₁ h₃ (f₁ nm); simp

end CanonicalBialgEquiv

/-! ### 4. Closed-form PBW basis pairings and Drinfeld double commutation equivariance -/

section PBWBasisPairings

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Bialgebra k A] [Semiring B] [Bialgebra k B]
  {P : A →ₗ[k] B →ₗ[k] k} {q : kˣ} {κ : Aˣ} {bPos : A} {e : Module.Basis (ℕ × ℤ) k A}
  {lam : Bˣ} {bNeg : B} {f : Module.Basis (ℕ × ℤ) k B}

/-- The invertible Cartan pairing $P(\kappa, \lambda) \in k^\times$ with inverse
$P(\kappa^{-1}, \lambda)$ in a paired Laurent quantum $\mathfrak{sl}_2$ system. -/
@[expose]
noncomputable def IsPairedQuantumSl2BorelSystem.cartanPairUnit
    (h : IsPairedQuantumSl2BorelSystem P q κ bPos e lam bNeg f) : kˣ :=
  h.isPairedQuantumSl2SkewPrimitive.isSkewPairing.pairUnits κ lam
    h.isNegQuantumSl2BorelModel.isNegBraidedSkewPrimitive.isGroupLikeElem

/-- Explicit `IsSkewPairing.pairUnits` definition of `cartanPairUnit`. -/
theorem IsPairedQuantumSl2BorelSystem.cartanPairUnit_def
    (h : IsPairedQuantumSl2BorelSystem P q κ bPos e lam bNeg f) : h.cartanPairUnit =
      h.isPairedQuantumSl2SkewPrimitive.isSkewPairing.pairUnits κ lam
        h.isNegQuantumSl2BorelModel.isNegBraidedSkewPrimitive.isGroupLikeElem := rfl

/-- Underlying scalar of the Cartan pairing unit `h.cartanPairUnit` is `P κ lam`. -/
@[simp, grind =] theorem IsPairedQuantumSl2BorelSystem.val_cartanPairUnit
    (h : IsPairedQuantumSl2BorelSystem P q κ bPos e lam bNeg f) :
    (h.cartanPairUnit : k) = P (κ : A) (lam : B) := rfl

/-- Underlying scalar of the inverse Cartan pairing unit `h.cartanPairUnit⁻¹` is `P ↑κ⁻¹ lam`. -/
@[simp, grind =] theorem IsPairedQuantumSl2BorelSystem.val_inv_cartanPairUnit
    (h : IsPairedQuantumSl2BorelSystem P q κ bPos e lam bNeg f) :
    (↑h.cartanPairUnit⁻¹ : k) = P (↑κ⁻¹ : A) (lam : B) := rfl

private lemma pair_kappa_zpow_lam (h : IsPairedQuantumSl2BorelSystem P q κ bPos e lam bNeg f)
    (r : ℤ) : P ((κ ^ r : Aˣ) : A) (lam : B) = ((h.cartanPairUnit ^ r : kˣ) : k) := by
  have hP := h.isPairedQuantumSl2SkewPrimitive.isSkewPairing
  have hlam := h.isNegQuantumSl2BorelModel.isNegBraidedSkewPrimitive.isGroupLikeElem
  cases r with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, hP.pair_pow_left_of_isGroupLikeElem hlam, h.val_cartanPairUnit]
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, Units.val_pow_eq_pow_val,
      Units.val_pow_eq_pow_val, hP.pair_pow_left_of_isGroupLikeElem hlam,
      h.val_inv_cartanPairUnit]

private lemma pair_kappa_zpow_lam_zpow (h : IsPairedQuantumSl2BorelSystem P q κ bPos e lam bNeg f)
    (r s : ℤ) :
    P ((κ ^ r : Aˣ) : A) ((lam ^ s : Bˣ) : B) = ((h.cartanPairUnit ^ (r * s) : kˣ) : k) := by
  have hP := h.isPairedQuantumSl2SkewPrimitive.isSkewPairing
  have hκr := h.isPosQuantumSl2BorelModel.isPosBraidedSkewPrimitive.isGroupLikeElem.units_zpow r
  have hlam := h.isNegQuantumSl2BorelModel.isNegBraidedSkewPrimitive.isGroupLikeElem
  cases s with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val,
      hP.pair_pow_right_of_isGroupLikeElem hκr, pair_kappa_zpow_lam h r, zpow_mul, zpow_natCast,
      Units.val_pow_eq_pow_val]
  | negSucc m =>
    have hinv : P ((κ ^ r : Aˣ) : A) (↑lam⁻¹ : B) = ((h.cartanPairUnit ^ (-r) : kˣ) : k) := by
      rw [hP.pair_inv_right_eq (κ ^ r) lam hκr hlam, ← zpow_neg, pair_kappa_zpow_lam h (-r)]
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val,
      hP.pair_pow_right_of_isGroupLikeElem hκr, hinv, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
      ← zpow_mul, Int.negSucc_eq, mul_neg, ← neg_mul, Nat.cast_add, Nat.cast_one]

private lemma pair_bPos_pow_lam_zpow (h : IsPairedQuantumSl2BorelSystem P q κ bPos e lam bNeg f)
    {j : ℕ} (hj : 1 ≤ j) (s : ℤ) : P (bPos ^ j) ((lam ^ s : Bˣ) : B) = 0 := by
  have hP := h.isPairedQuantumSl2SkewPrimitive.isSkewPairing
  have hstep : ∀ v : B, P (bPos ^ j) (v * (lam : B)) = P (bPos ^ j) v := fun v ↦ by
    rw [hP.pair_mul_right, h.isPosQuantumSl2BorelModel.isPosBraidedSkewPrimitive.comul_pow_right j,
      map_sum, LinearMap.sum_apply]
    have hmem : j ∈ Finset.range (j + 1) := Finset.mem_range.mpr (Nat.lt_succ_self j)
    refine (Finset.sum_eq_single j ?_ (fun hnot ↦ absurd hmem hnot)).trans ?_
    · intro i hi hij
      have hij' : 1 ≤ j - i := by have := Finset.mem_range.mp hi; omega
      rw [map_smul, LinearMap.smul_apply, tensorPairing_tmul,
        h.isPairedQuantumSl2SkewPrimitive.pair_bPos_pow_lam hij', mul_zero, smul_zero]
    · rw [map_smul, LinearMap.smul_apply, tensorPairing_tmul, qBinom_self, one_smul, Nat.sub_self,
        pow_zero, mul_one, pow_zero, hP.pair_one_left,
        h.isNegQuantumSl2BorelModel.isNegBraidedSkewPrimitive.counit_left, mul_one]
  induction s using Int.induction_on with
  | zero =>
    rw [zpow_zero, Units.val_one, hP.pair_one_right,
      h.isPosQuantumSl2BorelModel.isPosBraidedSkewPrimitive.counit_pow_right j]
    have hj0 : j ≠ 0 := by omega
    simp [hj0]
  | succ m ih => rw [zpow_add_one, Units.val_mul, hstep, ih]
  | pred m ih =>
    have hmul : (((lam ^ (-(m : ℤ) - 1) : Bˣ) : B) * (lam : B)) = ((lam ^ (-(m : ℤ)) : Bˣ) : B) :=
      by rw [zpow_sub_one, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
    rw [← hstep, hmul, ih]

private lemma pair_kappa_zpow_bNeg (h : IsPairedQuantumSl2BorelSystem P q κ bPos e lam bNeg f)
    (m : ℤ) : P ((κ ^ m : Aˣ) : A) bNeg = 0 := by
  have hP := h.isPairedQuantumSl2SkewPrimitive.isSkewPairing
  have hneg := h.isNegQuantumSl2BorelModel.isNegBraidedSkewPrimitive
  cases m with
  | ofNat r =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]
    exact h.isPairedQuantumSl2SkewPrimitive.pair_pow_bNeg r
  | negSucc r =>
    let s : ℕ := r + 1
    have h1 : P (1 : A) bNeg = 0 := by rw [hP.pair_one_left, hneg.counit_right]
    have hexp : -(r + 1 : ℤ) + (s : ℤ) = 0 := by dsimp [s]; omega
    have hmul : (((κ ^ Int.negSucc r : Aˣ) : A) * (κ : A) ^ s) = 1 := by
      rw [Int.negSucc_eq, ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul,
        ← zpow_add, hexp, zpow_zero, Units.val_one]
    rw [← hmul, hP.pair_mul_left, Coalgebra.comulOp_apply, hneg.comul_right, map_add,
      _root_.TensorProduct.comm_tmul, _root_.TensorProduct.comm_tmul, map_add, tensorPairing_tmul,
      tensorPairing_tmul, hP.pair_one_right,
      h.isPosQuantumSl2BorelModel.isPosBraidedSkewPrimitive.counit_pow_left s, mul_one,
      h.isPairedQuantumSl2SkewPrimitive.pair_pow_bNeg s, mul_zero, add_zero] at h1
    exact h1

private lemma pair_pos_basis_bNeg_pow (h : IsPairedQuantumSl2BorelSystem P q κ bPos e lam bNeg f)
    (n n' : ℕ) (m : ℤ) : P (e (n, m)) (bNeg ^ n') = P (bPos ^ n) (bNeg ^ n') := by
  have hP := h.isPairedQuantumSl2SkewPrimitive.isSkewPairing
  have hκm := h.isPosQuantumSl2BorelModel.isPosBraidedSkewPrimitive.isGroupLikeElem.units_zpow m
  rw [h.isPosQuantumSl2BorelModel.basis_eq n m, hP.pair_mul_left, Coalgebra.comulOp_apply,
    h.isNegQuantumSl2BorelModel.isNegBraidedSkewPrimitive.comul_pow_right n', map_sum, map_sum]
  have hmem : (0 : ℕ) ∈ Finset.range (n' + 1) := Finset.mem_range.mpr (Nat.succ_pos n')
  refine (Finset.sum_eq_single 0 ?_ (fun hnot ↦ absurd hmem hnot)).trans ?_
  · intro i _ hi0
    rw [map_smul, map_smul, _root_.TensorProduct.comm_tmul, tensorPairing_tmul,
      hP.pair_pow_right_of_isGroupLikeElem hκm, pair_kappa_zpow_bNeg h m, zero_pow hi0, mul_zero,
      smul_zero]
  · rw [map_smul, map_smul, _root_.TensorProduct.comm_tmul, tensorPairing_tmul, qBinom_zero_right,
      one_smul, pow_zero, one_mul, Nat.sub_zero, pow_zero, hP.pair_one_right, hκm.counit_eq_one,
      mul_one]

/-- Closed-form PBW basis pairing formula
$P(e_{n, m}, f_{n', m'}) = \delta_{n, n'} P(\kappa, \lambda)^{(n + m) m'} [n]_{q^2}! \,
P(b_+, b_-)^n$ in a paired Laurent quantum $\mathfrak{sl}_2$ system. -/
theorem IsPairedQuantumSl2BorelSystem.pair_basis
    (h : IsPairedQuantumSl2BorelSystem P q κ bPos e lam bNeg f) (n n' : ℕ) (m m' : ℤ) :
    P (e (n, m)) (f (n', m')) =
      if n = n' then
        ((h.cartanPairUnit ^ (((n : ℤ) + m) * m') : kˣ) : k) *
          QAnalogue.qFactorial ((q : k) ^ 2) n * P bPos bNeg ^ n
      else 0 := by
  have hP := h.isPairedQuantumSl2SkewPrimitive.isSkewPairing
  have hlamm' :=
    h.isNegQuantumSl2BorelModel.isNegBraidedSkewPrimitive.isGroupLikeElem.units_zpow m'
  rw [h.isNegQuantumSl2BorelModel.basis_eq n' m', hP.pair_mul_right,
    h.isPosQuantumSl2BorelModel.comul_basis n m, map_sum, LinearMap.sum_apply]
  have hmem : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
  refine (Finset.sum_eq_single 0 ?_ (fun hnot ↦ absurd hmem hnot)).trans ?_
  · intro j _ hj0
    rw [map_smul, LinearMap.smul_apply, tensorPairing_tmul, h.isPosQuantumSl2BorelModel.basis_eq,
      hP.pair_mul_left_of_comul_eq_tmul hlamm'.comul_eq_tmul_self,
      pair_bPos_pow_lam_zpow h (Nat.pos_of_ne_zero hj0) m', zero_mul, zero_mul, smul_zero]
  · rw [map_smul, LinearMap.smul_apply, tensorPairing_tmul, qBinom_zero_right, one_smul,
      Nat.sub_zero, h.isPosQuantumSl2BorelModel.basis_zero_zpow,
      pair_kappa_zpow_lam_zpow h ((n : ℤ) + m) m', pair_pos_basis_bNeg_pow h n n' m,
      h.isPairedQuantumSl2SkewPrimitive.pair_bPos_pow_bNeg_pow n n']
    rcases eq_or_ne n n' with rfl | hne
    · simp [mul_assoc]
    · simp [hne]

end PBWBasisPairings

section GeneratorCriterion

variable {k A₁ A₂ B₁ B₂ : Type*} [CommSemiring k]
  [Semiring A₁] [Bialgebra k A₁] [Semiring A₂] [Bialgebra k A₂]
  [Semiring B₁] [Bialgebra k B₁] [Semiring B₂] [Bialgebra k B₂]
  {P₁ : A₁ →ₗ[k] B₁ →ₗ[k] k} {P₂ : A₂ →ₗ[k] B₂ →ₗ[k] k} {q : kˣ}
  {κ₁ : A₁ˣ} {bPos₁ : A₁} {e₁ : Module.Basis (ℕ × ℤ) k A₁}
  {lam₁ : B₁ˣ} {bNeg₁ : B₁} {f₁ : Module.Basis (ℕ × ℤ) k B₁}
  {κ₂ : A₂ˣ} {bPos₂ : A₂} {e₂ : Module.Basis (ℕ × ℤ) k A₂}
  {lam₂ : B₂ˣ} {bNeg₂ : B₂} {f₂ : Module.Basis (ℕ × ℤ) k B₂}

/-- Two paired Laurent quantum $\mathfrak{sl}_2$ systems with parameter $q$ have identical PBW
basis pairings if and only if their Cartan and skew-primitive generator pairings coincide. -/
theorem IsPairedQuantumSl2BorelSystem.forall_pair_basis_eq_iff
    (h₁ : IsPairedQuantumSl2BorelSystem P₁ q κ₁ bPos₁ e₁ lam₁ bNeg₁ f₁)
    (h₂ : IsPairedQuantumSl2BorelSystem P₂ q κ₂ bPos₂ e₂ lam₂ bNeg₂ f₂) :
    (∀ nm nm' : ℕ × ℤ, P₁ (e₁ nm) (f₁ nm') = P₂ (e₂ nm) (f₂ nm')) ↔
      P₁ (κ₁ : A₁) (lam₁ : B₁) = P₂ (κ₂ : A₂) (lam₂ : B₂) ∧ P₁ bPos₁ bNeg₁ = P₂ bPos₂ bNeg₂ := by
  refine ⟨fun hall ↦ ⟨?_, ?_⟩, fun ⟨hcart, hskew⟩ ⟨n, m⟩ ⟨n', m'⟩ ↦ ?_⟩
  · simpa [h₁.isPosQuantumSl2BorelModel.basis_zero_one, h₁.isNegQuantumSl2BorelModel.basis_zero_one,
      h₂.isPosQuantumSl2BorelModel.basis_zero_one, h₂.isNegQuantumSl2BorelModel.basis_zero_one]
      using hall (0, 1) (0, 1)
  · simpa [h₁.isPosQuantumSl2BorelModel.basis_one_zero, h₁.isNegQuantumSl2BorelModel.basis_one_zero,
      h₂.isPosQuantumSl2BorelModel.basis_one_zero, h₂.isNegQuantumSl2BorelModel.basis_one_zero]
      using hall (1, 0) (1, 0)
  · have hu : h₁.cartanPairUnit = h₂.cartanPairUnit := Units.ext hcart
    rw [h₁.pair_basis, h₂.pair_basis, hu, hskew]

end GeneratorCriterion

section DrinfeldDoubleEquivariance

variable {k A₁ A₂ B₁ B₂ : Type*} [CommSemiring k]
  [Semiring A₁] [Bialgebra k A₁] [Semiring A₂] [Bialgebra k A₂]
  [Semiring B₁] [HopfAlgebra k B₁] [Semiring B₂] [HopfAlgebra k B₂] {q : kˣ}
  {κ₁ : A₁ˣ} {bPos₁ : A₁} {e₁ : Module.Basis (ℕ × ℤ) k A₁}
  {lam₁ : B₁ˣ} {bNeg₁ : B₁} {f₁ : Module.Basis (ℕ × ℤ) k B₁}
  {κ₂ : A₂ˣ} {bPos₂ : A₂} {e₂ : Module.Basis (ℕ × ℤ) k A₂}
  {lam₂ : B₂ˣ} {bNeg₂ : B₂} {f₂ : Module.Basis (ℕ × ℤ) k B₂}

/-- When $B_1$ and $B_2$ are $k$-Hopf algebras and $P_1, P_2$ agree on corresponding PBW basis
elements, $\Phi^{\ge} \otimes_k \Phi^{\le}$ intertwines $\mathcal{D}_{P_1}$ and
$\mathcal{D}_{P_2}$. -/
theorem congr_drinfeldCommTerm_of_forall_pair_basis_eq
    (P₁ : A₁ →ₗ[k] B₁ →ₗ[k] k) (P₂ : A₂ →ₗ[k] B₂ →ₗ[k] k)
    (hA₁ : IsPosQuantumSl2BorelModel q κ₁ bPos₁ e₁)
    (hB₁ : IsNegQuantumSl2BorelModel q lam₁ bNeg₁ f₁)
    (hA₂ : IsPosQuantumSl2BorelModel q κ₂ bPos₂ e₂)
    (hB₂ : IsNegQuantumSl2BorelModel q lam₂ bNeg₂ f₂)
    (hbasis : ∀ nm nm' : ℕ × ℤ, P₂ (e₂ nm) (f₂ nm') = P₁ (e₁ nm) (f₁ nm')) (a : A₁) (b : B₁) :
    Coalgebra.TensorProduct.congr
        (posQuantumSl2BorelBialgEquiv hA₁ hA₂ : A₁ ≃ₗc[k] A₂)
        (negQuantumSl2BorelBialgEquiv hB₁ hB₂ : B₁ ≃ₗc[k] B₂)
        (drinfeldCommTerm P₁ a b) =
      drinfeldCommTerm P₂ (posQuantumSl2BorelBialgEquiv hA₁ hA₂ a)
        (negQuantumSl2BorelBialgEquiv hB₁ hB₂ b) := by
  let ΦA := posQuantumSl2BorelBialgEquiv hA₁ hA₂
  let ΦB := negQuantumSl2BorelBialgEquiv hB₁ hB₂
  have hpair : ∀ x y, P₂ (ΦA x) (ΦB y) = P₁ x y := fun x y ↦ by
    let Q : A₁ →ₗ[k] B₁ →ₗ[k] k :=
      (P₂.comp (ΦA : A₁ →ₐc[k] A₂).toAlgHom.toLinearMap).compl₂
        (ΦB : B₁ →ₐc[k] B₂).toAlgHom.toLinearMap
    suffices hQ : Q = P₁ from LinearMap.congr_fun (LinearMap.congr_fun hQ x) y
    exact e₁.ext fun nm ↦ f₁.ext fun nm' ↦ by simp [Q, ΦA, ΦB, hbasis nm nm']
  rw [Coalgebra.TensorProduct.congr_apply]
  exact map_drinfeldCommTerm_of_bialgHom P₁ P₂ (ΦA : A₁ →ₗc[k] A₂) (ΦB : B₁ →ₐc[k] B₂) hpair a b

/-- Drinfeld double commutation equivariance for two paired Laurent quantum $\mathfrak{sl}_2$
systems with equal Cartan and skew-primitive generator pairings when $B_1, B_2$ are $k$-Hopf
algebras. -/
theorem IsPairedQuantumSl2BorelSystem.congr_drinfeldCommTerm
    {P₁ : A₁ →ₗ[k] B₁ →ₗ[k] k} {P₂ : A₂ →ₗ[k] B₂ →ₗ[k] k}
    (h₁ : IsPairedQuantumSl2BorelSystem P₁ q κ₁ bPos₁ e₁ lam₁ bNeg₁ f₁)
    (h₂ : IsPairedQuantumSl2BorelSystem P₂ q κ₂ bPos₂ e₂ lam₂ bNeg₂ f₂)
    (hcart : P₁ (κ₁ : A₁) (lam₁ : B₁) = P₂ (κ₂ : A₂) (lam₂ : B₂))
    (hskew : P₁ bPos₁ bNeg₁ = P₂ bPos₂ bNeg₂) (a : A₁) (b : B₁) :
    Coalgebra.TensorProduct.congr
        (posQuantumSl2BorelBialgEquiv h₁.isPosQuantumSl2BorelModel
          h₂.isPosQuantumSl2BorelModel : A₁ ≃ₗc[k] A₂)
        (negQuantumSl2BorelBialgEquiv h₁.isNegQuantumSl2BorelModel
          h₂.isNegQuantumSl2BorelModel : B₁ ≃ₗc[k] B₂)
        (drinfeldCommTerm P₁ a b) =
      drinfeldCommTerm P₂
        (posQuantumSl2BorelBialgEquiv h₁.isPosQuantumSl2BorelModel h₂.isPosQuantumSl2BorelModel a)
        (negQuantumSl2BorelBialgEquiv h₁.isNegQuantumSl2BorelModel
          h₂.isNegQuantumSl2BorelModel b) :=
  congr_drinfeldCommTerm_of_forall_pair_basis_eq P₁ P₂ h₁.isPosQuantumSl2BorelModel
    h₁.isNegQuantumSl2BorelModel h₂.isPosQuantumSl2BorelModel h₂.isNegQuantumSl2BorelModel
    (fun nm nm' ↦ ((h₁.forall_pair_basis_eq_iff h₂).mpr ⟨hcart, hskew⟩ nm nm').symm) a b

end DrinfeldDoubleEquivariance

/-! ### 5. Scaled rational Laurent Borel Hopf realizations over $\mathbb{Q}$ -/

noncomputable section ScaledRatModels

/-- Scaled $\mathbb{Q}$-basis $(c^n e_{n, m})_{(n, m) \in \mathbb{N} \times \mathbb{Z}}$ of
`PosRatLaurentBorel` for $c \in \mathbb{Q}^\times$. -/
@[expose]
def scaledPosRatLaurentBorelBasis (c : ℚˣ) : Module.Basis (ℕ × ℤ) ℚ PosRatLaurentBorel :=
  PosRatLaurentBorel.basis.unitsSMul fun nm ↦ c ^ nm.1

/-- Explicit `Module.Basis.unitsSMul` definition of `scaledPosRatLaurentBorelBasis`. -/
theorem scaledPosRatLaurentBorelBasis_def (c : ℚˣ) :
    scaledPosRatLaurentBorelBasis c = PosRatLaurentBorel.basis.unitsSMul fun nm ↦ c ^ nm.1 := rfl

/-- The $(n, m)$ element of `scaledPosRatLaurentBorelBasis c` is
$c^n \cdot \mathrm{basis}(n, m)$. -/
@[simp, grind =] theorem scaledPosRatLaurentBorelBasis_apply (c : ℚˣ) (n : ℕ) (m : ℤ) :
    scaledPosRatLaurentBorelBasis c (n, m) = ((c : ℚ) ^ n) • PosRatLaurentBorel.basis (n, m) := by
  rw [scaledPosRatLaurentBorelBasis_def, Module.Basis.unitsSMul_apply, Units.smul_def,
    Units.val_pow_eq_pow_val]

/-- Scaled $\mathbb{Q}$-basis $(c^{-n} f_{n, m})_{(n, m) \in \mathbb{N} \times \mathbb{Z}}$ of
`NegRatLaurentBorel` for $c \in \mathbb{Q}^\times$. -/
@[expose]
def scaledNegRatLaurentBorelBasis (c : ℚˣ) : Module.Basis (ℕ × ℤ) ℚ NegRatLaurentBorel :=
  NegRatLaurentBorel.basis.unitsSMul fun nm ↦ c⁻¹ ^ nm.1

/-- Explicit `Module.Basis.unitsSMul` definition of `scaledNegRatLaurentBorelBasis`. -/
theorem scaledNegRatLaurentBorelBasis_def (c : ℚˣ) :
    scaledNegRatLaurentBorelBasis c =
      NegRatLaurentBorel.basis.unitsSMul fun nm ↦ c⁻¹ ^ nm.1 := rfl

/-- The $(n, m)$ element of `scaledNegRatLaurentBorelBasis c` is
$c^{-n} \cdot \mathrm{basis}(n, m)$. -/
@[simp, grind =] theorem scaledNegRatLaurentBorelBasis_apply (c : ℚˣ) (n : ℕ) (m : ℤ) :
    scaledNegRatLaurentBorelBasis c (n, m) =
      ((↑c⁻¹ : ℚ) ^ n) • NegRatLaurentBorel.basis (n, m) := by
  rw [scaledNegRatLaurentBorelBasis_def, Module.Basis.unitsSMul_apply, Units.smul_def,
    Units.val_pow_eq_pow_val]

/-- For any $c \in \mathbb{Q}^\times$, $(e_{0, 1}, c e_{1, 0}, (c^n e_{n, m}))$ is a positive
Laurent Borel model on `PosRatLaurentBorel` at $q = 1$. -/
theorem isPosQuantumSl2BorelModel_scaledRatLaurentBorel (c : ℚˣ) :
    IsPosQuantumSl2BorelModel (1 : ℚˣ) PosRatLaurentBorel.kappaUnit
      ((c : ℚ) • PosRatLaurentBorel.bPos) (scaledPosRatLaurentBorelBasis c) := by
  refine ⟨?_, fun ⟨n, m⟩ ↦ ?_⟩
  · rw [isPosBraidedSkewPrimitive_iff_isSkewPrimitiveElem]
    exact ⟨by simp [mul_comm], PosRatLaurentBorel.isPosBraidedSkewPrimitive.isGroupLikeElem,
      PosRatLaurentBorel.isPosBraidedSkewPrimitive.isSkewPrimitiveElem.smul (c : ℚ)⟩
  · rw [scaledPosRatLaurentBorelBasis_apply,
      PosRatLaurentBorel.basis_eq_bPos_pow_mul_kappaUnit_zpow, smul_pow, smul_mul_assoc]

/-- Replacing the raising generator by $0$ while retaining the standard basis on
`PosRatLaurentBorel` fails `IsPosQuantumSl2BorelModel`. -/
theorem not_isPosQuantumSl2BorelModel_zero_bPos :
    ¬ IsPosQuantumSl2BorelModel (1 : ℚˣ) PosRatLaurentBorel.kappaUnit 0 PosRatLaurentBorel.basis :=
  fun h ↦ PosRatLaurentBorel.basis.ne_zero (1, 0) h.basis_one_zero

/-- For any $c \in \mathbb{Q}^\times$, $(e_{0, 1}, c^{-1} e_{1, 0}, (c^{-n} e_{n, m}))$ is a
negative Laurent Borel model on `NegRatLaurentBorel` at $q = 1$. -/
theorem isNegQuantumSl2BorelModel_scaledRatLaurentBorel (c : ℚˣ) :
    IsNegQuantumSl2BorelModel (1 : ℚˣ) NegRatLaurentBorel.lamUnit
      ((↑c⁻¹ : ℚ) • NegRatLaurentBorel.bNeg) (scaledNegRatLaurentBorelBasis c) := by
  refine ⟨?_, fun ⟨n, m⟩ ↦ ?_⟩
  · rw [isNegBraidedSkewPrimitive_iff_isSkewPrimitiveElem]
    exact ⟨by simp [mul_comm], NegRatLaurentBorel.isNegBraidedSkewPrimitive.isGroupLikeElem,
      NegRatLaurentBorel.isNegBraidedSkewPrimitive.isSkewPrimitiveElem.smul (↑c⁻¹ : ℚ)⟩
  · rw [scaledNegRatLaurentBorelBasis_apply,
      NegRatLaurentBorel.basis_eq_lamUnit_zpow_mul_bNeg_pow, smul_pow, mul_smul_comm]

/-- Negative witness: replacing the lowering generator by $0$ while retaining the standard basis on
`NegRatLaurentBorel` fails `IsNegQuantumSl2BorelModel`. -/
theorem not_isNegQuantumSl2BorelModel_zero_bNeg :
    ¬ IsNegQuantumSl2BorelModel (1 : ℚˣ) NegRatLaurentBorel.lamUnit 0 NegRatLaurentBorel.basis :=
  fun h ↦ NegRatLaurentBorel.basis.ne_zero (1, 0) h.basis_one_zero

/-- Pairing $(c b_+, c^{-1} b_-)$ under `ratLaurentBorelPairing` evaluates to $1$. -/
@[grind =] theorem ratLaurentBorelPairing_scaled_bPos_bNeg (c : ℚˣ) :
    ratLaurentBorelPairing ((c : ℚ) • PosRatLaurentBorel.bPos)
      ((↑c⁻¹ : ℚ) • NegRatLaurentBorel.bNeg) = 1 := by simp [smul_eq_mul]

/-- For every unit $c \in \mathbb{Q}^\times$, the scaled models on `PosRatLaurentBorel` and
`NegRatLaurentBorel` form a paired Laurent quantum $\mathfrak{sl}_2$ system under
`ratLaurentBorelPairing` at $q = 1$ with Cartan pairing $1$ and skew-primitive pairing $1$. -/
theorem isPairedQuantumSl2BorelSystem_scaledRatLaurentBorel (c : ℚˣ) :
    IsPairedQuantumSl2BorelSystem ratLaurentBorelPairing (1 : ℚˣ)
      PosRatLaurentBorel.kappaUnit ((c : ℚ) • PosRatLaurentBorel.bPos)
      (scaledPosRatLaurentBorelBasis c)
      NegRatLaurentBorel.lamUnit ((↑c⁻¹ : ℚ) • NegRatLaurentBorel.bNeg)
      (scaledNegRatLaurentBorelBasis c) := by
  refine ⟨isPosQuantumSl2BorelModel_scaledRatLaurentBorel c,
    isNegQuantumSl2BorelModel_scaledRatLaurentBorel c, ?_, ?_⟩
  · rw [isPairedQuantumSl2SkewPrimitive_iff_two_orth isSkewPairing_ratLaurentBorelPairing
      (isPosQuantumSl2BorelModel_scaledRatLaurentBorel c).isPosBraidedSkewPrimitive
      (isNegQuantumSl2BorelModel_scaledRatLaurentBorel c).isNegBraidedSkewPrimitive]
    simp [isPairedQuantumSl2SkewPrimitive_ratLaurentBorel.pair_kappa_bNeg,
      isPairedQuantumSl2SkewPrimitive_ratLaurentBorel.pair_bPos_lam]
  · rw [ratLaurentBorelPairing_scaled_bPos_bNeg c]; exact one_ne_zero

/-- Negative witness: replacing the raising generator by $0$ while retaining standard bases fails
`IsPairedQuantumSl2BorelSystem`. -/
theorem not_isPairedQuantumSl2BorelSystem_zero_bPos :
    ¬ IsPairedQuantumSl2BorelSystem ratLaurentBorelPairing (1 : ℚˣ)
        PosRatLaurentBorel.kappaUnit 0 PosRatLaurentBorel.basis
        NegRatLaurentBorel.lamUnit NegRatLaurentBorel.bNeg NegRatLaurentBorel.basis :=
  fun h ↦ not_isPosQuantumSl2BorelModel_zero_bPos h.isPosQuantumSl2BorelModel

/-- For any scaling units $c_1, c_2 \in \mathbb{Q}^\times$, the canonical Borel bialgebra
automorphisms $\Phi_{c_1, c_2}^{\ge}$ and $\Phi_{c_1, c_2}^{\le}$ intertwine
$\mathcal{D}_{\langle \cdot, \cdot \rangle}$ of `ratLaurentBorelPairing`. -/
theorem congr_drinfeldCommTerm_scaledRatLaurentBorel (c₁ c₂ : ℚˣ)
    (a : PosRatLaurentBorel) (b : NegRatLaurentBorel) :
    Coalgebra.TensorProduct.congr (posQuantumSl2BorelBialgEquiv
          (isPosQuantumSl2BorelModel_scaledRatLaurentBorel c₁)
          (isPosQuantumSl2BorelModel_scaledRatLaurentBorel c₂) :
          PosRatLaurentBorel ≃ₗc[ℚ] PosRatLaurentBorel)
        (negQuantumSl2BorelBialgEquiv (isNegQuantumSl2BorelModel_scaledRatLaurentBorel c₁)
          (isNegQuantumSl2BorelModel_scaledRatLaurentBorel c₂) :
          NegRatLaurentBorel ≃ₗc[ℚ] NegRatLaurentBorel)
        (drinfeldCommTerm ratLaurentBorelPairing a b) =
      drinfeldCommTerm ratLaurentBorelPairing
        (posQuantumSl2BorelBialgEquiv (isPosQuantumSl2BorelModel_scaledRatLaurentBorel c₁)
          (isPosQuantumSl2BorelModel_scaledRatLaurentBorel c₂) a)
        (negQuantumSl2BorelBialgEquiv (isNegQuantumSl2BorelModel_scaledRatLaurentBorel c₁)
          (isNegQuantumSl2BorelModel_scaledRatLaurentBorel c₂) b) :=
  (isPairedQuantumSl2BorelSystem_scaledRatLaurentBorel c₁).congr_drinfeldCommTerm
    (isPairedQuantumSl2BorelSystem_scaledRatLaurentBorel c₂) rfl (by simp) a b

end ScaledRatModels

end Bialgebra

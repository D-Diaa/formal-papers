module

public import PaperLib.Algebra.Bialgebra.BraidedSkewPrimitive
public import PaperLib.Algebra.QuantumGroup.QuantumMatrix

/-!
# Laurent Borel Hopf Algebra Realizations of Paired Braided Skew-Primitives

This module proves that integer powers of group-like units in any bialgebra remain group-like,
constructs the positive and negative commutative Laurent Borel $\mathbb{Q}$-Hopf algebras on the
monoid algebra $\mathbb{Q}[\mathbb{N} \times \mathbb{Z}]$ together with their factorial skew
bialgebra pairing at $q = 1$, and establishes specialization comparisons from Manin's $2 \times 2$
quantum matrix algebra `QuantumMatrixTwo ℚ (1 : ℚˣ)` (`QuantumMatrixTwo.comulAlgHom`).

## Main declarations

- `IsGroupLikeElem.units_zpow`, `IsGroupLikeElem.comul_units_zpow`,
  `IsGroupLikeElem.counit_units_zpow`: integer powers of group-like units are group-like.
- `Bialgebra.RatLaurentBorel.evAlgHom`, `Bialgebra.RatLaurentBorel.algHom_ext`,
  `Bialgebra.RatLaurentBorel.evAlgHom_unique`: universal evaluation $\mathbb{Q}$-algebra
  homomorphism out of $\mathbb{Q}[\mathbb{N} \times \mathbb{Z}]$ and generator extensionality.
- `Bialgebra.PosRatLaurentBorel`, `Bialgebra.PosRatLaurentBorel.basis`,
  `Bialgebra.PosRatLaurentBorel.kappaUnit`, `Bialgebra.PosRatLaurentBorel.bPos`,
  `Bialgebra.PosRatLaurentBorel.posBorelComulAlgHom`, `Bialgebra.PosRatLaurentBorel.comulAlgHom`,
  `Bialgebra.PosRatLaurentBorel.instHopfAlgebra`,
  `Bialgebra.PosRatLaurentBorel.isPosBraidedSkewPrimitive`: positive Laurent Borel
  $\mathbb{Q}$-Hopf algebra realization at $q = 1$ (with backward-compatible alias `comulAlgHom`).
- `Bialgebra.NegRatLaurentBorel`, `Bialgebra.NegRatLaurentBorel.basis`,
  `Bialgebra.NegRatLaurentBorel.lamUnit`, `Bialgebra.NegRatLaurentBorel.bNeg`,
  `Bialgebra.NegRatLaurentBorel.negBorelComulAlgHom`, `Bialgebra.NegRatLaurentBorel.comulAlgHom`,
  `Bialgebra.NegRatLaurentBorel.instHopfAlgebra`,
  `Bialgebra.NegRatLaurentBorel.isNegBraidedSkewPrimitive`: negative Laurent Borel
  $\mathbb{Q}$-Hopf algebra realization at $q = 1$ (with backward-compatible alias `comulAlgHom`).
- `Bialgebra.ratLaurentBorelPairing`, `Bialgebra.isSkewPairing_ratLaurentBorelPairing`,
  `Bialgebra.isPairedQuantumSl2SkewPrimitive_ratLaurentBorel`: factorial skew bialgebra pairing
  and paired quantum $\mathfrak{sl}_2$ skew-primitive generator tuple at $q = 1$.
- `Bialgebra.PosRatLaurentBorel.fromQuantumMatrixOne`,
  `Bialgebra.PosRatLaurentBorel.comul_comp_fromQuantumMatrixOne`,
  `Bialgebra.NegRatLaurentBorel.fromQuantumMatrixOne`,
  `Bialgebra.NegRatLaurentBorel.comul_comp_fromQuantumMatrixOne`: canonical $\mathbb{Q}$-bialgebra
  specializations from `QuantumMatrixTwo ℚ (1 : ℚˣ)` intertwining `QuantumMatrixTwo.comulAlgHom`
  with `posBorelComulAlgHom` and `negBorelComulAlgHom`, plus non-injectivity and non-surjectivity
  witnesses distinguishing the $2$-generator Laurent Borel Hopf algebras from $M_1(2; \mathbb{Q})$.
-/

@[expose] public section

open scoped TensorProduct

/-! ### 1. Group-like integer powers of units in a bialgebra -/

section GroupLikeUnitsZPow

variable {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]

/-- For any invertible group-like element $u \in H^\times$ in a $k$-bialgebra $H$ and any integer
$m \in \mathbb{Z}$, the integer power $u^m$ is group-like in $H$. -/
theorem IsGroupLikeElem.units_zpow {u : Hˣ} (hu : IsGroupLikeElem k (u : H)) (m : ℤ) :
    IsGroupLikeElem k ((u ^ m : Hˣ) : H) := by
  cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val]; exact hu.pow
  | negSucc n => rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]; exact hu.unitsInv.pow

/-- Coproduct $\Delta(u^m) = u^m \otimes u^m$ of an integer power of a group-like unit. -/
theorem IsGroupLikeElem.comul_units_zpow {u : Hˣ} (hu : IsGroupLikeElem k (u : H)) (m : ℤ) :
    Coalgebra.comul (R := k) ((u ^ m : Hˣ) : H) =
      ((u ^ m : Hˣ) : H) ⊗ₜ[k] ((u ^ m : Hˣ) : H) :=
  (hu.units_zpow m).comul_eq_tmul_self

/-- Counit $\varepsilon(u^m) = 1$ of an integer power of a group-like unit. -/
theorem IsGroupLikeElem.counit_units_zpow {u : Hˣ} (hu : IsGroupLikeElem k (u : H)) (m : ℤ) :
    Coalgebra.counit (R := k) ((u ^ m : Hˣ) : H) = 1 :=
  (hu.units_zpow m).counit_eq_one

end GroupLikeUnitsZPow

noncomputable section

namespace Bialgebra

/-! ### 2. Universal evaluation on $\mathbb{Q}[\mathbb{N} \times \mathbb{Z}]$ -/

namespace RatLaurentBorel

/-- Standard $(\mathbb{N} \times \mathbb{Z})$-indexed monomial $\mathbb{Q}$-basis of
$\mathbb{Q}[\mathbb{N} \times \mathbb{Z}]$. -/
def basis : Module.Basis (ℕ × ℤ) ℚ (AddMonoidAlgebra ℚ (ℕ × ℤ)) := AddMonoidAlgebra.basis (ℕ × ℤ) ℚ

/-- Explicit definition of `RatLaurentBorel.basis` via `AddMonoidAlgebra.basis`. -/
theorem basis_def : basis = AddMonoidAlgebra.basis (ℕ × ℤ) ℚ := rfl

/-- Evaluation of `RatLaurentBorel.basis` as a single-supported element. -/
theorem basis_apply (nm : ℕ × ℤ) : basis nm = AddMonoidAlgebra.single nm 1 :=
  AddMonoidAlgebra.basis_apply ℚ nm

/-- The $(0, 0)$ basis element of $\mathbb{Q}[\mathbb{N} \times \mathbb{Z}]$ equals `1`. -/
@[simp, grind =] theorem basis_zero_zero : basis (0, 0) = 1 := by
  rw [basis_apply, Prod.mk_zero_zero, AddMonoidAlgebra.one_def]

/-- Multiplying standard basis elements in $\mathbb{Q}[\mathbb{N} \times \mathbb{Z}]$ adds their
exponents. -/
@[simp, grind =] theorem basis_mul_basis (n n' : ℕ) (m m' : ℤ) :
    basis (n, m) * basis (n', m') = basis (n + n', m + m') := by
  rw [basis_apply, basis_apply, basis_apply, AddMonoidAlgebra.single_mul_single, mul_one,
    Prod.mk_add_mk]

/-- The invertible Cartan monomial $e_{0, 1} \in \mathbb{Q}[\mathbb{N} \times \mathbb{Z}]^\times$
with inverse $e_{0, -1}$. -/
def kappaUnit : (AddMonoidAlgebra ℚ (ℕ × ℤ))ˣ where
  val := basis (0, 1)
  inv := basis (0, -1)
  val_inv := by rw [basis_mul_basis]; simp
  inv_val := by rw [basis_mul_basis]; simp

/-- Underlying element $e_{0, 1}$ of `RatLaurentBorel.kappaUnit`. -/
theorem val_kappaUnit : (kappaUnit : AddMonoidAlgebra ℚ (ℕ × ℤ)) = basis (0, 1) := rfl

/-- Underlying element $e_{0, -1}$ of `RatLaurentBorel.kappaUnit⁻¹`. -/
theorem val_inv_kappaUnit : (↑kappaUnit⁻¹ : AddMonoidAlgebra ℚ (ℕ × ℤ)) = basis (0, -1) := rfl

/-- Integer powers of `kappaUnit` coincide with the Laurent monomials $e_{0, m}$. -/
theorem val_kappaUnit_zpow (m : ℤ) :
    ((kappaUnit ^ m : (AddMonoidAlgebra ℚ (ℕ × ℤ))ˣ) : AddMonoidAlgebra ℚ (ℕ × ℤ)) =
      basis (0, m) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Units.val_mul, ih, val_kappaUnit, basis_mul_basis, zero_add]
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih, val_inv_kappaUnit, basis_mul_basis, zero_add,
      sub_eq_add_neg]

/-- Monomial factorization $e_{n, m} = e_{1, 0}^n e_{0, 1}^m$ in
$\mathbb{Q}[\mathbb{N} \times \mathbb{Z}]$. -/
theorem basis_eq_pow_mul_zpow (n : ℕ) (m : ℤ) :
    basis (n, m) = basis (1, 0) ^ n * ↑(kappaUnit ^ m) := by
  have hpow : ∀ k : ℕ, basis (1, 0) ^ k = basis (k, 0) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ih, basis_mul_basis, add_zero]
  rw [hpow n, val_kappaUnit_zpow, basis_mul_basis, add_zero, zero_add]

/-- Multiplicative evaluation monoid homomorphism $(\mathbb{N} \times \mathbb{Z}) \to S$ sending
$(n, m) \mapsto x^n u^m$ in a commutative $\mathbb{Q}$-algebra $S$. -/
def evMonoidHom {S : Type*} [CommSemiring S] (x : S) (u : Sˣ) :
    Multiplicative (ℕ × ℤ) →* S where
  toFun g := x ^ (Multiplicative.toAdd g).1 * ((u ^ (Multiplicative.toAdd g).2 : Sˣ) : S)
  map_one' := by simp
  map_mul' g₁ g₂ := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, pow_add, zpow_add, Units.val_mul]
    exact mul_mul_mul_comm _ _ _ _

/-- Universal evaluation $\mathbb{Q}$-algebra homomorphism $\mathrm{ev}_{x, u} :
\mathbb{Q}[\mathbb{N} \times \mathbb{Z}] \to_{\mathbb{Q}} S$ sending $e_{1, 0} \mapsto x$ and
$e_{0, 1} \mapsto u$. -/
def evAlgHom {S : Type*} [CommSemiring S] [Algebra ℚ S] (x : S) (u : Sˣ) :
    AddMonoidAlgebra ℚ (ℕ × ℤ) →ₐ[ℚ] S :=
  AddMonoidAlgebra.lift ℚ S (ℕ × ℤ) (evMonoidHom x u)

/-- Explicit definition of `RatLaurentBorel.evAlgHom` via `AddMonoidAlgebra.lift`. -/
theorem evAlgHom_def {S : Type*} [CommSemiring S] [Algebra ℚ S] (x : S) (u : Sˣ) :
    evAlgHom x u = AddMonoidAlgebra.lift ℚ S (ℕ × ℤ) (evMonoidHom x u) := rfl

/-- Evaluating `RatLaurentBorel.evAlgHom x u` on `basis (n, m)` yields $x^n u^m$. -/
@[simp, grind =] theorem evAlgHom_basis {S : Type*} [CommSemiring S] [Algebra ℚ S]
    (x : S) (u : Sˣ) (n : ℕ) (m : ℤ) :
    evAlgHom x u (basis (n, m)) = x ^ n * ((u ^ m : Sˣ) : S) := by
  simp [evAlgHom, basis_apply, evMonoidHom]

/-- Two $\mathbb{Q}$-algebra homomorphisms out of $\mathbb{Q}[\mathbb{N} \times \mathbb{Z}]$ into
any $\mathbb{Q}$-algebra $S$ coincide whenever they agree on $e_{1, 0}$ and $e_{0, 1}$. -/
theorem algHom_ext {S : Type*} [Semiring S] [Algebra ℚ S]
    {φ₁ φ₂ : AddMonoidAlgebra ℚ (ℕ × ℤ) →ₐ[ℚ] S}
    (h10 : φ₁ (basis (1, 0)) = φ₂ (basis (1, 0)))
    (h01 : φ₁ (basis (0, 1)) = φ₂ (basis (0, 1))) : φ₁ = φ₂ := by
  have hu : Units.map φ₁.toRingHom.toMonoidHom kappaUnit =
      Units.map φ₂.toRingHom.toMonoidHom kappaUnit := Units.ext h01
  have hzpow : ∀ m : ℤ, φ₁ ↑(kappaUnit ^ m) = φ₂ ↑(kappaUnit ^ m) := fun m ↦ by
    have hm : (((Units.map φ₁.toRingHom.toMonoidHom kappaUnit) ^ m : Sˣ) : S) =
        (((Units.map φ₂.toRingHom.toMonoidHom kappaUnit) ^ m : Sˣ) : S) := by rw [hu]
    rw [← map_zpow, ← map_zpow] at hm
    exact hm
  refine AddMonoidAlgebra.algHom_ext (fun ⟨n, m⟩ ↦ ?_) (Subsingleton.elim _ _)
  rw [← basis_apply, basis_eq_pow_mul_zpow, map_mul, map_mul, map_pow, map_pow, h10, hzpow]

/-- Uniqueness of the universal evaluation homomorphism $\mathrm{ev}_{x, u}$. -/
theorem evAlgHom_unique {S : Type*} [CommSemiring S] [Algebra ℚ S] (x : S) (u : Sˣ)
    {φ : AddMonoidAlgebra ℚ (ℕ × ℤ) →ₐ[ℚ] S}
    (h10 : φ (basis (1, 0)) = x) (h01 : φ (basis (0, 1)) = (u : S)) : φ = evAlgHom x u :=
  algHom_ext (h10.trans (by simp)) (h01.trans (by simp))

end RatLaurentBorel

/-! ### 3. Positive Laurent Borel $\mathbb{Q}$-Hopf algebra at $q = 1$ -/

/-- Carrier of the positive commutative Laurent Borel $\mathbb{Q}$-Hopf algebra at $q = 1$. -/
@[ext] structure PosRatLaurentBorel where
  /-- Construct an element from the underlying monoid algebra. -/
  ofRaw ::
  /-- Underlying element of $\mathbb{Q}[\mathbb{N} \times \mathbb{Z}]$. -/
  toRaw : AddMonoidAlgebra ℚ (ℕ × ℤ)

namespace PosRatLaurentBorel

/-- Injectivity of the underlying projection `PosRatLaurentBorel.toRaw`. -/
theorem toRaw_injective : Function.Injective toRaw := fun a b h ↦ by cases a; cases b; congr

/-- Zero element of `PosRatLaurentBorel`. -/
instance instZero : Zero PosRatLaurentBorel := ⟨⟨0⟩⟩

/-- Multiplicative identity of `PosRatLaurentBorel`. -/
instance instOne : One PosRatLaurentBorel := ⟨⟨1⟩⟩

/-- Addition on `PosRatLaurentBorel`. -/
instance instAdd : Add PosRatLaurentBorel := ⟨fun a b ↦ ⟨a.1 + b.1⟩⟩

/-- Multiplication on `PosRatLaurentBorel`. -/
instance instMul : Mul PosRatLaurentBorel := ⟨fun a b ↦ ⟨a.1 * b.1⟩⟩

/-- Negation on `PosRatLaurentBorel`. -/
instance instNeg : Neg PosRatLaurentBorel := ⟨fun a ↦ ⟨-a.1⟩⟩

/-- Subtraction on `PosRatLaurentBorel`. -/
instance instSub : Sub PosRatLaurentBorel := ⟨fun a b ↦ ⟨a.1 - b.1⟩⟩

/-- Natural-number scalar multiplication on `PosRatLaurentBorel`. -/
instance instSMulNat : SMul ℕ PosRatLaurentBorel := ⟨fun n a ↦ ⟨n • a.1⟩⟩

/-- Integer scalar multiplication on `PosRatLaurentBorel`. -/
instance instSMulInt : SMul ℤ PosRatLaurentBorel := ⟨fun n a ↦ ⟨n • a.1⟩⟩

/-- Natural-number exponentiation on `PosRatLaurentBorel`. -/
instance instPowNat : Pow PosRatLaurentBorel ℕ := ⟨fun a n ↦ ⟨a.1 ^ n⟩⟩

/-- Natural-number cast into `PosRatLaurentBorel`. -/
instance instNatCast : NatCast PosRatLaurentBorel := ⟨fun n ↦ ⟨n⟩⟩

/-- Integer cast into `PosRatLaurentBorel`. -/
instance instIntCast : IntCast PosRatLaurentBorel := ⟨fun n ↦ ⟨n⟩⟩

/-- Commutative ring structure on `PosRatLaurentBorel`. -/
instance instCommRing : CommRing PosRatLaurentBorel :=
  toRaw_injective.commRing toRaw rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Ring equivalence between `PosRatLaurentBorel` and $\mathbb{Q}[\mathbb{N} \times \mathbb{Z}]$. -/
def rawRingEquiv : PosRatLaurentBorel ≃+* AddMonoidAlgebra ℚ (ℕ × ℤ) where
  toFun := toRaw; invFun := ofRaw
  left_inv a := by cases a; rfl
  right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl

/-- Canonical $\mathbb{Q}$-algebra structure on `PosRatLaurentBorel`. -/
instance instAlgebra : Algebra ℚ PosRatLaurentBorel where
  smul q a := ⟨q • a.1⟩
  algebraMap := rawRingEquiv.symm.toRingHom.comp (algebraMap ℚ (AddMonoidAlgebra ℚ (ℕ × ℤ)))
  commutes' _ _ := mul_comm _ _
  smul_def' q a := PosRatLaurentBorel.ext (Algebra.smul_def q a.1)

/-- `PosRatLaurentBorel` is nontrivial ($0 \neq 1$). -/
instance instNontrivial : Nontrivial PosRatLaurentBorel :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg toRaw h)⟩⟩

/-- Canonical $\mathbb{Q}$-algebra equivalence with $\mathbb{Q}[\mathbb{N} \times \mathbb{Z}]$. -/
def rawAlgEquiv : PosRatLaurentBorel ≃ₐ[ℚ] AddMonoidAlgebra ℚ (ℕ × ℤ) :=
  { rawRingEquiv with commutes' _ := rfl }

/-- Explicit structural definition of `PosRatLaurentBorel.rawAlgEquiv`. -/
theorem rawAlgEquiv_def : rawAlgEquiv = { rawRingEquiv with commutes' _ := rfl } := rfl

/-- Forward evaluation of `PosRatLaurentBorel.rawAlgEquiv`. -/
theorem rawAlgEquiv_apply (a : PosRatLaurentBorel) : rawAlgEquiv a = a.toRaw := rfl

/-- Inverse evaluation of `PosRatLaurentBorel.rawAlgEquiv`. -/
theorem rawAlgEquiv_symm_apply (x : AddMonoidAlgebra ℚ (ℕ × ℤ)) :
    rawAlgEquiv.symm x = ofRaw x := rfl

/-- Standard $(\mathbb{N} \times \mathbb{Z})$-indexed monomial $\mathbb{Q}$-basis. -/
def basis : Module.Basis (ℕ × ℤ) ℚ PosRatLaurentBorel :=
  RatLaurentBorel.basis.map rawAlgEquiv.symm.toLinearEquiv

/-- Explicit definition of `PosRatLaurentBorel.basis` via `rawAlgEquiv.symm`. -/
theorem basis_def : basis = RatLaurentBorel.basis.map rawAlgEquiv.symm.toLinearEquiv := rfl

/-- `PosRatLaurentBorel.rawAlgEquiv` sends `basis nm` to `RatLaurentBorel.basis nm`. -/
@[simp, grind =] theorem rawAlgEquiv_basis (nm : ℕ × ℤ) :
    rawAlgEquiv (basis nm) = RatLaurentBorel.basis nm := by simp [basis_def]

/-- The $(0, 0)$ basis element of `PosRatLaurentBorel` equals `1`. -/
@[simp, grind =] theorem basis_zero_zero : basis (0, 0) = 1 :=
  rawAlgEquiv.injective (by simp)

/-- Multiplying basis elements of `PosRatLaurentBorel` adds their $(\mathbb{N} \times \mathbb{Z})$
exponents. -/
@[simp, grind =] theorem basis_mul_basis (n n' : ℕ) (m m' : ℤ) :
    basis (n, m) * basis (n', m') = basis (n + n', m + m') :=
  rawAlgEquiv.injective (by simp)

/-- Positive Cartan unit $e_{0, 1}$ with inverse $e_{0, -1}$. -/
def kappaUnit : PosRatLaurentBorelˣ :=
  Units.map rawAlgEquiv.symm.toMulEquiv.toMonoidHom RatLaurentBorel.kappaUnit

/-- Explicit definition of `PosRatLaurentBorel.kappaUnit` via `Units.map`. -/
theorem kappaUnit_def :
    kappaUnit = Units.map rawAlgEquiv.symm.toMulEquiv.toMonoidHom RatLaurentBorel.kappaUnit := rfl

/-- Underlying basis element $e_{0, 1}$ of `PosRatLaurentBorel.kappaUnit`. -/
theorem val_kappaUnit : (kappaUnit : PosRatLaurentBorel) = basis (0, 1) :=
  rawAlgEquiv.injective (by simp [kappaUnit_def, RatLaurentBorel.val_kappaUnit])

/-- Underlying basis element $e_{0, -1}$ of `PosRatLaurentBorel.kappaUnit⁻¹`. -/
theorem val_inv_kappaUnit : (↑kappaUnit⁻¹ : PosRatLaurentBorel) = basis (0, -1) :=
  rawAlgEquiv.injective (by simp [kappaUnit_def, RatLaurentBorel.val_inv_kappaUnit])

/-- Integer powers of `PosRatLaurentBorel.kappaUnit` equal the Cartan monomials $e_{0, m}$. -/
theorem val_kappaUnit_zpow (m : ℤ) :
    ((kappaUnit ^ m : PosRatLaurentBorelˣ) : PosRatLaurentBorel) = basis (0, m) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Units.val_mul, ih, val_kappaUnit, basis_mul_basis, zero_add]
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih, val_inv_kappaUnit, basis_mul_basis, zero_add,
      sub_eq_add_neg]

/-- Raising generator $b_+ = e_{1, 0}$ of `PosRatLaurentBorel`. -/
def bPos : PosRatLaurentBorel := basis (1, 0)

/-- Explicit basis definition $b_+ = e_{1, 0}$ of `PosRatLaurentBorel.bPos`. -/
theorem bPos_def : bPos = basis (1, 0) := rfl

/-- Ordered monomial factorization $e_{n, m} = b_+^n \kappa^m$ in `PosRatLaurentBorel`. -/
theorem basis_eq_bPos_pow_mul_kappaUnit_zpow (n : ℕ) (m : ℤ) :
    basis (n, m) = bPos ^ n * ((kappaUnit ^ m : PosRatLaurentBorelˣ) : PosRatLaurentBorel) := by
  apply rawAlgEquiv.injective
  rw [map_mul, map_pow, bPos_def, val_kappaUnit_zpow, rawAlgEquiv_basis, rawAlgEquiv_basis,
    rawAlgEquiv_basis, RatLaurentBorel.basis_eq_pow_mul_zpow, RatLaurentBorel.val_kappaUnit_zpow]

/-- Universal evaluation $\mathbb{Q}$-algebra homomorphism out of `PosRatLaurentBorel`. -/
def evAlgHom {S : Type*} [CommSemiring S] [Algebra ℚ S] (x : S) (u : Sˣ) :
    PosRatLaurentBorel →ₐ[ℚ] S :=
  (RatLaurentBorel.evAlgHom x u).comp rawAlgEquiv.toAlgHom

/-- Explicit composition definition of `PosRatLaurentBorel.evAlgHom`. -/
theorem evAlgHom_def {S : Type*} [CommSemiring S] [Algebra ℚ S] (x : S) (u : Sˣ) :
    evAlgHom x u = (RatLaurentBorel.evAlgHom x u).comp rawAlgEquiv.toAlgHom := rfl

/-- Evaluating `PosRatLaurentBorel.evAlgHom x u` on `basis (n, m)` yields $x^n u^m$. -/
@[simp, grind =] theorem evAlgHom_basis {S : Type*} [CommSemiring S] [Algebra ℚ S]
    (x : S) (u : Sˣ) (n : ℕ) (m : ℤ) :
    evAlgHom x u (basis (n, m)) = x ^ n * ((u ^ m : Sˣ) : S) := by simp [evAlgHom_def]

/-- Evaluating `PosRatLaurentBorel.evAlgHom x u` on `bPos` returns `x`. -/
@[simp, grind =] theorem evAlgHom_bPos {S : Type*} [CommSemiring S] [Algebra ℚ S]
    (x : S) (u : Sˣ) : evAlgHom x u bPos = x := by simp [bPos_def]

/-- Evaluating `PosRatLaurentBorel.evAlgHom x u` on `(kappaUnit : PosRatLaurentBorel)` returns
`(u : S)`. -/
@[simp, grind =] theorem evAlgHom_kappaUnit {S : Type*} [CommSemiring S] [Algebra ℚ S]
    (x : S) (u : Sˣ) : evAlgHom x u (kappaUnit : PosRatLaurentBorel) = (u : S) := by
  simp [val_kappaUnit]

/-- Two $\mathbb{Q}$-algebra homomorphisms out of `PosRatLaurentBorel` coincide whenever they agree
on `bPos` and `kappaUnit`. -/
theorem algHom_ext {S : Type*} [Semiring S] [Algebra ℚ S]
    {φ₁ φ₂ : PosRatLaurentBorel →ₐ[ℚ] S} (hb : φ₁ bPos = φ₂ bPos)
    (hκ : φ₁ (kappaUnit : PosRatLaurentBorel) = φ₂ (kappaUnit : PosRatLaurentBorel)) : φ₁ = φ₂ := by
  have hcomp : φ₁.comp rawAlgEquiv.symm.toAlgHom = φ₂.comp rawAlgEquiv.symm.toAlgHom :=
    RatLaurentBorel.algHom_ext (by simpa [bPos_def, basis_def] using hb)
      (by simpa [val_kappaUnit, basis_def] using hκ)
  ext a; simpa using AlgHom.congr_fun hcomp (rawAlgEquiv a)

/-- Uniqueness of `PosRatLaurentBorel.evAlgHom`. -/
theorem evAlgHom_unique {S : Type*} [CommSemiring S] [Algebra ℚ S] (x : S) (u : Sˣ)
    {φ : PosRatLaurentBorel →ₐ[ℚ] S} (hb : φ bPos = x)
    (hκ : φ (kappaUnit : PosRatLaurentBorel) = (u : S)) : φ = evAlgHom x u :=
  algHom_ext (hb.trans (by simp)) (hκ.trans (by simp))

/-- Tensor square unit $e_{0, 1} \otimes e_{0, 1}$. -/
def kappaTensorUnit : (PosRatLaurentBorel ⊗[ℚ] PosRatLaurentBorel)ˣ where
  val := (kappaUnit : PosRatLaurentBorel) ⊗ₜ[ℚ] (kappaUnit : PosRatLaurentBorel)
  inv := (↑kappaUnit⁻¹ : PosRatLaurentBorel) ⊗ₜ[ℚ] (↑kappaUnit⁻¹ : PosRatLaurentBorel)
  val_inv := by simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]
  inv_val := by simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]

/-- Positive Borel comultiplication $\Delta_+$. -/
def posBorelComulAlgHom :
    PosRatLaurentBorel →ₐ[ℚ] PosRatLaurentBorel ⊗[ℚ] PosRatLaurentBorel :=
  evAlgHom ((kappaUnit : PosRatLaurentBorel) ⊗ₜ[ℚ] bPos + bPos ⊗ₜ[ℚ] 1) kappaTensorUnit

/-- Explicit evaluation-homomorphism definition of `PosRatLaurentBorel.posBorelComulAlgHom`. -/
theorem posBorelComulAlgHom_def : posBorelComulAlgHom =
    evAlgHom ((kappaUnit : PosRatLaurentBorel) ⊗ₜ[ℚ] bPos + bPos ⊗ₜ[ℚ] 1) kappaTensorUnit := rfl

/-- Counit $\varepsilon = \mathrm{ev}_{0, 1}$ on `PosRatLaurentBorel`. -/
def counitAlgHom : PosRatLaurentBorel →ₐ[ℚ] ℚ := evAlgHom 0 1

/-- Positive Borel antipode $S_+ = \mathrm{ev}_{-\kappa^{-1} b_+,\, \kappa^{-1}}$. -/
def antipodeAlgHom : PosRatLaurentBorel →ₐ[ℚ] PosRatLaurentBorel :=
  evAlgHom (-(↑kappaUnit⁻¹ * bPos)) kappaUnit⁻¹

/-- On `bPos`, `posBorelComulAlgHom` evaluates to `kappaUnit ⊗ₜ[ℚ] bPos + bPos ⊗ₜ[ℚ] 1`. -/
@[simp, grind =] theorem posBorelComulAlgHom_bPos :
    posBorelComulAlgHom bPos = (kappaUnit : PosRatLaurentBorel) ⊗ₜ[ℚ] bPos + bPos ⊗ₜ[ℚ] 1 := by
  simp [posBorelComulAlgHom_def]

/-- On `kappaUnit`, `posBorelComulAlgHom` evaluates to `kappaUnit ⊗ₜ[ℚ] kappaUnit`. -/
@[simp, grind =] theorem posBorelComulAlgHom_kappaUnit :
    posBorelComulAlgHom (kappaUnit : PosRatLaurentBorel) =
      (kappaUnit : PosRatLaurentBorel) ⊗ₜ[ℚ] (kappaUnit : PosRatLaurentBorel) := by
  simp [posBorelComulAlgHom_def, kappaTensorUnit]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `Bialgebra.PosRatLaurentBorel.posBorelComulAlgHom`.
Mathematically distinct from `QuantumMatrixTwo.comulAlgHom`: `PosRatLaurentBorel` is the
$2$-generator commutative Laurent Borel $\mathbb{Q}$-Hopf algebra $\mathbb{Q}[\mathbb{N} \times
\mathbb{Z}]$ with invertible Cartan unit $\kappa = e_{0, 1}$ and raising generator $b_+ =
e_{1, 0}$, whereas `QuantumMatrixTwo R q` is Manin's $4$-generator $2 \times 2$ quantum matrix
bialgebra $M_q(2; R)$ (non-Hopf, $\mathbb{N}^4$-PBW basis); at $q = 1$, `QuantumMatrixTwo ℚ 1`
specializes onto the polynomial Borel subbialgebra of `PosRatLaurentBorel` via
`PosRatLaurentBorel.fromQuantumMatrixOne`. -/
abbrev comulAlgHom : PosRatLaurentBorel →ₐ[ℚ] PosRatLaurentBorel ⊗[ℚ] PosRatLaurentBorel :=
  posBorelComulAlgHom

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `Bialgebra.PosRatLaurentBorel.posBorelComulAlgHom_bPos`. -/
theorem comulAlgHom_bPos :
    comulAlgHom bPos = (kappaUnit : PosRatLaurentBorel) ⊗ₜ[ℚ] bPos + bPos ⊗ₜ[ℚ] 1 :=
  posBorelComulAlgHom_bPos

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for
`Bialgebra.PosRatLaurentBorel.posBorelComulAlgHom_kappaUnit`. -/
theorem comulAlgHom_kappaUnit :
    comulAlgHom (kappaUnit : PosRatLaurentBorel) =
      (kappaUnit : PosRatLaurentBorel) ⊗ₜ[ℚ] (kappaUnit : PosRatLaurentBorel) :=
  posBorelComulAlgHom_kappaUnit

/-- On `bPos`, `counitAlgHom` evaluates to `0`. -/
@[simp, grind =] theorem counitAlgHom_bPos : counitAlgHom bPos = 0 := by simp [counitAlgHom]

/-- On `kappaUnit`, `counitAlgHom` evaluates to `1`. -/
@[simp, grind =] theorem counitAlgHom_kappaUnit :
    counitAlgHom (kappaUnit : PosRatLaurentBorel) = 1 := by simp [counitAlgHom]

/-- On `bPos`, `antipodeAlgHom` evaluates to `-(↑kappaUnit⁻¹ * bPos)`. -/
@[simp, grind =] theorem antipodeAlgHom_bPos :
    antipodeAlgHom bPos = -((↑kappaUnit⁻¹ : PosRatLaurentBorel) * bPos) := by simp [antipodeAlgHom]

/-- On `kappaUnit`, `antipodeAlgHom` evaluates to `↑kappaUnit⁻¹`. -/
@[simp, grind =] theorem antipodeAlgHom_kappaUnit :
    antipodeAlgHom (kappaUnit : PosRatLaurentBorel) = ↑kappaUnit⁻¹ := by simp [antipodeAlgHom]

/-- Positive Laurent Borel $\mathbb{Q}$-bialgebra structure on `PosRatLaurentBorel`. -/
instance instBialgebra : Bialgebra ℚ PosRatLaurentBorel :=
  Bialgebra.ofAlgHom posBorelComulAlgHom counitAlgHom
    (algHom_ext
      (by
        simp only [AlgHom.comp_apply, posBorelComulAlgHom_bPos, map_add,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, posBorelComulAlgHom_kappaUnit, map_one,
          Algebra.TensorProduct.one_def, _root_.TensorProduct.add_tmul,
          _root_.TensorProduct.tmul_add]
        abel)
      (by simp))
    (algHom_ext (by simp) (by simp))
    (algHom_ext (by simp) (by simp))

/-- `posBorelComulAlgHom` coincides with Mathlib's `Bialgebra.comulAlgHom ℚ PosRatLaurentBorel`. -/
theorem posBorelComulAlgHom_eq_bialgComulAlgHom :
    posBorelComulAlgHom = Bialgebra.comulAlgHom ℚ PosRatLaurentBorel := by
  ext x; rfl

/-- Coproduct of `bPos` in `PosRatLaurentBorel` is `kappaUnit ⊗ₜ[ℚ] bPos + bPos ⊗ₜ[ℚ] 1`. -/
@[simp, grind =] theorem comul_bPos :
    Coalgebra.comul (R := ℚ) bPos =
      (kappaUnit : PosRatLaurentBorel) ⊗ₜ[ℚ] bPos + bPos ⊗ₜ[ℚ] 1 := posBorelComulAlgHom_bPos

/-- Coproduct of `kappaUnit` in `PosRatLaurentBorel` is `kappaUnit ⊗ₜ[ℚ] kappaUnit`. -/
@[simp, grind =] theorem comul_kappaUnit :
    Coalgebra.comul (R := ℚ) (kappaUnit : PosRatLaurentBorel) =
      (kappaUnit : PosRatLaurentBorel) ⊗ₜ[ℚ] (kappaUnit : PosRatLaurentBorel) :=
  posBorelComulAlgHom_kappaUnit

/-- Counit of `bPos` in `PosRatLaurentBorel` is `0`. -/
@[simp, grind =] theorem counit_bPos : Coalgebra.counit (R := ℚ) bPos = 0 := counitAlgHom_bPos

/-- Counit of `kappaUnit` in `PosRatLaurentBorel` is `1`. -/
@[simp, grind =] theorem counit_kappaUnit :
    Coalgebra.counit (R := ℚ) (kappaUnit : PosRatLaurentBorel) = 1 := counitAlgHom_kappaUnit

/-- Positive Laurent Borel $\mathbb{Q}$-Hopf algebra structure on `PosRatLaurentBorel`. -/
instance instHopfAlgebra : HopfAlgebra ℚ PosRatLaurentBorel where
  antipode := antipodeAlgHom.toLinearMap
  mul_antipode_rTensor_comul := by
    have hl : LinearMap.mul' ℚ PosRatLaurentBorel ∘ₗ
          antipodeAlgHom.toLinearMap.rTensor PosRatLaurentBorel ∘ₗ
          (Coalgebra.comul (R := ℚ) (A := PosRatLaurentBorel)) =
        ((Algebra.TensorProduct.lmul' ℚ (S := PosRatLaurentBorel)).comp
          ((Algebra.TensorProduct.map antipodeAlgHom (AlgHom.id ℚ PosRatLaurentBorel)).comp
            posBorelComulAlgHom)).toLinearMap := by ext a; rfl
    have hr : (Algebra.linearMap ℚ PosRatLaurentBorel) ∘ₗ
          (Coalgebra.counit (R := ℚ) (A := PosRatLaurentBorel)) =
        ((Algebra.ofId ℚ PosRatLaurentBorel).comp counitAlgHom).toLinearMap := by ext a; rfl
    rw [hl, hr]
    refine congrArg AlgHom.toLinearMap (algHom_ext ?_ ?_) <;>
      simp [Algebra.TensorProduct.lmul'_apply_tmul]
  mul_antipode_lTensor_comul := by
    have hl : LinearMap.mul' ℚ PosRatLaurentBorel ∘ₗ
          antipodeAlgHom.toLinearMap.lTensor PosRatLaurentBorel ∘ₗ
          (Coalgebra.comul (R := ℚ) (A := PosRatLaurentBorel)) =
        ((Algebra.TensorProduct.lmul' ℚ (S := PosRatLaurentBorel)).comp
          ((Algebra.TensorProduct.map (AlgHom.id ℚ PosRatLaurentBorel) antipodeAlgHom).comp
            posBorelComulAlgHom)).toLinearMap := by ext a; rfl
    have hr : (Algebra.linearMap ℚ PosRatLaurentBorel) ∘ₗ
          (Coalgebra.counit (R := ℚ) (A := PosRatLaurentBorel)) =
        ((Algebra.ofId ℚ PosRatLaurentBorel).comp counitAlgHom).toLinearMap := by ext a; rfl
    rw [hl, hr]
    refine congrArg AlgHom.toLinearMap (algHom_ext ?_ ?_) <;>
      simp [Algebra.TensorProduct.lmul'_apply_tmul]

/-- Antipode of `bPos` in `PosRatLaurentBorel` is `-(↑kappaUnit⁻¹ * bPos)`. -/
@[simp, grind =] theorem antipode_bPos :
    HopfAlgebra.antipode ℚ bPos = -((↑kappaUnit⁻¹ : PosRatLaurentBorel) * bPos) := by
  change antipodeAlgHom bPos = _; exact antipodeAlgHom_bPos

/-- Antipode of `kappaUnit` in `PosRatLaurentBorel` is `↑kappaUnit⁻¹`. -/
@[simp, grind =] theorem antipode_kappaUnit :
    HopfAlgebra.antipode ℚ (kappaUnit : PosRatLaurentBorel) = ↑kappaUnit⁻¹ := by
  change antipodeAlgHom (kappaUnit : PosRatLaurentBorel) = _; exact antipodeAlgHom_kappaUnit

/-- In `PosRatLaurentBorel`, $(e_{0, 1}, e_{1, 0})$ is positive $1$-braided skew-primitive. -/
theorem isPosBraidedSkewPrimitive :
    IsPosBraidedSkewPrimitive (1 : ℚ) (kappaUnit : PosRatLaurentBorel) bPos := by simp [mul_comm]

/-- Negative witness: $(0, 0)$ is not positive $1$-braided skew-primitive. -/
theorem not_isPosBraidedSkewPrimitive_zero :
    ¬ IsPosBraidedSkewPrimitive (1 : ℚ) (0 : PosRatLaurentBorel) 0 :=
  Bialgebra.not_isPosBraidedSkewPrimitive_zero 1

end PosRatLaurentBorel

/-! ### 4. Negative Laurent Borel $\mathbb{Q}$-Hopf algebra at $q = 1$ -/

/-- Carrier of the negative commutative Laurent Borel $\mathbb{Q}$-Hopf algebra at $q = 1$. -/
@[ext] structure NegRatLaurentBorel where
  /-- Construct an element from the underlying monoid algebra. -/
  ofRaw ::
  /-- Underlying element of $\mathbb{Q}[\mathbb{N} \times \mathbb{Z}]$. -/
  toRaw : AddMonoidAlgebra ℚ (ℕ × ℤ)

namespace NegRatLaurentBorel

/-- Injectivity of the underlying projection `NegRatLaurentBorel.toRaw`. -/
theorem toRaw_injective : Function.Injective toRaw := fun a b h ↦ by cases a; cases b; congr

/-- Zero element of `NegRatLaurentBorel`. -/
instance instZero : Zero NegRatLaurentBorel := ⟨⟨0⟩⟩

/-- Multiplicative identity of `NegRatLaurentBorel`. -/
instance instOne : One NegRatLaurentBorel := ⟨⟨1⟩⟩

/-- Addition on `NegRatLaurentBorel`. -/
instance instAdd : Add NegRatLaurentBorel := ⟨fun a b ↦ ⟨a.1 + b.1⟩⟩

/-- Multiplication on `NegRatLaurentBorel`. -/
instance instMul : Mul NegRatLaurentBorel := ⟨fun a b ↦ ⟨a.1 * b.1⟩⟩

/-- Negation on `NegRatLaurentBorel`. -/
instance instNeg : Neg NegRatLaurentBorel := ⟨fun a ↦ ⟨-a.1⟩⟩

/-- Subtraction on `NegRatLaurentBorel`. -/
instance instSub : Sub NegRatLaurentBorel := ⟨fun a b ↦ ⟨a.1 - b.1⟩⟩

/-- Natural-number scalar multiplication on `NegRatLaurentBorel`. -/
instance instSMulNat : SMul ℕ NegRatLaurentBorel := ⟨fun n a ↦ ⟨n • a.1⟩⟩

/-- Integer scalar multiplication on `NegRatLaurentBorel`. -/
instance instSMulInt : SMul ℤ NegRatLaurentBorel := ⟨fun n a ↦ ⟨n • a.1⟩⟩

/-- Natural-number exponentiation on `NegRatLaurentBorel`. -/
instance instPowNat : Pow NegRatLaurentBorel ℕ := ⟨fun a n ↦ ⟨a.1 ^ n⟩⟩

/-- Natural-number cast into `NegRatLaurentBorel`. -/
instance instNatCast : NatCast NegRatLaurentBorel := ⟨fun n ↦ ⟨n⟩⟩

/-- Integer cast into `NegRatLaurentBorel`. -/
instance instIntCast : IntCast NegRatLaurentBorel := ⟨fun n ↦ ⟨n⟩⟩

/-- Commutative ring structure on `NegRatLaurentBorel`. -/
instance instCommRing : CommRing NegRatLaurentBorel :=
  toRaw_injective.commRing toRaw rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Ring equivalence between `NegRatLaurentBorel` and $\mathbb{Q}[\mathbb{N} \times \mathbb{Z}]$. -/
def rawRingEquiv : NegRatLaurentBorel ≃+* AddMonoidAlgebra ℚ (ℕ × ℤ) where
  toFun := toRaw; invFun := ofRaw
  left_inv a := by cases a; rfl
  right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl

/-- Canonical $\mathbb{Q}$-algebra structure on `NegRatLaurentBorel`. -/
instance instAlgebra : Algebra ℚ NegRatLaurentBorel where
  smul q a := ⟨q • a.1⟩
  algebraMap := rawRingEquiv.symm.toRingHom.comp (algebraMap ℚ (AddMonoidAlgebra ℚ (ℕ × ℤ)))
  commutes' _ _ := mul_comm _ _
  smul_def' q a := NegRatLaurentBorel.ext (Algebra.smul_def q a.1)

/-- `NegRatLaurentBorel` is nontrivial ($0 \neq 1$). -/
instance instNontrivial : Nontrivial NegRatLaurentBorel :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg toRaw h)⟩⟩

/-- Canonical $\mathbb{Q}$-algebra equivalence with $\mathbb{Q}[\mathbb{N} \times \mathbb{Z}]$. -/
def rawAlgEquiv : NegRatLaurentBorel ≃ₐ[ℚ] AddMonoidAlgebra ℚ (ℕ × ℤ) :=
  { rawRingEquiv with commutes' _ := rfl }

/-- Explicit structural definition of `NegRatLaurentBorel.rawAlgEquiv`. -/
theorem rawAlgEquiv_def : rawAlgEquiv = { rawRingEquiv with commutes' _ := rfl } := rfl

/-- Forward evaluation of `NegRatLaurentBorel.rawAlgEquiv`. -/
theorem rawAlgEquiv_apply (a : NegRatLaurentBorel) : rawAlgEquiv a = a.toRaw := rfl

/-- Inverse evaluation of `NegRatLaurentBorel.rawAlgEquiv`. -/
theorem rawAlgEquiv_symm_apply (x : AddMonoidAlgebra ℚ (ℕ × ℤ)) :
    rawAlgEquiv.symm x = ofRaw x := rfl

/-- Standard $(\mathbb{N} \times \mathbb{Z})$-indexed monomial $\mathbb{Q}$-basis. -/
def basis : Module.Basis (ℕ × ℤ) ℚ NegRatLaurentBorel :=
  RatLaurentBorel.basis.map rawAlgEquiv.symm.toLinearEquiv

/-- Explicit definition of `NegRatLaurentBorel.basis` via `rawAlgEquiv.symm`. -/
theorem basis_def : basis = RatLaurentBorel.basis.map rawAlgEquiv.symm.toLinearEquiv := rfl

/-- `NegRatLaurentBorel.rawAlgEquiv` sends `basis nm` to `RatLaurentBorel.basis nm`. -/
@[simp, grind =] theorem rawAlgEquiv_basis (nm : ℕ × ℤ) :
    rawAlgEquiv (basis nm) = RatLaurentBorel.basis nm := by simp [basis_def]

/-- The $(0, 0)$ basis element of `NegRatLaurentBorel` equals `1`. -/
@[simp, grind =] theorem basis_zero_zero : basis (0, 0) = 1 :=
  rawAlgEquiv.injective (by simp)

/-- Multiplying basis elements of `NegRatLaurentBorel` adds their $(\mathbb{N} \times \mathbb{Z})$
exponents. -/
@[simp, grind =] theorem basis_mul_basis (n n' : ℕ) (m m' : ℤ) :
    basis (n, m) * basis (n', m') = basis (n + n', m + m') :=
  rawAlgEquiv.injective (by simp)

/-- Negative Cartan unit $e_{0, 1}$ with inverse $e_{0, -1}$. -/
def lamUnit : NegRatLaurentBorelˣ :=
  Units.map rawAlgEquiv.symm.toMulEquiv.toMonoidHom RatLaurentBorel.kappaUnit

/-- Explicit definition of `NegRatLaurentBorel.lamUnit` via `Units.map`. -/
theorem lamUnit_def :
    lamUnit = Units.map rawAlgEquiv.symm.toMulEquiv.toMonoidHom RatLaurentBorel.kappaUnit := rfl

/-- Underlying basis element $e_{0, 1}$ of `NegRatLaurentBorel.lamUnit`. -/
theorem val_lamUnit : (lamUnit : NegRatLaurentBorel) = basis (0, 1) :=
  rawAlgEquiv.injective (by simp [lamUnit_def, RatLaurentBorel.val_kappaUnit])

/-- Underlying basis element $e_{0, -1}$ of `NegRatLaurentBorel.lamUnit⁻¹`. -/
theorem val_inv_lamUnit : (↑lamUnit⁻¹ : NegRatLaurentBorel) = basis (0, -1) :=
  rawAlgEquiv.injective (by simp [lamUnit_def, RatLaurentBorel.val_inv_kappaUnit])

/-- Integer powers of `NegRatLaurentBorel.lamUnit` equal the Cartan monomials $e_{0, m}$. -/
theorem val_lamUnit_zpow (m : ℤ) :
    ((lamUnit ^ m : NegRatLaurentBorelˣ) : NegRatLaurentBorel) = basis (0, m) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add_one, Units.val_mul, ih, val_lamUnit, basis_mul_basis, zero_add]
  | pred k ih =>
    rw [zpow_sub_one, Units.val_mul, ih, val_inv_lamUnit, basis_mul_basis, zero_add,
      sub_eq_add_neg]

/-- Lowering generator $b_- = e_{1, 0}$ of `NegRatLaurentBorel`. -/
def bNeg : NegRatLaurentBorel := basis (1, 0)

/-- Explicit basis definition $b_- = e_{1, 0}$ of `NegRatLaurentBorel.bNeg`. -/
theorem bNeg_def : bNeg = basis (1, 0) := rfl

/-- Ordered monomial factorization $f_{n, m} = \lambda^m b_-^n$ in `NegRatLaurentBorel`. -/
theorem basis_eq_lamUnit_zpow_mul_bNeg_pow (n : ℕ) (m : ℤ) :
    basis (n, m) = ((lamUnit ^ m : NegRatLaurentBorelˣ) : NegRatLaurentBorel) * bNeg ^ n := by
  apply rawAlgEquiv.injective
  rw [map_mul, map_pow, bNeg_def, val_lamUnit_zpow, rawAlgEquiv_basis, rawAlgEquiv_basis,
    rawAlgEquiv_basis, RatLaurentBorel.basis_eq_pow_mul_zpow, RatLaurentBorel.val_kappaUnit_zpow,
    mul_comm]

/-- Universal evaluation $\mathbb{Q}$-algebra homomorphism out of `NegRatLaurentBorel`. -/
def evAlgHom {S : Type*} [CommSemiring S] [Algebra ℚ S] (x : S) (u : Sˣ) :
    NegRatLaurentBorel →ₐ[ℚ] S :=
  (RatLaurentBorel.evAlgHom x u).comp rawAlgEquiv.toAlgHom

/-- Explicit composition definition of `NegRatLaurentBorel.evAlgHom`. -/
theorem evAlgHom_def {S : Type*} [CommSemiring S] [Algebra ℚ S] (x : S) (u : Sˣ) :
    evAlgHom x u = (RatLaurentBorel.evAlgHom x u).comp rawAlgEquiv.toAlgHom := rfl

/-- Evaluating `NegRatLaurentBorel.evAlgHom x u` on `basis (n, m)` yields $x^n u^m$. -/
@[simp, grind =] theorem evAlgHom_basis {S : Type*} [CommSemiring S] [Algebra ℚ S]
    (x : S) (u : Sˣ) (n : ℕ) (m : ℤ) :
    evAlgHom x u (basis (n, m)) = x ^ n * ((u ^ m : Sˣ) : S) := by simp [evAlgHom_def]

/-- Evaluating `NegRatLaurentBorel.evAlgHom x u` on `bNeg` returns `x`. -/
@[simp, grind =] theorem evAlgHom_bNeg {S : Type*} [CommSemiring S] [Algebra ℚ S]
    (x : S) (u : Sˣ) : evAlgHom x u bNeg = x := by simp [bNeg_def]

/-- Evaluating `NegRatLaurentBorel.evAlgHom x u` on `(lamUnit : NegRatLaurentBorel)` returns
`(u : S)`. -/
@[simp, grind =] theorem evAlgHom_lamUnit {S : Type*} [CommSemiring S] [Algebra ℚ S]
    (x : S) (u : Sˣ) : evAlgHom x u (lamUnit : NegRatLaurentBorel) = (u : S) := by
  simp [val_lamUnit]

/-- Two $\mathbb{Q}$-algebra homomorphisms out of `NegRatLaurentBorel` coincide whenever they agree
on `bNeg` and `lamUnit`. -/
theorem algHom_ext {S : Type*} [Semiring S] [Algebra ℚ S]
    {φ₁ φ₂ : NegRatLaurentBorel →ₐ[ℚ] S} (hb : φ₁ bNeg = φ₂ bNeg)
    (hlam : φ₁ (lamUnit : NegRatLaurentBorel) = φ₂ (lamUnit : NegRatLaurentBorel)) :
    φ₁ = φ₂ := by
  have hcomp : φ₁.comp rawAlgEquiv.symm.toAlgHom = φ₂.comp rawAlgEquiv.symm.toAlgHom :=
    RatLaurentBorel.algHom_ext (by simpa [bNeg_def, basis_def] using hb)
      (by simpa [val_lamUnit, basis_def] using hlam)
  ext a; simpa using AlgHom.congr_fun hcomp (rawAlgEquiv a)

/-- Uniqueness of `NegRatLaurentBorel.evAlgHom`. -/
theorem evAlgHom_unique {S : Type*} [CommSemiring S] [Algebra ℚ S] (x : S) (u : Sˣ)
    {φ : NegRatLaurentBorel →ₐ[ℚ] S} (hb : φ bNeg = x)
    (hlam : φ (lamUnit : NegRatLaurentBorel) = (u : S)) : φ = evAlgHom x u :=
  algHom_ext (hb.trans (by simp)) (hlam.trans (by simp))

/-- Tensor square unit $e_{0, 1} \otimes e_{0, 1}$. -/
def lamTensorUnit : (NegRatLaurentBorel ⊗[ℚ] NegRatLaurentBorel)ˣ where
  val := (lamUnit : NegRatLaurentBorel) ⊗ₜ[ℚ] (lamUnit : NegRatLaurentBorel)
  inv := (↑lamUnit⁻¹ : NegRatLaurentBorel) ⊗ₜ[ℚ] (↑lamUnit⁻¹ : NegRatLaurentBorel)
  val_inv := by simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]
  inv_val := by simp [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]

/-- Negative Borel comultiplication $\Delta_-$. -/
def negBorelComulAlgHom :
    NegRatLaurentBorel →ₐ[ℚ] NegRatLaurentBorel ⊗[ℚ] NegRatLaurentBorel :=
  evAlgHom (1 ⊗ₜ[ℚ] bNeg + bNeg ⊗ₜ[ℚ] (lamUnit : NegRatLaurentBorel)) lamTensorUnit

/-- Explicit evaluation-homomorphism definition of `NegRatLaurentBorel.negBorelComulAlgHom`. -/
theorem negBorelComulAlgHom_def : negBorelComulAlgHom =
    evAlgHom (1 ⊗ₜ[ℚ] bNeg + bNeg ⊗ₜ[ℚ] (lamUnit : NegRatLaurentBorel)) lamTensorUnit := rfl

/-- Counit $\varepsilon = \mathrm{ev}_{0, 1}$ on `NegRatLaurentBorel`. -/
def counitAlgHom : NegRatLaurentBorel →ₐ[ℚ] ℚ := evAlgHom 0 1

/-- Negative Borel antipode $S_- = \mathrm{ev}_{-b_- \lambda^{-1},\, \lambda^{-1}}$. -/
def antipodeAlgHom : NegRatLaurentBorel →ₐ[ℚ] NegRatLaurentBorel :=
  evAlgHom (-(bNeg * ↑lamUnit⁻¹)) lamUnit⁻¹

/-- On `bNeg`, `negBorelComulAlgHom` evaluates to `1 ⊗ₜ[ℚ] bNeg + bNeg ⊗ₜ[ℚ] lamUnit`. -/
@[simp, grind =] theorem negBorelComulAlgHom_bNeg :
    negBorelComulAlgHom bNeg = 1 ⊗ₜ[ℚ] bNeg + bNeg ⊗ₜ[ℚ] (lamUnit : NegRatLaurentBorel) := by
  simp [negBorelComulAlgHom_def]

/-- On `lamUnit`, `negBorelComulAlgHom` evaluates to `lamUnit ⊗ₜ[ℚ] lamUnit`. -/
@[simp, grind =] theorem negBorelComulAlgHom_lamUnit :
    negBorelComulAlgHom (lamUnit : NegRatLaurentBorel) =
      (lamUnit : NegRatLaurentBorel) ⊗ₜ[ℚ] (lamUnit : NegRatLaurentBorel) := by
  simp [negBorelComulAlgHom_def, lamTensorUnit]

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `Bialgebra.NegRatLaurentBorel.negBorelComulAlgHom`.
Mathematically distinct from `QuantumMatrixTwo.comulAlgHom`: `NegRatLaurentBorel` is the
$2$-generator commutative Laurent Borel $\mathbb{Q}$-Hopf algebra $\mathbb{Q}[\mathbb{N} \times
\mathbb{Z}]$ with invertible Cartan unit $\lambda = e_{0, 1}$ and lowering generator $b_- =
e_{1, 0}$, whereas `QuantumMatrixTwo R q` is Manin's $4$-generator $2 \times 2$ quantum matrix
bialgebra $M_q(2; R)$ (non-Hopf, $\mathbb{N}^4$-PBW basis); at $q = 1$, `QuantumMatrixTwo ℚ 1`
specializes onto the polynomial Borel subbialgebra of `NegRatLaurentBorel` via
`NegRatLaurentBorel.fromQuantumMatrixOne`. -/
abbrev comulAlgHom : NegRatLaurentBorel →ₐ[ℚ] NegRatLaurentBorel ⊗[ℚ] NegRatLaurentBorel :=
  negBorelComulAlgHom

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `Bialgebra.NegRatLaurentBorel.negBorelComulAlgHom_bNeg`. -/
theorem comulAlgHom_bNeg :
    comulAlgHom bNeg = 1 ⊗ₜ[ℚ] bNeg + bNeg ⊗ₜ[ℚ] (lamUnit : NegRatLaurentBorel) :=
  negBorelComulAlgHom_bNeg

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
/-- Backward-compatible alias for `Bialgebra.NegRatLaurentBorel.negBorelComulAlgHom_lamUnit`. -/
theorem comulAlgHom_lamUnit :
    comulAlgHom (lamUnit : NegRatLaurentBorel) =
      (lamUnit : NegRatLaurentBorel) ⊗ₜ[ℚ] (lamUnit : NegRatLaurentBorel) :=
  negBorelComulAlgHom_lamUnit

/-- On `bNeg`, `counitAlgHom` evaluates to `0`. -/
@[simp, grind =] theorem counitAlgHom_bNeg : counitAlgHom bNeg = 0 := by simp [counitAlgHom]

/-- On `lamUnit`, `counitAlgHom` evaluates to `1`. -/
@[simp, grind =] theorem counitAlgHom_lamUnit :
    counitAlgHom (lamUnit : NegRatLaurentBorel) = 1 := by simp [counitAlgHom]

/-- On `bNeg`, `antipodeAlgHom` evaluates to `-(bNeg * ↑lamUnit⁻¹)`. -/
@[simp, grind =] theorem antipodeAlgHom_bNeg :
    antipodeAlgHom bNeg = -(bNeg * (↑lamUnit⁻¹ : NegRatLaurentBorel)) := by simp [antipodeAlgHom]

/-- On `lamUnit`, `antipodeAlgHom` evaluates to `↑lamUnit⁻¹`. -/
@[simp, grind =] theorem antipodeAlgHom_lamUnit :
    antipodeAlgHom (lamUnit : NegRatLaurentBorel) = ↑lamUnit⁻¹ := by simp [antipodeAlgHom]

/-- Negative Laurent Borel $\mathbb{Q}$-bialgebra structure on `NegRatLaurentBorel`. -/
instance instBialgebra : Bialgebra ℚ NegRatLaurentBorel :=
  Bialgebra.ofAlgHom negBorelComulAlgHom counitAlgHom
    (algHom_ext
      (by
        simp only [AlgHom.comp_apply, negBorelComulAlgHom_bNeg, map_add,
          Algebra.TensorProduct.map_tmul, AlgHom.id_apply, negBorelComulAlgHom_lamUnit, map_one,
          Algebra.TensorProduct.one_def, _root_.TensorProduct.add_tmul,
          _root_.TensorProduct.tmul_add]
        abel)
      (by simp))
    (algHom_ext (by simp) (by simp))
    (algHom_ext (by simp) (by simp))

/-- `negBorelComulAlgHom` coincides with Mathlib's `Bialgebra.comulAlgHom ℚ NegRatLaurentBorel`. -/
theorem negBorelComulAlgHom_eq_bialgComulAlgHom :
    negBorelComulAlgHom = Bialgebra.comulAlgHom ℚ NegRatLaurentBorel := by
  ext x; rfl

/-- Coproduct of `bNeg` in `NegRatLaurentBorel` is `1 ⊗ₜ[ℚ] bNeg + bNeg ⊗ₜ[ℚ] lamUnit`. -/
@[simp, grind =] theorem comul_bNeg :
    Coalgebra.comul (R := ℚ) bNeg =
      1 ⊗ₜ[ℚ] bNeg + bNeg ⊗ₜ[ℚ] (lamUnit : NegRatLaurentBorel) := negBorelComulAlgHom_bNeg

/-- Coproduct of `lamUnit` in `NegRatLaurentBorel` is `lamUnit ⊗ₜ[ℚ] lamUnit`. -/
@[simp, grind =] theorem comul_lamUnit :
    Coalgebra.comul (R := ℚ) (lamUnit : NegRatLaurentBorel) =
      (lamUnit : NegRatLaurentBorel) ⊗ₜ[ℚ] (lamUnit : NegRatLaurentBorel) :=
  negBorelComulAlgHom_lamUnit

/-- Counit of `bNeg` in `NegRatLaurentBorel` is `0`. -/
@[simp, grind =] theorem counit_bNeg : Coalgebra.counit (R := ℚ) bNeg = 0 := counitAlgHom_bNeg

/-- Counit of `lamUnit` in `NegRatLaurentBorel` is `1`. -/
@[simp, grind =] theorem counit_lamUnit :
    Coalgebra.counit (R := ℚ) (lamUnit : NegRatLaurentBorel) = 1 := counitAlgHom_lamUnit

/-- Negative Laurent Borel $\mathbb{Q}$-Hopf algebra structure on `NegRatLaurentBorel`. -/
instance instHopfAlgebra : HopfAlgebra ℚ NegRatLaurentBorel where
  antipode := antipodeAlgHom.toLinearMap
  mul_antipode_rTensor_comul := by
    have hl : LinearMap.mul' ℚ NegRatLaurentBorel ∘ₗ
          antipodeAlgHom.toLinearMap.rTensor NegRatLaurentBorel ∘ₗ
          (Coalgebra.comul (R := ℚ) (A := NegRatLaurentBorel)) =
        ((Algebra.TensorProduct.lmul' ℚ (S := NegRatLaurentBorel)).comp
          ((Algebra.TensorProduct.map antipodeAlgHom (AlgHom.id ℚ NegRatLaurentBorel)).comp
            negBorelComulAlgHom)).toLinearMap := by ext a; rfl
    have hr : (Algebra.linearMap ℚ NegRatLaurentBorel) ∘ₗ
          (Coalgebra.counit (R := ℚ) (A := NegRatLaurentBorel)) =
        ((Algebra.ofId ℚ NegRatLaurentBorel).comp counitAlgHom).toLinearMap := by ext a; rfl
    rw [hl, hr]
    refine congrArg AlgHom.toLinearMap (algHom_ext ?_ ?_)
    · simp [Algebra.TensorProduct.lmul'_apply_tmul, mul_assoc]
    · simp [Algebra.TensorProduct.lmul'_apply_tmul]
  mul_antipode_lTensor_comul := by
    have hl : LinearMap.mul' ℚ NegRatLaurentBorel ∘ₗ
          antipodeAlgHom.toLinearMap.lTensor NegRatLaurentBorel ∘ₗ
          (Coalgebra.comul (R := ℚ) (A := NegRatLaurentBorel)) =
        ((Algebra.TensorProduct.lmul' ℚ (S := NegRatLaurentBorel)).comp
          ((Algebra.TensorProduct.map (AlgHom.id ℚ NegRatLaurentBorel) antipodeAlgHom).comp
            negBorelComulAlgHom)).toLinearMap := by ext a; rfl
    have hr : (Algebra.linearMap ℚ NegRatLaurentBorel) ∘ₗ
          (Coalgebra.counit (R := ℚ) (A := NegRatLaurentBorel)) =
        ((Algebra.ofId ℚ NegRatLaurentBorel).comp counitAlgHom).toLinearMap := by ext a; rfl
    rw [hl, hr]
    refine congrArg AlgHom.toLinearMap (algHom_ext ?_ ?_) <;>
      simp [Algebra.TensorProduct.lmul'_apply_tmul]

/-- Antipode of `bNeg` in `NegRatLaurentBorel` is `-(bNeg * ↑lamUnit⁻¹)`. -/
@[simp, grind =] theorem antipode_bNeg :
    HopfAlgebra.antipode ℚ bNeg = -(bNeg * (↑lamUnit⁻¹ : NegRatLaurentBorel)) := by
  change antipodeAlgHom bNeg = _; exact antipodeAlgHom_bNeg

/-- Antipode of `lamUnit` in `NegRatLaurentBorel` is `↑lamUnit⁻¹`. -/
@[simp, grind =] theorem antipode_lamUnit :
    HopfAlgebra.antipode ℚ (lamUnit : NegRatLaurentBorel) = ↑lamUnit⁻¹ := by
  change antipodeAlgHom (lamUnit : NegRatLaurentBorel) = _; exact antipodeAlgHom_lamUnit

/-- In `NegRatLaurentBorel`, $(e_{0, 1}, e_{1, 0})$ is negative $1$-braided skew-primitive. -/
theorem isNegBraidedSkewPrimitive :
    IsNegBraidedSkewPrimitive (1 : ℚ) (lamUnit : NegRatLaurentBorel) bNeg := by simp [mul_comm]

/-- Negative witness: $(0, 0)$ is not negative $1$-braided skew-primitive. -/
theorem not_isNegBraidedSkewPrimitive_zero :
    ¬ IsNegBraidedSkewPrimitive (1 : ℚ) (0 : NegRatLaurentBorel) 0 :=
  Bialgebra.not_isNegBraidedSkewPrimitive_zero 1

end NegRatLaurentBorel

/-! ### 5. Factorial skew bialgebra pairing between `PosRatLaurentBorel` and `NegRatLaurentBorel` -/

/-- Factorial $\mathbb{Q}$-bilinear pairing $\langle e_{n, m}, f_{n', m'} \rangle = \delta_{n, n'}
n!$ between `PosRatLaurentBorel` and `NegRatLaurentBorel`. -/
def ratLaurentBorelPairing : PosRatLaurentBorel →ₗ[ℚ] NegRatLaurentBorel →ₗ[ℚ] ℚ :=
  PosRatLaurentBorel.basis.constr ℚ fun nm ↦
    NegRatLaurentBorel.basis.constr ℚ fun nm' ↦
      if nm.1 = nm'.1 then (nm.1.factorial : ℚ) else 0

/-- Explicit `Module.Basis.constr` definition of `Bialgebra.ratLaurentBorelPairing`. -/
theorem ratLaurentBorelPairing_def : ratLaurentBorelPairing =
    PosRatLaurentBorel.basis.constr ℚ fun nm ↦ NegRatLaurentBorel.basis.constr ℚ fun nm' ↦
      if nm.1 = nm'.1 then (nm.1.factorial : ℚ) else 0 := rfl

/-- Value of `ratLaurentBorelPairing` on basis elements `(e_{n, m}, f_{n', m'})` is
$\delta_{n, n'} n!$. -/
@[simp, grind =] theorem ratLaurentBorelPairing_basis (n n' : ℕ) (m m' : ℤ) :
    ratLaurentBorelPairing (PosRatLaurentBorel.basis (n, m)) (NegRatLaurentBorel.basis (n', m')) =
      if n = n' then (n.factorial : ℚ) else 0 := by
  simp [ratLaurentBorelPairing_def]

private lemma comul_posRatLaurentBorel_basis (n : ℕ) (m : ℤ) :
    Coalgebra.comul (R := ℚ) (PosRatLaurentBorel.basis (n, m)) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℚ) •
          (PosRatLaurentBorel.basis (j, ((n - j : ℕ) : ℤ) + m) ⊗ₜ[ℚ]
            PosRatLaurentBorel.basis (n - j, m)) := by
  have hκ := PosRatLaurentBorel.isPosBraidedSkewPrimitive.isGroupLikeElem
  rw [PosRatLaurentBorel.basis_eq_bPos_pow_mul_kappaUnit_zpow, Bialgebra.comul_mul,
    PosRatLaurentBorel.isPosBraidedSkewPrimitive.comul_pow_right n, hκ.comul_units_zpow m,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, qBinom_one_eq_choose, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
    mul_assoc (PosRatLaurentBorel.bPos ^ j), ← Units.val_pow_eq_pow_val, ← zpow_natCast,
    ← Units.val_mul, ← zpow_add, ← PosRatLaurentBorel.basis_eq_bPos_pow_mul_kappaUnit_zpow,
    ← PosRatLaurentBorel.basis_eq_bPos_pow_mul_kappaUnit_zpow]

private lemma comul_negRatLaurentBorel_basis (n : ℕ) (m : ℤ) :
    Coalgebra.comul (R := ℚ) (NegRatLaurentBorel.basis (n, m)) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℚ) •
          (NegRatLaurentBorel.basis (j, m) ⊗ₜ[ℚ]
            NegRatLaurentBorel.basis (n - j, m + (j : ℤ))) := by
  have hlam := NegRatLaurentBorel.isNegBraidedSkewPrimitive.isGroupLikeElem
  rw [NegRatLaurentBorel.basis_eq_lamUnit_zpow_mul_bNeg_pow, Bialgebra.comul_mul,
    hlam.comul_units_zpow m, NegRatLaurentBorel.isNegBraidedSkewPrimitive.comul_pow_right n,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_pow, qBinom_one_eq_choose, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul,
    ← mul_assoc ((NegRatLaurentBorel.lamUnit ^ m : NegRatLaurentBorelˣ) : NegRatLaurentBorel),
    ← Units.val_pow_eq_pow_val, ← zpow_natCast, ← Units.val_mul, ← zpow_add,
    ← NegRatLaurentBorel.basis_eq_lamUnit_zpow_mul_bNeg_pow,
    ← NegRatLaurentBorel.basis_eq_lamUnit_zpow_mul_bNeg_pow]

private lemma sum_choose_factorial_rat (n n₁ n₂ : ℕ) :
    (∑ j ∈ Finset.range (n + 1),
      (n.choose j : ℚ) *
        ((if j = n₁ then (j.factorial : ℚ) else 0) *
          (if n - j = n₂ then ((n - j).factorial : ℚ) else 0))) =
      if n = n₁ + n₂ then (n.factorial : ℚ) else 0 := by
  rcases eq_or_ne n (n₁ + n₂) with rfl | hne
  · simp only [↓reduceIte]
    have hmem : n₁ ∈ Finset.range (n₁ + n₂ + 1) := Finset.mem_range.mpr (by omega)
    refine (Finset.sum_eq_single n₁ ?_ (fun hnot ↦ absurd hmem hnot)).trans ?_
    · intro j _ hjn₁; simp [hjn₁]
    · have hsub : n₁ + n₂ - n₁ = n₂ := Nat.add_sub_cancel_left n₁ n₂
      have hfac := qBinom_mul_qFactorial_mul_qFactorial (1 : ℚ) (n := n₁ + n₂) (k := n₁) (by omega)
      simp only [qBinom_one_eq_choose, QAnalogue.qFactorial_one_left, hsub] at hfac
      simp [hsub, hfac]
  · simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rcases eq_or_ne j n₁ with rfl | hjn₁
    · have hsub : n - j ≠ n₂ := by omega
      simp [hsub]
    · simp [hjn₁]

/-- The factorial bilinear form `ratLaurentBorelPairing` is a skew $\mathbb{Q}$-bialgebra pairing
between `PosRatLaurentBorel` and `NegRatLaurentBorel`. -/
theorem isSkewPairing_ratLaurentBorelPairing : IsSkewPairing ratLaurentBorelPairing where
  pair_mul_right a b₁ b₂ := by
    let L : PosRatLaurentBorel →ₗ[ℚ] NegRatLaurentBorel →ₗ[ℚ] NegRatLaurentBorel →ₗ[ℚ] ℚ :=
      { toFun x := (LinearMap.mul ℚ NegRatLaurentBorel).compr₂ (ratLaurentBorelPairing x)
        map_add' _ _ := by ext; simp
        map_smul' _ _ := by ext; simp }
    let R : PosRatLaurentBorel →ₗ[ℚ] NegRatLaurentBorel →ₗ[ℚ] NegRatLaurentBorel →ₗ[ℚ] ℚ :=
      { toFun x := (TensorProduct.mk ℚ NegRatLaurentBorel NegRatLaurentBorel).compr₂
            (tensorPairing ratLaurentBorelPairing ratLaurentBorelPairing (Coalgebra.comul x))
        map_add' _ _ := by ext; simp [map_add]
        map_smul' _ _ := by ext; simp [map_smul] }
    suffices hLR : L = R from
      LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun hLR a) b₁) b₂
    refine PosRatLaurentBorel.basis.ext fun ⟨n, m⟩ ↦
      NegRatLaurentBorel.basis.ext fun ⟨n₁, m₁⟩ ↦
        NegRatLaurentBorel.basis.ext fun ⟨n₂, m₂⟩ ↦ ?_
    simp only [L, R, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.compr₂_apply,
      LinearMap.mul_apply', TensorProduct.mk_apply, NegRatLaurentBorel.basis_mul_basis,
      ratLaurentBorelPairing_basis, comul_posRatLaurentBorel_basis, map_sum, LinearMap.sum_apply,
      map_smul, LinearMap.smul_apply, tensorPairing_tmul, smul_eq_mul]
    exact (sum_choose_factorial_rat n n₁ n₂).symm
  pair_mul_left a₁ a₂ b := by
    let L : NegRatLaurentBorel →ₗ[ℚ] PosRatLaurentBorel →ₗ[ℚ] PosRatLaurentBorel →ₗ[ℚ] ℚ :=
      { toFun y := (LinearMap.mul ℚ PosRatLaurentBorel).compr₂ (ratLaurentBorelPairing.flip y)
        map_add' _ _ := by ext; simp
        map_smul' _ _ := by ext; simp }
    let R : NegRatLaurentBorel →ₗ[ℚ] PosRatLaurentBorel →ₗ[ℚ] PosRatLaurentBorel →ₗ[ℚ] ℚ :=
      { toFun y := (TensorProduct.mk ℚ PosRatLaurentBorel PosRatLaurentBorel).compr₂
            ((tensorPairing ratLaurentBorelPairing ratLaurentBorelPairing).flip
              (Coalgebra.comulOp y))
        map_add' _ _ := by ext; simp [map_add]
        map_smul' _ _ := by ext; simp [map_smul] }
    suffices hLR : L = R from
      LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun hLR b) a₁) a₂
    refine NegRatLaurentBorel.basis.ext fun ⟨n, m⟩ ↦
      PosRatLaurentBorel.basis.ext fun ⟨n₁, m₁⟩ ↦
        PosRatLaurentBorel.basis.ext fun ⟨n₂, m₂⟩ ↦ ?_
    simp only [L, R, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.compr₂_apply,
      LinearMap.mul_apply', TensorProduct.mk_apply, PosRatLaurentBorel.basis_mul_basis,
      Coalgebra.comulOp_apply, comul_negRatLaurentBorel_basis, map_sum, LinearMap.sum_apply,
      map_smul, LinearMap.smul_apply, LinearMap.flip_apply, _root_.TensorProduct.comm_tmul,
      tensorPairing_tmul, ratLaurentBorelPairing_basis, smul_eq_mul]
    have hswap :
        (∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℚ) *
            ((if n₁ = n - j then (n₁.factorial : ℚ) else 0) *
              (if n₂ = j then (n₂.factorial : ℚ) else 0))) =
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ℚ) *
            ((if j = n₂ then (j.factorial : ℚ) else 0) *
              (if n - j = n₁ then ((n - j).factorial : ℚ) else 0)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases eq_or_ne j n₂ with rfl | hj2
      · rcases eq_or_ne (n - j) n₁ with hsub | hsub
        · simp [hsub, mul_comm]
        · have hsub' : n₁ ≠ n - j := fun h ↦ hsub h.symm
          simp [hsub, hsub']
      · have hj2' : n₂ ≠ j := fun h ↦ hj2 h.symm
        simp [hj2, hj2']
    rw [hswap, sum_choose_factorial_rat n n₂ n₁, add_comm n₂ n₁]
    rcases eq_or_ne (n₁ + n₂) n with hsum | hsum
    · simp [hsum]
    · have hsum' : n ≠ n₁ + n₂ := fun h ↦ hsum h.symm
      simp [hsum, hsum']
  pair_one_left b := by
    refine LinearMap.congr_fun (NegRatLaurentBorel.basis.ext fun ⟨n, m⟩ ↦ ?_) b
    rw [← PosRatLaurentBorel.basis_zero_zero, ratLaurentBorelPairing_basis,
      NegRatLaurentBorel.basis_eq_lamUnit_zpow_mul_bNeg_pow, Bialgebra.counit_mul,
      NegRatLaurentBorel.isNegBraidedSkewPrimitive.isGroupLikeElem.counit_units_zpow m, one_mul,
      NegRatLaurentBorel.isNegBraidedSkewPrimitive.counit_pow_right n]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn, hn.symm]
  pair_one_right a := by
    change ratLaurentBorelPairing.flip 1 a = Coalgebra.counit a
    refine LinearMap.congr_fun (PosRatLaurentBorel.basis.ext fun ⟨n, m⟩ ↦ ?_) a
    rw [LinearMap.flip_apply, ← NegRatLaurentBorel.basis_zero_zero, ratLaurentBorelPairing_basis,
      PosRatLaurentBorel.basis_eq_bPos_pow_mul_kappaUnit_zpow, Bialgebra.counit_mul,
      PosRatLaurentBorel.isPosBraidedSkewPrimitive.counit_pow_right n,
      PosRatLaurentBorel.isPosBraidedSkewPrimitive.isGroupLikeElem.counit_units_zpow m, mul_one]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]

/-- The generators `PosRatLaurentBorel.bPos` and `NegRatLaurentBorel.bNeg` pair to `1`. -/
@[simp, grind =] theorem ratLaurentBorelPairing_bPos_bNeg :
    ratLaurentBorelPairing PosRatLaurentBorel.bPos NegRatLaurentBorel.bNeg = 1 := by
  simp [PosRatLaurentBorel.bPos_def, NegRatLaurentBorel.bNeg_def]

/-- Generator pairing $\langle b_+, b_- \rangle = 1$ is nonzero in $\mathbb{Q}$. -/
theorem ratLaurentBorelPairing_bPos_bNeg_ne_zero :
    ratLaurentBorelPairing PosRatLaurentBorel.bPos NegRatLaurentBorel.bNeg ≠ 0 := by simp

/-- The Cartan units `PosRatLaurentBorel.kappaUnit` and `NegRatLaurentBorel.lamUnit` pair to
`1`. -/
@[simp, grind =] theorem ratLaurentBorelPairing_kappaUnit_lamUnit :
    ratLaurentBorelPairing (PosRatLaurentBorel.kappaUnit : PosRatLaurentBorel)
      (NegRatLaurentBorel.lamUnit : NegRatLaurentBorel) = 1 := by
  simp [PosRatLaurentBorel.val_kappaUnit, NegRatLaurentBorel.val_lamUnit]

/-- In `(PosRatLaurentBorel, NegRatLaurentBorel)`, $(e_{0, 1}, e_{1, 0}, e_{0, 1}, e_{1, 0})$ is a
paired quantum $\mathfrak{sl}_2$ skew-primitive generator tuple at $q = 1$ under
`ratLaurentBorelPairing`. -/
theorem isPairedQuantumSl2SkewPrimitive_ratLaurentBorel :
    IsPairedQuantumSl2SkewPrimitive ratLaurentBorelPairing (1 : ℚ)
      (PosRatLaurentBorel.kappaUnit : PosRatLaurentBorel) PosRatLaurentBorel.bPos
      (NegRatLaurentBorel.lamUnit : NegRatLaurentBorel) NegRatLaurentBorel.bNeg := by
  rw [isPairedQuantumSl2SkewPrimitive_iff_two_orth isSkewPairing_ratLaurentBorelPairing
    PosRatLaurentBorel.isPosBraidedSkewPrimitive NegRatLaurentBorel.isNegBraidedSkewPrimitive]
  simp [PosRatLaurentBorel.val_kappaUnit, PosRatLaurentBorel.bPos_def,
    NegRatLaurentBorel.val_lamUnit, NegRatLaurentBorel.bNeg_def]

/-- Negative witness on `(PosRatLaurentBorel, NegRatLaurentBorel)`: the zero bilinear form does not
yield a paired quantum $\mathfrak{sl}_2$ skew-primitive generator tuple. -/
theorem not_isPairedQuantumSl2SkewPrimitive_zero_ratLaurentBorel :
    ¬ IsPairedQuantumSl2SkewPrimitive (0 : PosRatLaurentBorel →ₗ[ℚ] NegRatLaurentBorel →ₗ[ℚ] ℚ)
        (1 : ℚ) (PosRatLaurentBorel.kappaUnit : PosRatLaurentBorel) PosRatLaurentBorel.bPos
        (NegRatLaurentBorel.lamUnit : NegRatLaurentBorel) NegRatLaurentBorel.bNeg :=
  not_isPairedQuantumSl2SkewPrimitive_zero 1 _ _ _ _

/-! ### 6. Comparison with `QuantumMatrixTwo.comulAlgHom` at $q = 1$ -/

namespace PosRatLaurentBorel

/-- Canonical specialization $\mathbb{Q}$-bialgebra homomorphism
$\pi_+ : M_1(2; \mathbb{Q}) \to_{\mathrm{bialg}} \mathrm{PosRatLaurentBorel}$ sending
$(a, b, c, d) \mapsto (\kappa, b_+, 0, 1)$. Unlike `QuantumMatrixTwo.comulAlgHom`, which acts on the
non-Hopf $4$-generator matrix bialgebra $M_q(2; R)$ ($\mathbb{N}^4$-PBW basis),
`posBorelComulAlgHom` is the comultiplication of the $2$-generator commutative Laurent Borel
$\mathbb{Q}$-Hopf algebra $\mathbb{Q}[\mathbb{N} \times \mathbb{Z}]$ with invertible Cartan unit
$\kappa = e_{0, 1}$. -/
def fromQuantumMatrixOne : QuantumMatrixTwo ℚ (1 : ℚˣ) →ₐc[ℚ] PosRatLaurentBorel :=
  let f : QuantumMatrixTwo ℚ (1 : ℚˣ) →ₐ[ℚ] PosRatLaurentBorel :=
    QuantumMatrixTwo.lift (kappaUnit : PosRatLaurentBorel) bPos 0 1 (by simp [mul_comm])
  { toLinearMap := f.toLinearMap
    map_one' := f.map_one
    map_mul' := f.map_mul
    counit_comp := by
      ext x
      have h := DFunLike.congr_fun (show counitAlgHom.comp f =
          QuantumMatrixTwo.counitAlgHom (R := ℚ) (1 : ℚˣ) by
        refine QuantumMatrixTwo.algHom_ext ?_ ?_ ?_ ?_ <;> simp [f]) x
      exact h
    map_comp_comul := by
      ext x
      have h := DFunLike.congr_fun (show (Algebra.TensorProduct.map f f).comp
          (QuantumMatrixTwo.comulAlgHom (R := ℚ) (1 : ℚˣ)) =
          posBorelComulAlgHom.comp f by
        refine QuantumMatrixTwo.algHom_ext ?_ ?_ ?_ ?_ <;>
          simp [f, Algebra.TensorProduct.one_def]) x
      exact h }

/-- Explicit `QuantumMatrixTwo.lift` definition of `PosRatLaurentBorel.fromQuantumMatrixOne`. -/
theorem fromQuantumMatrixOne_def :
    fromQuantumMatrixOne.toAlgHom =
      QuantumMatrixTwo.lift (kappaUnit : PosRatLaurentBorel) bPos 0 1 (by simp [mul_comm]) := rfl

/-- Evaluation of `PosRatLaurentBorel.fromQuantumMatrixOne` on `a 1` is `kappaUnit`. -/
@[simp, grind =] theorem fromQuantumMatrixOne_a :
    fromQuantumMatrixOne (QuantumMatrixTwo.a (R := ℚ) (1 : ℚˣ)) =
      (kappaUnit : PosRatLaurentBorel) := by
  change fromQuantumMatrixOne.toAlgHom _ = _
  rw [fromQuantumMatrixOne_def, QuantumMatrixTwo.lift_a]

/-- Evaluation of `PosRatLaurentBorel.fromQuantumMatrixOne` on `b 1` is `bPos`. -/
@[simp, grind =] theorem fromQuantumMatrixOne_b :
    fromQuantumMatrixOne (QuantumMatrixTwo.b (R := ℚ) (1 : ℚˣ)) = bPos := by
  change fromQuantumMatrixOne.toAlgHom _ = _
  rw [fromQuantumMatrixOne_def, QuantumMatrixTwo.lift_b]

/-- Evaluation of `PosRatLaurentBorel.fromQuantumMatrixOne` on `c 1` is `0`. -/
@[simp, grind =] theorem fromQuantumMatrixOne_c :
    fromQuantumMatrixOne (QuantumMatrixTwo.c (R := ℚ) (1 : ℚˣ)) = 0 := by
  change fromQuantumMatrixOne.toAlgHom _ = _
  rw [fromQuantumMatrixOne_def, QuantumMatrixTwo.lift_c]

/-- Evaluation of `PosRatLaurentBorel.fromQuantumMatrixOne` on `d 1` is `1`. -/
@[simp, grind =] theorem fromQuantumMatrixOne_d :
    fromQuantumMatrixOne (QuantumMatrixTwo.d (R := ℚ) (1 : ℚˣ)) = 1 := by
  change fromQuantumMatrixOne.toAlgHom _ = _
  rw [fromQuantumMatrixOne_def, QuantumMatrixTwo.lift_d]

/-- Intertwining identity between `QuantumMatrixTwo.comulAlgHom` at $q = 1$ and
`PosRatLaurentBorel.posBorelComulAlgHom`. -/
theorem comul_comp_fromQuantumMatrixOne :
    (Algebra.TensorProduct.map fromQuantumMatrixOne.toAlgHom
        fromQuantumMatrixOne.toAlgHom).comp
      (QuantumMatrixTwo.comulAlgHom (R := ℚ) (1 : ℚˣ)) =
    posBorelComulAlgHom.comp fromQuantumMatrixOne.toAlgHom := by
  refine QuantumMatrixTwo.algHom_ext ?_ ?_ ?_ ?_ <;>
    simp [Algebra.TensorProduct.one_def]

/-- `PosRatLaurentBorel.fromQuantumMatrixOne` is not injective since `QuantumMatrixTwo.c 1 ≠ 0`
maps to `0`. -/
theorem not_injective_fromQuantumMatrixOne : ¬ Function.Injective fromQuantumMatrixOne := by
  intro hinj
  have hc0 : QuantumMatrixTwo.c (R := ℚ) (1 : ℚˣ) = 0 := hinj (by simp)
  have hne : QuantumMatrixTwo.c (R := ℚ) (1 : ℚˣ) ≠ 0 := by
    have hb : QuantumMatrixTwo.basis (R := ℚ) (1 : ℚˣ) (0, 1, 0, 0) =
        QuantumMatrixTwo.c (R := ℚ) (1 : ℚˣ) := by
      simp [QuantumMatrixTwo.basis_apply]
    rw [← hb]
    exact (QuantumMatrixTwo.basis (R := ℚ) (1 : ℚˣ)).ne_zero (0, 1, 0, 0)
  exact hne hc0

/-- `PosRatLaurentBorel.fromQuantumMatrixOne` is not surjective: its image lies in the polynomial
subalgebra $\mathbb{Q}[\mathbb{N} \times \mathbb{N}]$, omitting $\kappa^{-1} = e_{0, -1}$. -/
theorem not_surjective_fromQuantumMatrixOne : ¬ Function.Surjective fromQuantumMatrixOne := by
  intro hsurj
  obtain ⟨z, hz⟩ := hsurj (↑kappaUnit⁻¹ : PosRatLaurentBorel)
  have him (w : QuantumMatrixTwo ℚ (1 : ℚˣ)) :
      ∀ nm : ℕ × ℤ, nm.2 < 0 → basis.repr (fromQuantumMatrixOne w) nm = 0 := by
    have hw : w ∈ Algebra.adjoin ℚ ({QuantumMatrixTwo.a (R := ℚ) (1 : ℚˣ),
        QuantumMatrixTwo.b 1, QuantumMatrixTwo.c 1, QuantumMatrixTwo.d 1} :
          Set (QuantumMatrixTwo ℚ (1 : ℚˣ))) := by
      rw [QuantumMatrixTwo.adjoin_generators_eq_top]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hw
    · rintro g (rfl | rfl | rfl | rfl) nm hnm
      · rw [fromQuantumMatrixOne_a, val_kappaUnit, basis.repr_self, Finsupp.single_apply]
        split_ifs with heq
        · subst heq; omega
        · rfl
      · rw [fromQuantumMatrixOne_b, bPos_def, basis.repr_self, Finsupp.single_apply]
        split_ifs with heq
        · subst heq; omega
        · rfl
      · simp
      · rw [fromQuantumMatrixOne_d, ← basis_zero_zero, basis.repr_self, Finsupp.single_apply]
        split_ifs with heq
        · subst heq; omega
        · rfl
    · intro r nm hnm
      rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, ← basis_zero_zero,
        map_smul, basis.repr_self, Finsupp.smul_single, Finsupp.single_apply]
      split_ifs with heq
      · subst heq; omega
      · rfl
    · intro u v _ _ hu hv nm hnm
      rw [map_add, map_add, Finsupp.add_apply, hu nm hnm, hv nm hnm, add_zero]
    · intro u v _ _ hu hv nm hnm
      rw [map_mul]
      have hx : fromQuantumMatrixOne u =
          ∑ a ∈ (basis.repr (fromQuantumMatrixOne u)).support,
            basis.repr (fromQuantumMatrixOne u) a • basis a := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
          (basis.linearCombination_repr (fromQuantumMatrixOne u)).symm
      have hy : fromQuantumMatrixOne v =
          ∑ b ∈ (basis.repr (fromQuantumMatrixOne v)).support,
            basis.repr (fromQuantumMatrixOne v) b • basis b := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
          (basis.linearCombination_repr (fromQuantumMatrixOne v)).symm
      rw [hx, hy, Finset.sum_mul]
      simp only [Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul,
        Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
      rw [basis_mul_basis a.1 b.1 a.2 b.2, basis.repr_self, Finsupp.single_apply]
      have ha0 : (0 : ℤ) ≤ a.2 := by
        by_contra! hlt
        exact (Finsupp.mem_support_iff.mp ha) (hu a hlt)
      have hb0 : (0 : ℤ) ≤ b.2 := by
        by_contra! hlt
        exact (Finsupp.mem_support_iff.mp hb) (hv b hlt)
      split_ifs with heq
      · exfalso; have := congrArg Prod.snd heq; dsimp at this; omega
      · exact mul_zero _
  have hzero := him z (0, -1) (by omega)
  rw [hz, val_inv_kappaUnit, basis.repr_self, Finsupp.single_eq_same] at hzero
  exact one_ne_zero hzero

end PosRatLaurentBorel

namespace NegRatLaurentBorel

/-- Canonical specialization $\mathbb{Q}$-bialgebra homomorphism
$\pi_- : M_1(2; \mathbb{Q}) \to_{\mathrm{bialg}} \mathrm{NegRatLaurentBorel}$ sending
$(a, b, c, d) \mapsto (1, b_-, 0, \lambda)$. -/
def fromQuantumMatrixOne : QuantumMatrixTwo ℚ (1 : ℚˣ) →ₐc[ℚ] NegRatLaurentBorel :=
  let f : QuantumMatrixTwo ℚ (1 : ℚˣ) →ₐ[ℚ] NegRatLaurentBorel :=
    QuantumMatrixTwo.lift 1 bNeg 0 (lamUnit : NegRatLaurentBorel) (by simp [mul_comm])
  { toLinearMap := f.toLinearMap
    map_one' := f.map_one
    map_mul' := f.map_mul
    counit_comp := by
      ext x
      have h := DFunLike.congr_fun (show counitAlgHom.comp f =
          QuantumMatrixTwo.counitAlgHom (R := ℚ) (1 : ℚˣ) by
        refine QuantumMatrixTwo.algHom_ext ?_ ?_ ?_ ?_ <;> simp [f]) x
      exact h
    map_comp_comul := by
      ext x
      have h := DFunLike.congr_fun (show (Algebra.TensorProduct.map f f).comp
          (QuantumMatrixTwo.comulAlgHom (R := ℚ) (1 : ℚˣ)) =
          negBorelComulAlgHom.comp f by
        refine QuantumMatrixTwo.algHom_ext ?_ ?_ ?_ ?_ <;>
          simp [f, Algebra.TensorProduct.one_def]) x
      exact h }

/-- Explicit `QuantumMatrixTwo.lift` definition of `NegRatLaurentBorel.fromQuantumMatrixOne`. -/
theorem fromQuantumMatrixOne_def :
    fromQuantumMatrixOne.toAlgHom =
      QuantumMatrixTwo.lift 1 bNeg 0 (lamUnit : NegRatLaurentBorel) (by simp [mul_comm]) := rfl

/-- Evaluation of `NegRatLaurentBorel.fromQuantumMatrixOne` on `a 1` is `1`. -/
@[simp, grind =] theorem fromQuantumMatrixOne_a :
    fromQuantumMatrixOne (QuantumMatrixTwo.a (R := ℚ) (1 : ℚˣ)) = 1 := by
  change fromQuantumMatrixOne.toAlgHom _ = _
  rw [fromQuantumMatrixOne_def, QuantumMatrixTwo.lift_a]

/-- Evaluation of `NegRatLaurentBorel.fromQuantumMatrixOne` on `b 1` is `bNeg`. -/
@[simp, grind =] theorem fromQuantumMatrixOne_b :
    fromQuantumMatrixOne (QuantumMatrixTwo.b (R := ℚ) (1 : ℚˣ)) = bNeg := by
  change fromQuantumMatrixOne.toAlgHom _ = _
  rw [fromQuantumMatrixOne_def, QuantumMatrixTwo.lift_b]

/-- Evaluation of `NegRatLaurentBorel.fromQuantumMatrixOne` on `c 1` is `0`. -/
@[simp, grind =] theorem fromQuantumMatrixOne_c :
    fromQuantumMatrixOne (QuantumMatrixTwo.c (R := ℚ) (1 : ℚˣ)) = 0 := by
  change fromQuantumMatrixOne.toAlgHom _ = _
  rw [fromQuantumMatrixOne_def, QuantumMatrixTwo.lift_c]

/-- Evaluation of `NegRatLaurentBorel.fromQuantumMatrixOne` on `d 1` is `lamUnit`. -/
@[simp, grind =] theorem fromQuantumMatrixOne_d :
    fromQuantumMatrixOne (QuantumMatrixTwo.d (R := ℚ) (1 : ℚˣ)) =
      (lamUnit : NegRatLaurentBorel) := by
  change fromQuantumMatrixOne.toAlgHom _ = _
  rw [fromQuantumMatrixOne_def, QuantumMatrixTwo.lift_d]

/-- Intertwining identity between `QuantumMatrixTwo.comulAlgHom` at $q = 1$ and
`NegRatLaurentBorel.negBorelComulAlgHom`. -/
theorem comul_comp_fromQuantumMatrixOne :
    (Algebra.TensorProduct.map fromQuantumMatrixOne.toAlgHom
        fromQuantumMatrixOne.toAlgHom).comp
      (QuantumMatrixTwo.comulAlgHom (R := ℚ) (1 : ℚˣ)) =
    negBorelComulAlgHom.comp fromQuantumMatrixOne.toAlgHom := by
  refine QuantumMatrixTwo.algHom_ext ?_ ?_ ?_ ?_ <;>
    simp [Algebra.TensorProduct.one_def]

/-- `NegRatLaurentBorel.fromQuantumMatrixOne` is not injective since `QuantumMatrixTwo.c 1 ≠ 0`
maps to `0`. -/
theorem not_injective_fromQuantumMatrixOne : ¬ Function.Injective fromQuantumMatrixOne := by
  intro hinj
  have hc0 : QuantumMatrixTwo.c (R := ℚ) (1 : ℚˣ) = 0 := hinj (by simp)
  have hne : QuantumMatrixTwo.c (R := ℚ) (1 : ℚˣ) ≠ 0 := by
    have hb : QuantumMatrixTwo.basis (R := ℚ) (1 : ℚˣ) (0, 1, 0, 0) =
        QuantumMatrixTwo.c (R := ℚ) (1 : ℚˣ) := by
      simp [QuantumMatrixTwo.basis_apply]
    rw [← hb]
    exact (QuantumMatrixTwo.basis (R := ℚ) (1 : ℚˣ)).ne_zero (0, 1, 0, 0)
  exact hne hc0

/-- `NegRatLaurentBorel.fromQuantumMatrixOne` is not surjective: its image lies in the polynomial
subalgebra $\mathbb{Q}[\mathbb{N} \times \mathbb{N}]$, omitting $\lambda^{-1} = e_{0, -1}$. -/
theorem not_surjective_fromQuantumMatrixOne : ¬ Function.Surjective fromQuantumMatrixOne := by
  intro hsurj
  obtain ⟨z, hz⟩ := hsurj (↑lamUnit⁻¹ : NegRatLaurentBorel)
  have him (w : QuantumMatrixTwo ℚ (1 : ℚˣ)) :
      ∀ nm : ℕ × ℤ, nm.2 < 0 → basis.repr (fromQuantumMatrixOne w) nm = 0 := by
    have hw : w ∈ Algebra.adjoin ℚ ({QuantumMatrixTwo.a (R := ℚ) (1 : ℚˣ),
        QuantumMatrixTwo.b 1, QuantumMatrixTwo.c 1, QuantumMatrixTwo.d 1} :
          Set (QuantumMatrixTwo ℚ (1 : ℚˣ))) := by
      rw [QuantumMatrixTwo.adjoin_generators_eq_top]; trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hw
    · rintro g (rfl | rfl | rfl | rfl) nm hnm
      · rw [fromQuantumMatrixOne_a, ← basis_zero_zero, basis.repr_self, Finsupp.single_apply]
        split_ifs with heq
        · subst heq; omega
        · rfl
      · rw [fromQuantumMatrixOne_b, bNeg_def, basis.repr_self, Finsupp.single_apply]
        split_ifs with heq
        · subst heq; omega
        · rfl
      · simp
      · rw [fromQuantumMatrixOne_d, val_lamUnit, basis.repr_self, Finsupp.single_apply]
        split_ifs with heq
        · subst heq; omega
        · rfl
    · intro r nm hnm
      rw [AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one, ← basis_zero_zero,
        map_smul, basis.repr_self, Finsupp.smul_single, Finsupp.single_apply]
      split_ifs with heq
      · subst heq; omega
      · rfl
    · intro u v _ _ hu hv nm hnm
      rw [map_add, map_add, Finsupp.add_apply, hu nm hnm, hv nm hnm, add_zero]
    · intro u v _ _ hu hv nm hnm
      rw [map_mul]
      have hx : fromQuantumMatrixOne u =
          ∑ a ∈ (basis.repr (fromQuantumMatrixOne u)).support,
            basis.repr (fromQuantumMatrixOne u) a • basis a := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
          (basis.linearCombination_repr (fromQuantumMatrixOne u)).symm
      have hy : fromQuantumMatrixOne v =
          ∑ b ∈ (basis.repr (fromQuantumMatrixOne v)).support,
            basis.repr (fromQuantumMatrixOne v) b • basis b := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
          (basis.linearCombination_repr (fromQuantumMatrixOne v)).symm
      rw [hx, hy, Finset.sum_mul]
      simp only [Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul,
        Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
      rw [basis_mul_basis a.1 b.1 a.2 b.2, basis.repr_self, Finsupp.single_apply]
      have ha0 : (0 : ℤ) ≤ a.2 := by
        by_contra! hlt
        exact (Finsupp.mem_support_iff.mp ha) (hu a hlt)
      have hb0 : (0 : ℤ) ≤ b.2 := by
        by_contra! hlt
        exact (Finsupp.mem_support_iff.mp hb) (hv b hlt)
      split_ifs with heq
      · exfalso; have := congrArg Prod.snd heq; dsimp at this; omega
      · exact mul_zero _
  have hzero := him z (0, -1) (by omega)
  rw [hz, val_inv_lamUnit, basis.repr_self, Finsupp.single_eq_same] at hzero
  exact one_ne_zero hzero

end NegRatLaurentBorel

end Bialgebra

end

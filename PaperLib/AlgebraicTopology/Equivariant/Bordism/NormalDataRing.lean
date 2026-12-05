module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Normal-Data Laurent–Polynomial Algebras, Whitney Antipodes, and the Geometric Cone

Unified algebraic infrastructure for the tom Dieck–Sinha–Hanke–Firsching fixed-point normal-data
rings in both complex unitary bordism ($R = \mathrm{MU}_*$) and real unoriented bordism
($R = \mathrm{MO}_*$):

1. The representation Laurent group ring $A(J) = \mathbb{Z}[\mathbb{Z}^{(J)}]$
   (`PaperLib.AlgebraicTopology.RepLaurentRing`) with mutually inverse Euler generators $e_V$ and
   $e_V^{-1}$, the classifying polynomial algebra $B_R(J) = R[X_{V, m}]_{V \in J, m \ge 1}$
   (`PaperLib.AlgebraicTopology.ClassifyingPolyRing`), the fixed-point tensor algebra $T_R(J)$
   (`PaperLib.AlgebraicTopology.FixedPointTensorRing`), and its canonical isomorphism with
   $B_R(J) \otimes_{\mathbb{Z}} A(J)$ (`PaperLib.AlgebraicTopology.tensorRepLaurentAlgEquiv`).
2. The normal-data Laurent–polynomial algebra $\Lambda_R(\rho) = R[e_V, e_V^{-1}, Y_{V, d}]$
   (`PaperLib.AlgebraicTopology.NormalDataRing`, $d \ge \rho(V) + 1$) and the
   Kochman–Sinha–Hanke–Firsching $R$-algebra isomorphism
   $\Xi_\rho : T_R(J) \simeq_R \Lambda_R(\rho)$
   (`PaperLib.AlgebraicTopology.kochmanNormalDataAlgEquiv`) sending
   $X_{V, m} \mapsto Y_{V, \rho(V) + m} e_V$ and $Y_{V, d} \leftrightarrow X_{V, d - \rho(V)}
   e_V^{-1}$, preserving weighted degrees.
3. The Whitney-sum $H$-space antipode $\nu : B_R(J) \simeq_R B_R(J)$
   (`PaperLib.AlgebraicTopology.whitneyAntipodeAlgEquiv`) and transported normal-data involution
   $\iota : \Lambda_R(\rho) \simeq_R \Lambda_R(\rho)$
   (`PaperLib.AlgebraicTopology.normalDataInvolution`), proving $\nu^2 = \mathrm{id}$,
   $\iota^2 = \mathrm{id}$, $\iota(e_V^{\pm 1}) = e_V^{\pm 1}$,
   $\iota(Y_{V, \rho(V)+1}) = -Y_{V, \rho(V)+1}$, and
   $\iota(Y_{V, \rho(V)+2}) = Y_{V, \rho(V)+1}^2 e_V - Y_{V, \rho(V)+2}$ (showing
   $\iota \neq \mathrm{id}$ over every nontrivial coefficient ring $R$, including characteristic
   $2$).
4. The geometric cone $\Gamma_R(\rho) = R[e_V^{-1}, Y_{V, d}]$
   (`PaperLib.AlgebraicTopology.GeometricConeRing`), injectivity and support characterization of
   $\mathrm{incl} : \Gamma_R(\rho) \to \Lambda_R(\rho)$, and the exact Grassmannian factor-degree
   criterion (`PaperLib.AlgebraicTopology.kochman_mem_range_geometricConeIncl_iff`).

## Main definitions

- `PaperLib.AlgebraicTopology.RepLaurentRing`, `PaperLib.AlgebraicTopology.repEuler`,
  `PaperLib.AlgebraicTopology.repEulerInv`, `PaperLib.AlgebraicTopology.ClassifyingPolyRing`,
  `PaperLib.AlgebraicTopology.classifyingGen`, `PaperLib.AlgebraicTopology.FixedPointTensorRing`,
  `PaperLib.AlgebraicTopology.tensorRepLaurentAlgEquiv`.
- `PaperLib.AlgebraicTopology.NormalDataVar`, `PaperLib.AlgebraicTopology.NormalDataRing`,
  `PaperLib.AlgebraicTopology.normalEuler`, `PaperLib.AlgebraicTopology.normalEulerInv`,
  `PaperLib.AlgebraicTopology.normalVar`,
  `PaperLib.AlgebraicTopology.kochmanNormalDataAlgEquiv`.
- `PaperLib.AlgebraicTopology.whitneyAntipodeSeq`, `PaperLib.AlgebraicTopology.whitneyAntipode`,
  `PaperLib.AlgebraicTopology.whitneyAntipodeAlgEquiv`,
  `PaperLib.AlgebraicTopology.normalDataInvolution`.
- `PaperLib.AlgebraicTopology.GeometricConeRing`, `PaperLib.AlgebraicTopology.geometricConeIncl`,
  `PaperLib.AlgebraicTopology.HasFactorDegreeLE`,
  `PaperLib.AlgebraicTopology.projectiveBundleConeElem`.

## Main results

- `PaperLib.AlgebraicTopology.normalDataMonomialDeg_kochman_step`: degree preservation of the
  Kochman–Sinha–Hanke–Firsching substitution.
- `PaperLib.AlgebraicTopology.whitneyAntipode_involutive`,
  `PaperLib.AlgebraicTopology.normalDataInvolution_involutive`,
  `PaperLib.AlgebraicTopology.normalDataInvolution_ne_refl`: order-two involutivity and
  nontriviality of the Whitney antipode and normal-data involution.
- `PaperLib.AlgebraicTopology.injective_geometricConeIncl`,
  `PaperLib.AlgebraicTopology.mem_range_geometricConeIncl_iff`,
  `PaperLib.AlgebraicTopology.kochman_mem_range_geometricConeIncl_iff`,
  `PaperLib.AlgebraicTopology.geometricConeIncl_projectiveBundleConeElem_of_two_le`: injectivity
  of the geometric cone inclusion, exact Grassmannian factor-degree characterization, and
  projective-bundle realizations.

## References

- P. E. Conner and E. E. Floyd, *Differentiable Periodic Maps*, Springer-Verlag, 1964,
  DOI `10.1007/978-3-662-41633-4`.
- T. tom Dieck, *Bordism of $G$-manifolds and integrality theorems*, Topology 9 (1970),
  345–358, DOI `10.1016/0040-9383(70)90058-3`.
- J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Princeton University Press, 1974.
- T. tom Dieck, *Transformation Groups and Representation Theory*, Springer-Verlag, 1979,
  DOI `10.1007/bfb0085965`.
- D. Sinha, *Computations of complex equivariant bordism rings*, Amer. J. Math. 123 (2001),
  577–605, DOI `10.1353/ajm.2001.0028`.
-/
public section
noncomputable section

open scoped TensorProduct

namespace PaperLib.AlgebraicTopology

/-! ### 1. Representation Laurent Ring, Classifying Polynomials, and Fixed-Point Tensor Algebra -/

section Carriers

/-- The representation Laurent ring $A(J) = \mathbb{Z}[\mathbb{Z}^{(J)}]$ on an index set $J$ of
nontrivial irreducible representations. -/
abbrev RepLaurentRing (J : Type*) : Type _ := AddMonoidAlgebra ℤ (J →₀ ℤ)

/-- The Euler generator $e_V \in A(J)$ corresponding to $-\delta_V \in \mathbb{Z}^{(J)}$. -/
@[expose] def repEuler {J : Type*} (V : J) : RepLaurentRing J :=
  AddMonoidAlgebra.single (Finsupp.single V (-1)) 1

/-- The formal inverse Euler generator $e_V^{-1} \in A(J)$ corresponding to
$+\delta_V \in \mathbb{Z}^{(J)}$. -/
@[expose] def repEulerInv {J : Type*} (V : J) : RepLaurentRing J :=
  AddMonoidAlgebra.single (Finsupp.single V 1) 1

@[simp, grind =]
theorem repEuler_mul_repEulerInv {J : Type*} (V : J) :
    repEuler V * repEulerInv V = (1 : RepLaurentRing J) := by
  classical
  rw [repEuler, repEulerInv, AddMonoidAlgebra.single_mul_single,
    ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero, mul_one]
  rfl

@[simp, grind =]
theorem repEulerInv_mul_repEuler {J : Type*} (V : J) :
    repEulerInv V * repEuler V = (1 : RepLaurentRing J) := by
  rw [mul_comm, repEuler_mul_repEulerInv]

/-- Every representation Euler generator $e_V \in A(J)$ is a unit. -/
theorem isUnit_repEuler {J : Type*} (V : J) : IsUnit (repEuler V) :=
  ⟨⟨repEuler V, repEulerInv V, repEuler_mul_repEulerInv V, repEulerInv_mul_repEuler V⟩, rfl⟩

/-- Classifying-space polynomial algebra $B_R(J) = R[X_{V, m}]_{V \in J, m \in \mathbb{N}_+}$. -/
abbrev ClassifyingPolyRing (R J : Type*) [CommSemiring R] : Type _ :=
  MvPolynomial (J × ℕ+) R

/-- Polynomial generator $X_{V, m} \in B_R(J)$. -/
@[expose] def classifyingGen (R : Type*) [CommSemiring R] {J : Type*} (V : J) (m : ℕ+) :
    ClassifyingPolyRing R J :=
  MvPolynomial.X (V, m)

/-- The fixed-point tensor algebra $T_R(J) = B_R(J)[\mathbb{Z}^{(J)}]$. -/
abbrev FixedPointTensorRing (R J : Type*) [CommSemiring R] : Type _ :=
  AddMonoidAlgebra (ClassifyingPolyRing R J) (J →₀ ℤ)

/-- Canonical $\mathbb{Z}$-algebra isomorphism $B_R(J) \otimes_{\mathbb{Z}} A(J) \simeq_{\mathbb{Z}}
T_R(J)$. -/
def tensorRepLaurentAlgEquiv (R J : Type*) [CommRing R] :
    (ClassifyingPolyRing R J ⊗[ℤ] RepLaurentRing J) ≃ₐ[ℤ] FixedPointTensorRing R J := by
  let S := ClassifyingPolyRing R J
  let rightHom : RepLaurentRing J →ₐ[ℤ] FixedPointTensorRing R J :=
    AddMonoidAlgebra.mapAlgHom (J →₀ ℤ) (Algebra.ofId ℤ S)
  let fwdS : (S ⊗[ℤ] RepLaurentRing J) →ₐ[S] FixedPointTensorRing R J :=
    rightHom.liftEquiv ℤ S (RepLaurentRing J) (FixedPointTensorRing R J)
  let invOnMon : Multiplicative (J →₀ ℤ) →* (S ⊗[ℤ] RepLaurentRing J) :=
    { toFun := fun α ↦
        1 ⊗ₜ[ℤ] (AddMonoidAlgebra.single (Multiplicative.toAdd α) 1 : RepLaurentRing J)
      map_one' := by change 1 ⊗ₜ[ℤ] (1 : RepLaurentRing J) = 1; rfl
      map_mul' := fun α β ↦ by
        classical
        have hm : Multiplicative.toAdd (α * β) = Multiplicative.toAdd α + Multiplicative.toAdd β :=
          rfl
        rw [hm, Algebra.TensorProduct.tmul_mul_tmul, one_mul, AddMonoidAlgebra.single_mul_single,
          one_mul] }
  let invS : FixedPointTensorRing R J →ₐ[S] (S ⊗[ℤ] RepLaurentRing J) :=
    AddMonoidAlgebra.lift (R := S) (M := J →₀ ℤ) (A := S ⊗[ℤ] RepLaurentRing J) invOnMon
  let equivS : (S ⊗[ℤ] RepLaurentRing J) ≃ₐ[S] FixedPointTensorRing R J :=
    AlgEquiv.ofAlgHom fwdS invS
      ((AddMonoidAlgebra.lift (R := S) (M := J →₀ ℤ)
        (A := FixedPointTensorRing R J)).symm.injective <|
        MonoidHom.ext fun α ↦ by
          change fwdS (invS (AddMonoidAlgebra.single (Multiplicative.toAdd α) 1)) =
            AddMonoidAlgebra.single (Multiplicative.toAdd α) 1
          have hi : invS (AddMonoidAlgebra.single (Multiplicative.toAdd α) 1) = invOnMon α := by
            simp [invS]
          rw [hi]
          change (1 : S) • rightHom (AddMonoidAlgebra.single (Multiplicative.toAdd α) 1) = _
          simp [rightHom])
      (Algebra.TensorProduct.ext_ring <|
        (AddMonoidAlgebra.lift (R := ℤ) (M := J →₀ ℤ)
          (A := S ⊗[ℤ] RepLaurentRing J)).symm.injective <|
          MonoidHom.ext fun α ↦ by
            change invS (fwdS (1 ⊗ₜ[ℤ] AddMonoidAlgebra.single (Multiplicative.toAdd α) 1)) =
              1 ⊗ₜ[ℤ] AddMonoidAlgebra.single (Multiplicative.toAdd α) 1
            have hf : fwdS (1 ⊗ₜ[ℤ] AddMonoidAlgebra.single (Multiplicative.toAdd α) 1) =
                AddMonoidAlgebra.single (Multiplicative.toAdd α) 1 := by
              change (1 : S) • rightHom (AddMonoidAlgebra.single (Multiplicative.toAdd α) 1) = _
              simp [rightHom]
            rw [hf]; simp [invS, invOnMon])
  exact { equivS with commutes' := fun z ↦ (equivS.toAlgHom.restrictScalars ℤ).commutes z }

/-- Index type $\mathcal{V}(\rho) = \{(V, d) \in J \times \mathbb{N} \mid \rho(V) + 1 \le d\}$ of
normal-data variables $Y_{V, d}$. -/
@[ext]
structure NormalDataVar {J : Type*} (rankV : J → ℕ) where
  /-- Representation label $V \in J$. -/
  rep : J
  /-- Degree index $d \in \mathbb{N}$ satisfying $\rho(V) + 1 \le d$. -/
  deg : ℕ
  /-- Lower bound $\rho(V) + 1 \le d$. -/
  rank_add_one_le : rankV rep + 1 ≤ deg

/-- The normal-data Laurent–polynomial algebra $\Lambda_R(\rho) = R[e_V, e_V^{-1}, Y_{V, d}]$. -/
abbrev NormalDataRing (R : Type*) [CommSemiring R] {J : Type*} (rankV : J → ℕ) : Type _ :=
  AddMonoidAlgebra (MvPolynomial (NormalDataVar rankV) R) (J →₀ ℤ)

/-- The Euler class $e_V \in \Lambda_R(\rho)$ at exponent $-\delta_V$. -/
def normalEuler (R : Type*) [CommSemiring R] {J : Type*} (rankV : J → ℕ) (V : J) :
    NormalDataRing R rankV :=
  AddMonoidAlgebra.single (Finsupp.single V (-1)) 1

theorem normalEuler_def (R : Type*) [CommSemiring R] {J : Type*} (rankV : J → ℕ) (V : J) :
    normalEuler R rankV V = AddMonoidAlgebra.single (Finsupp.single V (-1)) 1 := by rfl

/-- The formal inverse Euler class $e_V^{-1} \in \Lambda_R(\rho)$ at exponent $+\delta_V$. -/
def normalEulerInv (R : Type*) [CommSemiring R] {J : Type*} (rankV : J → ℕ) (V : J) :
    NormalDataRing R rankV :=
  AddMonoidAlgebra.single (Finsupp.single V 1) 1

theorem normalEulerInv_def (R : Type*) [CommSemiring R] {J : Type*} (rankV : J → ℕ) (V : J) :
    normalEulerInv R rankV V = AddMonoidAlgebra.single (Finsupp.single V 1) 1 := by rfl

@[simp, grind =]
theorem normalEuler_mul_normalEulerInv (R : Type*) [CommSemiring R] {J : Type*}
    (rankV : J → ℕ) (V : J) :
    normalEuler R rankV V * normalEulerInv R rankV V = 1 := by
  classical
  rw [normalEuler_def, normalEulerInv_def, AddMonoidAlgebra.single_mul_single,
    ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero, mul_one]
  rfl

@[simp, grind =]
theorem normalEulerInv_mul_normalEuler (R : Type*) [CommSemiring R] {J : Type*}
    (rankV : J → ℕ) (V : J) :
    normalEulerInv R rankV V * normalEuler R rankV V = 1 := by
  rw [mul_comm, normalEuler_mul_normalEulerInv]

/-- Every Euler generator $e_V \in \Lambda_R(\rho)$ is a unit. -/
theorem isUnit_normalEuler (R : Type*) [CommSemiring R] {J : Type*} (rankV : J → ℕ) (V : J) :
    IsUnit (normalEuler R rankV V) :=
  ⟨⟨normalEuler R rankV V, normalEulerInv R rankV V,
    normalEuler_mul_normalEulerInv R rankV V, normalEulerInv_mul_normalEuler R rankV V⟩, rfl⟩

/-- The normal-data polynomial generator $Y_{V, d} \in \Lambda_R(\rho)$ ($\rho(V) + 1 \le d$). -/
def normalVar (R : Type*) [CommSemiring R] {J : Type*} (rankV : J → ℕ) (V : J) (d : ℕ)
    (hd : rankV V + 1 ≤ d) : NormalDataRing R rankV :=
  AddMonoidAlgebra.single 0 (MvPolynomial.X ⟨V, d, hd⟩)

theorem normalVar_def (R : Type*) [CommSemiring R] {J : Type*} (rankV : J → ℕ) (V : J) (d : ℕ)
    (hd : rankV V + 1 ≤ d) :
    normalVar R rankV V d hd = AddMonoidAlgebra.single 0 (MvPolynomial.X ⟨V, d, hd⟩) := by rfl

end Carriers

/-! ### 2. Kochman–Sinha–Hanke–Firsching Isomorphism $\Xi_\rho : T_R(J) \simeq_R \Lambda_R(\rho)$ -/

section KochmanIsomorphism

/-- Multiplicative embedding $\mathbb{Z}^{(J)} \to P[\mathbb{Z}^{(J)}]$ of Laurent monomials. -/
def laurentBasisMonoidHom (P : Type*) [CommSemiring P] (J : Type*) :
    Multiplicative (J →₀ ℤ) →* AddMonoidAlgebra P (J →₀ ℤ) where
  toFun m := AddMonoidAlgebra.single (Multiplicative.toAdd m) 1
  map_one' := rfl
  map_mul' m₁ m₂ := by
    classical
    have hm : Multiplicative.toAdd (m₁ * m₂) = Multiplicative.toAdd m₁ + Multiplicative.toAdd m₂ :=
      rfl
    rw [hm, ← mul_one (1 : P), AddMonoidAlgebra.single_mul_single]
    simp

/-- Forward $R$-algebra homomorphism $\Xi_\rho : T_R(J) \to \Lambda_R(\rho)$ sending
$X_{V, m} \mapsto Y_{V, \rho(V) + m} \cdot e_V$ and fixing $e_V^{\pm 1}$. -/
def kochmanNormalDataToFun (R : Type*) [CommRing R] {J : Type*} (rankV : J → ℕ) :
    FixedPointTensorRing R J →ₐ[R] NormalDataRing R rankV :=
  let onPoly : ClassifyingPolyRing R J →ₐ[R] NormalDataRing R rankV :=
    MvPolynomial.aeval fun p ↦
      normalVar R rankV p.1 (rankV p.1 + p.2.1) (by have := p.2.2; omega) *
        normalEuler R rankV p.1
  AddMonoidAlgebra.liftNCAlgHom onPoly (laurentBasisMonoidHom _ J) fun _ _ ↦ mul_comm _ _

/-- Inverse $R$-algebra homomorphism $\Xi_\rho^{-1} : \Lambda_R(\rho) \to T_R(J)$ sending
$Y_{V, d} \mapsto X_{V, d - \rho(V)} \cdot e_V^{-1}$ and fixing $e_V^{\pm 1}$. -/
def kochmanNormalDataInvFun (R : Type*) [CommRing R] {J : Type*} (rankV : J → ℕ) :
    NormalDataRing R rankV →ₐ[R] FixedPointTensorRing R J :=
  let onPoly : MvPolynomial (NormalDataVar rankV) R →ₐ[R] FixedPointTensorRing R J :=
    MvPolynomial.aeval fun v ↦
      AddMonoidAlgebra.single (Finsupp.single v.rep 1)
        (MvPolynomial.X (v.rep, (⟨v.deg - rankV v.rep, by have := v.rank_add_one_le; omega⟩ : ℕ+)))
  AddMonoidAlgebra.liftNCAlgHom onPoly (laurentBasisMonoidHom _ J) fun _ _ ↦ mul_comm _ _

/-- **Kochman–Sinha–Hanke–Firsching normal-data algebra isomorphism**
$T_R(J) \simeq_R \Lambda_R(\rho)$. -/
def kochmanNormalDataAlgEquiv (R : Type*) [CommRing R] {J : Type*} (rankV : J → ℕ) :
    FixedPointTensorRing R J ≃ₐ[R] NormalDataRing R rankV := by
  refine AlgEquiv.ofAlgHom (kochmanNormalDataToFun R rankV) (kochmanNormalDataInvFun R rankV) ?_ ?_
  · apply AddMonoidAlgebra.algHom_ext'
    · refine MonoidHom.ext fun α ↦ ?_
      simp [kochmanNormalDataToFun, kochmanNormalDataInvFun, laurentBasisMonoidHom]
    · apply MvPolynomial.algHom_ext
      rintro ⟨V, d, hd⟩
      let md : ℕ+ := ⟨d - rankV V, by omega⟩
      have h_eval1 : kochmanNormalDataInvFun R rankV
          (AddMonoidAlgebra.single 0 (MvPolynomial.X ⟨V, d, hd⟩)) =
          AddMonoidAlgebra.single (Finsupp.single V 1) (MvPolynomial.X (V, md)) := by
        simp [kochmanNormalDataInvFun, laurentBasisMonoidHom, ← AddMonoidAlgebra.one_def, md]
      have hsplit : (AddMonoidAlgebra.single (Finsupp.single V (1 : ℤ))
          (MvPolynomial.X (V, md)) : FixedPointTensorRing R J) =
          AddMonoidAlgebra.single 0 (MvPolynomial.X (V, md)) *
            AddMonoidAlgebra.single (Finsupp.single V 1) 1 := by
        classical rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      simp only [AlgHom.comp_apply, AddMonoidAlgebra.singleZeroAlgHom_apply, AlgHom.id_apply]
      rw [h_eval1, hsplit, map_mul]
      have h_eval2 : kochmanNormalDataToFun R rankV
          (AddMonoidAlgebra.single 0 (MvPolynomial.X (V, md))) =
          normalVar R rankV V (rankV V + md.1) (by have := md.2; omega) *
            normalEuler R rankV V := by
        simp [kochmanNormalDataToFun, laurentBasisMonoidHom, ← AddMonoidAlgebra.one_def]
      have h_einv : kochmanNormalDataToFun R rankV
          (AddMonoidAlgebra.single (Finsupp.single V 1) 1) = normalEulerInv R rankV V := by
        simp [kochmanNormalDataToFun, laurentBasisMonoidHom, normalEulerInv_def]
      rw [h_eval2, h_einv, mul_assoc, normalEuler_mul_normalEulerInv, mul_one]
      have hadd : rankV V + md.1 = d := by change rankV V + (d - rankV V) = d; omega
      dsimp only [normalVar]; congr 2; exact NormalDataVar.ext rfl hadd
  · apply AddMonoidAlgebra.algHom_ext'
    · refine MonoidHom.ext fun α ↦ ?_
      simp [kochmanNormalDataToFun, kochmanNormalDataInvFun, laurentBasisMonoidHom]
    · apply MvPolynomial.algHom_ext
      rintro ⟨V, m⟩
      have hm : 0 < m.1 := m.2
      simp only [AlgHom.comp_apply, AddMonoidAlgebra.singleZeroAlgHom_apply, AlgHom.id_apply]
      have h_eval1 : kochmanNormalDataToFun R rankV
          (AddMonoidAlgebra.single 0 (MvPolynomial.X (V, m))) =
          normalVar R rankV V (rankV V + m.1) (by omega) * normalEuler R rankV V := by
        simp [kochmanNormalDataToFun, laurentBasisMonoidHom, ← AddMonoidAlgebra.one_def]
      rw [h_eval1, map_mul]
      let m' : ℕ+ := ⟨rankV V + m.1 - rankV V, by omega⟩
      have h_eval2 : kochmanNormalDataInvFun R rankV
          (normalVar R rankV V (rankV V + m.1) (by omega)) =
          AddMonoidAlgebra.single (Finsupp.single V 1) (MvPolynomial.X (V, m')) := by
        simp [normalVar_def, kochmanNormalDataInvFun, laurentBasisMonoidHom,
          ← AddMonoidAlgebra.one_def, m']
      have h_e : kochmanNormalDataInvFun R rankV (normalEuler R rankV V) =
          AddMonoidAlgebra.single (Finsupp.single V (-1)) 1 := by
        simp [normalEuler_def, kochmanNormalDataInvFun, laurentBasisMonoidHom]
      rw [h_eval2, h_e]
      classical
      rw [AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add, add_neg_cancel,
        Finsupp.single_zero, mul_one]
      have hm_eq : m' = m := PNat.eq (by change rankV V + m.1 - rankV V = m.1; omega)
      rw [hm_eq]

@[simp, grind =]
theorem kochmanNormalDataAlgEquiv_classifyingGen (R : Type*) [CommRing R] {J : Type*}
    (rankV : J → ℕ) (V : J) (m : ℕ+) :
    kochmanNormalDataAlgEquiv R rankV (AddMonoidAlgebra.single 0 (classifyingGen R V m)) =
      normalVar R rankV V (rankV V + m.1) (by have := m.2; omega) * normalEuler R rankV V := by
  simp [kochmanNormalDataAlgEquiv, kochmanNormalDataToFun, classifyingGen,
    laurentBasisMonoidHom, ← AddMonoidAlgebra.one_def]

@[simp, grind =]
theorem kochmanNormalDataAlgEquiv_laurentSingle (R : Type*) [CommRing R] {J : Type*}
    (rankV : J → ℕ) (α : J →₀ ℤ) :
    kochmanNormalDataAlgEquiv R rankV (AddMonoidAlgebra.single α 1) =
      AddMonoidAlgebra.single α 1 := by
  simp [kochmanNormalDataAlgEquiv, kochmanNormalDataToFun, laurentBasisMonoidHom]

@[simp, grind =]
theorem kochmanNormalDataAlgEquiv_symm_normalVar (R : Type*) [CommRing R] {J : Type*}
    (rankV : J → ℕ) (V : J) (d : ℕ) (hd : rankV V + 1 ≤ d) :
    (kochmanNormalDataAlgEquiv R rankV).symm (normalVar R rankV V d hd) =
      AddMonoidAlgebra.single (Finsupp.single V 1)
        (classifyingGen R V (⟨d - rankV V, by omega⟩ : ℕ+)) := by
  simp [kochmanNormalDataAlgEquiv, kochmanNormalDataInvFun, normalVar_def, classifyingGen,
    laurentBasisMonoidHom, ← AddMonoidAlgebra.one_def]

/-- Weighted integer degree of a monomial $(X^\mu, e^{-\alpha})$ in $T_R(J)$ (`step = 2` for
unitary bordism, `step = 1` for unoriented bordism). -/
@[expose] def fixedPointMonomialDeg {J : Type*} (step : ℤ) (rankV : J → ℕ)
    (μ : (J × ℕ+) →₀ ℕ) (α : J →₀ ℤ) : ℤ :=
  (μ.sum fun p k ↦ (k : ℤ) * (step * p.2.1)) + (α.sum fun V c ↦ c * (step * rankV V))

/-- Weighted integer degree of a monomial $(Y^\nu, e^{-\alpha})$ in $\Lambda_R(\rho)$. -/
@[expose] def normalDataMonomialDeg {J : Type*} (step : ℤ) (rankV : J → ℕ)
    (ν : NormalDataVar rankV →₀ ℕ) (α : J →₀ ℤ) : ℤ :=
  (ν.sum fun v k ↦ (k : ℤ) * (step * v.deg)) + (α.sum fun V c ↦ c * (step * rankV V))

/-- Degree identity $\deg(Y_{V, \rho(V) + m} \cdot e_V) = \deg(X_{V, m})$ matching the Kochman
generator substitution. -/
theorem normalDataMonomialDeg_kochman_step {J : Type*} (step : ℤ) (rankV : J → ℕ)
    (V : J) (m : ℕ+) :
    normalDataMonomialDeg step rankV
      (Finsupp.single ⟨V, rankV V + m.1, by have := m.2; omega⟩ 1)
      (Finsupp.single V (-1)) =
      fixedPointMonomialDeg step rankV (Finsupp.single (V, m) 1) 0 := by
  have h1 : (Finsupp.single (⟨V, rankV V + m.1, by have := m.2; omega⟩ :
      NormalDataVar rankV) (1 : ℕ)).sum (fun v k ↦ (k : ℤ) * (step * (v.deg : ℤ))) =
      1 * (step * ((rankV V + m.1 : ℕ) : ℤ)) :=
    Finsupp.sum_single_index (by simp)
  have h2 : (Finsupp.single V (-1 : ℤ)).sum (fun W c ↦ c * (step * (rankV W : ℤ))) =
      (-1) * (step * (rankV V : ℤ)) :=
    Finsupp.sum_single_index (by simp)
  have h3 : (Finsupp.single (V, m) (1 : ℕ)).sum (fun p k ↦ (k : ℤ) * (step * (p.2.1 : ℤ))) =
      1 * (step * (m.1 : ℤ)) :=
    Finsupp.sum_single_index (by simp)
  simp only [normalDataMonomialDeg, fixedPointMonomialDeg, h1, h2, h3, Finsupp.sum_zero_index,
    add_zero, Nat.cast_add]
  ring

end KochmanIsomorphism

/-! ### 3. Whitney-Sum Hopf Antipode $\nu$ and Normal-Data Involution $\iota$ -/

section WhitneyAntipode

/-- Extended generator $X_{V, n}$ ($1$ at $n = 0$, $X_{V, n}$ for $n \ge 1$) in $B_R(J)$. -/
def classifyingGenOrOne (R : Type*) [CommRing R] {J : Type*} (V : J) : ℕ → ClassifyingPolyRing R J
  | 0 => 1
  | n + 1 => classifyingGen R V (⟨n + 1, Nat.succ_pos n⟩ : ℕ+)

@[simp]
theorem classifyingGenOrOne_zero (R : Type*) [CommRing R] {J : Type*} (V : J) :
    classifyingGenOrOne R V 0 = 1 := by rfl

@[simp]
theorem classifyingGenOrOne_succ (R : Type*) [CommRing R] {J : Type*} (V : J) (n : ℕ) :
    classifyingGenOrOne R V (n + 1) =
      classifyingGen R V (⟨n + 1, Nat.succ_pos n⟩ : ℕ+) := by rfl

/-- Recursive Whitney antipode polynomial sequence $\nu_{V, n} \in B_R(J)$ satisfying
$\sum_{k = 0}^n X_{V, k} \nu_{V, n - k} = \delta_{n, 0}$. -/
def whitneyAntipodeSeq (R : Type*) [CommRing R] {J : Type*} (V : J) : ℕ → ClassifyingPolyRing R J
  | 0 => 1
  | n + 1 =>
    - ∑ i : Fin (n + 1),
        have _hbound : n - i.1 < n + 1 := Nat.lt_succ_of_le (Nat.sub_le n i.1)
        classifyingGen R V (⟨i.1 + 1, Nat.succ_pos i.1⟩ : ℕ+) * whitneyAntipodeSeq R V (n - i.1)

@[simp, grind =]
theorem whitneyAntipodeSeq_zero (R : Type*) [CommRing R] {J : Type*} (V : J) :
    whitneyAntipodeSeq R V 0 = 1 := by rw [whitneyAntipodeSeq]

@[simp, grind =]
theorem whitneyAntipodeSeq_one (R : Type*) [CommRing R] {J : Type*} (V : J) :
    whitneyAntipodeSeq R V 1 = -classifyingGen R V 1 := by
  rw [whitneyAntipodeSeq]; simp

theorem whitneyAntipodeSeq_two (R : Type*) [CommRing R] {J : Type*} (V : J) :
    whitneyAntipodeSeq R V 2 = classifyingGen R V 1 ^ 2 - classifyingGen R V 2 := by
  rw [whitneyAntipodeSeq, Fin.sum_univ_two]
  simp only [Fin.val_zero, Nat.sub_zero, zero_add, Fin.val_one, Nat.sub_self,
    whitneyAntipodeSeq_one, whitneyAntipodeSeq_zero, mul_neg, mul_one]
  change -(-(classifyingGen R V 1 * classifyingGen R V 1) + classifyingGen R V 2) = _
  ring

/-- Right convolution identity $\sum_{k = 0}^n X_{V, k} \nu_{V, n - k} = \delta_{n, 0}$. -/
theorem sum_classGen_mul_whitneyAntipodeSeq (R : Type*) [CommRing R] {J : Type*}
    (V : J) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), classifyingGenOrOne R V k * whitneyAntipodeSeq R V (n - k)) =
      if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, classifyingGenOrOne_zero, one_mul, Nat.add_one_ne_zero, ↓reduceIte]
    have hrest : (∑ k ∈ Finset.range (m + 1),
        classifyingGenOrOne R V (k + 1) * whitneyAntipodeSeq R V (m + 1 - (k + 1))) =
        ∑ i : Fin (m + 1),
          classifyingGen R V (⟨i.1 + 1, Nat.succ_pos i.1⟩ : ℕ+) *
            whitneyAntipodeSeq R V (m - i.1) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [classifyingGenOrOne_succ, Nat.succ_sub_succ]
    rw [hrest, whitneyAntipodeSeq]; abel

/-- Left convolution identity $\sum_{k = 0}^n \nu_{V, k} X_{V, n - k} = \delta_{n, 0}$. -/
theorem sum_whitneyAntipodeSeq_mul_classGen (R : Type*) [CommRing R] {J : Type*}
    (V : J) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), whitneyAntipodeSeq R V k * classifyingGenOrOne R V (n - k)) =
      if n = 0 then 1 else 0 := by
  refine Finset.sum_bij (fun k _ ↦ n - k)
    (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
    (fun a ha b hb h ↦ by
      have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)
    (fun b hb ↦ ⟨n - b, Finset.mem_range.mpr (by have := Finset.mem_range.mp hb; omega),
      by have := Finset.mem_range.mp hb; omega⟩)
    (fun k hk ↦ ?_) |>.trans (sum_classGen_mul_whitneyAntipodeSeq R V n)
  have := Finset.mem_range.mp hk
  rw [show n - (n - k) = k by omega, mul_comm]

/-- The Whitney-sum $H$-space antipode $\nu : B_R(J) \toₐ[R] B_R(J)$ sending
$X_{V, m} \mapsto \nu_{V, m}$. -/
def whitneyAntipode (R : Type*) [CommRing R] (J : Type*) :
    ClassifyingPolyRing R J →ₐ[R] ClassifyingPolyRing R J :=
  MvPolynomial.aeval fun p ↦ whitneyAntipodeSeq R p.1 p.2.1

@[simp, grind =]
theorem whitneyAntipode_classifyingGen (R : Type*) [CommRing R] {J : Type*} (V : J) (m : ℕ+) :
    whitneyAntipode R J (classifyingGen R V m) = whitneyAntipodeSeq R V m.1 := by
  simp [whitneyAntipode, classifyingGen]

private lemma whitneyAntipode_classifyingGenOrOne (R : Type*) [CommRing R] {J : Type*}
    (V : J) (k : ℕ) :
    whitneyAntipode R J (classifyingGenOrOne R V k) = whitneyAntipodeSeq R V k := by
  cases k with
  | zero => simp
  | succ m => simp [classifyingGenOrOne, whitneyAntipode, classifyingGen]

private lemma whitneyAntipode_whitneyAntipodeSeq (R : Type*) [CommRing R] {J : Type*}
    (V : J) : ∀ n : ℕ, whitneyAntipode R J (whitneyAntipodeSeq R V n) =
      classifyingGenOrOne R V n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hconv := congrArg (whitneyAntipode R J) (sum_whitneyAntipodeSeq_mul_classGen R V (m + 1))
      simp only [Nat.add_one_ne_zero, ↓reduceIte, map_zero, map_sum, map_mul,
        whitneyAntipode_classifyingGenOrOne] at hconv
      rw [Finset.sum_range_succ] at hconv
      simp only [Nat.sub_self, whitneyAntipodeSeq_zero, mul_one] at hconv
      have hprev : (∑ x ∈ Finset.range (m + 1),
          whitneyAntipode R J (whitneyAntipodeSeq R V x) * whitneyAntipodeSeq R V (m + 1 - x)) =
          ∑ x ∈ Finset.range (m + 1),
            classifyingGenOrOne R V x * whitneyAntipodeSeq R V (m + 1 - x) :=
        Finset.sum_congr rfl fun x hx ↦ by rw [ih x (Finset.mem_range.mp hx)]
      rw [hprev] at hconv
      have hright := sum_classGen_mul_whitneyAntipodeSeq R V (m + 1)
      simp only [Nat.add_one_ne_zero, ↓reduceIte] at hright
      rw [Finset.sum_range_succ] at hright
      simp only [Nat.sub_self, whitneyAntipodeSeq_zero, mul_one] at hright
      linear_combination hconv - hright

/-- The Whitney antipode $\nu$ is an involution ($\nu(\nu(p)) = p$). -/
theorem whitneyAntipode_involutive (R : Type*) [CommRing R] (J : Type*) :
    Function.Involutive (whitneyAntipode R J) := by
  have hcomp : (whitneyAntipode R J).comp (whitneyAntipode R J) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    rintro ⟨V, m⟩
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    change whitneyAntipode R J (whitneyAntipode R J (classifyingGen R V m)) = _
    rw [whitneyAntipode_classifyingGen]
    have hm : ∃ k : ℕ, m = (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) :=
      ⟨m.1 - 1, PNat.eq (by have hpos : 0 < m.1 := m.2; change m.1 = m.1 - 1 + 1; omega)⟩
    rcases hm with ⟨k, rfl⟩
    exact whitneyAntipode_whitneyAntipodeSeq R V (k + 1)
  exact fun p ↦ DFunLike.congr_fun hcomp p

/-- Bundled $R$-algebra involution $\nu : B_R(J) \simeq_R B_R(J)$. -/
def whitneyAntipodeAlgEquiv (R : Type*) [CommRing R] (J : Type*) :
    ClassifyingPolyRing R J ≃ₐ[R] ClassifyingPolyRing R J :=
  AlgEquiv.ofAlgHom (whitneyAntipode R J) (whitneyAntipode R J)
    (AlgHom.ext (whitneyAntipode_involutive R J))
    (AlgHom.ext (whitneyAntipode_involutive R J))

/-- Coefficientwise extension $\widetilde{\nu} = \nu \otimes \mathrm{id}$ on $T_R(J)$. -/
def tensorWhitneyAntipode (R : Type*) [CommRing R] (J : Type*) :
    FixedPointTensorRing R J ≃ₐ[R] FixedPointTensorRing R J :=
  AddMonoidAlgebra.mapAlgEquiv R (J →₀ ℤ) (whitneyAntipodeAlgEquiv R J)

@[simp]
theorem tensorWhitneyAntipode_single (R : Type*) [CommRing R] {J : Type*}
    (α : J →₀ ℤ) (p : ClassifyingPolyRing R J) :
    tensorWhitneyAntipode R J (AddMonoidAlgebra.single α p) =
      AddMonoidAlgebra.single α (whitneyAntipode R J p) := by
  change AddMonoidAlgebra.mapAlgHom (J →₀ ℤ) (whitneyAntipodeAlgEquiv R J).toAlgHom _ = _
  rw [AddMonoidAlgebra.mapAlgHom_single]; rfl

/-- The normal-data involution $\iota : \Lambda_R(\rho) \simeq_R \Lambda_R(\rho)$ transported from
$\nu \otimes \mathrm{id}$ along $\Xi_\rho$. -/
def normalDataInvolution (R : Type*) [CommRing R] {J : Type*} (rankV : J → ℕ) :
    NormalDataRing R rankV ≃ₐ[R] NormalDataRing R rankV :=
  (kochmanNormalDataAlgEquiv R rankV).symm.trans
    ((tensorWhitneyAntipode R J).trans (kochmanNormalDataAlgEquiv R rankV))

/-- Commutativity of $\iota \circ \Xi_\rho = \Xi_\rho \circ \widetilde{\nu}$. -/
@[simp, grind =]
theorem normalDataInvolution_kochman (R : Type*) [CommRing R] {J : Type*} (rankV : J → ℕ)
    (x : FixedPointTensorRing R J) :
    normalDataInvolution R rankV (kochmanNormalDataAlgEquiv R rankV x) =
      kochmanNormalDataAlgEquiv R rankV (tensorWhitneyAntipode R J x) := by
  simp [normalDataInvolution]

/-- $\iota$ has order dividing $2$ ($\iota(\iota(z)) = z$). -/
@[simp]
theorem normalDataInvolution_involutive (R : Type*) [CommRing R] {J : Type*} (rankV : J → ℕ)
    (z : NormalDataRing R rankV) :
    normalDataInvolution R rankV (normalDataInvolution R rankV z) = z := by
  simp only [normalDataInvolution, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply]
  have hinv : tensorWhitneyAntipode R J
      (tensorWhitneyAntipode R J ((kochmanNormalDataAlgEquiv R rankV).symm z)) =
      (kochmanNormalDataAlgEquiv R rankV).symm z := by
    apply AddMonoidAlgebra.coeff_injective
    refine Finsupp.ext fun α ↦ ?_
    exact whitneyAntipode_involutive R J _
  rw [hinv, AlgEquiv.apply_symm_apply]

/-- $\iota(e_V) = e_V$ for every $V \in J$. -/
@[simp, grind =]
theorem normalDataInvolution_normalEuler (R : Type*) [CommRing R] {J : Type*}
    (rankV : J → ℕ) (V : J) :
    normalDataInvolution R rankV (normalEuler R rankV V) = normalEuler R rankV V := by
  rw [normalEuler_def, ← kochmanNormalDataAlgEquiv_laurentSingle R rankV,
    normalDataInvolution_kochman, tensorWhitneyAntipode_single, map_one]

/-- $\iota(e_V^{-1}) = e_V^{-1}$ for every $V \in J$. -/
@[simp, grind =]
theorem normalDataInvolution_normalEulerInv (R : Type*) [CommRing R] {J : Type*}
    (rankV : J → ℕ) (V : J) :
    normalDataInvolution R rankV (normalEulerInv R rankV V) = normalEulerInv R rankV V := by
  rw [normalEulerInv_def, ← kochmanNormalDataAlgEquiv_laurentSingle R rankV,
    normalDataInvolution_kochman, tensorWhitneyAntipode_single, map_one]

/-- $\iota(Y_{V, \rho(V) + 1}) = -Y_{V, \rho(V) + 1}$. -/
@[simp, grind =]
theorem normalDataInvolution_normalVar_one (R : Type*) [CommRing R] {J : Type*}
    (rankV : J → ℕ) (V : J) :
    normalDataInvolution R rankV (normalVar R rankV V (rankV V + 1) (le_refl _)) =
      -normalVar R rankV V (rankV V + 1) (le_refl _) := by
  simp only [normalDataInvolution, AlgEquiv.trans_apply, kochmanNormalDataAlgEquiv_symm_normalVar,
    tensorWhitneyAntipode_single]
  have h1 : (⟨rankV V + 1 - rankV V, by omega⟩ : ℕ+) = (1 : ℕ+) :=
    PNat.eq (by change rankV V + 1 - rankV V = 1; omega)
  rw [h1, whitneyAntipode_classifyingGen]
  change kochmanNormalDataAlgEquiv R rankV
    (AddMonoidAlgebra.single (Finsupp.single V 1) (whitneyAntipodeSeq R V 1)) = _
  rw [whitneyAntipodeSeq_one, AddMonoidAlgebra.single_neg, map_neg]
  have hsplit : (AddMonoidAlgebra.single (Finsupp.single V (1 : ℤ))
      (classifyingGen R V 1) : FixedPointTensorRing R J) =
      AddMonoidAlgebra.single 0 (classifyingGen R V 1) *
        AddMonoidAlgebra.single (Finsupp.single V 1) 1 := by
    classical rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rw [hsplit, map_mul, kochmanNormalDataAlgEquiv_classifyingGen,
    kochmanNormalDataAlgEquiv_laurentSingle, ← normalEulerInv_def, mul_assoc,
    normalEuler_mul_normalEulerInv, mul_one]
  rfl

/-- $\iota(Y_{V, \rho(V) + 2}) = Y_{V, \rho(V) + 1}^2 e_V - Y_{V, \rho(V) + 2}$. -/
theorem normalDataInvolution_normalVar_two (R : Type*) [CommRing R] {J : Type*}
    (rankV : J → ℕ) (V : J) :
    normalDataInvolution R rankV (normalVar R rankV V (rankV V + 2) (by omega)) =
      normalVar R rankV V (rankV V + 1) (le_refl _) ^ 2 * normalEuler R rankV V -
        normalVar R rankV V (rankV V + 2) (by omega) := by
  simp only [normalDataInvolution, AlgEquiv.trans_apply, kochmanNormalDataAlgEquiv_symm_normalVar,
    tensorWhitneyAntipode_single]
  have h2 : (⟨rankV V + 2 - rankV V, by omega⟩ : ℕ+) = (2 : ℕ+) :=
    PNat.eq (by change rankV V + 2 - rankV V = 2; omega)
  rw [h2, whitneyAntipode_classifyingGen]
  change kochmanNormalDataAlgEquiv R rankV
    (AddMonoidAlgebra.single (Finsupp.single V 1) (whitneyAntipodeSeq R V 2)) = _
  rw [whitneyAntipodeSeq_two]
  have hsplit : (AddMonoidAlgebra.single (Finsupp.single V (1 : ℤ))
      (classifyingGen R V 1 ^ 2 - classifyingGen R V 2) : FixedPointTensorRing R J) =
      (AddMonoidAlgebra.single 0 (classifyingGen R V 1) ^ 2 -
        AddMonoidAlgebra.single 0 (classifyingGen R V 2)) *
        AddMonoidAlgebra.single (Finsupp.single V 1) 1 := by
    classical
    rw [sq (AddMonoidAlgebra.single 0 _), AddMonoidAlgebra.single_mul_single, add_zero,
      ← sq (classifyingGen R V 1), sub_mul, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, zero_add, mul_one, mul_one,
      AddMonoidAlgebra.single_sub]
  rw [hsplit, map_mul, map_sub, map_pow, kochmanNormalDataAlgEquiv_classifyingGen,
    kochmanNormalDataAlgEquiv_classifyingGen, kochmanNormalDataAlgEquiv_laurentSingle,
    ← normalEulerInv_def]
  have hring : ((normalVar R rankV V (rankV V + (1 : ℕ+).1)
      (by change rankV V + 1 ≤ rankV V + 1; omega) * normalEuler R rankV V) ^ 2 -
      normalVar R rankV V (rankV V + (2 : ℕ+).1)
        (by change rankV V + 1 ≤ rankV V + 2; omega) * normalEuler R rankV V) *
      normalEulerInv R rankV V =
      normalVar R rankV V (rankV V + 1) (le_refl _) ^ 2 *
        (normalEuler R rankV V * (normalEuler R rankV V * normalEulerInv R rankV V)) -
        normalVar R rankV V (rankV V + 2) (by omega) *
          (normalEuler R rankV V * normalEulerInv R rankV V) := by
    change ((normalVar R rankV V (rankV V + 1) (le_refl _) * normalEuler R rankV V) ^ 2 -
      normalVar R rankV V (rankV V + 2) (by omega) * normalEuler R rankV V) *
      normalEulerInv R rankV V = _
    ring
  rw [hring, normalEuler_mul_normalEulerInv, mul_one, mul_one]

/-- Over any nontrivial ring $R$ (including characteristic $2$) and nonempty $J$,
$\iota \neq \mathrm{id}$. -/
theorem normalDataInvolution_ne_refl (R : Type*) [CommRing R] [Nontrivial R] {J : Type*}
    [Nonempty J] (rankV : J → ℕ) :
    normalDataInvolution R rankV ≠ AlgEquiv.refl := by
  obtain ⟨V⟩ := ‹Nonempty J›
  intro heq
  have hval := congrArg (fun f : NormalDataRing R rankV ≃ₐ[R] NormalDataRing R rankV ↦
    (f (normalVar R rankV V (rankV V + 2) (by omega))).coeff (Finsupp.single V (-1))) heq
  simp only [AlgEquiv.coe_refl, id_eq] at hval
  rw [normalDataInvolution_normalVar_two] at hval
  classical
  have hne0 : Finsupp.single V (-1 : ℤ) ≠ 0 := Finsupp.single_ne_zero.mpr (by decide)
  have hrhs : (normalVar R rankV V (rankV V + 2) (by omega)).coeff (Finsupp.single V (-1)) = 0 := by
    simp [normalVar_def, AddMonoidAlgebra.coeff_single]
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, hrhs, sub_zero, normalVar_def,
    normalEuler_def, sq, AddMonoidAlgebra.single_mul_single, add_zero,
    AddMonoidAlgebra.single_mul_single, zero_add, mul_one, ← sq, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at hval
  have hev := congrArg (MvPolynomial.eval fun _ ↦ (1 : R)) hval
  simp only [map_pow, MvPolynomial.eval_X, one_pow, map_zero] at hev
  exact one_ne_zero hev

end WhitneyAntipode

/-! ### 4. The Geometric Cone $\Gamma_R(\rho)$ and Grassmannian Rank-Bound Theorem -/

section GeometricCone

/-- The geometric cone $\Gamma_R(\rho) = R[e_V^{-1}, Y_{V, d}]$. -/
abbrev GeometricConeRing (R : Type*) [CommSemiring R] {J : Type*} (rankV : J → ℕ) : Type _ :=
  AddMonoidAlgebra (MvPolynomial (NormalDataVar rankV) R) (J →₀ ℕ)

/-- Canonical inclusion homomorphism $(J \to_0 \mathbb{N}) \to_+ (J \to_0 \mathbb{Z})$. -/
@[expose] def natToIntFinsuppHom (J : Type*) : (J →₀ ℕ) →+ (J →₀ ℤ) :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)

theorem natToIntFinsuppHom_injective (J : Type*) :
    Function.Injective (natToIntFinsuppHom J) := by
  intro a b h
  ext V
  exact Nat.cast_injective (DFunLike.congr_fun h V)

/-- Canonical $R$-algebra inclusion $\mathrm{incl} : \Gamma_R(\rho) \to \Lambda_R(\rho)$. -/
@[expose] def geometricConeIncl (R : Type*) [CommSemiring R] {J : Type*} (rankV : J → ℕ) :
    GeometricConeRing R rankV →ₐ[R] NormalDataRing R rankV :=
  AddMonoidAlgebra.mapDomainAlgHom R (MvPolynomial (NormalDataVar rankV) R) (natToIntFinsuppHom J)

/-- `geometricConeIncl` is injective. -/
theorem injective_geometricConeIncl (R : Type*) [CommSemiring R] {J : Type*} (rankV : J → ℕ) :
    Function.Injective (geometricConeIncl R rankV) :=
  AddMonoidAlgebra.mapDomain_injective (natToIntFinsuppHom_injective J)

/-- Support characterization of the geometric cone: $z \in \mathrm{im}(\mathrm{incl})$ iff every
Laurent exponent $\alpha \in \mathrm{supp}(z)$ is componentwise nonnegative. -/
theorem mem_range_geometricConeIncl_iff {R : Type*} [CommSemiring R] {J : Type*}
    {rankV : J → ℕ} (z : NormalDataRing R rankV) :
    z ∈ Set.range (geometricConeIncl R rankV) ↔
      ∀ α ∈ z.coeff.support, ∀ V : J, 0 ≤ α V := by
  classical
  constructor
  · rintro ⟨w, rfl⟩ α hα V
    have hcoeff : (geometricConeIncl R rankV w).coeff =
        Finsupp.mapDomain (natToIntFinsuppHom J) w.coeff := rfl
    rw [hcoeff] at hα
    rcases Finset.mem_image.mp (Finsupp.mapDomain_support hα) with ⟨β, _, rfl⟩
    exact Nat.cast_nonneg (β V)
  · intro hnonneg
    let liftExp : (J →₀ ℤ) → (J →₀ ℕ) := fun α ↦ α.mapRange Int.toNat rfl
    refine ⟨z.coeff.support.sum fun α ↦ AddMonoidAlgebra.single (liftExp α) (z.coeff α), ?_⟩
    have hmd_sum : ∀ (s : Finset (J →₀ ℤ))
        (f : (J →₀ ℤ) → (J →₀ ℕ) →₀ MvPolynomial (NormalDataVar rankV) R),
        Finsupp.mapDomain (natToIntFinsuppHom J) (∑ a ∈ s, f a) =
          ∑ a ∈ s, Finsupp.mapDomain (natToIntFinsuppHom J) (f a) :=
      fun s f ↦ Finset.induction_on s Finsupp.mapDomain_zero fun _ _ ha ih ↦ by
        rw [Finset.sum_insert ha, Finsupp.mapDomain_add, ih, Finset.sum_insert ha]
    apply AddMonoidAlgebra.coeff_injective
    change Finsupp.mapDomain (natToIntFinsuppHom J) _ = z.coeff
    rw [AddMonoidAlgebra.coeff_sum, hmd_sum]
    conv_rhs => rw [← Finsupp.sum_single z.coeff]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.mapDomain_single]
    congr 1; ext V
    exact Int.toNat_of_nonneg (hnonneg α hα V)

/-- Negative witness: $\iota(Y_{V, \rho(V) + 2})$ lies outside the geometric cone whenever $R$ is
nontrivial (even in characteristic $2$). -/
theorem normalDataInvolution_normalVar_two_notMem_range_geometricConeIncl (R : Type*) [CommRing R]
    [Nontrivial R] {J : Type*} (rankV : J → ℕ) (V : J) :
    normalDataInvolution R rankV (normalVar R rankV V (rankV V + 2) (by omega)) ∉
      Set.range (geometricConeIncl R rankV) := by
  rw [mem_range_geometricConeIncl_iff]
  push Not
  classical
  refine ⟨Finsupp.single V (-1), ?_, V, by simp⟩
  rw [Finsupp.mem_support_iff, normalDataInvolution_normalVar_two]
  have hrhs : (normalVar R rankV V (rankV V + 2) (by omega)).coeff (Finsupp.single V (-1)) = 0 := by
    simp [normalVar_def, AddMonoidAlgebra.coeff_single]
  rw [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, hrhs, sub_zero, normalVar_def,
    normalEuler_def, sq, AddMonoidAlgebra.single_mul_single, add_zero,
    AddMonoidAlgebra.single_mul_single, zero_add, mul_one, ← sq, AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same]
  intro h0
  have hev := congrArg (MvPolynomial.eval fun _ ↦ (1 : R)) h0
  simp only [map_pow, MvPolynomial.eval_X, one_pow, map_zero] at hev
  exact one_ne_zero hev

/-- Number of $V$-factors in a classifying-space monomial $\mu : (J \times \mathbb{N}_+) \to_0
\mathbb{N}$. -/
@[expose] def vFactorCount {J : Type*} [DecidableEq J] (μ : (J × ℕ+) →₀ ℕ) (V : J) : ℕ :=
  (μ.support.filter fun p ↦ p.1 = V).sum fun p ↦ μ p

/-- A classifying polynomial $b \in B_R(J)$ **has factor degree bounded by $r$** if every monomial
in the support of $b$ contains at most $r(V)$ factors in the $V$-variables for every $V \in J$. -/
def HasFactorDegreeLE {R J : Type*} [CommSemiring R] (r : J →₀ ℕ) (b : ClassifyingPolyRing R J) :
    Prop :=
  ∀ μ ∈ b.support, ∀ V : J,
    (let dec : DecidableEq J := Classical.decEq J; @vFactorCount J dec μ V) ≤ r V

@[grind =]
theorem hasFactorDegreeLE_iff {R J : Type*} [CommSemiring R] (r : J →₀ ℕ)
    (b : ClassifyingPolyRing R J) :
    HasFactorDegreeLE r b ↔
      ∀ μ ∈ b.support, ∀ V : J,
        (let dec : DecidableEq J := Classical.decEq J; @vFactorCount J dec μ V) ≤ r V := Iff.rfl

private def shiftMonomial {J : Type*} (rankV : J → ℕ) (μ : (J × ℕ+) →₀ ℕ) :
    NormalDataVar rankV →₀ ℕ :=
  μ.mapDomain fun p ↦ ⟨p.1, rankV p.1 + p.2.1, by have := p.2.2; omega⟩

private lemma shiftMonomial_injective {J : Type*} (rankV : J → ℕ) :
    Function.Injective (shiftMonomial rankV) := by
  refine Finsupp.mapDomain_injective ?_
  rintro ⟨V₁, m₁⟩ ⟨V₂, m₂⟩ h
  have hV : V₁ = V₂ := congrArg NormalDataVar.rep h
  subst hV
  have hd : rankV V₁ + m₁.1 = rankV V₁ + m₂.1 := congrArg NormalDataVar.deg h
  exact Prod.ext rfl (PNat.eq (Nat.add_left_cancel hd))

private def factorCountFinsupp {J : Type*} (μ : (J × ℕ+) →₀ ℕ) : J →₀ ℕ :=
  μ.mapDomain Prod.fst

private lemma finsupp_sum_apply {ι α β : Type*} [AddCommMonoid β] (s : Finset ι)
    (f : ι → α →₀ β) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finsupp.coe_add, Pi.add_apply, ih,
      Finset.sum_insert hx]

private lemma factorCountFinsupp_apply {J : Type*} [DecidableEq J] (μ : (J × ℕ+) →₀ ℕ) (V : J) :
    factorCountFinsupp μ V = vFactorCount μ V := by
  change (μ.sum fun p k ↦ Finsupp.single p.1 k) V = _
  rw [Finsupp.sum, finsupp_sum_apply, vFactorCount, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : p.1 = V <;> simp [hp]

private lemma kochman_monomial_eq (R : Type*) [CommRing R] {J : Type*} (rankV : J → ℕ)
    (c : R) (μ : (J × ℕ+) →₀ ℕ) (α : J →₀ ℤ) :
    kochmanNormalDataAlgEquiv R rankV (AddMonoidAlgebra.single α (MvPolynomial.monomial μ c)) =
      AddMonoidAlgebra.single (α - natToIntFinsuppHom J (factorCountFinsupp μ))
        (MvPolynomial.monomial (shiftMonomial rankV μ) c) := by
  classical
  have hpow : ∀ (V : J) (m : ℕ+) (j : ℕ),
      AddMonoidAlgebra.single (0 : J →₀ ℤ)
        (MvPolynomial.monomial (Finsupp.single (V, m) j) (1 : R)) =
        (AddMonoidAlgebra.single 0 (classifyingGen R V m : ClassifyingPolyRing R J)) ^ j := by
    intro V m j
    induction j with
    | zero => simp; rfl
    | succ j ihj =>
      symm
      rw [pow_succ, ← ihj, classifyingGen, AddMonoidAlgebra.single_mul_single, zero_add,
        ← MvPolynomial.X_pow_eq_monomial, ← pow_succ, MvPolynomial.X_pow_eq_monomial]
  have hunit : ∀ ν : (J × ℕ+) →₀ ℕ,
      kochmanNormalDataAlgEquiv R rankV (AddMonoidAlgebra.single 0 (MvPolynomial.monomial ν 1)) =
        AddMonoidAlgebra.single (-natToIntFinsuppHom J (factorCountFinsupp ν))
          (MvPolynomial.monomial (shiftMonomial rankV ν) 1) := by
    intro ν
    induction ν using Finsupp.induction with
    | zero =>
      simp only [MvPolynomial.monomial_zero', factorCountFinsupp, shiftMonomial,
        Finsupp.mapDomain_zero, map_zero, neg_zero]
      exact map_one (kochmanNormalDataAlgEquiv R rankV)
    | single_add p k ν hp _hk ih =>
      rcases p with ⟨V, m⟩
      have hm := m.2
      rw [← mul_one (1 : R), ← MvPolynomial.monomial_mul_monomial,
        ← zero_add (0 : J →₀ ℤ), ← AddMonoidAlgebra.single_mul_single, map_mul, ih,
        mul_one (1 : R), hpow V m k, map_pow, kochmanNormalDataAlgEquiv_classifyingGen, mul_pow]
      have hnpow : ∀ j : ℕ,
          normalVar R rankV V (rankV V + m.1) (by omega) ^ j =
            AddMonoidAlgebra.single 0 (MvPolynomial.monomial
              (Finsupp.single ⟨V, rankV V + m.1, by omega⟩ j) 1) := by
        intro j; induction j with
        | zero => simp; rfl
        | succ j ihj =>
          rw [pow_succ, ihj, normalVar_def, AddMonoidAlgebra.single_mul_single, zero_add,
            ← MvPolynomial.X_pow_eq_monomial, ← pow_succ, MvPolynomial.X_pow_eq_monomial]
      have hepow : ∀ j : ℕ,
          normalEuler R rankV V ^ j =
            AddMonoidAlgebra.single (Finsupp.single V (-(j : ℤ))) (1 : MvPolynomial _ R) := by
        intro j; induction j with
        | zero => simp; rfl
        | succ j ihj =>
          rw [pow_succ, ihj, normalEuler_def, AddMonoidAlgebra.single_mul_single, mul_one,
            ← Finsupp.single_add]
          congr 2; push_cast; ring
      rw [hnpow, hepow, AddMonoidAlgebra.single_mul_single, zero_add, mul_one,
        AddMonoidAlgebra.single_mul_single, MvPolynomial.monomial_mul_monomial, mul_one]
      congr 1
      · simp only [factorCountFinsupp, Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add,
          neg_add_rev]
        ext W; simp [natToIntFinsuppHom, Finsupp.mapRange_apply, add_comm]
      · simp [shiftMonomial, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  have hfull : AddMonoidAlgebra.single α (MvPolynomial.monomial μ c) =
      c • (AddMonoidAlgebra.single 0 (MvPolynomial.monomial μ (1 : R)) *
        AddMonoidAlgebra.single α 1) := by
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one, Algebra.smul_def]
    change AddMonoidAlgebra.single α (MvPolynomial.monomial μ c) =
      AddMonoidAlgebra.single 0 (MvPolynomial.C c) *
        AddMonoidAlgebra.single α (MvPolynomial.monomial μ 1)
    rw [AddMonoidAlgebra.single_mul_single, zero_add, MvPolynomial.C_mul_monomial, mul_one]
  rw [hfull, map_smul, map_mul, hunit, kochmanNormalDataAlgEquiv_laurentSingle,
    AddMonoidAlgebra.single_mul_single, mul_one, Algebra.smul_def]
  change AddMonoidAlgebra.single 0 (MvPolynomial.C c) * _ = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, MvPolynomial.C_mul_monomial, mul_one]
  congr 2; abel

/-- **Exact Grassmannian factor-degree criterion**: $\Xi_\rho(b \cdot e^{-r})$ belongs to the
geometric cone $\Gamma_R(\rho)$ if and only if $b$ has factor degree bounded by $r$. -/
theorem kochman_mem_range_geometricConeIncl_iff {R : Type*} [CommRing R] {J : Type*}
    (rankV : J → ℕ) (r : J →₀ ℕ) (b : ClassifyingPolyRing R J) :
    kochmanNormalDataAlgEquiv R rankV (AddMonoidAlgebra.single (natToIntFinsuppHom J r) b) ∈
      Set.range (geometricConeIncl R rankV) ↔ HasFactorDegreeLE r b := by
  classical
  let z := kochmanNormalDataAlgEquiv R rankV (AddMonoidAlgebra.single (natToIntFinsuppHom J r) b)
  have hb_sum : b = b.support.sum fun μ ↦ MvPolynomial.monomial μ (b.coeff μ) := b.as_sum
  have hz_sum : z = b.support.sum fun μ ↦
      AddMonoidAlgebra.single (natToIntFinsuppHom J r - natToIntFinsuppHom J (factorCountFinsupp μ))
        (MvPolynomial.monomial (shiftMonomial rankV μ) (b.coeff μ)) := by
    dsimp [z]
    have hls : AddMonoidAlgebra.single (natToIntFinsuppHom J r) b =
        b.support.sum fun μ ↦ AddMonoidAlgebra.single (natToIntFinsuppHom J r)
          (MvPolynomial.monomial μ (b.coeff μ)) := by
      conv_lhs => rw [hb_sum]
      exact map_sum (AddMonoidAlgebra.lsingle (R := ℤ) (natToIntFinsuppHom J r)) _ _
    rw [hls, map_sum]
    exact Finset.sum_congr rfl fun μ _ ↦ kochman_monomial_eq R rankV (b.coeff μ) μ _
  have hcoeff_iff : ∀ α : J →₀ ℤ, ∀ μ : (J × ℕ+) →₀ ℕ,
      (z.coeff α).coeff (shiftMonomial rankV μ) =
        if natToIntFinsuppHom J r - natToIntFinsuppHom J (factorCountFinsupp μ) = α
        then b.coeff μ else 0 := by
    intro α μ
    rw [hz_sum, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply, MvPolynomial.coeff_sum]
    by_cases hμ : μ ∈ b.support
    · rw [Finset.sum_eq_single μ]
      · rw [AddMonoidAlgebra.coeff_single]
        by_cases hα : natToIntFinsuppHom J r - natToIntFinsuppHom J (factorCountFinsupp μ) = α
        · subst hα; simp
        · simp [hα]
      · intro ν _ hνμ
        rw [AddMonoidAlgebra.coeff_single]
        have hsh_ne : shiftMonomial rankV ν ≠ shiftMonomial rankV μ :=
          fun h ↦ hνμ (shiftMonomial_injective rankV h)
        by_cases hα : natToIntFinsuppHom J r - natToIntFinsuppHom J (factorCountFinsupp ν) = α
        · subst hα; simp [MvPolynomial.coeff_monomial, hsh_ne]
        · simp [hα]
      · intro hnot; exact False.elim (hnot hμ)
    · have hc0 : b.coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hμ
      rw [hc0, ite_self]
      refine Finset.sum_eq_zero fun ν hν ↦ ?_
      rw [AddMonoidAlgebra.coeff_single]
      have hνμ : ν ≠ μ := fun h ↦ hμ (h ▸ hν)
      have hsh_ne : shiftMonomial rankV ν ≠ shiftMonomial rankV μ :=
        fun h ↦ hνμ (shiftMonomial_injective rankV h)
      by_cases hα : natToIntFinsuppHom J r - natToIntFinsuppHom J (factorCountFinsupp ν) = α
      · subst hα; simp [MvPolynomial.coeff_monomial, hsh_ne]
      · simp [hα]
  rw [mem_range_geometricConeIncl_iff, hasFactorDegreeLE_iff]
  constructor
  · intro hcone μ hμ V
    let α := natToIntFinsuppHom J r - natToIntFinsuppHom J (factorCountFinsupp μ)
    have hα_supp : α ∈ z.coeff.support := by
      rw [Finsupp.mem_support_iff]
      intro hz0
      have hc := hcoeff_iff α μ
      rw [hz0, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
        ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)] at hc
      exact (MvPolynomial.mem_support_iff.mp hμ) hc.symm
    have h0le : 0 ≤ α V := hcone α hα_supp V
    have hval : α V = (r V : ℤ) - (vFactorCount μ V : ℤ) := by
      simp [α, natToIntFinsuppHom, factorCountFinsupp_apply]
    have hdec : (let dec : DecidableEq J := Classical.decEq J; @vFactorCount J dec μ V) =
        vFactorCount μ V := by congr
    rw [hdec]; omega
  · intro hdeg α hα V
    rw [Finsupp.mem_support_iff] at hα
    have hex : ∃ μ ∈ b.support,
        natToIntFinsuppHom J r - natToIntFinsuppHom J (factorCountFinsupp μ) = α := by
      by_contra hnone
      push Not at hnone
      apply hα
      change z.coeff α = 0
      rw [hz_sum, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
      refine Finset.sum_eq_zero fun μ hμ ↦ ?_
      simp [AddMonoidAlgebra.coeff_single, (hnone μ hμ).symm]
    rcases hex with ⟨μ, hμ, rfl⟩
    have hle : vFactorCount μ V ≤ r V := by
      have hdec : (let dec : DecidableEq J := Classical.decEq J; @vFactorCount J dec μ V) =
          vFactorCount μ V := by congr
      simpa [hdec] using hdeg μ hμ V
    change 0 ≤ (r V : ℤ) - (factorCountFinsupp μ V : ℤ)
    rw [factorCountFinsupp_apply]; omega

/-- Sufficient-direction corollary for Grassmannian normal-bundle components. -/
theorem mem_range_geometricConeIncl_of_hasFactorDegreeLE {R : Type*} [CommRing R] {J : Type*}
    (rankV : J → ℕ) {r : J →₀ ℕ} {b : ClassifyingPolyRing R J} (hb : HasFactorDegreeLE r b) :
    kochmanNormalDataAlgEquiv R rankV (AddMonoidAlgebra.single (natToIntFinsuppHom J r) b) ∈
      Set.range (geometricConeIncl R rankV) :=
  (kochman_mem_range_geometricConeIncl_iff rankV r b).mpr hb

/-- Canonical fixed-point normal-data element $Y_{V, d} + e_{V^*}^{-d} \in \Gamma_R(\rho)$ of the
projective bundle $\mathbb{P}(\mathbb{K}^d \oplus V)$ for a rank-$1$ representation $V$ with
conjugate $V^*$ ($d \ge 1$, setting $Y_{V, 1} = e_V^{-1}$). -/
def projectiveBundleConeElem (R : Type*) [CommRing R] {J : Type*} (rankV : J → ℕ)
    (V Vstar : J) (hV : rankV V = 1) (d : ℕ) (_hd : 1 ≤ d) :
    GeometricConeRing R rankV :=
  (if h2 : 2 ≤ d then
      AddMonoidAlgebra.single 0 (MvPolynomial.X ⟨V, d, by omega⟩)
    else
      AddMonoidAlgebra.single (Finsupp.single V 1) 1) +
    AddMonoidAlgebra.single (Finsupp.single Vstar d) 1

@[simp, grind =]
theorem geometricConeIncl_projectiveBundleConeElem_of_two_le (R : Type*) [CommRing R] {J : Type*}
    (rankV : J → ℕ) (V Vstar : J) (hV : rankV V = 1) (d : ℕ) (hd : 2 ≤ d) :
    geometricConeIncl R rankV
      (projectiveBundleConeElem R rankV V Vstar hV d (by omega)) =
      normalVar R rankV V d (by omega) + normalEulerInv R rankV Vstar ^ d := by
  classical
  simp only [projectiveBundleConeElem, hd, ↓reduceDIte, map_add]
  have hmap : ∀ (m : J →₀ ℕ) (p : MvPolynomial (NormalDataVar rankV) R),
      geometricConeIncl R rankV (AddMonoidAlgebra.single m p) =
        AddMonoidAlgebra.single (natToIntFinsuppHom J m) p := by
    intro m p
    change AddMonoidAlgebra.mapDomain (natToIntFinsuppHom J) (AddMonoidAlgebra.single m p) = _
    exact AddMonoidAlgebra.mapDomain_single
  rw [hmap, hmap]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [map_zero, normalVar_def]
  · have hepow : ∀ k : ℕ,
        normalEulerInv R rankV Vstar ^ k =
          AddMonoidAlgebra.single (Finsupp.single Vstar (k : ℤ)) 1 := by
      intro k; induction k with
      | zero => simp; rfl
      | succ k ih =>
        rw [pow_succ, ih, normalEulerInv_def, AddMonoidAlgebra.single_mul_single, mul_one,
          ← Finsupp.single_add]
        congr 2
    have h2 : natToIntFinsuppHom J (Finsupp.single Vstar d) = Finsupp.single Vstar (d : ℤ) := by
      refine Finsupp.ext fun W ↦ ?_
      by_cases hW : W = Vstar <;> simp [hW, natToIntFinsuppHom]
    rw [hepow, h2]

@[simp, grind =]
theorem geometricConeIncl_projectiveBundleConeElem_one (R : Type*) [CommRing R] {J : Type*}
    (rankV : J → ℕ) (V Vstar : J) (hV : rankV V = 1) :
    geometricConeIncl R rankV (projectiveBundleConeElem R rankV V Vstar hV 1 (le_refl 1)) =
      normalEulerInv R rankV V + normalEulerInv R rankV Vstar := by
  classical
  simp only [projectiveBundleConeElem, show ¬ (2 ≤ 1) by omega, ↓reduceDIte, map_add,
    normalEulerInv_def]
  have hmap : ∀ (m : J →₀ ℕ) (p : MvPolynomial (NormalDataVar rankV) R),
      geometricConeIncl R rankV (AddMonoidAlgebra.single m p) =
        AddMonoidAlgebra.single (natToIntFinsuppHom J m) p := by
    intro m p
    change AddMonoidAlgebra.mapDomain (natToIntFinsuppHom J) (AddMonoidAlgebra.single m p) = _
    exact AddMonoidAlgebra.mapDomain_single
  rw [hmap, hmap]
  have h1 : natToIntFinsuppHom J (Finsupp.single V 1) = Finsupp.single V 1 := by
    refine Finsupp.ext fun W ↦ ?_
    by_cases hW : W = V <;> simp [hW, natToIntFinsuppHom]
  have h2 : natToIntFinsuppHom J (Finsupp.single Vstar 1) = Finsupp.single Vstar 1 := by
    refine Finsupp.ext fun W ↦ ?_
    by_cases hW : W = Vstar <;> simp [hW, natToIntFinsuppHom]
  rw [h1, h2]

end GeometricCone

end PaperLib.AlgebraicTopology

end

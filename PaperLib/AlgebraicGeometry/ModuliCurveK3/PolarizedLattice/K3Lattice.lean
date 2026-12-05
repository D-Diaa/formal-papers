module

public import PaperLib.AlgebraicGeometry.K3Surface.Lattice
public import PaperLib.AlgebraicGeometry.K3Surface.Severi
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Operations
public import TauCeti.LinearAlgebra.IntegralLattice.RankOne.Discriminant
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction

/-!
# Primitive Polarized K3 Lattices and Nikulin Discriminants

This module develops the integral-lattice foundations of primitively polarized K3 surfaces of
degree $2 d$ on canonical `TauCeti.IntegralLattice` carriers:

1. **Primitive hyperbolic polarization vectors and orthogonal complement in $U$**:
   `rankOneCarrierEquiv`, `hyperbolicPolVec d` ($h_d = (1, d)$), `hyperbolicOrthoVec d`
   ($w_d = (1, -d)$), primitivity in $U$, $(h_d)^\perp = \mathbb{Z} w_d$,
   `hyperbolicPrimitiveSubmoduleEquiv d`, and `hyperbolicPrimitiveLatticeIsometry d` identifying
   `hyperbolicPlane.restrict ((h_d)^\perp)` isometrically with `rankOne (-2 * d)`.
2. **The model primitive polarized K3 lattice $\Lambda_{2d}$ and Nikulin discriminant form**:
   `polarizedK3UnimodularBlock` ($U^{\oplus 2} \oplus E_8(-1)^{\oplus 2}$), `polarizedK3Lattice d`
   ($\Lambda_{2d} = \langle -2d \rangle \oplus U^{\oplus 2} \oplus E_8(-1)^{\oplus 2}$),
   `k3PolVec d`, `k3PrimitiveLatticeIsometry d`, signature $(2, 0, 19)$ and Hirzebruch index $-17$
   for $d > 0$, `polarizedK3DiscGen d`, `polarizedK3DiscEquiv d` ($A_{\Lambda_{2d}} \simeq_+
   \mathbb{Z}/2|d|\mathbb{Z}$), and Nikulin bilinear/quadratic values $-\frac{k l}{2d}$ and
   $-\frac{k^2}{4d} \bmod \mathbb{Z}$.

## Main declarations

* `AlgebraicGeometry.rankOneCarrierEquiv`, `AlgebraicGeometry.hyperbolicPolVec`,
  `AlgebraicGeometry.hyperbolicOrthoVec`, `AlgebraicGeometry.hyperbolicPrimitiveSubmoduleEquiv`,
  `AlgebraicGeometry.hyperbolicPrimitiveLatticeIsometry`.
* `AlgebraicGeometry.polarizedK3UnimodularBlock`, `AlgebraicGeometry.polarizedK3Lattice`,
  `AlgebraicGeometry.k3PolVec`, `AlgebraicGeometry.k3PrimitiveLatticeIsometry`,
  `AlgebraicGeometry.finrank_polarizedK3Lattice`, `AlgebraicGeometry.signature_polarizedK3Lattice`,
  `AlgebraicGeometry.hirzebruchSignature_polarizedK3Lattice`,
  `AlgebraicGeometry.polarizedK3DiscGen`, `AlgebraicGeometry.polarizedK3DiscEquiv`,
  `AlgebraicGeometry.discriminantPairing_zsmul_polarizedK3DiscGen`,
  `AlgebraicGeometry.discriminantQuadraticMap_zsmul_polarizedK3DiscGen`.
-/

@[expose] public section

open Module TauCeti TauCeti.IntegralLattice

namespace AlgebraicGeometry

/-! ### 1. Primitive hyperbolic polarization vectors and orthogonal complement in $U$ -/

section HyperbolicPolarization

private lemma integralForm_restrict_equiv_aux
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    {L : IntegralLattice V} {M : IntegralLattice W} {S : Submodule ℤ L}
    (eS : S ≃ₗ[ℤ] M) (heS : ∀ s t : S, M.integralForm (eS s) (eS t) = L.integralForm s.1 t.1)
    (x y : L.restrict S) :
    M.integralForm (eS ((L.restrictCarrierEquiv S).symm x))
        (eS ((L.restrictCarrierEquiv S).symm y)) = (L.restrict S).integralForm x y := by
  obtain ⟨s, rfl⟩ := (L.restrictCarrierEquiv S).surjective x
  obtain ⟨t, rfl⟩ := (L.restrictCarrierEquiv S).surjective y
  rw [(L.restrictCarrierEquiv S).symm_apply_apply s, (L.restrictCarrierEquiv S).symm_apply_apply t,
    heS s t, (L.integralForm_restrictCarrierEquiv S s t).symm]

/-- Canonical `ℤ`-linear equivalence `ℤ ≃ₗ[ℤ] rankOne a` sending `k ↦ (k : ℚ)`. -/
def rankOneCarrierEquiv (a : ℤ) : ℤ ≃ₗ[ℤ] rankOne a where
  toFun k := ⟨(k : ℚ), (mem_rankOne_carrier_iff a _).mpr ⟨k, rfl⟩⟩
  invFun w := (w : ℚ).num
  left_inv k := Rat.num_intCast k
  right_inv w := Subtype.ext <| by
    obtain ⟨z, hz⟩ := (mem_rankOne_carrier_iff a (w : ℚ)).mp w.2
    dsimp only; rw [← hz, Rat.num_intCast]
  map_add' _ _ := Subtype.ext (by push_cast; rfl)
  map_smul' _ _ := Subtype.ext (by simp)

/-- The coercion of `rankOneCarrierEquiv a k` to `ℚ` is `(k : ℚ)`. -/
@[simp, grind =] theorem coe_rankOneCarrierEquiv_apply (a k : ℤ) :
    ((rankOneCarrierEquiv a k : rankOne a) : ℚ) = (k : ℚ) := rfl

/-- The inverse `(rankOneCarrierEquiv a).symm` sends `w : rankOne a` to `(w : ℚ).num`. -/
@[simp, grind =] theorem rankOneCarrierEquiv_symm_apply (a : ℤ) (w : rankOne a) :
    (rankOneCarrierEquiv a).symm w = (w : ℚ).num := rfl

/-- Under `rankOneCarrierEquiv a`, the integral bilinear form on `rankOne a` evaluates to
`a * k * l`. -/
@[simp, grind =] theorem integralForm_rankOneCarrierEquiv (a k l : ℤ) :
    (rankOne a).integralForm (rankOneCarrierEquiv a k) (rankOneCarrierEquiv a l) = a * k * l :=
  integralForm_rankOne_eq _ _ rfl rfl

/-- The **degree-$2d$ hyperbolic polarization vector** $h_d := e_0 + d e_1 = (1, d) \in U$. -/
noncomputable def hyperbolicPolVec (d : ℤ) : hyperbolicPlane :=
  hyperbolicPlaneBasis 0 + d • hyperbolicPlaneBasis 1

/-- Definitional expansion of `hyperbolicPolVec d` in the standard hyperbolic plane basis. -/
theorem hyperbolicPolVec_def (d : ℤ) :
    hyperbolicPolVec d = hyperbolicPlaneBasis 0 + d • hyperbolicPlaneBasis 1 := rfl

/-- The **orthogonal primitive companion vector** $w_d := e_0 - d e_1 = (1, -d) \in U$. -/
noncomputable def hyperbolicOrthoVec (d : ℤ) : hyperbolicPlane :=
  hyperbolicPlaneBasis 0 - d • hyperbolicPlaneBasis 1

/-- Definitional expansion of `hyperbolicOrthoVec d` in the standard hyperbolic plane basis. -/
theorem hyperbolicOrthoVec_def (d : ℤ) :
    hyperbolicOrthoVec d = hyperbolicPlaneBasis 0 - d • hyperbolicPlaneBasis 1 := rfl

/-- The ambient `Fin 2 → ℚ` coordinate vector of `hyperbolicPolVec d` is `![1, (d : ℚ)]`. -/
@[simp, grind =] theorem coe_hyperbolicPolVec (d : ℤ) :
    (hyperbolicPolVec d : Fin 2 → ℚ) = ![1, (d : ℚ)] := by
  ext i; fin_cases i <;> simp [hyperbolicPolVec]

/-- The ambient `Fin 2 → ℚ` coordinate vector of `hyperbolicOrthoVec d` is `![1, -(d : ℚ)]`. -/
@[simp, grind =] theorem coe_hyperbolicOrthoVec (d : ℤ) :
    (hyperbolicOrthoVec d : Fin 2 → ℚ) = ![1, -(d : ℚ)] := by
  ext i; fin_cases i <;> simp [hyperbolicOrthoVec]

/-- The `0`-th coordinate of `hyperbolicPolVec d` in `hyperbolicPlaneBasis` is `1`. -/
@[simp, grind =] theorem hyperbolicPlaneBasis_repr_hyperbolicPolVec_zero (d : ℤ) :
    hyperbolicPlaneBasis.repr (hyperbolicPolVec d) 0 = 1 := by simp [hyperbolicPolVec]

/-- The `1`-st coordinate of `hyperbolicPolVec d` in `hyperbolicPlaneBasis` is `d`. -/
@[simp, grind =] theorem hyperbolicPlaneBasis_repr_hyperbolicPolVec_one (d : ℤ) :
    hyperbolicPlaneBasis.repr (hyperbolicPolVec d) 1 = d := by simp [hyperbolicPolVec]

/-- The `0`-th coordinate of `hyperbolicOrthoVec d` in `hyperbolicPlaneBasis` is `1`. -/
@[simp, grind =] theorem hyperbolicPlaneBasis_repr_hyperbolicOrthoVec_zero (d : ℤ) :
    hyperbolicPlaneBasis.repr (hyperbolicOrthoVec d) 0 = 1 := by simp [hyperbolicOrthoVec]

/-- The `1`-st coordinate of `hyperbolicOrthoVec d` in `hyperbolicPlaneBasis` is `-d`. -/
@[simp, grind =] theorem hyperbolicPlaneBasis_repr_hyperbolicOrthoVec_one (d : ℤ) :
    hyperbolicPlaneBasis.repr (hyperbolicOrthoVec d) 1 = -d := by simp [hyperbolicOrthoVec]

/-- The polarization vector `hyperbolicPolVec d` is nonzero in $U$ for every $d \in \mathbb{Z}$. -/
theorem hyperbolicPolVec_ne_zero (d : ℤ) : hyperbolicPolVec d ≠ 0 := fun h0 ↦ by
  have h := congrArg (fun v ↦ hyperbolicPlaneBasis.repr v 0) h0; simp at h

/-- The companion vector `hyperbolicOrthoVec d` is nonzero in $U$ for every $d \in \mathbb{Z}$. -/
theorem hyperbolicOrthoVec_ne_zero (d : ℤ) : hyperbolicOrthoVec d ≠ 0 := fun h0 ↦ by
  have h := congrArg (fun v ↦ hyperbolicPlaneBasis.repr v 0) h0; simp at h

private lemma integralForm_hyperbolicPlane_linearCombination (a b c e : ℤ) :
    hyperbolicPlane.integralForm
      (a • hyperbolicPlaneBasis 0 + b • hyperbolicPlaneBasis 1)
      (c • hyperbolicPlaneBasis 0 + e • hyperbolicPlaneBasis 1) = a * e + b * c := by
  simp only [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    ← hyperbolicPlane.gramMatrix_apply hyperbolicPlaneBasis, gramMatrix_hyperbolicPlaneBasis,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

/-- Pairing `hyperbolicPolVec d` with `hyperbolicPlaneBasis 0` in $U$ gives `d`. -/
@[simp, grind =] theorem integralForm_hyperbolicPolVec_basis_zero (d : ℤ) :
    hyperbolicPlane.integralForm (hyperbolicPolVec d) (hyperbolicPlaneBasis 0) = d := by
  simpa [hyperbolicPolVec] using integralForm_hyperbolicPlane_linearCombination 1 d 1 0

/-- Pairing `hyperbolicPolVec d` with `hyperbolicPlaneBasis 1` in $U$ gives `1`. -/
@[simp, grind =] theorem integralForm_hyperbolicPolVec_basis_one (d : ℤ) :
    hyperbolicPlane.integralForm (hyperbolicPolVec d) (hyperbolicPlaneBasis 1) = 1 := by
  simpa [hyperbolicPolVec] using integralForm_hyperbolicPlane_linearCombination 1 d 0 1

/-- The self-pairing norm of $h_d = (1, d)$ in the hyperbolic plane $U$ is $2 d$. -/
@[simp, grind =] theorem integralNorm_hyperbolicPolVec (d : ℤ) :
    hyperbolicPlane.integralNorm (hyperbolicPolVec d) = 2 * d := by
  rw [hyperbolicPlane.integralNorm_apply]
  simpa [hyperbolicPolVec, two_mul] using integralForm_hyperbolicPlane_linearCombination 1 d 1 d

/-- The bilinear self-pairing of `hyperbolicPolVec d` in the hyperbolic plane $U$ is $2 d$. -/
@[simp, grind =] theorem integralForm_hyperbolicPolVec_self (d : ℤ) :
    hyperbolicPlane.integralForm (hyperbolicPolVec d) (hyperbolicPolVec d) = 2 * d := by
  rw [← hyperbolicPlane.integralNorm_apply, integralNorm_hyperbolicPolVec]

/-- The self-pairing norm of $w_d = (1, -d)$ in the hyperbolic plane $U$ is $-2 d$. -/
@[simp, grind =] theorem integralNorm_hyperbolicOrthoVec (d : ℤ) :
    hyperbolicPlane.integralNorm (hyperbolicOrthoVec d) = -2 * d := by
  rw [hyperbolicPlane.integralNorm_apply]
  have h := integralForm_hyperbolicPlane_linearCombination 1 (-d) 1 (-d)
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at h
  rw [hyperbolicOrthoVec, h]; ring

/-- The bilinear self-pairing of `hyperbolicOrthoVec d` in the hyperbolic plane $U$ is $-2 d$. -/
@[simp, grind =] theorem integralForm_hyperbolicOrthoVec_self (d : ℤ) :
    hyperbolicPlane.integralForm (hyperbolicOrthoVec d) (hyperbolicOrthoVec d) = -2 * d := by
  rw [← hyperbolicPlane.integralNorm_apply, integralNorm_hyperbolicOrthoVec]

/-- Orthogonality $(h_d, w_d)_U = 0$ between $h_d = (1, d)$ and $w_d = (1, -d)$ in $U$. -/
@[simp, grind =] theorem integralForm_hyperbolicPolVec_hyperbolicOrthoVec (d : ℤ) :
    hyperbolicPlane.integralForm (hyperbolicPolVec d) (hyperbolicOrthoVec d) = 0 := by
  simp [hyperbolicOrthoVec]

/-- Symmetrized orthogonality $(w_d, h_d)_U = 0$ between $w_d$ and $h_d$ in $U$. -/
@[simp, grind =] theorem integralForm_hyperbolicOrthoVec_hyperbolicPolVec (d : ℤ) :
    hyperbolicPlane.integralForm (hyperbolicOrthoVec d) (hyperbolicPolVec d) = 0 := by
  rw [hyperbolicPlane.isSymm_integralForm.eq, integralForm_hyperbolicPolVec_hyperbolicOrthoVec]

/-- **Primitivity of $h_d$ in $U$**: whenever $n \cdot x = m \cdot h_d$ in $U$, $n$ divides $m$. -/
theorem dvd_of_zsmul_eq_zsmul_hyperbolicPolVec {d n m : ℤ} {x : hyperbolicPlane}
    (h : n • x = m • hyperbolicPolVec d) : n ∣ m :=
  ⟨hyperbolicPlaneBasis.repr x 0, by
    simpa [mul_comm] using (congrArg (fun v ↦ hyperbolicPlaneBasis.repr v 0) h).symm⟩

/-- If $n \cdot x = h_d$ in $U$, then $n$ is a unit of $\mathbb{Z}$. -/
theorem isUnit_of_zsmul_eq_hyperbolicPolVec {d n : ℤ} {x : hyperbolicPlane}
    (h : n • x = hyperbolicPolVec d) : IsUnit n :=
  isUnit_of_dvd_one
    (dvd_of_zsmul_eq_zsmul_hyperbolicPolVec (m := 1) (by simpa only [one_smul] using h))

/-- **Primitivity of $w_d$ in $U$**: whenever $n \cdot x = m \cdot w_d$ in $U$, $n$ divides $m$. -/
theorem dvd_of_zsmul_eq_zsmul_hyperbolicOrthoVec {d n m : ℤ} {x : hyperbolicPlane}
    (h : n • x = m • hyperbolicOrthoVec d) : n ∣ m :=
  ⟨hyperbolicPlaneBasis.repr x 0, by
    simpa [mul_comm] using (congrArg (fun v ↦ hyperbolicPlaneBasis.repr v 0) h).symm⟩

/-- If $n \cdot x = w_d$ in $U$, then $n$ is a unit of $\mathbb{Z}$. -/
theorem isUnit_of_zsmul_eq_hyperbolicOrthoVec {d n : ℤ} {x : hyperbolicPlane}
    (h : n • x = hyperbolicOrthoVec d) : IsUnit n :=
  isUnit_of_dvd_one
    (dvd_of_zsmul_eq_zsmul_hyperbolicOrthoVec (m := 1) (by simpa only [one_smul] using h))

/-- A vector $x \in U$ is orthogonal to $h_d$ if and only if $x$ is an integer multiple of $w_d$. -/
theorem mem_primitiveSubmodule_hyperbolicPolVec_iff (d : ℤ) (x : hyperbolicPlane) :
    x ∈ hyperbolicPlane.integralForm.primitiveSubmodule (hyperbolicPolVec d) ↔
      ∃ k : ℤ, x = k • hyperbolicOrthoVec d := by
  rw [LinearMap.BilinForm.mem_primitiveSubmodule_iff]
  refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ by
    rw [hk, map_zsmul, integralForm_hyperbolicPolVec_hyperbolicOrthoVec, smul_zero]⟩
  let k := hyperbolicPlaneBasis.repr x 0
  let m := hyperbolicPlaneBasis.repr x 1
  have hx_eq : x = k • hyperbolicPlaneBasis 0 + m • hyperbolicPlaneBasis 1 := by
    simpa only [Fin.sum_univ_two] using (hyperbolicPlaneBasis.sum_repr x).symm
  have hpair : d * k + m = 0 := by
    simpa only [hx_eq, map_add, map_zsmul, integralForm_hyperbolicPolVec_basis_zero,
      integralForm_hyperbolicPolVec_basis_one, smul_eq_mul, mul_one, one_mul, mul_comm] using hx
  have hm_eq : m = -(k * d) := by linarith
  exact ⟨k, by rw [hx_eq, hm_eq, hyperbolicOrthoVec]; module⟩

/-- **Orthogonal complement of $h_d$ in $U$**: $(h_d)^\perp = \mathbb{Z} w_d$. -/
theorem primitiveSubmodule_hyperbolicPolVec_eq_span (d : ℤ) :
    hyperbolicPlane.integralForm.primitiveSubmodule (hyperbolicPolVec d) =
      Submodule.span ℤ {hyperbolicOrthoVec d} := by
  ext x; rw [mem_primitiveSubmodule_hyperbolicPolVec_iff, Submodule.mem_span_singleton]
  exact exists_congr fun _ ↦ eq_comm

/-- Explicit `ℤ`-linear isomorphism $\mathbb{Z} \xrightarrow{\sim} (h_d)^\perp \subset U$ sending
$k \mapsto k \cdot w_d$. -/
noncomputable def hyperbolicPrimitiveSubmoduleEquiv (d : ℤ) :
    ℤ ≃ₗ[ℤ] hyperbolicPlane.integralForm.primitiveSubmodule (hyperbolicPolVec d) where
  toFun k := ⟨k • hyperbolicOrthoVec d,
    (mem_primitiveSubmodule_hyperbolicPolVec_iff d _).mpr ⟨k, rfl⟩⟩
  invFun u := hyperbolicPlaneBasis.repr (u : hyperbolicPlane) 0
  left_inv k := by simp
  right_inv u := Subtype.ext <| by
    obtain ⟨k, hk⟩ := (mem_primitiveSubmodule_hyperbolicPolVec_iff d u.1).mp u.2
    dsimp only; rw [hk]; simp
  map_add' k l := Subtype.ext (add_smul k l _)
  map_smul' _ _ := Subtype.ext (by simp [mul_smul])

/-- As an element of $U$, `hyperbolicPrimitiveSubmoduleEquiv d k` equals
`k • hyperbolicOrthoVec d`. -/
@[simp, grind =] theorem coe_hyperbolicPrimitiveSubmoduleEquiv_apply (d k : ℤ) :
    (hyperbolicPrimitiveSubmoduleEquiv d k : hyperbolicPlane) = k • hyperbolicOrthoVec d := rfl

/-- The inverse of `hyperbolicPrimitiveSubmoduleEquiv d` extracts the `0`-th basis coordinate. -/
@[simp, grind =] theorem hyperbolicPrimitiveSubmoduleEquiv_symm_apply (d : ℤ)
    (u : hyperbolicPlane.integralForm.primitiveSubmodule (hyperbolicPolVec d)) :
    (hyperbolicPrimitiveSubmoduleEquiv d).symm u =
      hyperbolicPlaneBasis.repr (u : hyperbolicPlane) 0 := rfl

/-- **Canonical integral-lattice isometry** between `hyperbolicPlane.restrict ((h_d)^\perp)` and
$\langle -2 d \rangle$ (`rankOne (-2 * d)`). -/
noncomputable def hyperbolicPrimitiveLatticeIsometry (d : ℤ) :
    Isometry
      (hyperbolicPlane.restrict
        (hyperbolicPlane.integralForm.primitiveSubmodule (hyperbolicPolVec d)))
      (rankOne (-2 * d)) :=
  Isometry.ofCarrierEquiv
    ((hyperbolicPlane.restrictCarrierEquiv _).symm.trans
      ((hyperbolicPrimitiveSubmoduleEquiv d).symm.trans (rankOneCarrierEquiv (-2 * d))))
    (by
      refine integralForm_restrict_equiv_aux
        ((hyperbolicPrimitiveSubmoduleEquiv d).symm.trans (rankOneCarrierEquiv (-2 * d)))
        fun s t ↦ ?_
      obtain ⟨k, rfl⟩ := (hyperbolicPrimitiveSubmoduleEquiv d).surjective s
      obtain ⟨l, rfl⟩ := (hyperbolicPrimitiveSubmoduleEquiv d).surjective t
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
        (hyperbolicPrimitiveSubmoduleEquiv d).symm_apply_apply k,
        (hyperbolicPrimitiveSubmoduleEquiv d).symm_apply_apply l,
        integralForm_rankOneCarrierEquiv, coe_hyperbolicPrimitiveSubmoduleEquiv_apply,
        coe_hyperbolicPrimitiveSubmoduleEquiv_apply, map_zsmul, map_zsmul,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, integralForm_hyperbolicOrthoVec_self]
      ring)

/-- Explicit formula for the carrier equivalence of `hyperbolicPrimitiveLatticeIsometry d`. -/
@[simp, grind =] theorem carrierEquiv_hyperbolicPrimitiveLatticeIsometry (d : ℤ) :
    (hyperbolicPrimitiveLatticeIsometry d).carrierEquiv =
      (hyperbolicPlane.restrictCarrierEquiv _).symm.trans
        ((hyperbolicPrimitiveSubmoduleEquiv d).symm.trans (rankOneCarrierEquiv (-2 * d))) :=
  Isometry.carrierEquiv_ofCarrierEquiv _ _

end HyperbolicPolarization

/-! ### 2. The model primitive polarized K3 lattice $\Lambda_{2d}$ and Nikulin discriminant -/

section PolarizedK3Lattice

private lemma isIndefinite_of_sigPos_of_sigNeg {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L : IntegralLattice V} (hpos : 0 < L.sigPos) (hneg : 0 < L.sigNeg) : L.IsIndefinite :=
  L.isIndefinite_iff_not_semidef.mpr
    ⟨fun hp ↦ hneg.ne' (L.isPosSemidef_iff_sigNeg_eq_zero.mp hp),
      fun hn ↦ hpos.ne' (L.isNegSemidef_iff_sigPos_eq_zero.mp hn)⟩

/-- The rank-$20$ even unimodular companion block $M_0 := U^{\oplus 2} \oplus E_8(-1)^{\oplus 2}$
of signature $(2, 0, 18)$ inside $\Lambda_{\mathrm{K3}}$. -/
noncomputable def polarizedK3UnimodularBlock :=
  hyperbolicPlaneTwo.orthogonalSum negativeE₈PairLattice

/-- Definitional expansion of `polarizedK3UnimodularBlock` as
$U^{\oplus 2} \oplus E_8(-1)^{\oplus 2}$. -/
theorem polarizedK3UnimodularBlock_def :
    polarizedK3UnimodularBlock = hyperbolicPlaneTwo.orthogonalSum negativeE₈PairLattice := rfl

/-- The companion block $U^{\oplus 2} \oplus E_8(-1)^{\oplus 2}$ is nondegenerate. -/
instance instIsNondegeneratePolarizedK3UnimodularBlock :
    polarizedK3UnimodularBlock.IsNondegenerate :=
  instIsNondegenerateOrthogonalSum hyperbolicPlaneTwo negativeE₈PairLattice

/-- The companion block $U^{\oplus 2} \oplus E_8(-1)^{\oplus 2}$ is even. -/
theorem isEven_polarizedK3UnimodularBlock : polarizedK3UnimodularBlock.IsEven :=
  (isEven_orthogonalSum_iff _ _).mpr ⟨isEven_hyperbolicPlaneTwo, isEven_negativeE₈PairLattice⟩

/-- The `ℤ`-rank of the companion block $U^{\oplus 2} \oplus E_8(-1)^{\oplus 2}$ is `20`. -/
@[simp, grind =] theorem finrank_polarizedK3UnimodularBlock :
    Module.finrank ℤ polarizedK3UnimodularBlock = 20 := by
  rw [polarizedK3UnimodularBlock_def, finrank_orthogonalSum, finrank_hyperbolicPlaneTwo,
    finrank_negativeE₈PairLattice]

/-- The signed determinant of $U^{\oplus 2} \oplus E_8(-1)^{\oplus 2}$ is `1`. -/
@[simp, grind =] theorem determinant_polarizedK3UnimodularBlock :
    polarizedK3UnimodularBlock.determinant = 1 := by simp [polarizedK3UnimodularBlock_def]

/-- The nonnegative discriminant of $U^{\oplus 2} \oplus E_8(-1)^{\oplus 2}$ is `1`. -/
@[simp, grind =] theorem discriminant_polarizedK3UnimodularBlock :
    polarizedK3UnimodularBlock.discriminant = 1 := by simp [polarizedK3UnimodularBlock_def]

/-- The companion block $U^{\oplus 2} \oplus E_8(-1)^{\oplus 2}$ is unimodular. -/
theorem isUnimodular_polarizedK3UnimodularBlock : polarizedK3UnimodularBlock.IsUnimodular :=
  polarizedK3UnimodularBlock.isUnimodular_iff_discriminant_eq_one.mpr
    discriminant_polarizedK3UnimodularBlock

/-- Because $U^{\oplus 2} \oplus E_8(-1)^{\oplus 2}$ is unimodular, its discriminant group is
trivial. -/
instance instSubsingletonPolarizedK3UnimodularBlockDiscriminant :
    Subsingleton polarizedK3UnimodularBlock.DiscriminantGroup :=
  polarizedK3UnimodularBlock.isUnimodular_iff_subsingleton_discriminantGroup.mp
    isUnimodular_polarizedK3UnimodularBlock

/-- The positive signature index $n_+$ of $U^{\oplus 2} \oplus E_8(-1)^{\oplus 2}$ is `2`. -/
@[simp, grind =] theorem sigPos_polarizedK3UnimodularBlock :
    polarizedK3UnimodularBlock.sigPos = 2 := by simp [polarizedK3UnimodularBlock_def]

/-- The nullity index $n_0$ of $U^{\oplus 2} \oplus E_8(-1)^{\oplus 2}$ is `0`. -/
@[simp, grind =] theorem sigNull_polarizedK3UnimodularBlock :
    polarizedK3UnimodularBlock.sigNull = 0 := by simp [polarizedK3UnimodularBlock_def]

/-- The negative signature index $n_-$ of $U^{\oplus 2} \oplus E_8(-1)^{\oplus 2}$ is `18`. -/
@[simp, grind =] theorem sigNeg_polarizedK3UnimodularBlock :
    polarizedK3UnimodularBlock.sigNeg = 18 := by simp [polarizedK3UnimodularBlock_def]

/-- The signature of $U^{\oplus 2} \oplus E_8(-1)^{\oplus 2}$ is `(2, 0, 18)`. -/
@[grind =] theorem signature_polarizedK3UnimodularBlock :
    polarizedK3UnimodularBlock.signature = (2, 0, 18) :=
  Prod.ext sigPos_polarizedK3UnimodularBlock
    (Prod.ext sigNull_polarizedK3UnimodularBlock sigNeg_polarizedK3UnimodularBlock)

/-- The carrier of $U^{\oplus 2} \oplus E_8(-1)^{\oplus 2}$ is nontrivial. -/
instance instNontrivialPolarizedK3UnimodularBlock : Nontrivial polarizedK3UnimodularBlock :=
  Module.nontrivial_of_finrank_pos (R := ℤ) (by rw [finrank_polarizedK3UnimodularBlock]; decide)

/-- The **model primitive polarized K3 lattice of degree $2 d$**:
$\Lambda_{2d} := \langle -2d \rangle \oplus \bigl(U^{\oplus 2} \oplus E_8(-1)^{\oplus 2}\bigr)$. -/
noncomputable def polarizedK3Lattice (d : ℤ) :=
  (rankOne (-2 * d)).orthogonalSum polarizedK3UnimodularBlock

/-- Definitional expansion of `polarizedK3Lattice d` as $\langle -2d \rangle \oplus M_0$. -/
theorem polarizedK3Lattice_def (d : ℤ) :
    polarizedK3Lattice d = (rankOne (-2 * d)).orthogonalSum polarizedK3UnimodularBlock := rfl

/-- Associativity isometry identifying $\Lambda_{\mathrm{K3}} = (U \oplus U^{\oplus 2}) \oplus
E_8(-1)^{\oplus 2}$ with $U \oplus (U^{\oplus 2} \oplus E_8(-1)^{\oplus 2})$. -/
noncomputable def k3BlockIsometry :
    Isometry k3Lattice (hyperbolicPlane.orthogonalSum polarizedK3UnimodularBlock) :=
  Isometry.orthogonalSumAssoc hyperbolicPlane hyperbolicPlaneTwo negativeE₈PairLattice

/-- Canonical `ℤ`-linear carrier splitting $\Lambda_{\mathrm{K3}} \simeq U \times M_0$. -/
noncomputable def k3SplitEquiv :
    k3Lattice ≃ₗ[ℤ] hyperbolicPlane × polarizedK3UnimodularBlock :=
  k3BlockIsometry.carrierEquiv.trans
    (orthogonalSumCarrierEquiv hyperbolicPlane polarizedK3UnimodularBlock)

private lemma integralForm_k3Lattice_eq_k3SplitEquiv (x y : k3Lattice) :
    k3Lattice.integralForm x y =
      hyperbolicPlane.integralForm (k3SplitEquiv x).1 (k3SplitEquiv y).1 +
        polarizedK3UnimodularBlock.integralForm (k3SplitEquiv x).2 (k3SplitEquiv y).2 := by
  rw [← k3BlockIsometry.carrierEquiv_map_integralForm x y, integralForm_orthogonalSum,
    orthogonalSumFst_apply, orthogonalSumFst_apply, orthogonalSumSnd_apply, orthogonalSumSnd_apply]
  rfl

/-- The **canonical K3 polarization vector of degree $2d$**
$h_{d, \mathrm{K3}} := ((h_d, 0), 0) \in \Lambda_{\mathrm{K3}}$. -/
noncomputable def k3PolVec (d : ℤ) : k3Lattice :=
  orthogonalSumInl hyperbolicPlaneThree negativeE₈PairLattice
    (orthogonalSumInl hyperbolicPlane hyperbolicPlaneTwo (hyperbolicPolVec d))

/-- Definitional expansion of `k3PolVec d` via orthogonal-sum inclusions into
$\Lambda_{\mathrm{K3}}$. -/
theorem k3PolVec_def (d : ℤ) :
    k3PolVec d =
      orthogonalSumInl hyperbolicPlaneThree negativeE₈PairLattice
        (orthogonalSumInl hyperbolicPlane hyperbolicPlaneTwo (hyperbolicPolVec d)) := rfl

/-- Ambient rational coordinates of the canonical K3 polarization vector `k3PolVec d`. -/
@[simp, grind =] theorem coe_k3PolVec (d : ℤ) :
    (k3PolVec d :
      ((Fin 2 → ℚ) × (Fin 2 → ℚ) × (Fin 2 → ℚ)) × ((Fin 8 → ℚ) × (Fin 8 → ℚ))) =
      (((![1, (d : ℚ)] : Fin 2 → ℚ), 0), 0) := by
  rw [k3PolVec_def]
  have h1 := orthogonalSumInl_apply hyperbolicPlaneThree negativeE₈PairLattice
    (orthogonalSumInl hyperbolicPlane hyperbolicPlaneTwo (hyperbolicPolVec d))
  have h2 := orthogonalSumInl_apply hyperbolicPlane hyperbolicPlaneTwo (hyperbolicPolVec d)
  exact h1.trans (Prod.ext (h2.trans (Prod.ext (coe_hyperbolicPolVec d) rfl)) rfl)

private lemma k3SplitEquiv_k3PolVec (d : ℤ) :
    k3SplitEquiv (k3PolVec d) = (hyperbolicPolVec d, 0) := by
  have hk3 : (k3BlockIsometry (k3PolVec d : _) : _) =
      ((![1, (d : ℚ)] : Fin 2 → ℚ), ((0 : _), (0 : _))) := by
    rw [coe_k3PolVec]
    exact Isometry.orthogonalSumAssoc_apply hyperbolicPlane hyperbolicPlaneTwo
      negativeE₈PairLattice (((![1, (d : ℚ)] : Fin 2 → ℚ), 0), 0)
  rw [k3SplitEquiv, LinearEquiv.trans_apply]
  exact Prod.ext
    (Subtype.ext (by
      rw [coe_orthogonalSumCarrierEquiv_fst, Isometry.coe_carrierEquiv_apply, hk3,
        coe_hyperbolicPolVec]))
    (Subtype.ext (by
      rw [coe_orthogonalSumCarrierEquiv_snd, Isometry.coe_carrierEquiv_apply, hk3]; rfl))

/-- The K3 polarization vector $h_{d, \mathrm{K3}}$ is nonzero for every $d \in \mathbb{Z}$. -/
theorem k3PolVec_ne_zero (d : ℤ) : k3PolVec d ≠ 0 := fun h0 ↦ by
  have h := congrArg (fun z ↦ (k3SplitEquiv z).1) h0
  rw [k3SplitEquiv_k3PolVec, map_zero, Prod.fst_zero] at h
  exact hyperbolicPolVec_ne_zero d h

/-- The self-intersection norm of $h_{d, \mathrm{K3}}$ in $\Lambda_{\mathrm{K3}}$ is $2 d$. -/
@[simp, grind =] theorem integralNorm_k3PolVec (d : ℤ) :
    k3Lattice.integralNorm (k3PolVec d) = 2 * d := by
  rw [k3Lattice.integralNorm_apply, integralForm_k3Lattice_eq_k3SplitEquiv,
    k3SplitEquiv_k3PolVec, map_zero, add_zero,
    ← hyperbolicPlane.integralNorm_apply, integralNorm_hyperbolicPolVec]

/-- The bilinear self-pairing of `k3PolVec d` in $\Lambda_{\mathrm{K3}}$ is $2 d$. -/
@[simp, grind =] theorem integralForm_k3PolVec_self (d : ℤ) :
    k3Lattice.integralForm (k3PolVec d) (k3PolVec d) = 2 * d := by
  rw [← k3Lattice.integralNorm_apply, integralNorm_k3PolVec]

/-- For $d > 0$, `k3PolVec d` is a degree-$2 d$ polarization class of `k3Lattice.integralForm`. -/
theorem isPolarizationClass_k3PolVec {d : ℤ} (hd : 0 < d) :
    k3Lattice.integralForm.IsPolarizationClass (k3PolVec d) d :=
  LinearMap.BilinForm.isPolarizationClass_iff.mpr ⟨hd, integralForm_k3PolVec_self d⟩

/-- **Primitivity of $h_{d, \mathrm{K3}}$ in $\Lambda_{\mathrm{K3}}$**: whenever
$n \cdot x = m \cdot h_{d, \mathrm{K3}}$ in $\Lambda_{\mathrm{K3}}$, $n$ divides $m$. -/
theorem dvd_of_zsmul_eq_zsmul_k3PolVec {d n m : ℤ} {x : k3Lattice}
    (h : n • x = m • k3PolVec d) : n ∣ m := by
  have h1 := congrArg (fun z ↦ (k3SplitEquiv z).1) h
  rw [map_zsmul, map_zsmul, k3SplitEquiv_k3PolVec] at h1
  exact dvd_of_zsmul_eq_zsmul_hyperbolicPolVec h1

/-- If $n \cdot x = h_{d, \mathrm{K3}}$ in $\Lambda_{\mathrm{K3}}$, then $n$ is a unit. -/
theorem isUnit_of_zsmul_eq_k3PolVec {d n : ℤ} {x : k3Lattice}
    (h : n • x = k3PolVec d) : IsUnit n :=
  isUnit_of_dvd_one
    (dvd_of_zsmul_eq_zsmul_k3PolVec (m := 1) (by simpa only [one_smul] using h))

private lemma mem_primitiveSubmodule_k3PolVec_iff (d : ℤ) (x : k3Lattice) :
    x ∈ k3Lattice.integralForm.primitiveSubmodule (k3PolVec d) ↔
      (k3SplitEquiv x).1 ∈
        hyperbolicPlane.integralForm.primitiveSubmodule (hyperbolicPolVec d) := by
  rw [LinearMap.BilinForm.mem_primitiveSubmodule_iff,
    LinearMap.BilinForm.mem_primitiveSubmodule_iff, integralForm_k3Lattice_eq_k3SplitEquiv,
    k3SplitEquiv_k3PolVec, map_zero, LinearMap.zero_apply, add_zero]

/-- Explicit `ℤ`-linear isomorphism from $(h_{d, \mathrm{K3}})^\perp \subset \Lambda_{\mathrm{K3}}$
onto $(h_d)^\perp \times M_0$ inside $U \times M_0$. -/
noncomputable def k3PrimitiveProdEquiv (d : ℤ) :
    k3Lattice.integralForm.primitiveSubmodule (k3PolVec d) ≃ₗ[ℤ]
      hyperbolicPlane.integralForm.primitiveSubmodule (hyperbolicPolVec d) ×
        polarizedK3UnimodularBlock where
  toFun s :=
    (⟨(k3SplitEquiv s.1).1, by exact (mem_primitiveSubmodule_k3PolVec_iff d s.1).mp s.2⟩,
      (k3SplitEquiv s.1).2)
  invFun p :=
    ⟨k3SplitEquiv.symm (p.1.1, p.2), by
      exact (mem_primitiveSubmodule_k3PolVec_iff d _).mpr
        (by rw [k3SplitEquiv.apply_symm_apply]; exact p.1.2)⟩
  left_inv s := Subtype.ext (by simp)
  right_inv p := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Explicit `ℤ`-linear isomorphism from $(h_{d, \mathrm{K3}})^\perp \subset \Lambda_{\mathrm{K3}}$
onto the carrier of $\Lambda_{2d}$. -/
noncomputable def k3PrimitiveSubmoduleEquiv (d : ℤ) :
    k3Lattice.integralForm.primitiveSubmodule (k3PolVec d) ≃ₗ[ℤ] polarizedK3Lattice d :=
  (k3PrimitiveProdEquiv d).trans
    ((((hyperbolicPrimitiveSubmoduleEquiv d).symm.trans (rankOneCarrierEquiv (-2 * d))).prodCongr
      (.refl ℤ polarizedK3UnimodularBlock)).trans
      (orthogonalSumCarrierEquiv (rankOne (-2 * d)) polarizedK3UnimodularBlock).symm)

/-- The isomorphism `k3PrimitiveSubmoduleEquiv d` preserves the integral bilinear pairing. -/
theorem integralForm_k3PrimitiveSubmoduleEquiv (d : ℤ)
    (s t : k3Lattice.integralForm.primitiveSubmodule (k3PolVec d)) :
    (polarizedK3Lattice d).integralForm
        (k3PrimitiveSubmoduleEquiv d s) (k3PrimitiveSubmoduleEquiv d t) =
      k3Lattice.integralForm s.1 t.1 := by
  let u := (k3PrimitiveProdEquiv d s).1
  let v := (k3PrimitiveProdEquiv d t).1
  obtain ⟨k, hku⟩ := (hyperbolicPrimitiveSubmoduleEquiv d).surjective u
  obtain ⟨l, hlv⟩ := (hyperbolicPrimitiveSubmoduleEquiv d).surjective v
  let ps : (rankOne (-2 * d)).orthogonalSum polarizedK3UnimodularBlock :=
    k3PrimitiveSubmoduleEquiv d s
  let pt : (rankOne (-2 * d)).orthogonalSum polarizedK3UnimodularBlock :=
    k3PrimitiveSubmoduleEquiv d t
  have hortho := integralForm_orthogonalSum (rankOne (-2 * d)) polarizedK3UnimodularBlock ps pt
  rw [show (polarizedK3Lattice d).integralForm
      (k3PrimitiveSubmoduleEquiv d s) (k3PrimitiveSubmoduleEquiv d t) =
    ((rankOne (-2 * d)).orthogonalSum polarizedK3UnimodularBlock).integralForm ps pt from rfl,
    hortho, orthogonalSumFst_apply, orthogonalSumSnd_apply, orthogonalSumFst_apply,
    orthogonalSumSnd_apply, integralForm_k3Lattice_eq_k3SplitEquiv]
  have hps : orthogonalSumCarrierEquiv (rankOne (-2 * d)) polarizedK3UnimodularBlock ps =
      (rankOneCarrierEquiv (-2 * d) ((hyperbolicPrimitiveSubmoduleEquiv d).symm u),
        (k3SplitEquiv s.1).2) :=
    LinearEquiv.apply_symm_apply _ _
  have hpt : orthogonalSumCarrierEquiv (rankOne (-2 * d)) polarizedK3UnimodularBlock pt =
      (rankOneCarrierEquiv (-2 * d) ((hyperbolicPrimitiveSubmoduleEquiv d).symm v),
        (k3SplitEquiv t.1).2) :=
    LinearEquiv.apply_symm_apply _ _
  rw [hps, hpt]
  dsimp only
  congr 1
  have hu1 : u.1 = (k3SplitEquiv s.1).1 := rfl
  have hv1 : v.1 = (k3SplitEquiv t.1).1 := rfl
  rw [← hu1, ← hv1, ← hku, ← hlv, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
    integralForm_rankOneCarrierEquiv, coe_hyperbolicPrimitiveSubmoduleEquiv_apply,
    coe_hyperbolicPrimitiveSubmoduleEquiv_apply, map_zsmul, map_zsmul, LinearMap.smul_apply,
    smul_eq_mul, smul_eq_mul, integralForm_hyperbolicOrthoVec_self]
  ring

/-- **Canonical integral-lattice isometry** between the restricted K3 lattice on
$(h_{d, \mathrm{K3}})^\perp \subset \Lambda_{\mathrm{K3}}$ and $\Lambda_{2d}$. -/
noncomputable def k3PrimitiveLatticeIsometry (d : ℤ) :
    Isometry
      (k3Lattice.restrict (k3Lattice.integralForm.primitiveSubmodule (k3PolVec d)))
      (polarizedK3Lattice d) :=
  Isometry.ofCarrierEquiv
    ((k3Lattice.restrictCarrierEquiv _).symm.trans (k3PrimitiveSubmoduleEquiv d))
    (by
      exact integralForm_restrict_equiv_aux (k3PrimitiveSubmoduleEquiv d)
        (integralForm_k3PrimitiveSubmoduleEquiv d))

/-- Explicit formula for the carrier equivalence of `k3PrimitiveLatticeIsometry d`. -/
@[simp, grind =] theorem carrierEquiv_k3PrimitiveLatticeIsometry (d : ℤ) :
    (k3PrimitiveLatticeIsometry d).carrierEquiv =
      (k3Lattice.restrictCarrierEquiv _).symm.trans (k3PrimitiveSubmoduleEquiv d) :=
  Isometry.carrierEquiv_ofCarrierEquiv _ _

/-- For every integer $d$, the model polarized K3 lattice $\Lambda_{2d}$ is even. -/
theorem isEven_polarizedK3Lattice (d : ℤ) : (polarizedK3Lattice d).IsEven :=
  (isEven_orthogonalSum_iff _ _).mpr
    ⟨by simpa only [neg_mul, two_mul, neg_add] using isEven_rankOne_two_mul (-d),
      isEven_polarizedK3UnimodularBlock⟩

/-- The `ℤ`-rank of the primitive polarized K3 lattice $\Lambda_{2d}$ is `21` for every
$d \in \mathbb{Z}$. -/
@[simp] theorem finrank_polarizedK3Lattice (d : ℤ) :
    Module.finrank ℤ (polarizedK3Lattice d) = 21 := by
  rw [polarizedK3Lattice_def, finrank_orthogonalSum, finrank_rankOne,
    finrank_polarizedK3UnimodularBlock]

/-- The signed determinant of $\Lambda_{2d}$ is $-2 d$. -/
@[simp, grind =] theorem determinant_polarizedK3Lattice (d : ℤ) :
    (polarizedK3Lattice d).determinant = -2 * d := by simp [polarizedK3Lattice_def]

/-- The nonnegative discriminant of $\Lambda_{2d}$ is $2 |d|$. -/
@[simp, grind =] theorem discriminant_polarizedK3Lattice (d : ℤ) :
    (polarizedK3Lattice d).discriminant = 2 * d.natAbs := by
  rw [polarizedK3Lattice_def, discriminant_orthogonalSum, rankOne_discriminant,
    discriminant_polarizedK3UnimodularBlock, mul_one, Int.natAbs_mul]; rfl

/-- The carrier of $\Lambda_{2d}$ is nontrivial for every $d \in \mathbb{Z}$. -/
instance instNontrivialPolarizedK3Lattice (d : ℤ) : Nontrivial (polarizedK3Lattice d) :=
  Module.nontrivial_of_finrank_pos (R := ℤ) (by rw [finrank_polarizedK3Lattice]; decide)

/-- The model primitive polarized K3 lattice $\Lambda_{2d}$ is never unimodular ($2 |d| \neq 1$). -/
theorem not_isUnimodular_polarizedK3Lattice (d : ℤ) : ¬ (polarizedK3Lattice d).IsUnimodular := by
  rw [(polarizedK3Lattice d).isUnimodular_iff_discriminant_eq_one, discriminant_polarizedK3Lattice]
  omega

/-- The `Nat.card` of the Nikulin discriminant group $A_{\Lambda_{2d}}$ equals $2 |d|$. -/
theorem natCard_polarizedK3Lattice_discriminantGroup (d : ℤ) :
    Nat.card (polarizedK3Lattice d).DiscriminantGroup = 2 * d.natAbs := by
  rw [polarizedK3Lattice_def,
    Nat.card_congr ((rankOne (-2 * d)).discriminantGroupOrthogonalSumEquiv
      polarizedK3UnimodularBlock).toEquiv,
    Nat.card_prod, natCard_rankOne_discriminantGroup, Nat.card_unique, mul_one, Int.natAbs_mul]; rfl

/-- For $d > 0$, the positive signature index $n_+(\Lambda_{2d})$ equals `2`. -/
theorem sigPos_polarizedK3Lattice {d : ℤ} (hd : 0 < d) :
    (polarizedK3Lattice d).sigPos = 2 := by
  have h1 : (rankOne (-2 * d)).sigPos = 0 :=
    congrArg Prod.fst (rankOne_signature_of_neg (a := -2 * d) (by omega))
  rw [polarizedK3Lattice_def, sigPos_orthogonalSum, h1, sigPos_polarizedK3UnimodularBlock, zero_add]

/-- For $d > 0$, the nullity index $n_0(\Lambda_{2d})$ equals `0`. -/
theorem sigNull_polarizedK3Lattice {d : ℤ} (hd : 0 < d) :
    (polarizedK3Lattice d).sigNull = 0 := by
  have h1 : (rankOne (-2 * d)).sigNull = 0 :=
    congrArg (Prod.fst ∘ Prod.snd) (rankOne_signature_of_neg (a := -2 * d) (by omega))
  rw [polarizedK3Lattice_def, sigNull_orthogonalSum, h1, sigNull_polarizedK3UnimodularBlock,
    zero_add]

/-- For $d > 0$, the negative signature index $n_-(\Lambda_{2d})$ equals `19`. -/
theorem sigNeg_polarizedK3Lattice {d : ℤ} (hd : 0 < d) :
    (polarizedK3Lattice d).sigNeg = 19 := by
  have h1 : (rankOne (-2 * d)).sigNeg = 1 :=
    congrArg (Prod.snd ∘ Prod.snd) (rankOne_signature_of_neg (a := -2 * d) (by omega))
  rw [polarizedK3Lattice_def, sigNeg_orthogonalSum, h1, sigNeg_polarizedK3UnimodularBlock]

/-- For $d > 0$, the signature $(n_+, n_0, n_-)$ of $\Lambda_{2d}$ is `(2, 0, 19)`. -/
theorem signature_polarizedK3Lattice {d : ℤ} (hd : 0 < d) :
    (polarizedK3Lattice d).signature = (2, 0, 19) :=
  Prod.ext (sigPos_polarizedK3Lattice hd)
    (Prod.ext (sigNull_polarizedK3Lattice hd) (sigNeg_polarizedK3Lattice hd))

/-- For $d > 0$, the primitive polarized K3 lattice $\Lambda_{2d}$ is indefinite. -/
theorem isIndefinite_polarizedK3Lattice {d : ℤ} (hd : 0 < d) :
    (polarizedK3Lattice d).IsIndefinite :=
  isIndefinite_of_sigPos_of_sigNeg
    (by rw [sigPos_polarizedK3Lattice hd]; decide) (by rw [sigNeg_polarizedK3Lattice hd]; decide)

/-- For $d > 0$, the Hirzebruch signature $n_+ - n_-$ of $\Lambda_{2d}$ is `2 - 19 = -17`. -/
theorem hirzebruchSignature_polarizedK3Lattice {d : ℤ} (hd : 0 < d) :
    ((polarizedK3Lattice d).sigPos : ℤ) - (polarizedK3Lattice d).sigNeg = -17 := by
  rw [sigPos_polarizedK3Lattice hd, sigNeg_polarizedK3Lattice hd]; norm_num

end PolarizedK3Lattice

section NikulinDiscriminant

private lemma natAbs_neg_two_mul_eq (d : ℤ) : (-2 * d).natAbs = 2 * d.natAbs := by
  rw [Int.natAbs_mul]; rfl

private lemma zmod_eq_rec_one {m n : ℕ} (h : m = n) :
    (Eq.ndrec (motive := fun k ↦ ZMod m ≃+ ZMod k) (AddEquiv.refl (ZMod m)) h) 1 = 1 := by
  subst h; rfl

variable (d : ℤ) [NeZero d]

/-- When `d ≠ 0`, `-2 * d` is also nonzero. -/
scoped instance instNeZeroNegTwoMul : NeZero (-2 * d) :=
  ⟨mul_ne_zero (by decide) (NeZero.ne d)⟩

/-- Whenever `d ≠ 0` (`[NeZero d]`), the model polarized K3 lattice $\Lambda_{2d}$ is
nondegenerate. -/
instance instIsNondegeneratePolarizedK3Lattice : (polarizedK3Lattice d).IsNondegenerate :=
  instIsNondegenerateOrthogonalSum (rankOne (-2 * d)) polarizedK3UnimodularBlock

/-- The **distinguished generator** $\gamma_d \in A_{\Lambda_{2d}}$ of the Nikulin discriminant
group of $\Lambda_{2d}$, supported on `rankOneClass (-2 * d)` and `0` on the unimodular block. -/
noncomputable def polarizedK3DiscGen : (polarizedK3Lattice d).DiscriminantGroup :=
  ((rankOne (-2 * d)).discriminantGroupOrthogonalSumEquiv polarizedK3UnimodularBlock).symm
    (rankOneClass (-2 * d), 0)

/-- Definitional expansion of the distinguished discriminant generator `polarizedK3DiscGen d`. -/
theorem polarizedK3DiscGen_def :
    polarizedK3DiscGen d =
      ((rankOne (-2 * d)).discriminantGroupOrthogonalSumEquiv polarizedK3UnimodularBlock).symm
        (rankOneClass (-2 * d), 0) := rfl

/-- Under the orthogonal-sum discriminant splitting, `polarizedK3DiscGen d` maps to
`(rankOneClass (-2 * d), 0)`. -/
@[simp, grind =] theorem discriminantGroupOrthogonalSumEquiv_polarizedK3DiscGen :
    ((rankOne (-2 * d)).discriminantGroupOrthogonalSumEquiv polarizedK3UnimodularBlock)
        (polarizedK3DiscGen d) = (rankOneClass (-2 * d), 0) :=
  LinearEquiv.apply_symm_apply _ (rankOneClass (-2 * d), 0)

/-- The **canonical cyclic Nikulin discriminant isomorphism**
$A_{\Lambda_{2d}} \xrightarrow{\sim} \mathbb{Z} / 2|d|\mathbb{Z}$ sending
$\gamma_d \mapsto \overline{1}$. -/
noncomputable def polarizedK3DiscEquiv :
    (polarizedK3Lattice d).DiscriminantGroup ≃+ ZMod (2 * d.natAbs) :=
  (((rankOne (-2 * d)).discriminantGroupOrthogonalSumEquiv
      polarizedK3UnimodularBlock).toAddEquiv.trans
    { toFun := Prod.fst
      invFun := fun m ↦ (m, 0)
      left_inv := fun p ↦ Prod.ext rfl (Subsingleton.elim 0 p.2)
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }).trans
    ((rankOneDiscriminantEquiv (-2 * d)).trans
      (Eq.ndrec (motive := fun k ↦ ZMod (-2 * d).natAbs ≃+ ZMod k)
        (AddEquiv.refl (ZMod (-2 * d).natAbs)) (by exact natAbs_neg_two_mul_eq d)))

/-- `polarizedK3DiscEquiv d` sends the distinguished generator $\gamma_d$ to `1`. -/
@[simp, grind =] theorem polarizedK3DiscEquiv_polarizedK3DiscGen :
    polarizedK3DiscEquiv d (polarizedK3DiscGen d) = 1 := by
  let g₀ : ((rankOne (-2 * d)).orthogonalSum polarizedK3UnimodularBlock).DiscriminantGroup :=
    polarizedK3DiscGen d
  have heq : (rankOne (-2 * d)).discriminantGroupOrthogonalSumEquiv polarizedK3UnimodularBlock g₀ =
      (rankOneClass (-2 * d), 0) :=
    discriminantGroupOrthogonalSumEquiv_polarizedK3DiscGen d
  change (Eq.ndrec (motive := fun k ↦ ZMod (-2 * d).natAbs ≃+ ZMod k)
        (AddEquiv.refl (ZMod (-2 * d).natAbs)) (by exact natAbs_neg_two_mul_eq d))
      (rankOneDiscriminantEquiv (-2 * d)
        ((rankOne (-2 * d)).discriminantGroupOrthogonalSumEquiv polarizedK3UnimodularBlock g₀).1) =
    1
  rw [heq]
  dsimp only
  rw [rankOneDiscriminantEquiv_rankOneClass, zmod_eq_rec_one]

/-- `polarizedK3DiscEquiv d` maps $k \cdot \gamma_d$ to $(k : \mathrm{ZMod}(2 |d|))$. -/
@[simp, grind =] theorem polarizedK3DiscEquiv_zsmul_polarizedK3DiscGen (k : ℤ) :
    polarizedK3DiscEquiv d (k • polarizedK3DiscGen d) = (k : ZMod (2 * d.natAbs)) := by
  rw [map_zsmul, polarizedK3DiscEquiv_polarizedK3DiscGen, zsmul_eq_mul, mul_one]

/-- Every element of $A_{\Lambda_{2d}}$ is an integer multiple of $\gamma_d$. -/
theorem span_polarizedK3DiscGen_eq_top :
    Submodule.span ℤ {polarizedK3DiscGen d} =
      (⊤ : Submodule ℤ (polarizedK3Lattice d).DiscriminantGroup) := by
  rw [eq_top_iff]
  rintro (x : ((rankOne (-2 * d)).orthogonalSum polarizedK3UnimodularBlock).DiscriminantGroup) -
  let eqv := (rankOne (-2 * d)).discriminantGroupOrthogonalSumEquiv polarizedK3UnimodularBlock
  let g₀ : ((rankOne (-2 * d)).orthogonalSum polarizedK3UnimodularBlock).DiscriminantGroup :=
    polarizedK3DiscGen d
  have hx1 : (eqv x).1 ∈ Submodule.span ℤ {rankOneClass (-2 * d)} := by
    rw [span_rankOneClass_eq_top (-2 * d)]; exact Submodule.mem_top
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hx1
  refine Submodule.mem_span_singleton.mpr ⟨k, eqv.injective ?_⟩
  change eqv (k • g₀) = eqv x
  rw [map_zsmul, show eqv g₀ = (rankOneClass (-2 * d), 0) from
      discriminantGroupOrthogonalSumEquiv_polarizedK3DiscGen d, Prod.smul_mk, smul_zero]
  exact Prod.ext hk (Subsingleton.elim 0 (eqv x).2)

/-- **Nikulin discriminant bilinear pairing on $\Lambda_{2d}$**:
$b_{\Lambda_{2d}}(k \gamma_d, l \gamma_d) = -\frac{k l}{2 d} \bmod \mathbb{Z}$. -/
@[grind =] theorem discriminantPairing_zsmul_polarizedK3DiscGen (k l : ℤ) :
    (polarizedK3Lattice d).discriminantPairing
        (k • polarizedK3DiscGen d) (l • polarizedK3DiscGen d) =
      ((-(k * l : ℚ) / (2 * (d : ℚ))) : AddCircle (1 : ℚ)) := by
  have hd : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (NeZero.ne d)
  let M₀ := (rankOne (-2 * d)).orthogonalSum polarizedK3UnimodularBlock
  let iso := (rankOne (-2 * d)).discriminantBilinearIsometryOrthogonalSum
    polarizedK3UnimodularBlock
  let g₀ : M₀.DiscriminantGroup := polarizedK3DiscGen d
  let x : M₀.DiscriminantGroup := k • g₀
  let y : M₀.DiscriminantGroup := l • g₀
  have hiso_x : iso x = (k • rankOneClass (-2 * d), 0) := by
    rw [discriminantBilinearIsometryOrthogonalSum_apply, map_zsmul,
      show (rankOne (-2 * d)).discriminantGroupOrthogonalSumEquiv polarizedK3UnimodularBlock g₀ =
        (rankOneClass (-2 * d), 0) from discriminantGroupOrthogonalSumEquiv_polarizedK3DiscGen d,
      Prod.smul_mk, smul_zero]
    rfl
  have hiso_y : iso y = (l • rankOneClass (-2 * d), 0) := by
    rw [discriminantBilinearIsometryOrthogonalSum_apply, map_zsmul,
      show (rankOne (-2 * d)).discriminantGroupOrthogonalSumEquiv polarizedK3UnimodularBlock g₀ =
        (rankOneClass (-2 * d), 0) from discriminantGroupOrthogonalSumEquiv_polarizedK3DiscGen d,
      Prod.smul_mk, smul_zero]
    rfl
  have h1 := (iso.map_pairing x y).trans (M₀.discriminantBilinearModule_pairing x y)
  change M₀.discriminantPairing x y = _
  rw [← h1]
  erw [hiso_x, hiso_y, FiniteBilinearModule.prod_pairing]
  dsimp only
  rw [(rankOne (-2 * d)).discriminantBilinearModule_pairing, map_zero, add_zero,
    discriminantPairing_zsmul_rankOneClass]
  congr 1; push_cast; field_simp

/-- Self-pairing of the generator $\gamma_d \in A_{\Lambda_{2d}}$:
$b_{\Lambda_{2d}}(\gamma_d, \gamma_d) = -\frac{1}{2 d} \bmod \mathbb{Z}$. -/
@[simp, grind =] theorem discriminantPairing_polarizedK3DiscGen_self :
    (polarizedK3Lattice d).discriminantPairing (polarizedK3DiscGen d) (polarizedK3DiscGen d) =
      ((-(1 : ℚ) / (2 * (d : ℚ))) : AddCircle (1 : ℚ)) := by
  simpa using discriminantPairing_zsmul_polarizedK3DiscGen d 1 1

/-- **Nikulin discriminant half-norm quadratic form on $\Lambda_{2d}$**:
$q_{\Lambda_{2d}}(k \gamma_d) = -\frac{k^2}{4 d} \bmod \mathbb{Z}$. -/
@[simp, grind =] theorem discriminantQuadraticMap_zsmul_polarizedK3DiscGen (k : ℤ) :
    (polarizedK3Lattice d).discriminantQuadraticMap (isEven_polarizedK3Lattice d)
        (k • polarizedK3DiscGen d) =
      ((-(k ^ 2 : ℚ) / (4 * (d : ℚ))) : AddCircle (1 : ℚ)) := by
  have hd : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (NeZero.ne d)
  have hev : Even (-2 * d) := ⟨-d, by ring⟩
  let M₀ := (rankOne (-2 * d)).orthogonalSum polarizedK3UnimodularBlock
  let hL := (isEven_rankOne_iff (-2 * d)).mpr hev
  let hM := isEven_polarizedK3UnimodularBlock
  let iso := (rankOne (-2 * d)).discriminantQuadraticIsometryOrthogonalSum
    polarizedK3UnimodularBlock hL hM
  let g₀ : M₀.DiscriminantGroup := polarizedK3DiscGen d
  let x : M₀.DiscriminantGroup := k • g₀
  have hiso_x : iso x = (k • rankOneClass (-2 * d), 0) := by
    rw [discriminantQuadraticIsometryOrthogonalSum_apply, map_zsmul,
      show (rankOne (-2 * d)).discriminantGroupOrthogonalSumEquiv polarizedK3UnimodularBlock g₀ =
        (rankOneClass (-2 * d), 0) from discriminantGroupOrthogonalSumEquiv_polarizedK3DiscGen d,
      Prod.smul_mk, smul_zero]
    rfl
  have h1 := (iso.map_app x).trans
    (M₀.discriminantQuadraticModule_quadratic ((isEven_orthogonalSum_iff _ _).mpr ⟨hL, hM⟩) x)
  change M₀.discriminantQuadraticMap _ x = _
  rw [← h1]
  erw [hiso_x, FiniteQuadraticModule.prod_quadratic]
  rw [(rankOne (-2 * d)).discriminantQuadraticModule_quadratic hL,
    QuadraticMap.map_zero, add_zero, discriminantQuadraticMap_zsmul_rankOneClass (-2 * d) hev k]
  congr 1; push_cast; field_simp; ring

/-- Half-norm quadratic value of the generator $\gamma_d \in A_{\Lambda_{2d}}$:
$q_{\Lambda_{2d}}(\gamma_d) = -\frac{1}{4 d} \bmod \mathbb{Z}$. -/
@[simp, grind =] theorem discriminantQuadraticMap_polarizedK3DiscGen :
    (polarizedK3Lattice d).discriminantQuadraticMap (isEven_polarizedK3Lattice d)
        (polarizedK3DiscGen d) = ((-(1 : ℚ) / (4 * (d : ℚ))) : AddCircle (1 : ℚ)) := by
  simpa using discriminantQuadraticMap_zsmul_polarizedK3DiscGen d 1

end NikulinDiscriminant

end AlgebraicGeometry

module

public import PaperLib.RepresentationTheory.SphericalUnitaryBaseChangeHecke.UnramifiedFundamentalLemma

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Unramified Base-Change Unit Matching on `U(1)` and `U(1, 1)`

Proves unconditionally under standard Lean axioms:
1. **Rank-1 (`U(1)`) unramified base-change unit matching**: Galois base-change involution and norm
   `δ ↦ δ σ(δ)⁻¹` on `Eˣ`, Hilbert's Theorem 90 surjectivity onto `E^1`, and exact twisted coset
   count (`1` for even valuation, `0` for odd valuation).
2. **Rank-2 (`U(1, 1)`) unramified base-change unit matching**: outer involution
   `θ(g) = H (g^{σ,⊤})⁻¹ H` on `GL_2(E)` and norm `N(δ) = δ θ(δ)`, the exact lattice identity
   `g⁻¹ δ θ(g) ∈ GL_2(O_E) ↔ δ • L♯ = L`, lower-triangular shell classification of even (`δ`) and
   odd (`ϖ δ`) base-change fixed lattices matching `SelfDualFixed` and `PiModularFixed`, and both
   stable and `κ`-twisted base-change unit matching.
-/

public section

open Matrix

namespace UnitaryEndoscopy

open scoped UnitaryEndoscopy.UnramifiedQuadraticDVR

/-! ## Section 2: Unramified Base-Change Unit Matching on `U(1)` -/

section U1BaseChange

namespace UnramifiedQuadraticDVR

/-- The star involution on units `D.quadRingˣ`. -/
def starUnits (D : UnramifiedQuadraticDVR) (u : D.quadRingˣ) : D.quadRingˣ where
  val := star (u : D.quadRing)
  inv := star ((u⁻¹ : D.quadRingˣ) : D.quadRing)
  val_inv := by rw [← star_mul, Units.inv_mul, star_one]
  inv_val := by rw [← star_mul, Units.mul_inv, star_one]

@[simp] theorem coe_starUnits (D : UnramifiedQuadraticDVR) (u : D.quadRingˣ) :
    ((D.starUnits u : D.quadRingˣ) : D.quadRing) = star (u : D.quadRing) := by rfl

@[simp] theorem coe_inv_starUnits (D : UnramifiedQuadraticDVR) (u : D.quadRingˣ) :
    (((D.starUnits u)⁻¹ : D.quadRingˣ) : D.quadRing) =
      star ((u⁻¹ : D.quadRingˣ) : D.quadRing) := by rfl

/-- The `U(1)` norm element `u * (star u)⁻¹ ∈ D.quadRing` of a unit `u : D.quadRingˣ`. -/
def u1NormOfUnit (D : UnramifiedQuadraticDVR) (u : D.quadRingˣ) : D.quadRing :=
  ((u * (D.starUnits u)⁻¹ : D.quadRingˣ) : D.quadRing)

theorem u1NormOfUnit_def (D : UnramifiedQuadraticDVR) (u : D.quadRingˣ) :
    D.u1NormOfUnit u = (u : D.quadRing) * star ((u⁻¹ : D.quadRingˣ) : D.quadRing) := by rfl

/-- Every `u1NormOfUnit D u` has norm `1`. -/
theorem norm_u1NormOfUnit (D : UnramifiedQuadraticDVR) (u : D.quadRingˣ) :
    (D.u1NormOfUnit u).norm = 1 := by
  rw [u1NormOfUnit_def, map_mul QuadraticAlgebra.norm]
  have hstar : (star ((u⁻¹ : D.quadRingˣ) : D.quadRing)).norm =
      ((u⁻¹ : D.quadRingˣ) : D.quadRing).norm := by
    simp [QuadraticAlgebra.norm_def]
  rw [hstar, ← map_mul QuadraticAlgebra.norm, Units.mul_inv, map_one]

/-- The `U(1)` base-change involution `z ↦ (σ z)⁻¹` on `D.quadFieldˣ`. -/
noncomputable def u1BaseChangeInvolution (D : UnramifiedQuadraticDVR) :
    D.quadFieldˣ ≃* D.quadFieldˣ where
  toFun z := (Units.map D.quadSigma.toMonoidHom z)⁻¹
  invFun z := (Units.map D.quadSigma.toMonoidHom z)⁻¹
  left_inv z := by
    apply Units.ext
    simp only [Units.val_inv_eq_inv_val, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, map_inv₀, inv_inv]
    exact D.quadSigma_involutive _
  right_inv z := by
    apply Units.ext
    simp only [Units.val_inv_eq_inv_val, Units.coe_map, RingHom.toMonoidHom_eq_coe,
      MonoidHom.coe_ofClass, map_inv₀, inv_inv]
    exact D.quadSigma_involutive _
  map_mul' z w := by
    apply Units.ext
    simp only [Units.val_inv_eq_inv_val, Units.val_mul, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_mul, mul_inv]

theorem u1BaseChangeInvolution_involutive (D : UnramifiedQuadraticDVR) :
    Function.Involutive D.u1BaseChangeInvolution := fun z ↦
  D.u1BaseChangeInvolution.left_inv z

/-- The `U(1)` base-change norm `N_1(δ) = δ * σ(δ)⁻¹` on `D.quadFieldˣ`. -/
noncomputable def u1BaseChangeNorm (D : UnramifiedQuadraticDVR) (δ : D.quadFieldˣ) :
    D.quadFieldˣ :=
  δ * D.u1BaseChangeInvolution δ

theorem coe_u1BaseChangeNorm (D : UnramifiedQuadraticDVR) (δ : D.quadFieldˣ) :
    (D.u1BaseChangeNorm δ : D.quadField) =
      (δ : D.quadField) * (D.quadSigma (δ : D.quadField))⁻¹ := by
  simp only [u1BaseChangeNorm, u1BaseChangeInvolution, MulEquiv.coe_mk, Equiv.coe_fn_mk,
    Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass]

/-- The `U(1)` base-change norm lands in the norm-1 torus `E^1 = {γ | σ(γ) * γ = 1}`. -/
theorem u1BaseChangeNorm_mem_normOne (D : UnramifiedQuadraticDVR) (δ : D.quadFieldˣ) :
    D.quadSigma (D.u1BaseChangeNorm δ : D.quadField) *
      (D.u1BaseChangeNorm δ : D.quadField) = 1 := by
  rw [coe_u1BaseChangeNorm, map_mul, map_inv₀, D.quadSigma_involutive]
  have h1 : (δ : D.quadField) ≠ 0 := δ.ne_zero
  have h2 : D.quadSigma (δ : D.quadField) ≠ 0 :=
    fun h ↦ h1 (by have := congrArg D.quadSigma h; rwa [D.quadSigma_involutive, map_zero] at this)
  field_simp [h1, h2]

/-- Invariance of `u1BaseChangeNorm` under twisted conjugation `δ ↦ x * δ * σ(x)`. -/
theorem u1BaseChangeNorm_twistedConj (D : UnramifiedQuadraticDVR) (x δ : D.quadFieldˣ) :
    D.u1BaseChangeNorm (x * δ * (D.u1BaseChangeInvolution x)⁻¹) = D.u1BaseChangeNorm δ := by
  apply Units.ext
  rw [coe_u1BaseChangeNorm, coe_u1BaseChangeNorm]
  have hinv : (((D.u1BaseChangeInvolution x)⁻¹ : D.quadFieldˣ) : D.quadField) =
      D.quadSigma (x : D.quadField) := by
    simp only [u1BaseChangeInvolution, MulEquiv.coe_mk, Equiv.coe_fn_mk, inv_inv, Units.coe_map,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
  simp only [Units.val_mul, hinv]
  have hx : (x : D.quadField) ≠ 0 := x.ne_zero
  have hσx : D.quadSigma (x : D.quadField) ≠ 0 :=
    fun h ↦ hx (by have := congrArg D.quadSigma h; rwa [D.quadSigma_involutive, map_zero] at this)
  have hσδ : D.quadSigma (δ : D.quadField) ≠ 0 :=
    fun h ↦ δ.ne_zero
      (by have := congrArg D.quadSigma h; rwa [D.quadSigma_involutive, map_zero] at this)
  rw [map_mul, map_mul, D.quadSigma_involutive]
  field_simp [hx, hσx, hσδ]

/-- **Hilbert's Theorem 90 for `U(1)`**: every norm-1 element `γ ∈ E^1` arises as
`D.u1BaseChangeNorm δ = δ * σ(δ)⁻¹` for some `δ ∈ Eˣ`. -/
theorem exists_u1BaseChangeNorm_eq (D : UnramifiedQuadraticDVR) (γ : D.quadFieldˣ)
    (hγ : D.quadSigma (γ : D.quadField) * (γ : D.quadField) = 1) :
    ∃ δ : D.quadFieldˣ, D.u1BaseChangeNorm δ = γ := by
  by_cases hm : (γ : D.quadField) = -1
  · let s0 : D.quadRing := ⟨0, 1⟩
    let s : D.quadField := algebraMap D.quadRing D.quadField s0
    have hs_ne : s ≠ 0 := fun h ↦ one_ne_zero (congrArg QuadraticAlgebra.im
      (D.algebraMap_quad_injective (h.trans (map_zero _).symm)))
    refine ⟨Units.mk0 s hs_ne, Units.ext ?_⟩
    rw [coe_u1BaseChangeNorm, Units.val_mk0, hm]
    have hσs : D.quadSigma s = -s := by
      rw [show s = algebraMap D.quadRing D.quadField s0 from rfl, D.quadSigma_algebraMap,
        ← map_neg]
      congr 1
      exact QuadraticAlgebra.ext (by simp [s0]) (by simp [s0])
    rw [hσs, inv_neg, mul_neg, mul_inv_cancel₀ hs_ne]
  · have h1γ : (1 : D.quadField) + (γ : D.quadField) ≠ 0 := fun h ↦
      hm (eq_neg_of_add_eq_zero_right h)
    refine ⟨Units.mk0 (1 + (γ : D.quadField)) h1γ, Units.ext ?_⟩
    rw [coe_u1BaseChangeNorm, Units.val_mk0, map_add, map_one]
    have hσγ : D.quadSigma (γ : D.quadField) = (γ : D.quadField)⁻¹ :=
      eq_inv_of_mul_eq_one_left hγ
    rw [hσγ]
    have hγ0 : (γ : D.quadField) ≠ 0 := γ.ne_zero
    have hden : 1 + (γ : D.quadField)⁻¹ ≠ 0 := by
      intro h
      have := congrArg ((γ : D.quadField) * ·) h
      rw [mul_add, mul_one, mul_inv_cancel₀ hγ0, mul_zero, add_comm] at this
      exact h1γ this
    have hEq : (1 + (γ : D.quadField)) = (γ : D.quadField) * (1 + (γ : D.quadField)⁻¹) := by
      rw [mul_add, mul_one, mul_inv_cancel₀ hγ0, add_comm]
    rw [hEq, mul_assoc, mul_inv_cancel₀ hden, mul_one]

/-- The set of `O_Eˣ`-cosets `ϖ^k O_Eˣ` in `Eˣ / O_Eˣ ≃ ℤ` whose twisted conjugate
`ϖ^k δ σ(ϖ^k) = ϖ^{2k} δ` lies in `O_Eˣ`. -/
def U1BaseChangeOrbit (D : UnramifiedQuadraticDVR) (δ : D.quadFieldˣ) : Type _ :=
  {k : ℤ // ∃ u : D.quadRingˣ,
    (D.ϖUnit : D.quadField) ^ (2 * k) * (δ : D.quadField) =
      algebraMap D.quadRing D.quadField u}

/-- Valuation uniqueness for `D.ϖUnit ^ n * u = u'`: forces `n = 0`. -/
theorem eq_zero_of_zpow_ϖUnit_mul_unit (D : UnramifiedQuadraticDVR) {n : ℤ}
    {u v : D.quadRingˣ}
    (h : (D.ϖUnit : D.quadField) ^ n * algebraMap D.quadRing D.quadField u =
      algebraMap D.quadRing D.quadField v) : n = 0 := by
  have h1 : (D.ϖUnit : D.quadField) ^ n =
      algebraMap D.quadRing D.quadField ((v * u⁻¹ : D.quadRingˣ) : D.quadRing) := by
    have hu : algebraMap D.quadRing D.quadField (u : D.quadRing) ≠ 0 :=
      fun h0 ↦ u.ne_zero (D.algebraMap_quad_injective (by rwa [map_zero]))
    calc (D.ϖUnit : D.quadField) ^ n
        = (D.ϖUnit : D.quadField) ^ n * algebraMap D.quadRing D.quadField u *
            algebraMap D.quadRing D.quadField ((u⁻¹ : D.quadRingˣ) : D.quadRing) := by
          rw [mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
      _ = algebraMap D.quadRing D.quadField ((v * u⁻¹ : D.quadRingˣ) : D.quadRing) := by
          rw [h, ← map_mul]; rfl
  have h2 : (D.ϖUnit : D.quadField) ^ (-n) =
      algebraMap D.quadRing D.quadField ((u * v⁻¹ : D.quadRingˣ) : D.quadRing) := by
    have hv : algebraMap D.quadRing D.quadField (v : D.quadRing) ≠ 0 :=
      fun h0 ↦ v.ne_zero (D.algebraMap_quad_injective (by rwa [map_zero]))
    calc (D.ϖUnit : D.quadField) ^ (-n)
        = ((D.ϖUnit : D.quadField) ^ n)⁻¹ := zpow_neg _ _
      _ = (algebraMap D.quadRing D.quadField ((v * u⁻¹ : D.quadRingˣ) : D.quadRing))⁻¹ := by
          rw [h1]
      _ = algebraMap D.quadRing D.quadField ((u * v⁻¹ : D.quadRingˣ) : D.quadRing) := by
          apply inv_eq_of_mul_eq_one_right
          rw [← map_mul, show ((v * u⁻¹ : D.quadRingˣ) : D.quadRing) *
              ((u * v⁻¹ : D.quadRingˣ) : D.quadRing) = 1 by
            change ((v * u⁻¹) * (u * v⁻¹) : D.quadRingˣ).1 = 1
            rw [mul_assoc, ← mul_assoc u⁻¹, inv_mul_cancel, one_mul, mul_inv_cancel]; rfl,
            map_one]
  have hge : 0 ≤ n := (D.zpow_ϖUnit_mem_range_iff n).mp ⟨_, h1.symm⟩
  have hle : 0 ≤ -n := (D.zpow_ϖUnit_mem_range_iff (-n)).mp ⟨_, h2.symm⟩
  omega

/-- **Unconditional Unramified Base-Change Unit Matching on `U(1)` (even valuation)**:
when `δ = ϖ^{2k} u` with `u ∈ O_Eˣ`, the twisted orbit set `U1BaseChangeOrbit D δ` is in
bijection with `Unit` (`card = 1`), matching `O_{N_1(δ)}(1_{U(1)(O_F)}) = 1`. -/
noncomputable def u1BaseChangeOrbitEquivUnit (D : UnramifiedQuadraticDVR) (δ : D.quadFieldˣ)
    (k : ℤ) (u : D.quadRingˣ)
    (hδ : (δ : D.quadField) =
      (D.ϖUnit : D.quadField) ^ (2 * k) * algebraMap D.quadRing D.quadField u) :
    D.U1BaseChangeOrbit δ ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨-k, u, by
    rw [hδ, ← mul_assoc, ← zpow_add₀ D.ϖUnit.ne_zero, show 2 * -k + 2 * k = 0 by ring,
      zpow_zero, one_mul]⟩
  left_inv := fun ⟨j, v, hj⟩ ↦ by
    apply Subtype.ext
    change -k = j
    have hmul : (D.ϖUnit : D.quadField) ^ (2 * j + 2 * k) *
        algebraMap D.quadRing D.quadField u = algebraMap D.quadRing D.quadField v := by
      rw [zpow_add₀ D.ϖUnit.ne_zero, mul_assoc, ← hδ, hj]
    have hzero := D.eq_zero_of_zpow_ϖUnit_mul_unit hmul
    omega
  right_inv := fun () ↦ rfl

/-- **Unconditional Unramified Base-Change Unit Matching on `U(1)` (odd valuation)**:
when `δ = ϖ^{2k + 1} u` with `u ∈ O_Eˣ`, the twisted orbit set `U1BaseChangeOrbit D δ` is empty
(`card = 0`). -/
theorem u1BaseChangeOrbit_isEmpty_of_odd (D : UnramifiedQuadraticDVR) (δ : D.quadFieldˣ)
    (k : ℤ) (u : D.quadRingˣ)
    (hδ : (δ : D.quadField) =
      (D.ϖUnit : D.quadField) ^ (2 * k + 1) * algebraMap D.quadRing D.quadField u) :
    IsEmpty (D.U1BaseChangeOrbit δ) := by
  refine ⟨fun ⟨j, v, hj⟩ ↦ ?_⟩
  have hmul : (D.ϖUnit : D.quadField) ^ (2 * j + (2 * k + 1)) *
      algebraMap D.quadRing D.quadField u = algebraMap D.quadRing D.quadField v := by
    rw [zpow_add₀ D.ϖUnit.ne_zero, mul_assoc, ← hδ, hj]
  have hzero := D.eq_zero_of_zpow_ϖUnit_mul_unit hmul
  omega

end UnramifiedQuadraticDVR

end U1BaseChange

/-! ## Section 3: Unramified Base-Change Unit Matching on `U(1, 1)` -/

section U11BaseChange

namespace UnramifiedQuadraticDVR

/-- The Hermitian form `H = diag(1, -1)` as an element of `GL (Fin 2) D.quadField`. -/
noncomputable def u11FormGL (D : UnramifiedQuadraticDVR) : GL (Fin 2) D.quadField :=
  GeneralLinearGroup.mk'' D.u11Form D.u11Form_det_isUnit

theorem u11FormGL_mul_self (D : UnramifiedQuadraticDVR) :
    D.u11FormGL * D.u11FormGL = 1 := by
  apply Units.ext
  change D.u11Form * D.u11Form = 1
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> simp [D.u11Form_def, Matrix.mul_apply, Fin.sum_univ_two]

theorem inv_u11FormGL (D : UnramifiedQuadraticDVR) : D.u11FormGL⁻¹ = D.u11FormGL :=
  inv_eq_of_mul_eq_one_right D.u11FormGL_mul_self

theorem sigmaTransposeGL_u11FormGL (D : UnramifiedQuadraticDVR) :
    BruhatTits.sigmaTransposeGL D.quadSigma D.u11FormGL = D.u11FormGL := by
  apply Units.ext
  rw [BruhatTits.coe_sigmaTransposeGL]
  exact D.u11Form_herm

/-- The unitary base-change outer involution `θ(g) = H⁻¹ (g^{σ,⊤})⁻¹ H` on
`GL (Fin 2) D.quadField`. -/
noncomputable def u11BaseChangeInvolution (D : UnramifiedQuadraticDVR) :
    GL (Fin 2) D.quadField ≃* GL (Fin 2) D.quadField where
  toFun g := D.u11FormGL * (BruhatTits.sigmaTransposeGL D.quadSigma g)⁻¹ * D.u11FormGL
  invFun g := D.u11FormGL * (BruhatTits.sigmaTransposeGL D.quadSigma g)⁻¹ * D.u11FormGL
  left_inv g := by
    simp only [BruhatTits.sigmaTransposeGL_mul, BruhatTits.sigmaTransposeGL_inv,
      D.sigmaTransposeGL_u11FormGL,
      BruhatTits.sigmaTransposeGL_sigmaTransposeGL D.quadSigma_involutive,
      _root_.mul_inv_rev, inv_inv, D.inv_u11FormGL, mul_assoc]
    rw [← mul_assoc D.u11FormGL D.u11FormGL, D.u11FormGL_mul_self, one_mul, mul_one]
  right_inv g := by
    simp only [BruhatTits.sigmaTransposeGL_mul, BruhatTits.sigmaTransposeGL_inv,
      D.sigmaTransposeGL_u11FormGL,
      BruhatTits.sigmaTransposeGL_sigmaTransposeGL D.quadSigma_involutive,
      _root_.mul_inv_rev, inv_inv, D.inv_u11FormGL, mul_assoc]
    rw [← mul_assoc D.u11FormGL D.u11FormGL, D.u11FormGL_mul_self, one_mul, mul_one]
  map_mul' g h := by
    simp only [BruhatTits.sigmaTransposeGL_mul, _root_.mul_inv_rev, mul_assoc]
    rw [← mul_assoc D.u11FormGL D.u11FormGL, D.u11FormGL_mul_self, one_mul]

theorem u11BaseChangeInvolution_involutive (D : UnramifiedQuadraticDVR) :
    Function.Involutive D.u11BaseChangeInvolution := fun g ↦
  D.u11BaseChangeInvolution.left_inv g

/-- `D.u11FormGL` stabilizes the standard lattice `O_E²`. -/
theorem u11FormGL_mem_stabilizer (D : UnramifiedQuadraticDVR) :
    D.u11FormGL ∈ MulAction.stabilizer (GL (Fin 2) D.quadField)
      (BruhatTits.stdLattice D.quadRing D.quadField 2) := by
  apply D.mem_stabilizer_of_entries_det_unit
  · intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨1, by simp [u11FormGL, D.u11Form_def]⟩
    · exact ⟨0, by simp [u11FormGL, D.u11Form_def]⟩
    · exact ⟨0, by simp [u11FormGL, D.u11Form_def]⟩
    · exact ⟨-1, by simp [u11FormGL, D.u11Form_def]⟩
  · refine ⟨-1, ?_⟩
    change D.u11Form.det = algebraMap D.quadRing D.quadField (-1 : D.quadRing)
    simp [D.u11Form_def]

/-- Exact geometric meaning of `u11BaseChangeInvolution`: `θ(g) • O_E² = (g • O_E²)♯`. -/
theorem u11BaseChangeInvolution_smul_stdLattice (D : UnramifiedQuadraticDVR)
    (g : GL (Fin 2) D.quadField) :
    D.u11BaseChangeInvolution g • BruhatTits.stdLattice D.quadRing D.quadField 2 =
      D.dualLat (g • BruhatTits.stdLattice D.quadRing D.quadField 2) := by
  rw [D.dualLat_def, BruhatTits.dualLattice_smul_stdLattice]
  change (D.u11FormGL * (BruhatTits.sigmaTransposeGL D.quadSigma g)⁻¹ * D.u11FormGL) •
      BruhatTits.stdLattice D.quadRing D.quadField 2 =
    (D.u11FormGL⁻¹ * (BruhatTits.sigmaTransposeGL D.quadSigma g)⁻¹) •
      BruhatTits.stdLattice D.quadRing D.quadField 2
  rw [D.inv_u11FormGL, mul_smul, MulAction.mem_stabilizer_iff.mp D.u11FormGL_mem_stabilizer]

/-- The `GL_2(E) → U(1, 1)` base-change norm map `N(δ) = δ * θ(δ)`. -/
noncomputable def u11BaseChangeNorm (D : UnramifiedQuadraticDVR) (δ : GL (Fin 2) D.quadField) :
    GL (Fin 2) D.quadField :=
  δ * D.u11BaseChangeInvolution δ

theorem u11BaseChangeNorm_twistedConj (D : UnramifiedQuadraticDVR)
    (x δ : GL (Fin 2) D.quadField) :
    D.u11BaseChangeNorm (x⁻¹ * δ * D.u11BaseChangeInvolution x) =
      x⁻¹ * D.u11BaseChangeNorm δ * x := by
  simp only [u11BaseChangeNorm, map_mul, map_inv, D.u11BaseChangeInvolution_involutive x, mul_assoc]
  rw [← mul_assoc (D.u11BaseChangeInvolution x), mul_inv_cancel, one_mul]

/-- Exact lattice characterization of the `GL_2(E)` base-change twisted orbital integral of
`1_{GL_2(O_E)}`: `g⁻¹ δ θ(g) ∈ GL_2(O_E) ↔ δ • L♯ = L` for `L = g • O_E²`. -/
theorem mem_stabilizer_twistedConj_iff_smul_dualLat (D : UnramifiedQuadraticDVR)
    (δ g : GL (Fin 2) D.quadField) :
    g⁻¹ * δ * D.u11BaseChangeInvolution g ∈
        MulAction.stabilizer (GL (Fin 2) D.quadField)
          (BruhatTits.stdLattice D.quadRing D.quadField 2) ↔
      δ • D.dualLat (g • BruhatTits.stdLattice D.quadRing D.quadField 2) =
        g • BruhatTits.stdLattice D.quadRing D.quadField 2 := by
  rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul,
    D.u11BaseChangeInvolution_smul_stdLattice, inv_smul_eq_iff]

/-- Every lattice `L` satisfying `δ • L♯ = L` is fixed by the base-change norm `N(δ) = δ θ(δ)`. -/
theorem u11BaseChangeNorm_smul_of_smul_dualLat (D : UnramifiedQuadraticDVR)
    {δ : GL (Fin 2) D.quadField}
    {L : BruhatTits.FullRankLattice D.quadRing D.quadField 2}
    (hL : δ • D.dualLat L = L) : D.u11BaseChangeNorm δ • L = L := by
  rcases D.exists_lowerTriGL_smul_stdLattice L with ⟨r, s, c, rfl⟩
  let g := D.lowerTriGL r s c
  have h1 : D.dualLat (δ • D.dualLat (g • BruhatTits.stdLattice D.quadRing D.quadField 2)) =
      D.u11BaseChangeInvolution δ • (g • BruhatTits.stdLattice D.quadRing D.quadField 2) := by
    rw [← D.u11BaseChangeInvolution_smul_stdLattice g, ← mul_smul,
      ← D.u11BaseChangeInvolution_smul_stdLattice (δ * D.u11BaseChangeInvolution g),
      map_mul, D.u11BaseChangeInvolution_involutive g, mul_smul]
  have h2 : D.u11BaseChangeInvolution δ • (g • BruhatTits.stdLattice D.quadRing D.quadField 2) =
      D.dualLat (g • BruhatTits.stdLattice D.quadRing D.quadField 2) := by
    rw [← h1, hL]
  rw [u11BaseChangeNorm, mul_smul, h2, hL]

/-- Diagonal matrix `diag(δ₁, δ₂) ∈ GL (Fin 2) D.quadField` from units `δ₁, δ₂ : D.quadRingˣ`. -/
def diagGLOfUnits (D : UnramifiedQuadraticDVR) (δ₁ δ₂ : D.quadRingˣ) :
    GL (Fin 2) D.quadField where
  val := Matrix.diagonal ![algebraMap D.quadRing D.quadField δ₁,
    algebraMap D.quadRing D.quadField δ₂]
  inv := Matrix.diagonal ![algebraMap D.quadRing D.quadField ((δ₁⁻¹ : D.quadRingˣ) : D.quadRing),
    algebraMap D.quadRing D.quadField ((δ₂⁻¹ : D.quadRingˣ) : D.quadRing)]
  val_inv := Matrix.ext fun i j ↦ by
    have h1 : algebraMap D.quadRing D.quadField (δ₁ : D.quadRing) ≠ 0 :=
      fun h ↦ δ₁.ne_zero (D.algebraMap_quad_injective (h.trans (map_zero _).symm))
    have h2 : algebraMap D.quadRing D.quadField (δ₂ : D.quadRing) ≠ 0 :=
      fun h ↦ δ₂.ne_zero (D.algebraMap_quad_injective (h.trans (map_zero _).symm))
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ h1, mul_inv_cancel₀ h2]
  inv_val := Matrix.ext fun i j ↦ by
    have h1 : algebraMap D.quadRing D.quadField (δ₁ : D.quadRing) ≠ 0 :=
      fun h ↦ δ₁.ne_zero (D.algebraMap_quad_injective (h.trans (map_zero _).symm))
    have h2 : algebraMap D.quadRing D.quadField (δ₂ : D.quadRing) ≠ 0 :=
      fun h ↦ δ₂.ne_zero (D.algebraMap_quad_injective (h.trans (map_zero _).symm))
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ h1, inv_mul_cancel₀ h2]

/-- The base-change norm of `diag(δ₁, δ₂)` is `diag(δ₁ σ(δ₁)⁻¹, δ₂ σ(δ₂)⁻¹) ∈ U(1, 1)(O_F)`. -/
theorem u11BaseChangeNorm_diagGLOfUnits (D : UnramifiedQuadraticDVR) (δ₁ δ₂ : D.quadRingˣ) :
    D.u11BaseChangeNorm (D.diagGLOfUnits δ₁ δ₂) =
      D.diagUnitaryGL (D.u1NormOfUnit δ₁) (D.u1NormOfUnit δ₂)
        (D.norm_u1NormOfUnit δ₁) (D.norm_u1NormOfUnit δ₂) := by
  apply Units.ext
  have hσ : (BruhatTits.sigmaTransposeGL D.quadSigma (D.diagGLOfUnits δ₁ δ₂))⁻¹ =
      D.diagGLOfUnits (D.starUnits δ₁)⁻¹ (D.starUnits δ₂)⁻¹ := by
    apply inv_eq_of_mul_eq_one_right
    apply Units.ext
    rw [GeneralLinearGroup.coe_mul, BruhatTits.coe_sigmaTransposeGL]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [diagGLOfUnits, Matrix.mul_apply, Fin.sum_univ_two, ← map_mul,
        ← star_mul]
  rw [u11BaseChangeNorm, show D.u11BaseChangeInvolution (D.diagGLOfUnits δ₁ δ₂) =
      D.u11FormGL * D.diagGLOfUnits (D.starUnits δ₁)⁻¹ (D.starUnits δ₂)⁻¹ * D.u11FormGL by
      change D.u11FormGL * (BruhatTits.sigmaTransposeGL D.quadSigma
        (D.diagGLOfUnits δ₁ δ₂))⁻¹ * D.u11FormGL = _; rw [hσ]]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [diagGLOfUnits, D.coe_diagUnitaryGL, u11FormGL, D.u11Form_def, u1NormOfUnit_def,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- Scaling by `ϖ` preserves the `U(1, 1)` base-change norm: `N(ϖ δ) = N(δ)`. -/
theorem u11BaseChangeNorm_scalar_ϖUnit (D : UnramifiedQuadraticDVR)
    (δ : GL (Fin 2) D.quadField) :
    D.u11BaseChangeNorm (GeneralLinearGroup.scalar (Fin 2) D.ϖUnit * δ) =
      D.u11BaseChangeNorm δ := by
  have hcomm : ∀ (u : D.quadFieldˣ) (g : GL (Fin 2) D.quadField),
      GeneralLinearGroup.scalar (Fin 2) u * g = g * GeneralLinearGroup.scalar (Fin 2) u := by
    intro u g
    apply Units.ext
    have hsc : (GeneralLinearGroup.scalar (Fin 2) u : Matrix (Fin 2) (Fin 2) D.quadField) =
        Matrix.diagonal (fun _ ↦ (u : D.quadField)) := rfl
    rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul, hsc]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_mul,
        add_zero, zero_add]; ring)
  have hσ : BruhatTits.sigmaTransposeGL D.quadSigma (GeneralLinearGroup.scalar (Fin 2) D.ϖUnit) =
      GeneralLinearGroup.scalar (Fin 2) D.ϖUnit := by
    apply Units.ext
    rw [BruhatTits.coe_sigmaTransposeGL]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.scalar, D.star_ϖQuad]
  have hθ : D.u11BaseChangeInvolution (GeneralLinearGroup.scalar (Fin 2) D.ϖUnit) =
      GeneralLinearGroup.scalar (Fin 2) D.ϖUnit⁻¹ := by
    change D.u11FormGL * (BruhatTits.sigmaTransposeGL D.quadSigma
      (GeneralLinearGroup.scalar (Fin 2) D.ϖUnit))⁻¹ * D.u11FormGL = _
    rw [hσ, ← map_inv (GeneralLinearGroup.scalar (Fin 2)), mul_assoc D.u11FormGL,
      hcomm D.ϖUnit⁻¹ D.u11FormGL, ← mul_assoc, D.u11FormGL_mul_self, one_mul]
  rw [u11BaseChangeNorm, map_mul, hθ, u11BaseChangeNorm,
    mul_assoc (GeneralLinearGroup.scalar (Fin 2) D.ϖUnit) δ,
    ← mul_assoc δ (GeneralLinearGroup.scalar (Fin 2) D.ϖUnit⁻¹),
    ← hcomm D.ϖUnit⁻¹ δ, ← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]

/-- Even base-change lattice set `{L | δ • L♯ = L}` (counting `TO_δ(1_{GL_2(O_E)})`). -/
abbrev BaseChangeEvenFixed (D : UnramifiedQuadraticDVR) (δ : GL (Fin 2) D.quadField) :=
  {L : BruhatTits.FullRankLattice D.quadRing D.quadField 2 // δ • D.dualLat L = L}

/-- Odd base-change lattice set `{L | (ϖ δ) • L♯ = L}` (counting `TO_{ϖ δ}(1_{GL_2(O_E)})`). -/
abbrev BaseChangeOddFixed (D : UnramifiedQuadraticDVR) (δ : GL (Fin 2) D.quadField) :=
  {L : BruhatTits.FullRankLattice D.quadRing D.quadField 2 //
    (GeneralLinearGroup.scalar (Fin 2) D.ϖUnit * δ) • D.dualLat L = L}

/-- Key algebraic relation between `star (δ₂ δ₁⁻¹) - δ₂ δ₁⁻¹` and `γ₁ - γ₂`. -/
theorem star_ratio_sub_self_eq (D : UnramifiedQuadraticDVR) (δ₁ δ₂ : D.quadRingˣ) :
    star ((δ₂ * δ₁⁻¹ : D.quadRingˣ) : D.quadRing) - ((δ₂ * δ₁⁻¹ : D.quadRingˣ) : D.quadRing) =
      ((D.starUnits δ₂ * δ₁⁻¹ : D.quadRingˣ) : D.quadRing) *
        (D.u1NormOfUnit δ₁ - D.u1NormOfUnit δ₂) := by
  have h1 : ((D.starUnits δ₂ * δ₁⁻¹ : D.quadRingˣ) : D.quadRing) * D.u1NormOfUnit δ₁ =
      star ((δ₂ * δ₁⁻¹ : D.quadRingˣ) : D.quadRing) := by
    rw [u1NormOfUnit_def, Units.val_mul, Units.val_mul, star_mul, coe_starUnits]
    calc star (δ₂ : D.quadRing) * ((δ₁⁻¹ : D.quadRingˣ) : D.quadRing) *
          ((δ₁ : D.quadRing) * star ((δ₁⁻¹ : D.quadRingˣ) : D.quadRing))
        = star (δ₂ : D.quadRing) *
            (((δ₁⁻¹ : D.quadRingˣ) : D.quadRing) * (δ₁ : D.quadRing)) *
            star ((δ₁⁻¹ : D.quadRingˣ) : D.quadRing) := by ring
      _ = star (δ₂ : D.quadRing) * star ((δ₁⁻¹ : D.quadRingˣ) : D.quadRing) := by
            rw [Units.inv_mul, mul_one]
      _ = star ((δ₁⁻¹ : D.quadRingˣ) : D.quadRing) * star (δ₂ : D.quadRing) := mul_comm _ _
  have h2 : ((D.starUnits δ₂ * δ₁⁻¹ : D.quadRingˣ) : D.quadRing) * D.u1NormOfUnit δ₂ =
      ((δ₂ * δ₁⁻¹ : D.quadRingˣ) : D.quadRing) := by
    rw [u1NormOfUnit_def, Units.val_mul, Units.val_mul, coe_starUnits]
    calc star (δ₂ : D.quadRing) * ((δ₁⁻¹ : D.quadRingˣ) : D.quadRing) *
          ((δ₂ : D.quadRing) * star ((δ₂⁻¹ : D.quadRingˣ) : D.quadRing))
        = (δ₂ : D.quadRing) * ((δ₁⁻¹ : D.quadRingˣ) : D.quadRing) *
            (star (δ₂ : D.quadRing) * star ((δ₂⁻¹ : D.quadRingˣ) : D.quadRing)) := by ring
      _ = (δ₂ : D.quadRing) * ((δ₁⁻¹ : D.quadRingˣ) : D.quadRing) := by
            rw [← star_mul, Units.inv_mul, star_one, mul_one]
  rw [mul_sub, h1, h2]

/-- Divisibility equivalence: `ϖ^d ∣ (δ₂ δ₁⁻¹).im ↔ ϖ^d ∣ (γ₁ - γ₂)`. -/
theorem dvd_im_ratio_iff_dvd_norm_sub (D : UnramifiedQuadraticDVR) (δ₁ δ₂ : D.quadRingˣ)
    (d : ℕ) :
    D.ϖ ^ d ∣ ((δ₂ * δ₁⁻¹ : D.quadRingˣ) : D.quadRing).im ↔
      D.ϖQuad ^ d ∣ (D.u1NormOfUnit δ₁ - D.u1NormOfUnit δ₂) := by
  let w : D.quadRing := ((δ₂ * δ₁⁻¹ : D.quadRingˣ) : D.quadRing)
  let v : D.quadRingˣ := D.starUnits δ₂ * δ₁⁻¹
  have hrel : star w - w = (v : D.quadRing) * (D.u1NormOfUnit δ₁ - D.u1NormOfUnit δ₂) :=
    D.star_ratio_sub_self_eq δ₁ δ₂
  have hdvd_v : D.ϖQuad ^ d ∣ (D.u1NormOfUnit δ₁ - D.u1NormOfUnit δ₂) ↔
      D.ϖQuad ^ d ∣ (star w - w) := by
    rw [hrel]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨(v : D.quadRing) * q, by rw [hq]; ring⟩,
      fun ⟨q, hq⟩ ↦ ⟨((v⁻¹ : D.quadRingˣ) : D.quadRing) * q, by
        calc D.u1NormOfUnit δ₁ - D.u1NormOfUnit δ₂
            = ((v⁻¹ : D.quadRingˣ) : D.quadRing) *
                ((v : D.quadRing) * (D.u1NormOfUnit δ₁ - D.u1NormOfUnit δ₂)) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = D.ϖQuad ^ d * (((v⁻¹ : D.quadRingˣ) : D.quadRing) * q) := by
              rw [hq]; ring⟩⟩
  rw [hdvd_v]
  have hre : (star w - w).re = 0 := by simp [QuadraticAlgebra.re_sub]
  have him : (star w - w).im = -(2 : D.A) * w.im := by
    simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_star]; ring
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨⟨0, -(2 : D.A) * a⟩, QuadraticAlgebra.ext ?_ ?_⟩
    · simp [QuadraticAlgebra.re_mul, D.pow_ϖQuad_re, D.pow_ϖQuad_im, hre]
    · simp only [QuadraticAlgebra.im_mul, D.pow_ϖQuad_re, D.pow_ϖQuad_im, him]
      change -(2 : D.A) * ((δ₂ * δ₁⁻¹ : D.quadRingˣ) : D.quadRing).im = _
      rw [ha]; ring
  · rintro ⟨q, hq⟩
    have hqim := congrArg QuadraticAlgebra.im hq
    simp only [QuadraticAlgebra.im_mul, D.pow_ϖQuad_re, D.pow_ϖQuad_im, him, zero_mul,
      add_zero] at hqim
    let u2 : D.Aˣ := D.two_isUnit.unit
    refine ⟨-(((u2⁻¹ : D.Aˣ) : D.A) * q.im), ?_⟩
    have hmul := congrArg (-((u2⁻¹ : D.Aˣ) : D.A) * ·) hqim
    have hu2 : ((u2⁻¹ : D.Aˣ) : D.A) * (2 : D.A) = 1 := Units.inv_mul u2
    calc w.im = 1 * w.im := (one_mul _).symm
      _ = -((u2⁻¹ : D.Aˣ) : D.A) * (-(2 : D.A) * w.im) := by
          rw [neg_mul, ← mul_assoc, mul_neg, hu2, neg_mul, neg_neg]
      _ = D.ϖ ^ d * -(((u2⁻¹ : D.Aˣ) : D.A) * q.im) := by rw [hmul]; ring

/-- When `ϖ^d ∣ (δ₂ δ₁⁻¹).im`, the residue of `(δ₂ δ₁⁻¹).re` modulo `ϖ^d` is a unit in
`D.modPow d`. -/
theorem isUnit_mk_re_ratio (D : UnramifiedQuadraticDVR) (δ₁ δ₂ : D.quadRingˣ) (d : ℕ)
    (hd : D.ϖ ^ d ∣ ((δ₂ * δ₁⁻¹ : D.quadRingˣ) : D.quadRing).im) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d})
      ((δ₂ * δ₁⁻¹ : D.quadRingˣ) : D.quadRing).re) := by
  let w : D.quadRingˣ := δ₂ * δ₁⁻¹
  have hwnorm : IsUnit (w : D.quadRing).norm :=
    QuadraticAlgebra.isUnit_iff_norm_isUnit.mp w.isUnit
  have hmk : Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) (w : D.quadRing).im = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hd)
  have hsq : (Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) (w : D.quadRing).re) ^ 2 =
      Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) (w : D.quadRing).norm := by
    simp only [QuadraticAlgebra.norm_def, zero_mul, add_zero, map_sub, map_mul, hmk]
    ring
  have hunit_sq : IsUnit ((Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d}) (w : D.quadRing).re) ^ 2) := by
    rw [hsq]; exact hwnorm.map _
  exact (isUnit_pow_iff (by decide : 2 ≠ 0)).mp hunit_sq

/-- Exact lower-triangular criterion for `(ϖ^t δ) • L♯ = L` with `δ = diag(δ₁, δ₂)`. -/
theorem lowerTriGL_baseChange_iff (D : UnramifiedQuadraticDVR) (δ₁ δ₂ : D.quadRingˣ)
    {m : ℕ} (hm : Associated (D.u1NormOfUnit δ₁ - D.u1NormOfUnit δ₂) (D.ϖQuad ^ m))
    (t r s : ℤ) (c : D.quadField) :
    (GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ t) * D.diagGLOfUnits δ₁ δ₂) •
        D.dualLat (D.lowerTriGL r s c • BruhatTits.stdLattice D.quadRing D.quadField 2) =
      D.lowerTriGL r s c • BruhatTits.stdLattice D.quadRing D.quadField 2 ↔
      r + s = t ∧ 0 ≤ 2 * s - t ∧ (2 * s - t).toNat ≤ m ∧
        ∃ u : D.quadRing,
          c = (D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField u ∧
          (D.quadToModPow (2 * s - t).toNat u).norm =
            Ideal.Quotient.mk (Ideal.span {D.ϖ ^ (2 * s - t).toNat})
              ((δ₂ * δ₁⁻¹ : D.quadRingˣ) : D.quadRing).re := by
  have hϖ := D.ϖUnit.ne_zero
  let g := D.lowerTriGL r s c
  let δ := D.diagGLOfUnits δ₁ δ₂
  let M := BruhatTits.sigmaTransposeGL D.quadSigma g * D.u11FormGL *
    (GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ (-t)) * δ⁻¹ * g)
  have hstab : (GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ t) * δ) •
      D.dualLat (g • BruhatTits.stdLattice D.quadRing D.quadField 2) =
      g • BruhatTits.stdLattice D.quadRing D.quadField 2 ↔
      M ∈ MulAction.stabilizer (GL (Fin 2) D.quadField)
        (BruhatTits.stdLattice D.quadRing D.quadField 2) := by
    rw [D.dualLat_def, BruhatTits.dualLattice_smul_stdLattice, ← mul_smul,
      ← inv_smul_eq_iff, ← mul_smul, ← MulAction.mem_stabilizer_iff, ← Subgroup.inv_mem_iff]
    have hcomm_sc : δ⁻¹ * GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ (-t)) =
        GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ (-t)) * δ⁻¹ := by
      apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      rw [GeneralLinearGroup.coe_mul, GeneralLinearGroup.coe_mul, D.coe_scalar_zpow (-t)]
      fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Fin.isValue,
          Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_mul,
          add_zero, zero_add]; ring)
    simp only [M, u11FormGL, _root_.mul_inv_rev, inv_inv, mul_assoc,
      ← map_inv (GeneralLinearGroup.scalar (Fin 2)), ← zpow_neg]
    rw [← mul_assoc δ⁻¹, hcomm_sc, mul_assoc]
  rw [hstab]
  have hσϖz : ∀ k : ℤ, D.quadSigma ((D.ϖUnit : D.quadField) ^ k) = (D.ϖUnit : D.quadField) ^ k :=
    fun k ↦ by rw [map_zpow₀, quadSigma_ϖUnit]
  let a₁ : D.quadField := algebraMap D.quadRing D.quadField ((δ₁⁻¹ : D.quadRingˣ) : D.quadRing)
  let a₂ : D.quadField := algebraMap D.quadRing D.quadField ((δ₂⁻¹ : D.quadRingˣ) : D.quadRing)
  have hM_val : M.1 =
      Matrix.of ![![(D.ϖUnit : D.quadField) ^ (-t) *
          ((D.ϖUnit : D.quadField) ^ (2 * r) * a₁ - a₂ * D.quadSigma c * c),
          -((D.ϖUnit : D.quadField) ^ (s - t) * a₂ * D.quadSigma c)],
        ![-((D.ϖUnit : D.quadField) ^ (s - t) * a₂ * c),
          -((D.ϖUnit : D.quadField) ^ (2 * s - t) * a₂)]] := by
    have hσg : (BruhatTits.sigmaTransposeGL D.quadSigma g).1 =
        Matrix.of ![![(D.ϖUnit : D.quadField) ^ r, D.quadSigma c],
          ![0, (D.ϖUnit : D.quadField) ^ s]] := by
      rw [BruhatTits.coe_sigmaTransposeGL, coe_lowerTriGL]
      refine Matrix.ext fun a b ↦ ?_
      fin_cases a <;> fin_cases b <;> simp [D.star_ϖQuad]
    have hδinv : (δ⁻¹ : GL (Fin 2) D.quadField).1 = Matrix.diagonal ![a₁, a₂] := rfl
    refine Matrix.ext fun i j ↦ ?_
    rw [show M.1 = (BruhatTits.sigmaTransposeGL D.quadSigma g).1 * D.u11Form *
        ((GeneralLinearGroup.scalar (Fin 2) (D.ϖUnit ^ (-t))).1 *
          (δ⁻¹ : GL (Fin 2) D.quadField).1 * g.1) by rfl,
      hσg, D.coe_scalar_zpow (-t), hδinv, coe_lowerTriGL]
    fin_cases i <;> fin_cases j <;>
      simp only [D.u11Form_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.diagonal_apply, Fin.isValue,
        Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero, zero_mul,
        add_zero, zero_add, mul_one, mul_neg, neg_mul]
    · rw [show (D.ϖUnit : D.quadField) ^ r *
          ((D.ϖUnit : D.quadField) ^ (-t) * a₁ * (D.ϖUnit : D.quadField) ^ r) =
          (D.ϖUnit : D.quadField) ^ (-t) * ((D.ϖUnit : D.quadField) ^ (2 * r) * a₁) by
          rw [show (2 * r : ℤ) = r + r by ring, zpow_add₀ hϖ]; ring]; ring
    · rw [show -(D.quadSigma c * ((D.ϖUnit : D.quadField) ^ (-t) * a₂ *
          (D.ϖUnit : D.quadField) ^ s)) =
          -((D.ϖUnit : D.quadField) ^ (s - t) * a₂ * D.quadSigma c) by
          rw [show s - t = -t + s by ring, zpow_add₀ hϖ]; ring]
    · rw [show -((D.ϖUnit : D.quadField) ^ s * ((D.ϖUnit : D.quadField) ^ (-t) * a₂ * c)) =
          -((D.ϖUnit : D.quadField) ^ (s - t) * a₂ * c) by
          rw [show s - t = s + -t by ring, zpow_add₀ hϖ]; ring]
    · rw [show -((D.ϖUnit : D.quadField) ^ s *
          ((D.ϖUnit : D.quadField) ^ (-t) * a₂ * (D.ϖUnit : D.quadField) ^ s)) =
          -((D.ϖUnit : D.quadField) ^ (2 * s - t) * a₂) by
          rw [show 2 * s - t = s + -t + s by ring, zpow_add₀ hϖ, zpow_add₀ hϖ]; ring]
  have hMdet : M.1.det = -(a₁ * a₂ * (D.ϖUnit : D.quadField) ^ (2 * (r + s - t))) := by
    rw [hM_val, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (D.ϖUnit : D.quadField) ^ (-t) * (D.ϖUnit : D.quadField) ^ (2 * r) *
        (D.ϖUnit : D.quadField) ^ (2 * s - t) = (D.ϖUnit : D.quadField) ^ (2 * (r + s - t)) := by
      rw [← zpow_add₀ hϖ, ← zpow_add₀ hϖ]; congr 1; ring
    have h2 : (D.ϖUnit : D.quadField) ^ (-t) * (D.ϖUnit : D.quadField) ^ (2 * s - t) =
        (D.ϖUnit : D.quadField) ^ (s - t) * (D.ϖUnit : D.quadField) ^ (s - t) := by
      rw [← zpow_add₀ hϖ, ← zpow_add₀ hϖ]; congr 1; ring
    calc _ = -(a₁ * a₂ * ((D.ϖUnit : D.quadField) ^ (-t) * (D.ϖUnit : D.quadField) ^ (2 * r) *
              (D.ϖUnit : D.quadField) ^ (2 * s - t))) +
            a₂ * a₂ * D.quadSigma c * c *
              ((D.ϖUnit : D.quadField) ^ (-t) * (D.ϖUnit : D.quadField) ^ (2 * s - t) -
                (D.ϖUnit : D.quadField) ^ (s - t) * (D.ϖUnit : D.quadField) ^ (s - t)) := by ring
      _ = -(a₁ * a₂ * (D.ϖUnit : D.quadField) ^ (2 * (r + s - t))) := by
          rw [h1, h2, sub_self, mul_zero, add_zero]
  have hmul_star : ∀ u : D.quadRing,
      algebraMap D.quadRing D.quadField (star u) * algebraMap D.quadRing D.quadField u =
        algebraMap D.quadRing D.quadField (algebraMap D.A D.quadRing u.norm) := fun u ↦ by
    rw [← map_mul, mul_comm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star]
  let w : D.quadRingˣ := δ₂ * δ₁⁻¹
  constructor
  · intro hM
    obtain ⟨u_det, hu_det⟩ := D.det_unit_of_mem_stabilizer hM
    rw [BruhatTits.mem_stabilizer_stdLattice_iff] at hM
    have hdet_eq : (D.ϖUnit : D.quadField) ^ (2 * (r + s - t)) =
        algebraMap D.quadRing D.quadField ((-(δ₁ * δ₂ * u_det) : D.quadRingˣ) : D.quadRing) := by
      have ha : a₁ * a₂ * algebraMap D.quadRing D.quadField ((δ₁ * δ₂ : D.quadRingˣ) : D.quadRing) =
          1 := by
        simp only [a₁, a₂, ← map_mul]
        rw [show ((δ₁⁻¹ : D.quadRingˣ) : D.quadRing) * ((δ₂⁻¹ : D.quadRingˣ) : D.quadRing) *
            ((δ₁ * δ₂ : D.quadRingˣ) : D.quadRing) = 1 by
          change (δ₁⁻¹ * δ₂⁻¹ * (δ₁ * δ₂) : D.quadRingˣ).1 = 1
          rw [mul_comm δ₁⁻¹ δ₂⁻¹, mul_assoc, ← mul_assoc δ₁⁻¹, inv_mul_cancel, one_mul,
            inv_mul_cancel]; rfl, map_one]
      have h0 : a₁ * a₂ * (D.ϖUnit : D.quadField) ^ (2 * (r + s - t)) =
          algebraMap D.quadRing D.quadField (-(u_det : D.quadRing)) := by
        rw [map_neg, ← hu_det, hMdet, neg_neg]
      calc (D.ϖUnit : D.quadField) ^ (2 * (r + s - t))
          = (a₁ * a₂ * algebraMap D.quadRing D.quadField
              ((δ₁ * δ₂ : D.quadRingˣ) : D.quadRing)) *
              (D.ϖUnit : D.quadField) ^ (2 * (r + s - t)) := by rw [ha, one_mul]
        _ = algebraMap D.quadRing D.quadField ((δ₁ * δ₂ : D.quadRingˣ) : D.quadRing) *
              (a₁ * a₂ * (D.ϖUnit : D.quadField) ^ (2 * (r + s - t))) := by ring
        _ = algebraMap D.quadRing D.quadField
              ((-(δ₁ * δ₂ * u_det) : D.quadRingˣ) : D.quadRing) := by
            rw [h0, ← map_mul]; simp [Units.val_mul]
    have hrs : r + s = t := by
      have h0 := D.eq_zero_of_zpow_ϖUnit_mul_unit (u := 1)
        (v := -(δ₁ * δ₂ * u_det)) (by simpa [map_one] using hdet_eq)
      omega
    have hs_ge : 0 ≤ 2 * s - t := by
      rcases hM.1 1 1 with ⟨z, hz⟩
      rw [hM_val] at hz
      have hz' : (D.ϖUnit : D.quadField) ^ (2 * s - t) =
          algebraMap D.quadRing D.quadField (-(δ₂ : D.quadRing) * z) := by
        have h11 : algebraMap D.quadRing D.quadField z =
            -((D.ϖUnit : D.quadField) ^ (2 * s - t) * a₂) := hz
        calc (D.ϖUnit : D.quadField) ^ (2 * s - t)
            = -((D.ϖUnit : D.quadField) ^ (2 * s - t) * a₂) *
                (-(algebraMap D.quadRing D.quadField (δ₂ : D.quadRing))) := by
              rw [mul_neg, neg_mul, neg_neg, mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one]
          _ = algebraMap D.quadRing D.quadField (-(δ₂ : D.quadRing) * z) := by
              rw [← h11, map_mul, map_neg]; ring
      exact (D.zpow_ϖUnit_mem_range_iff (2 * s - t)).mp ⟨-(δ₂ : D.quadRing) * z, hz'.symm⟩
    rcases hM.1 1 0 with ⟨u', hu'⟩
    rw [hM_val] at hu'
    let u : D.quadRing := -(δ₂ : D.quadRing) * u'
    have hc : c = (D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField u := by
      have h10 : algebraMap D.quadRing D.quadField u' =
          -((D.ϖUnit : D.quadField) ^ (s - t) * a₂ * c) := hu'
      calc c = (D.ϖUnit : D.quadField) ^ r *
            ((D.ϖUnit : D.quadField) ^ (s - t) * a₂ * c) *
            algebraMap D.quadRing D.quadField (δ₂ : D.quadRing) := by
            have ha₂ : a₂ * algebraMap D.quadRing D.quadField (δ₂ : D.quadRing) = 1 := by
              rw [← map_mul, Units.inv_mul, map_one]
            have hϖ0 : (D.ϖUnit : D.quadField) ^ r * (D.ϖUnit : D.quadField) ^ (s - t) = 1 := by
              rw [← zpow_add₀ hϖ, show r + (s - t) = 0 by omega, zpow_zero]
            calc c = 1 * 1 * c := by ring
              _ = ((D.ϖUnit : D.quadField) ^ r * (D.ϖUnit : D.quadField) ^ (s - t)) *
                    (a₂ * algebraMap D.quadRing D.quadField (δ₂ : D.quadRing)) * c := by
                  rw [hϖ0, ha₂]
              _ = _ := by ring
        _ = (D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField u := by
            have h10' : (D.ϖUnit : D.quadField) ^ (s - t) * a₂ * c =
                -algebraMap D.quadRing D.quadField u' := by rw [h10, neg_neg]
            rw [h10', mul_neg, neg_mul, show u = -(δ₂ : D.quadRing) * u' from rfl,
              map_mul, map_neg]; ring
    rcases hM.1 0 0 with ⟨z, hz⟩
    rw [hM_val] at hz
    change algebraMap D.quadRing D.quadField z =
      (D.ϖUnit : D.quadField) ^ (-t) *
        ((D.ϖUnit : D.quadField) ^ (2 * r) * a₁ - a₂ * D.quadSigma c * c) at hz
    rw [hc, map_mul, hσϖz, quadSigma_algebraMap] at hz
    have h00_eq : algebraMap D.quadRing D.quadField ((δ₂ : D.quadRing) * z) =
        (D.ϖUnit : D.quadField) ^ (-(2 * s - t)) *
          algebraMap D.quadRing D.quadField
            ((w : D.quadRing) - algebraMap D.A D.quadRing u.norm) := by
      have hmul_c : (D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField (star u) *
          ((D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField u) =
          (D.ϖUnit : D.quadField) ^ (2 * r) *
            algebraMap D.quadRing D.quadField (algebraMap D.A D.quadRing u.norm) := by
        rw [show (2 * r : ℤ) = r + r by ring, zpow_add₀ hϖ]
        calc _ = (D.ϖUnit : D.quadField) ^ r * (D.ϖUnit : D.quadField) ^ r *
              (algebraMap D.quadRing D.quadField (star u) *
                algebraMap D.quadRing D.quadField u) := by ring
          _ = _ := by rw [hmul_star]
      have hδ₂a₂ : algebraMap D.quadRing D.quadField (δ₂ : D.quadRing) * a₂ = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      have hδ₂a₁ : algebraMap D.quadRing D.quadField (δ₂ : D.quadRing) * a₁ =
          algebraMap D.quadRing D.quadField (w : D.quadRing) := by
        rw [← map_mul]; rfl
      rw [map_mul, hz, map_sub, show -(2 * s - t) = -t + 2 * r by omega, zpow_add₀ hϖ]
      calc algebraMap D.quadRing D.quadField (δ₂ : D.quadRing) *
            ((D.ϖUnit : D.quadField) ^ (-t) *
              ((D.ϖUnit : D.quadField) ^ (2 * r) * a₁ -
                a₂ * ((D.ϖUnit : D.quadField) ^ r *
                  algebraMap D.quadRing D.quadField (star u)) *
                  ((D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField u)))
          = (D.ϖUnit : D.quadField) ^ (-t) *
              ((D.ϖUnit : D.quadField) ^ (2 * r) *
                  (algebraMap D.quadRing D.quadField (δ₂ : D.quadRing) * a₁) -
                (algebraMap D.quadRing D.quadField (δ₂ : D.quadRing) * a₂) *
                  ((D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField (star u) *
                    ((D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField u))) := by
            ring
        _ = (D.ϖUnit : D.quadField) ^ (-t) * (D.ϖUnit : D.quadField) ^ (2 * r) *
              (algebraMap D.quadRing D.quadField (w : D.quadRing) -
                algebraMap D.quadRing D.quadField (algebraMap D.A D.quadRing u.norm)) := by
            rw [hδ₂a₁, hδ₂a₂, one_mul, hmul_c]; ring
    set d : ℕ := (2 * s - t).toNat
    have hd_eq : (d : ℤ) = 2 * s - t := Int.toNat_of_nonneg hs_ge
    have hdiv : D.ϖQuad ^ d * ((δ₂ : D.quadRing) * z) =
        (w : D.quadRing) - algebraMap D.A D.quadRing u.norm :=
      D.algebraMap_quad_injective (by
        rw [map_mul, map_pow, ← coe_ϖUnit, h00_eq, ← mul_assoc, ← zpow_natCast, hd_eq,
          ← zpow_add₀ hϖ, add_neg_cancel, zpow_zero, one_mul])
    have hdvd_im : D.ϖ ^ d ∣ (w : D.quadRing).im := by
      refine ⟨((δ₂ : D.quadRing) * z).im, ?_⟩
      have him := congrArg QuadraticAlgebra.im hdiv
      rw [QuadraticAlgebra.im_mul, D.pow_ϖQuad_re, D.pow_ϖQuad_im, QuadraticAlgebra.im_sub] at him
      have him0 : (algebraMap D.A D.quadRing u.norm).im = 0 := rfl
      simp only [zero_mul, add_zero, him0, sub_zero] at him
      exact him.symm
    have hdm : d ≤ m := by
      have hdvd_norm : D.ϖQuad ^ d ∣ (D.u1NormOfUnit δ₁ - D.u1NormOfUnit δ₂) :=
        (D.dvd_im_ratio_iff_dvd_norm_sub δ₁ δ₂ d).mp hdvd_im
      by_contra hgt
      have hsucc : m + 1 ≤ d := by omega
      rcases dvd_trans (pow_dvd_pow D.ϖQuad hsucc) (dvd_trans hdvd_norm hm.dvd) with ⟨q, hq⟩
      have hre_q := congrArg QuadraticAlgebra.re hq
      rw [QuadraticAlgebra.re_mul, D.pow_ϖQuad_re, D.pow_ϖQuad_re, D.pow_ϖQuad_im] at hre_q
      simp only [mul_zero, zero_mul, add_zero] at hre_q
      exact D.not_dvd_pow_succ_of_associated Associated.rfl ⟨q.re, hre_q⟩
    have hre : D.ϖ ^ d ∣ ((w : D.quadRing).re - u.norm) := by
      refine ⟨((δ₂ : D.quadRing) * z).re, ?_⟩
      have hre0 := congrArg QuadraticAlgebra.re hdiv
      rw [QuadraticAlgebra.re_mul, D.pow_ϖQuad_re, D.pow_ϖQuad_im, QuadraticAlgebra.re_sub] at hre0
      have hre1 : (algebraMap D.A D.quadRing u.norm).re = u.norm := rfl
      simp only [mul_zero, zero_mul, add_zero, hre1] at hre0
      exact hre0.symm
    refine ⟨hrs, hs_ge, hdm, u, hc, ?_⟩
    rw [D.norm_quadToModPow]
    symm
    rw [Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton.mpr hre
  · rintro ⟨hrs, hs_ge, hdm, u, rfl, hnorm⟩
    set d : ℕ := (2 * s - t).toNat
    have hd_eq : (d : ℤ) = 2 * s - t := Int.toNat_of_nonneg hs_ge
    have hdvd_norm : D.ϖQuad ^ d ∣ (D.u1NormOfUnit δ₁ - D.u1NormOfUnit δ₂) :=
      dvd_trans (pow_dvd_pow D.ϖQuad hdm) hm.symm.dvd
    have hdvd_im : D.ϖ ^ d ∣ (w : D.quadRing).im :=
      (D.dvd_im_ratio_iff_dvd_norm_sub δ₁ δ₂ d).mpr hdvd_norm
    rw [D.norm_quadToModPow] at hnorm
    have hdvd_re : D.ϖ ^ d ∣ ((w : D.quadRing).re - u.norm) :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hnorm.symm)
    rcases hdvd_re with ⟨qre, hqre⟩
    rcases hdvd_im with ⟨qim, hqim⟩
    apply D.mem_stabilizer_of_entries_det_unit
    · intro i j
      rw [hM_val]
      fin_cases i <;> fin_cases j
      · let qz : D.quadRing := ⟨qre, qim⟩
        refine ⟨((δ₂⁻¹ : D.quadRingˣ) : D.quadRing) * qz, ?_⟩
        change algebraMap D.quadRing D.quadField (((δ₂⁻¹ : D.quadRingˣ) : D.quadRing) * qz) =
          (D.ϖUnit : D.quadField) ^ (-t) *
            ((D.ϖUnit : D.quadField) ^ (2 * r) * a₁ -
              a₂ * D.quadSigma ((D.ϖUnit : D.quadField) ^ r *
                algebraMap D.quadRing D.quadField u) *
                ((D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField u))
        have hqz : (w : D.quadRing) - algebraMap D.A D.quadRing u.norm = D.ϖQuad ^ d * qz := by
          refine QuadraticAlgebra.ext ?_ ?_
          · simp [QuadraticAlgebra.re_mul, D.pow_ϖQuad_re, D.pow_ϖQuad_im, qz, hqre]
          · simp [QuadraticAlgebra.im_mul, D.pow_ϖQuad_re, D.pow_ϖQuad_im, qz, hqim]
        have hwa₂ : a₂ * algebraMap D.quadRing D.quadField (w : D.quadRing) = a₁ := by
          simp only [a₁, a₂, ← map_mul]
          congr 1
          change ((δ₂⁻¹ : D.quadRingˣ) : D.quadRing) *
            ((δ₂ * δ₁⁻¹ : D.quadRingˣ) : D.quadRing) = _
          rw [Units.val_mul, ← mul_assoc, Units.inv_mul, one_mul]
        rw [map_mul D.quadSigma, hσϖz, quadSigma_algebraMap]
        have h1 : algebraMap D.quadRing D.quadField qz =
            (D.ϖUnit : D.quadField) ^ (-(2 * s - t)) *
              (algebraMap D.quadRing D.quadField (w : D.quadRing) -
                algebraMap D.quadRing D.quadField (algebraMap D.A D.quadRing u.norm)) := by
          rw [← map_sub, hqz, map_mul, map_pow, ← coe_ϖUnit, ← mul_assoc, ← zpow_natCast, hd_eq,
            ← zpow_add₀ hϖ, neg_add_cancel, zpow_zero, one_mul]
        rw [map_mul, show algebraMap D.quadRing D.quadField ((δ₂⁻¹ : D.quadRingˣ) : D.quadRing) =
            a₂ from rfl, h1, show -(2 * s - t) = -t + 2 * r by omega, zpow_add₀ hϖ,
          ← hmul_star u]
        have h2 : (D.ϖUnit : D.quadField) ^ (2 * r) =
            (D.ϖUnit : D.quadField) ^ r * (D.ϖUnit : D.quadField) ^ r := by
          rw [show (2 * r : ℤ) = r + r by ring, zpow_add₀ hϖ]
        calc a₂ * ((D.ϖUnit : D.quadField) ^ (-t) * (D.ϖUnit : D.quadField) ^ (2 * r) *
              (algebraMap D.quadRing D.quadField (w : D.quadRing) -
                algebraMap D.quadRing D.quadField (star u) *
                  algebraMap D.quadRing D.quadField u))
            = (D.ϖUnit : D.quadField) ^ (-t) *
                ((D.ϖUnit : D.quadField) ^ (2 * r) *
                    (a₂ * algebraMap D.quadRing D.quadField (w : D.quadRing)) -
                  a₂ * ((D.ϖUnit : D.quadField) ^ r * (D.ϖUnit : D.quadField) ^ r) *
                    (algebraMap D.quadRing D.quadField (star u) *
                      algebraMap D.quadRing D.quadField u)) := by rw [← h2]; ring
          _ = _ := by rw [hwa₂]; ring
      · refine ⟨-(((δ₂⁻¹ : D.quadRingˣ) : D.quadRing) * star u), ?_⟩
        change _ = -((D.ϖUnit : D.quadField) ^ (s - t) * a₂ *
          D.quadSigma ((D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField u))
        rw [map_mul, hσϖz, quadSigma_algebraMap, map_neg, map_mul,
          show algebraMap D.quadRing D.quadField ((δ₂⁻¹ : D.quadRingˣ) : D.quadRing) = a₂ from rfl]
        have h0 : (D.ϖUnit : D.quadField) ^ (s - t) * (D.ϖUnit : D.quadField) ^ r = 1 := by
          rw [← zpow_add₀ hϖ, show s - t + r = 0 by omega, zpow_zero]
        calc -(a₂ * algebraMap D.quadRing D.quadField (star u))
            = -(((D.ϖUnit : D.quadField) ^ (s - t) * (D.ϖUnit : D.quadField) ^ r) *
                a₂ * algebraMap D.quadRing D.quadField (star u)) := by rw [h0, one_mul]
          _ = _ := by ring
      · refine ⟨-(((δ₂⁻¹ : D.quadRingˣ) : D.quadRing) * u), ?_⟩
        change _ = -((D.ϖUnit : D.quadField) ^ (s - t) * a₂ *
          ((D.ϖUnit : D.quadField) ^ r * algebraMap D.quadRing D.quadField u))
        rw [map_neg, map_mul,
          show algebraMap D.quadRing D.quadField ((δ₂⁻¹ : D.quadRingˣ) : D.quadRing) = a₂ from rfl]
        have h0 : (D.ϖUnit : D.quadField) ^ (s - t) * (D.ϖUnit : D.quadField) ^ r = 1 := by
          rw [← zpow_add₀ hϖ, show s - t + r = 0 by omega, zpow_zero]
        calc -(a₂ * algebraMap D.quadRing D.quadField u)
            = -(((D.ϖUnit : D.quadField) ^ (s - t) * (D.ϖUnit : D.quadField) ^ r) *
                a₂ * algebraMap D.quadRing D.quadField u) := by rw [h0, one_mul]
          _ = _ := by ring
      · refine ⟨-(((δ₂⁻¹ : D.quadRingˣ) : D.quadRing) * D.ϖQuad ^ d), ?_⟩
        change _ = -((D.ϖUnit : D.quadField) ^ (2 * s - t) * a₂)
        rw [map_neg, map_mul, map_pow, ← coe_ϖUnit, ← zpow_natCast, hd_eq,
          show algebraMap D.quadRing D.quadField ((δ₂⁻¹ : D.quadRingˣ) : D.quadRing) = a₂ from rfl,
          mul_comm]
    · refine ⟨-(δ₁⁻¹ * δ₂⁻¹), ?_⟩
      rw [hMdet, show 2 * (r + s - t) = 0 by omega, zpow_zero, mul_one]
      simp [a₁, a₂, map_mul, Units.val_mul]

/-- Distance-`d` base-change lattice parametrized by `u ∈ O_E / ϖ^d` with
`norm u = (δ₂ δ₁⁻¹).re mod ϖ^d`. -/
noncomputable def baseChangeLatticeAt (D : UnramifiedQuadraticDVR) (δ₁ δ₂ : D.quadRingˣ) (d : ℕ)
    (u : {u : D.quadModPow d //
      u.norm = Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d})
        ((δ₂ * δ₁⁻¹ : D.quadRingˣ) : D.quadRing).re}) :
    BruhatTits.FullRankLattice D.quadRing D.quadField 2 :=
  D.lowerTriGL (-((d / 2 : ℕ) : ℤ)) (((d + 1) / 2 : ℕ) : ℤ)
    ((D.ϖUnit : D.quadField) ^ (-((d / 2 : ℕ) : ℤ)) *
      algebraMap D.quadRing D.quadField (D.quadToModPow_surjective d u.1).choose) •
    BruhatTits.stdLattice D.quadRing D.quadField 2

theorem baseChangeLatticeAt_eq_iff (D : UnramifiedQuadraticDVR) (δ₁ δ₂ : D.quadRingˣ)
    {d₁ d₂ : ℕ}
    {u₁ : {u : D.quadModPow d₁ //
      u.norm = Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d₁})
        ((δ₂ * δ₁⁻¹ : D.quadRingˣ) : D.quadRing).re}}
    {u₂ : {u : D.quadModPow d₂ //
      u.norm = Ideal.Quotient.mk (Ideal.span {D.ϖ ^ d₂})
        ((δ₂ * δ₁⁻¹ : D.quadRingˣ) : D.quadRing).re}} :
    D.baseChangeLatticeAt δ₁ δ₂ d₁ u₁ = D.baseChangeLatticeAt δ₁ δ₂ d₂ u₂ ↔
      ∃ hd : d₁ = d₂, hd ▸ u₁ = u₂ := by
  constructor
  · intro heq
    rw [baseChangeLatticeAt, baseChangeLatticeAt, D.lowerTriGL_smul_eq_iff] at heq
    rcases heq with ⟨hr, hs, hdiff⟩
    have hd : d₁ = d₂ := by omega
    subst hd
    refine ⟨rfl, Subtype.ext ?_⟩
    set w₁ := (D.quadToModPow_surjective d₁ u₁.1).choose
    set w₂ := (D.quadToModPow_surjective d₁ u₂.1).choose
    have hw₁ : D.quadToModPow d₁ w₁ = u₁.1 := (D.quadToModPow_surjective d₁ u₁.1).choose_spec
    have hw₂ : D.quadToModPow d₁ w₂ = u₂.1 := (D.quadToModPow_surjective d₁ u₂.1).choose_spec
    rcases hdiff with ⟨q, hq⟩
    have hdiv : D.ϖQuad ^ d₁ * q = w₂ - w₁ := D.algebraMap_quad_injective (by
      rw [map_mul, map_pow, ← coe_ϖUnit, hq, map_sub, ← mul_sub, ← mul_assoc, ← mul_assoc,
        ← zpow_natCast, ← zpow_add₀ D.ϖUnit.ne_zero, ← zpow_add₀ D.ϖUnit.ne_zero,
        show (d₁ : ℤ) + -((d₁ + 1) / 2 : ℕ) + -((d₁ / 2 : ℕ) : ℤ) = 0 by omega,
        zpow_zero, one_mul])
    rw [← hw₁, ← hw₂, D.quadToModPow_eq_iff]
    exact ⟨-q, by rw [mul_neg, hdiv]; ring⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem baseChangeLatticeAt_even_mem (D : UnramifiedQuadraticDVR) (δ₁ δ₂ : D.quadRingˣ)
    {m : ℕ} (hm : Associated (D.u1NormOfUnit δ₁ - D.u1NormOfUnit δ₂) (D.ϖQuad ^ m))
    {k : ℕ} (hk : 2 * k ≤ m)
    (u : {u : D.quadModPow (2 * k) //
      u.norm = Ideal.Quotient.mk (Ideal.span {D.ϖ ^ (2 * k)})
        ((δ₂ * δ₁⁻¹ : D.quadRingˣ) : D.quadRing).re}) :
    D.diagGLOfUnits δ₁ δ₂ • D.dualLat (D.baseChangeLatticeAt δ₁ δ₂ (2 * k) u) =
      D.baseChangeLatticeAt δ₁ δ₂ (2 * k) u := by
  have h := (D.lowerTriGL_baseChange_iff δ₁ δ₂ hm 0 (-((2 * k / 2 : ℕ) : ℤ))
      (((2 * k + 1) / 2 : ℕ) : ℤ) _).mpr
    ⟨by omega, by omega, by
      have : (2 * (((2 * k + 1) / 2 : ℕ) : ℤ) - 0).toNat = 2 * k := by omega
      rw [this]; exact hk,
      (D.quadToModPow_surjective (2 * k) u.1).choose, rfl, by
      have h2k : (2 * (((2 * k + 1) / 2 : ℕ) : ℤ) - 0).toNat = 2 * k := by omega
      rw [h2k, (D.quadToModPow_surjective (2 * k) u.1).choose_spec, u.2]⟩
  simpa [baseChangeLatticeAt, zpow_zero, map_one, one_mul] using h

theorem baseChangeLatticeAt_odd_mem (D : UnramifiedQuadraticDVR) (δ₁ δ₂ : D.quadRingˣ)
    {m : ℕ} (hm : Associated (D.u1NormOfUnit δ₁ - D.u1NormOfUnit δ₂) (D.ϖQuad ^ m))
    {k : ℕ} (hk : 2 * k + 1 ≤ m)
    (u : {u : D.quadModPow (2 * k + 1) //
      u.norm = Ideal.Quotient.mk (Ideal.span {D.ϖ ^ (2 * k + 1)})
        ((δ₂ * δ₁⁻¹ : D.quadRingˣ) : D.quadRing).re}) :
    (GeneralLinearGroup.scalar (Fin 2) D.ϖUnit * D.diagGLOfUnits δ₁ δ₂) •
        D.dualLat (D.baseChangeLatticeAt δ₁ δ₂ (2 * k + 1) u) =
      D.baseChangeLatticeAt δ₁ δ₂ (2 * k + 1) u := by
  have h := (D.lowerTriGL_baseChange_iff δ₁ δ₂ hm 1 (-(((2 * k + 1) / 2 : ℕ) : ℤ))
      (((2 * k + 1 + 1) / 2 : ℕ) : ℤ) _).mpr
    ⟨by omega, by omega, by
      have : (2 * (((2 * k + 1 + 1) / 2 : ℕ) : ℤ) - 1).toNat = 2 * k + 1 := by omega
      rw [this]; exact hk,
      (D.quadToModPow_surjective (2 * k + 1) u.1).choose, rfl, by
      have h2k : (2 * (((2 * k + 1 + 1) / 2 : ℕ) : ℤ) - 1).toNat = 2 * k + 1 := by omega
      rw [h2k, (D.quadToModPow_surjective (2 * k + 1) u.1).choose_spec, u.2]⟩
  simpa [baseChangeLatticeAt, zpow_one] using h

/-- Explicit bijection parametrizing `BaseChangeEvenFixed D (diag(δ₁, δ₂))` by shells `2k ≤ m`. -/
noncomputable def baseChangeEvenFixedEquiv (D : UnramifiedQuadraticDVR) (δ₁ δ₂ : D.quadRingˣ)
    {m : ℕ} (hm : Associated (D.u1NormOfUnit δ₁ - D.u1NormOfUnit δ₂) (D.ϖQuad ^ m)) :
    (Unit ⊕ Σ k : Fin (m / 2),
      {u : D.quadModPow (2 * (k.1 + 1)) //
        u.norm = Ideal.Quotient.mk (Ideal.span {D.ϖ ^ (2 * (k.1 + 1))})
          ((δ₂ * δ₁⁻¹ : D.quadRingˣ) : D.quadRing).re}) ≃
      D.BaseChangeEvenFixed (D.diagGLOfUnits δ₁ δ₂) := by
  let stdMem : D.diagGLOfUnits δ₁ δ₂ •
      D.dualLat (BruhatTits.stdLattice D.quadRing D.quadField 2) =
      BruhatTits.stdLattice D.quadRing D.quadField 2 := by
    have h0 : Subsingleton (D.modPow (2 * (0 : ℤ) - 0).toNat) :=
      Ideal.Quotient.subsingleton_iff.mpr (by simp)
    have h := (D.lowerTriGL_baseChange_iff δ₁ δ₂ hm 0 0 0 0).mpr
      ⟨rfl, by omega, Nat.zero_le m, 0, by simp, Subsingleton.elim _ _⟩
    simpa [D.lowerTriGL_zero, zpow_zero, map_one, one_mul] using h
  refine Equiv.ofBijective
    (fun x ↦ match x with
      | Sum.inl () => ⟨BruhatTits.stdLattice D.quadRing D.quadField 2, stdMem⟩
      | Sum.inr ⟨k, u⟩ => ⟨D.baseChangeLatticeAt δ₁ δ₂ (2 * (k.1 + 1)) u,
          D.baseChangeLatticeAt_even_mem δ₁ δ₂ hm (by omega) u⟩)
    ⟨?_, ?_⟩
  · intro x y h
    cases x with
    | inl u =>
      cases y with
      | inl v => rfl
      | inr p =>
        exfalso
        have heq : BruhatTits.stdLattice D.quadRing D.quadField 2 =
            D.baseChangeLatticeAt δ₁ δ₂ (2 * (p.1.1 + 1)) p.2 := congrArg Subtype.val h
        rw [baseChangeLatticeAt] at heq
        conv at heq => lhs; rw [show BruhatTits.stdLattice D.quadRing D.quadField 2 =
          D.lowerTriGL 0 0 0 • BruhatTits.stdLattice D.quadRing D.quadField 2 by
          rw [D.lowerTriGL_zero, one_smul]]
        rw [D.lowerTriGL_smul_eq_iff] at heq; omega
    | inr p =>
      cases y with
      | inl v =>
        exfalso
        have heq : D.baseChangeLatticeAt δ₁ δ₂ (2 * (p.1.1 + 1)) p.2 =
            BruhatTits.stdLattice D.quadRing D.quadField 2 := congrArg Subtype.val h
        rw [baseChangeLatticeAt] at heq
        conv at heq => rhs; rw [show BruhatTits.stdLattice D.quadRing D.quadField 2 =
          D.lowerTriGL 0 0 0 • BruhatTits.stdLattice D.quadRing D.quadField 2 by
          rw [D.lowerTriGL_zero, one_smul]]
        rw [D.lowerTriGL_smul_eq_iff] at heq; omega
      | inr q =>
        rcases (D.baseChangeLatticeAt_eq_iff δ₁ δ₂).mp (congrArg Subtype.val h) with ⟨hd, hu⟩
        have hk : p.1 = q.1 := Fin.ext (by omega)
        cases p with | mk pk pu => cases q with | mk qk qu =>
          dsimp only at hk hd hu; subst hk
          exact congrArg Sum.inr (congrArg (Sigma.mk pk) (by simpa using hu))
  · rintro ⟨L, hL⟩
    rcases D.exists_lowerTriGL_smul_stdLattice L with ⟨r, s, c, rfl⟩
    rcases (D.lowerTriGL_baseChange_iff δ₁ δ₂ hm 0 r s c).mp
      (by simpa [zpow_zero, map_one, one_mul] using hL) with ⟨hrs, hs0, hsm, u, rfl, hnorm⟩
    have hs_nonneg : 0 ≤ s := by omega
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hs_nonneg
    have hrk : r = -(k : ℤ) := by omega
    subst hrk
    cases k with
    | zero =>
      refine ⟨Sum.inl (), Subtype.ext ?_⟩
      change BruhatTits.stdLattice D.quadRing D.quadField 2 = _
      conv => lhs; rw [show BruhatTits.stdLattice D.quadRing D.quadField 2 =
        D.lowerTriGL 0 0 0 • BruhatTits.stdLattice D.quadRing D.quadField 2 by
        rw [D.lowerTriGL_zero, one_smul]]
      rw [D.lowerTriGL_smul_eq_iff]
      exact ⟨rfl, rfl, ⟨u, by simp⟩⟩
    | succ k =>
      have hkm : k < m / 2 := by omega
      have h2k : (2 * ((k + 1 : ℕ) : ℤ) - 0).toNat = 2 * (k + 1) := by omega
      rw [h2k] at hnorm
      refine ⟨Sum.inr ⟨⟨k, hkm⟩, ⟨D.quadToModPow (2 * (k + 1)) u, hnorm⟩⟩, Subtype.ext ?_⟩
      change D.baseChangeLatticeAt δ₁ δ₂ (2 * (k + 1)) _ = _
      rw [baseChangeLatticeAt, D.lowerTriGL_smul_eq_iff]
      refine ⟨by omega, by omega, ?_⟩
      set w₀ := (D.quadToModPow_surjective (2 * (k + 1))
        (D.quadToModPow (2 * (k + 1)) u)).choose
      have hw₀ : D.quadToModPow (2 * (k + 1)) w₀ = D.quadToModPow (2 * (k + 1)) u :=
        (D.quadToModPow_surjective (2 * (k + 1)) _).choose_spec
      rcases (D.quadToModPow_eq_iff (2 * (k + 1))).mp hw₀.symm with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have h1 : (D.ϖUnit : D.quadField) ^ (-((2 * (k + 1) / 2 : ℕ) : ℤ)) =
          (D.ϖUnit : D.quadField) ^ (-((k + 1 : ℕ) : ℤ)) := by
        congr 1; omega
      have h2 : (D.ϖUnit : D.quadField) ^ (-(((2 * (k + 1) + 1) / 2 : ℕ) : ℤ)) =
          (D.ϖUnit : D.quadField) ^ (-((k + 1 : ℕ) : ℤ)) := by
        congr 1; omega
      rw [h1, h2, ← mul_sub, ← map_sub, ← mul_assoc, ← zpow_add₀ D.ϖUnit.ne_zero, hq,
        map_mul, map_pow, ← coe_ϖUnit, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ D.ϖUnit.ne_zero,
        show -((k + 1 : ℕ) : ℤ) + -((k + 1 : ℕ) : ℤ) + (2 * (k + 1) : ℕ) = 0 by omega,
        zpow_zero, one_mul]

/-- Explicit bijection parametrizing `BaseChangeOddFixed D (diag(δ₁, δ₂))` by shells `2k+1 ≤ m`. -/
noncomputable def baseChangeOddFixedEquiv (D : UnramifiedQuadraticDVR) (δ₁ δ₂ : D.quadRingˣ)
    {m : ℕ} (hm : Associated (D.u1NormOfUnit δ₁ - D.u1NormOfUnit δ₂) (D.ϖQuad ^ m)) :
    (Σ k : Fin ((m + 1) / 2),
      {u : D.quadModPow (2 * k.1 + 1) //
        u.norm = Ideal.Quotient.mk (Ideal.span {D.ϖ ^ (2 * k.1 + 1)})
          ((δ₂ * δ₁⁻¹ : D.quadRingˣ) : D.quadRing).re}) ≃
      D.BaseChangeOddFixed (D.diagGLOfUnits δ₁ δ₂) := by
  refine Equiv.ofBijective
    (fun p ↦ ⟨D.baseChangeLatticeAt δ₁ δ₂ (2 * p.1.1 + 1) p.2,
      D.baseChangeLatticeAt_odd_mem δ₁ δ₂ hm (by omega) p.2⟩)
    ⟨?_, ?_⟩
  · intro p q h
    rcases (D.baseChangeLatticeAt_eq_iff δ₁ δ₂).mp (congrArg Subtype.val h) with ⟨hd, hu⟩
    have hk : p.1 = q.1 := Fin.ext (by omega)
    cases p with | mk pk pu => cases q with | mk qk qu =>
      dsimp only at hk hd hu; subst hk
      exact congrArg (Sigma.mk pk) (by simpa using hu)
  · rintro ⟨L, hL⟩
    rcases D.exists_lowerTriGL_smul_stdLattice L with ⟨r, s, c, rfl⟩
    rcases (D.lowerTriGL_baseChange_iff δ₁ δ₂ hm 1 r s c).mp
      (by simpa [zpow_one] using hL) with ⟨hrs, hs0, hsm, u, rfl, hnorm⟩
    have hs1 : 1 ≤ s := by omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ s - 1 by omega)
    have hsk : s = (k + 1 : ℕ) := by omega
    have hrk : r = -(k : ℤ) := by omega
    subst hsk; subst hrk
    have hkm : k < (m + 1) / 2 := by omega
    have h2k : (2 * ((k + 1 : ℕ) : ℤ) - 1).toNat = 2 * k + 1 := by omega
    rw [h2k] at hnorm
    refine ⟨⟨⟨k, hkm⟩, ⟨D.quadToModPow (2 * k + 1) u, hnorm⟩⟩, Subtype.ext ?_⟩
    change D.baseChangeLatticeAt δ₁ δ₂ (2 * k + 1) _ = _
    rw [baseChangeLatticeAt, D.lowerTriGL_smul_eq_iff]
    refine ⟨by omega, by omega, ?_⟩
    set w₀ := (D.quadToModPow_surjective (2 * k + 1) (D.quadToModPow (2 * k + 1) u)).choose
    have hw₀ : D.quadToModPow (2 * k + 1) w₀ = D.quadToModPow (2 * k + 1) u :=
      (D.quadToModPow_surjective (2 * k + 1) _).choose_spec
    rcases (D.quadToModPow_eq_iff (2 * k + 1)).mp hw₀.symm with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h1 : (D.ϖUnit : D.quadField) ^ (-(((2 * k + 1) / 2 : ℕ) : ℤ)) =
        (D.ϖUnit : D.quadField) ^ (-(k : ℤ)) := by
      congr 1; omega
    have h2 : (D.ϖUnit : D.quadField) ^ (-(((2 * k + 1 + 1) / 2 : ℕ) : ℤ)) =
        (D.ϖUnit : D.quadField) ^ (-((k + 1 : ℕ) : ℤ)) := by
      congr 1; omega
    rw [h1, h2, ← mul_sub, ← map_sub, ← mul_assoc, ← zpow_add₀ D.ϖUnit.ne_zero, hq,
      map_mul, map_pow, ← coe_ϖUnit, ← mul_assoc, ← zpow_natCast, ← zpow_add₀ D.ϖUnit.ne_zero,
      show -((k + 1 : ℕ) : ℤ) + -(k : ℤ) + (2 * k + 1 : ℕ) = 0 by omega,
      zpow_zero, one_mul]

end UnramifiedQuadraticDVR

/-- Exact cardinality of `BaseChangeEvenFixed D (diag(δ₁, δ₂))` equals `u11EvenOrbitCount q m`. -/
theorem card_baseChangeEvenFixed (D : UnramifiedQuadraticDVR) (δ₁ δ₂ : D.quadRingˣ)
    {m : ℕ} (hm : Associated (D.u1NormOfUnit δ₁ - D.u1NormOfUnit δ₂) (D.ϖQuad ^ m))
    [Fintype (D.BaseChangeEvenFixed (D.diagGLOfUnits δ₁ δ₂))] :
    Fintype.card (D.BaseChangeEvenFixed (D.diagGLOfUnits δ₁ δ₂)) =
      u11EvenOrbitCount D.residueCard m := by
  rw [← Fintype.card_congr (D.baseChangeEvenFixedEquiv δ₁ δ₂ hm), Fintype.card_sum,
    Fintype.card_unit, Fintype.card_sigma, u11EvenOrbitCount_def]
  congr 1
  calc ∑ k : Fin (m / 2),
        Fintype.card {u : D.quadModPow (2 * (k.1 + 1)) //
          u.norm = Ideal.Quotient.mk (Ideal.span {D.ϖ ^ (2 * (k.1 + 1))})
            ((δ₂ * δ₁⁻¹ : D.quadRingˣ) : D.quadRing).re}
      = ∑ k : Fin (m / 2), (D.residueCard + 1) * D.residueCard ^ (2 * (k.1 + 1) - 1) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hdvd_norm : D.ϖQuad ^ (2 * (k.1 + 1)) ∣ (D.u1NormOfUnit δ₁ - D.u1NormOfUnit δ₂) :=
          dvd_trans (pow_dvd_pow D.ϖQuad (by omega)) hm.symm.dvd
        have hunit := D.isUnit_mk_re_ratio δ₁ δ₂ (2 * (k.1 + 1))
          ((D.dvd_im_ratio_iff_dvd_norm_sub δ₁ δ₂ _).mpr hdvd_norm)
        exact D.card_quadAlg_norm_eq_unit_mod_pow (2 * (k.1 + 1)) (by omega) hunit.unit
    _ = ∑ k ∈ Finset.range (m / 2), (D.residueCard + 1) * D.residueCard ^ (2 * (k + 1) - 1) :=
        Fin.sum_univ_eq_sum_range (fun k ↦ (D.residueCard + 1) * D.residueCard ^ (2 * (k + 1) - 1))
          (m / 2)
    _ = ∑ k ∈ Finset.Icc 1 (m / 2), (D.residueCard + 1) * D.residueCard ^ (2 * k - 1) :=
        Finset.sum_nbij (· + 1) (fun a ha ↦ Finset.mem_Icc.mpr ⟨by omega, by
            have := Finset.mem_range.mp ha; omega⟩)
          (fun _ _ _ _ h ↦ Nat.succ.inj h)
          (fun b hb ↦ ⟨b - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hb; omega),
            by dsimp only; have := Finset.mem_Icc.mp hb; omega⟩) (fun _ _ ↦ rfl)

/-- Exact cardinality of `BaseChangeOddFixed D (diag(δ₁, δ₂))` equals `u11OddOrbitCount q m`. -/
theorem card_baseChangeOddFixed (D : UnramifiedQuadraticDVR) (δ₁ δ₂ : D.quadRingˣ)
    {m : ℕ} (hm : Associated (D.u1NormOfUnit δ₁ - D.u1NormOfUnit δ₂) (D.ϖQuad ^ m))
    [Fintype (D.BaseChangeOddFixed (D.diagGLOfUnits δ₁ δ₂))] :
    Fintype.card (D.BaseChangeOddFixed (D.diagGLOfUnits δ₁ δ₂)) =
      u11OddOrbitCount D.residueCard m := by
  rw [← Fintype.card_congr (D.baseChangeOddFixedEquiv δ₁ δ₂ hm), Fintype.card_sigma,
    u11OddOrbitCount_def]
  calc ∑ k : Fin ((m + 1) / 2),
        Fintype.card {u : D.quadModPow (2 * k.1 + 1) //
          u.norm = Ideal.Quotient.mk (Ideal.span {D.ϖ ^ (2 * k.1 + 1)})
            ((δ₂ * δ₁⁻¹ : D.quadRingˣ) : D.quadRing).re}
      = ∑ k : Fin ((m + 1) / 2), (D.residueCard + 1) * D.residueCard ^ (2 * k.1) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hdvd_norm : D.ϖQuad ^ (2 * k.1 + 1) ∣ (D.u1NormOfUnit δ₁ - D.u1NormOfUnit δ₂) :=
          dvd_trans (pow_dvd_pow D.ϖQuad (by omega)) hm.symm.dvd
        have hunit := D.isUnit_mk_re_ratio δ₁ δ₂ (2 * k.1 + 1)
          ((D.dvd_im_ratio_iff_dvd_norm_sub δ₁ δ₂ _).mpr hdvd_norm)
        simpa using D.card_quadAlg_norm_eq_unit_mod_pow (2 * k.1 + 1) (by omega) hunit.unit
    _ = ∑ k ∈ Finset.range ((m + 1) / 2), (D.residueCard + 1) * D.residueCard ^ (2 * k) :=
        Fin.sum_univ_eq_sum_range (fun k ↦ (D.residueCard + 1) * D.residueCard ^ (2 * k))
          ((m + 1) / 2)

/-- **Unconditional Stable Unramified Base-Change Unit Matching on `U(1, 1)`**: the sum of the
even and odd twisted orbital integrals of `1_{GL_2(O_E)}` at `δ = diag(δ₁, δ₂)` equals the stable
orbital integral of `1_{U(1, 1)(O_F)}` at `γ = N(δ) = diag(δ₁ σ(δ₁)⁻¹, δ₂ σ(δ₂)⁻¹)`. -/
theorem u11_baseChange_unit_matching_stable (D : UnramifiedQuadraticDVR) (δ₁ δ₂ : D.quadRingˣ)
    {m : ℕ} (hm : Associated (D.u1NormOfUnit δ₁ - D.u1NormOfUnit δ₂) (D.ϖQuad ^ m))
    [Fintype (D.BaseChangeEvenFixed (D.diagGLOfUnits δ₁ δ₂))]
    [Fintype (D.BaseChangeOddFixed (D.diagGLOfUnits δ₁ δ₂))]
    [Fintype (D.SelfDualFixed (D.u11BaseChangeNorm (D.diagGLOfUnits δ₁ δ₂)))]
    [Fintype (D.PiModularFixed (D.u11BaseChangeNorm (D.diagGLOfUnits δ₁ δ₂)))] :
    Fintype.card (D.BaseChangeEvenFixed (D.diagGLOfUnits δ₁ δ₂)) +
        Fintype.card (D.BaseChangeOddFixed (D.diagGLOfUnits δ₁ δ₂)) =
      Fintype.card (D.SelfDualFixed (D.u11BaseChangeNorm (D.diagGLOfUnits δ₁ δ₂))) +
        Fintype.card (D.PiModularFixed (D.u11BaseChangeNorm (D.diagGLOfUnits δ₁ δ₂))) := by
  have hnorm := D.u11BaseChangeNorm_diagGLOfUnits δ₁ δ₂
  rw [card_baseChangeEvenFixed D δ₁ δ₂ hm, card_baseChangeOddFixed D δ₁ δ₂ hm]
  have he : Fintype.card (D.SelfDualFixed (D.u11BaseChangeNorm (D.diagGLOfUnits δ₁ δ₂))) =
      u11EvenOrbitCount D.residueCard m := by
    let e : D.SelfDualFixed (D.u11BaseChangeNorm (D.diagGLOfUnits δ₁ δ₂)) ≃
        D.SelfDualFixed (D.diagUnitaryGL (D.u1NormOfUnit δ₁) (D.u1NormOfUnit δ₂)
          (D.norm_u1NormOfUnit δ₁) (D.norm_u1NormOfUnit δ₂)) :=
      Equiv.cast (congrArg (fun g ↦ D.SelfDualFixed g) hnorm)
    let _ : Fintype (D.SelfDualFixed (D.diagUnitaryGL (D.u1NormOfUnit δ₁) (D.u1NormOfUnit δ₂)
        (D.norm_u1NormOfUnit δ₁) (D.norm_u1NormOfUnit δ₂))) := Fintype.ofEquiv _ e
    rw [Fintype.card_congr e]
    exact card_selfDualFixed D _ _ (D.norm_u1NormOfUnit δ₁) (D.norm_u1NormOfUnit δ₂) hm
  have ho : Fintype.card (D.PiModularFixed (D.u11BaseChangeNorm (D.diagGLOfUnits δ₁ δ₂))) =
      u11OddOrbitCount D.residueCard m := by
    let e : D.PiModularFixed (D.u11BaseChangeNorm (D.diagGLOfUnits δ₁ δ₂)) ≃
        D.PiModularFixed (D.diagUnitaryGL (D.u1NormOfUnit δ₁) (D.u1NormOfUnit δ₂)
          (D.norm_u1NormOfUnit δ₁) (D.norm_u1NormOfUnit δ₂)) :=
      Equiv.cast (congrArg (fun g ↦ D.PiModularFixed g) hnorm)
    let _ : Fintype (D.PiModularFixed (D.diagUnitaryGL (D.u1NormOfUnit δ₁) (D.u1NormOfUnit δ₂)
        (D.norm_u1NormOfUnit δ₁) (D.norm_u1NormOfUnit δ₂))) := Fintype.ofEquiv _ e
    rw [Fintype.card_congr e]
    exact card_piModularFixed D _ _ (D.norm_u1NormOfUnit δ₁) (D.norm_u1NormOfUnit δ₂) hm
  rw [he, ho]

/-- **Unconditional `κ`-Twisted Unramified Base-Change Unit Matching on `U(1, 1)`**: the
alternating difference of the even and odd twisted orbital integrals of `1_{GL_2(O_E)}` cancels
`u11TransferFactor q m` to give `1 = SO_{(γ₁, γ₂)}(1_{O_E^1 × O_E^1})`. -/
theorem u11_baseChange_unit_matching_kappa (D : UnramifiedQuadraticDVR) (δ₁ δ₂ : D.quadRingˣ)
    {m : ℕ} (hm : Associated (D.u1NormOfUnit δ₁ - D.u1NormOfUnit δ₂) (D.ϖQuad ^ m))
    [Fintype (D.BaseChangeEvenFixed (D.diagGLOfUnits δ₁ δ₂))]
    [Fintype (D.BaseChangeOddFixed (D.diagGLOfUnits δ₁ δ₂))] :
    u11TransferFactor D.residueCard m *
        ((Fintype.card (D.BaseChangeEvenFixed (D.diagGLOfUnits δ₁ δ₂)) : ℚ) -
          (Fintype.card (D.BaseChangeOddFixed (D.diagGLOfUnits δ₁ δ₂)) : ℚ)) = 1 := by
  rw [card_baseChangeEvenFixed D δ₁ δ₂ hm, card_baseChangeOddFixed D δ₁ δ₂ hm]
  exact u11_endoscopic_fundamental_lemma_unit D.residueCard m
    (Nat.cast_ne_zero.mpr D.residueCard_ne_zero)

end U11BaseChange


end UnitaryEndoscopy

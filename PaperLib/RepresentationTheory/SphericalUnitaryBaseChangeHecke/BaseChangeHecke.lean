module

public import PaperLib.RepresentationTheory.SphericalUnitaryBaseChangeHecke.SphericalBaseChange
public import PaperLib.RepresentationTheory.SphericalUnitaryBaseChangeHecke.UnramifiedBaseChange
public import PaperLib.RepresentationTheory.SphericalUnitaryBaseChangeHecke.UnramifiedFundamentalLemma

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Full Spherical Hecke Fundamental Lemma and Instantiated `ℤ_[3]` Unitary Base-Change Synthesis

Synthesizes Cayley descent (`CayleyLieDescent`), spherical Satake base-change and endoscopic Hecke
homomorphisms (`SphericalBaseChange`), split-place twisted matching (`SplitBaseChange`),
Bruhat–Tits tree lattice counting (`UnramifiedFundamentalLemma`), and `U(1)`/`U(1, 1)` unramified
base-change unit matching (`UnramifiedBaseChange`) under standard Lean axioms:

1. Constructs the spherical Hecke basis `u11HeckeBasis` of `unitaryInertSatakeAlg ℚ 2` and proves
   unconditionally the full spherical Hecke fundamental lemma
   `Δ(γ_H, γ) · O_γ^κ(f) = endoscopicSatakeHomU11 ℚ f` for all `f : unitaryInertSatakeAlg ℚ 2`.
2. Constructs the explicit regular elliptic family `baseChangeWitnessUnit` for any unramified
   quadratic DVR and instantiates all tree-counting, full spherical Hecke, and `U(1)`/`U(1, 1)`
   base-change matching identities over `ℤ_[3]` (`q = 3`) for all `m : ℕ`, with explicit numerical
   verifications at `m = 0, 1, 2`.
-/

public section

namespace UnitaryEndoscopy

open scoped UnitaryEndoscopy.UnramifiedQuadraticDVR

/-! ## Section 1: Full Spherical Hecke Algebra Fundamental Lemma for `U(1) × U(1) → U(1, 1)` -/

section FullSphericalHeckeFL

/-- The dominant rank-1 cocharacter `(k) ∈ signedDominantSet 1` for `k : ℕ`. -/
def u1DomCochar (k : ℕ) : signedDominantSet 1 :=
  ⟨⟨fun _ ↦ (k : ℤ)⟩, by
    rw [mem_signedDominantSet, isSignedDominant_iff]
    exact ⟨fun _ ↦ Int.natCast_nonneg k, fun _ _ _ ↦ le_rfl⟩⟩

@[simp] theorem u1DomCochar_toVec (k : ℕ) (i : Fin 1) :
    (u1DomCochar k : UnitaryCochar 1).toVec i = (k : ℤ) := by rfl

/-- Bijection between `signedDominantSet 1` and `ℕ`. -/
def signedDominantOneEquivNat : signedDominantSet 1 ≃ ℕ where
  toFun lam := (lam.1.toVec 0).toNat
  invFun := u1DomCochar
  left_inv lam := by
    apply Subtype.ext; apply UnitaryCochar.ext; funext i
    rw [Fin.eq_zero i]
    exact Int.toNat_of_nonneg ((isSignedDominant_iff.mp (mem_signedDominantSet.mp lam.2)).1 0)
  right_inv k := Int.toNat_natCast k

/-- Orbit-sum basis of `unitaryInertSatakeAlg ℚ 2` indexed by `ℕ`. -/
noncomputable def u11OrbitBasis : Module.Basis ℕ ℚ (unitaryInertSatakeAlg ℚ 2) :=
  (unitaryInertOrbitSumBasis ℚ 2).reindex signedDominantOneEquivNat

@[simp] theorem u11OrbitBasis_repr_apply (p : unitaryInertSatakeAlg ℚ 2) (k : ℕ) :
    u11OrbitBasis.repr p k = p.1.coeff (u1DomCochar k : UnitaryCochar 1) := by
  rw [u11OrbitBasis, Module.Basis.repr_reindex_apply, unitaryInertOrbitSumBasis_repr_apply]
  rfl

private theorem u11OrbitBasis_repr_hecke_zero (q : ℚ) (k : ℕ) :
    u11OrbitBasis.repr (u11HeckeSatake ℚ q 0) k = if k = 0 then 1 else 0 := by
  rw [u11OrbitBasis_repr_apply]
  have h1 : (u11HeckeSatake ℚ q 0 : MonoidAlgebra ℚ (UnitaryCochar 1)) = 1 := by
    rw [u11HeckeSatake_zero]; rfl
  rw [h1, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hiff : (1 : UnitaryCochar 1) = (u1DomCochar k : UnitaryCochar 1) ↔ k = 0 := by
    constructor
    · intro h
      have h0 := congrArg (fun v : UnitaryCochar 1 ↦ v.toVec 0) h
      simp only [UnitaryCochar.one_toVec, u1DomCochar_toVec] at h0
      exact Int.ofNat.inj h0.symm
    · rintro rfl
      apply UnitaryCochar.ext; funext i; simp [u1DomCochar_toVec]
  by_cases hk : k = 0
  · rw [ite_eq_left (hiff.mpr hk), ite_eq_left hk]
  · rw [ite_eq_right (fun h ↦ hk (hiff.mp h)), ite_eq_right hk]

private theorem u11OrbitBasis_repr_hecke_succ (q : ℚ) (r k : ℕ) :
    u11OrbitBasis.repr (u11HeckeSatake ℚ q (r + 1)) k =
      if k = r + 1 then q ^ (r + 1)
      else if k ≤ r then (q - 1) * q ^ r else 0 := by
  rw [u11OrbitBasis_repr_apply, coeff_u11HeckeSatake_succ, u1DomCochar_toVec,
    abs_of_nonneg (Int.natCast_nonneg k)]
  have h1 : ((k : ℤ) = (r + 1 : ℤ)) ↔ k = r + 1 := by omega
  have h2 : ((k : ℤ) ≤ (r : ℤ)) ↔ k ≤ r := by omega
  simp only [h1, h2]

private theorem u11OrbitBasis_repr_hecke_diag (q : ℚ) (r : ℕ) :
    u11OrbitBasis.repr (u11HeckeSatake ℚ q r) r = q ^ r := by
  cases r with
  | zero => rw [u11OrbitBasis_repr_hecke_zero]; simp
  | succ r => rw [u11OrbitBasis_repr_hecke_succ]; simp

private theorem u11OrbitBasis_repr_hecke_gt (q : ℚ) {r k : ℕ} (h : r < k) :
    u11OrbitBasis.repr (u11HeckeSatake ℚ q r) k = 0 := by
  cases r with
  | zero =>
    rw [u11OrbitBasis_repr_hecke_zero, ite_eq_right (by omega)]
  | succ r =>
    rw [u11OrbitBasis_repr_hecke_succ, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Linear independence of the spherical Hecke Satake polynomials `u11HeckeSatake ℚ q` for
`q ≠ 0`. -/
theorem linearIndependent_u11HeckeSatake (q : ℚ) (hq : q ≠ 0) :
    LinearIndependent ℚ (u11HeckeSatake ℚ q) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hne
  let s' := s.filter fun j ↦ g j ≠ 0
  have hs' : s'.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
  let m := s'.max' hs'
  have hm_mem : m ∈ s' := Finset.max'_mem s' hs'
  have hgm : g m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
  have hcoord : u11OrbitBasis.repr (∑ j ∈ s, g j • u11HeckeSatake ℚ q j) m = 0 := by
    rw [hg, map_zero, Finsupp.zero_apply]
  rw [map_sum, Finset.sum_apply'] at hcoord
  have hsingle : ∑ j ∈ s, u11OrbitBasis.repr (g j • u11HeckeSatake ℚ q j) m = g m * q ^ m := by
    rw [Finset.sum_eq_single m]
    · rw [map_smul, Finsupp.smul_apply, smul_eq_mul, u11OrbitBasis_repr_hecke_diag]
    · intro j hjs hjm
      by_cases hgj : g j = 0
      · simp [hgj]
      · have hle : j ≤ m := Finset.le_max' s' j (Finset.mem_filter.mpr ⟨hjs, hgj⟩)
        have hlt : j < m := lt_of_le_of_ne hle hjm
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, u11OrbitBasis_repr_hecke_gt q hlt, mul_zero]
    · intro hm_not
      exact absurd (Finset.mem_filter.mp hm_mem).1 hm_not
  rw [hsingle] at hcoord
  exact mul_ne_zero hgm (pow_ne_zero m hq) hcoord

/-- Spanning property of `u11HeckeSatake ℚ q` for `unitaryInertSatakeAlg ℚ 2` when `q ≠ 0`. -/
theorem span_u11HeckeSatake_eq_top (q : ℚ) (hq : q ≠ 0) :
    ⊤ ≤ Submodule.span ℚ (Set.range (u11HeckeSatake ℚ q)) := by
  have hbasis_mem : ∀ n : ℕ,
      u11OrbitBasis n ∈ Submodule.span ℚ (Set.range (u11HeckeSatake ℚ q)) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      cases n with
      | zero =>
        have h0 : u11OrbitBasis 0 = u11HeckeSatake ℚ q 0 := by
          apply u11OrbitBasis.repr.injective
          ext k
          rw [Module.Basis.repr_self, Finsupp.single_apply, u11OrbitBasis_repr_hecke_zero]
          by_cases hk : k = 0 <;> simp [hk, eq_comm]
        rw [h0]
        exact Submodule.subset_span ⟨0, rfl⟩
      | succ r =>
        have hdecomp : u11HeckeSatake ℚ q (r + 1) =
            q ^ (r + 1) • u11OrbitBasis (r + 1) +
              ((q - 1) * q ^ r) • ∑ j ∈ Finset.range (r + 1), u11OrbitBasis j := by
          apply u11OrbitBasis.repr.injective
          ext k
          rw [u11OrbitBasis_repr_hecke_succ, map_add, Finsupp.add_apply, map_smul,
            Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, map_smul,
            Finsupp.smul_apply, map_sum, Finset.sum_apply']
          simp only [Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
          by_cases hk1 : k = r + 1
          · subst hk1
            have hsum0 : ∑ x ∈ Finset.range (r + 1), (if x = r + 1 then (1 : ℚ) else 0) = 0 :=
              Finset.sum_eq_zero fun x hx ↦ ite_eq_right (by have := Finset.mem_range.mp hx; omega)
            rw [ite_eq_left rfl, ite_eq_left rfl, hsum0]; ring
          · rw [ite_eq_right hk1, ite_eq_right (Ne.symm hk1), mul_zero, zero_add]
            by_cases hkr : k ≤ r
            · have hkmem : k ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
              rw [ite_eq_left hkr, Finset.sum_eq_single k]
              · simp
              · intro x _ hxk; simp [hxk]
              · intro h; exact absurd hkmem h
            · have hsum0 : ∑ x ∈ Finset.range (r + 1), (if x = k then (1 : ℚ) else 0) = 0 :=
                Finset.sum_eq_zero fun x hx ↦
                  ite_eq_right (by have := Finset.mem_range.mp hx; omega)
              rw [ite_eq_right hkr, hsum0, mul_zero]
        have hlow : ∑ j ∈ Finset.range (r + 1), u11OrbitBasis j ∈
            Submodule.span ℚ (Set.range (u11HeckeSatake ℚ q)) :=
          Submodule.sum_mem _ fun j hj ↦ ih j (Finset.mem_range.mp hj)
        have hhecke : u11HeckeSatake ℚ q (r + 1) ∈
            Submodule.span ℚ (Set.range (u11HeckeSatake ℚ q)) :=
          Submodule.subset_span ⟨r + 1, rfl⟩
        have hdiff : q ^ (r + 1) • u11OrbitBasis (r + 1) ∈
            Submodule.span ℚ (Set.range (u11HeckeSatake ℚ q)) := by
          have heq : q ^ (r + 1) • u11OrbitBasis (r + 1) =
              u11HeckeSatake ℚ q (r + 1) -
                ((q - 1) * q ^ r) • ∑ j ∈ Finset.range (r + 1), u11OrbitBasis j := by
            rw [hdecomp, add_sub_cancel_right]
          rw [heq]
          exact Submodule.sub_mem _ hhecke (Submodule.smul_mem _ _ hlow)
        have hmul := Submodule.smul_mem _ (q ^ (r + 1))⁻¹ hdiff
        rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero (r + 1) hq), one_smul] at hmul
  rw [← u11OrbitBasis.span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨n, rfl⟩
  exact hbasis_mem n

/-- The spherical Hecke `ℚ`-basis `{S(T_r) : r ∈ ℕ}` of `unitaryInertSatakeAlg ℚ 2` for `q ≠ 0`. -/
noncomputable def u11HeckeBasis (q : ℚ) (hq : q ≠ 0) :
    Module.Basis ℕ ℚ (unitaryInertSatakeAlg ℚ 2) :=
  Module.Basis.mk (linearIndependent_u11HeckeSatake q hq) (span_u11HeckeSatake_eq_top q hq)

@[simp] theorem u11HeckeBasis_apply (q : ℚ) (hq : q ≠ 0) (r : ℕ) :
    u11HeckeBasis q hq r = u11HeckeSatake ℚ q r := by
  rw [u11HeckeBasis, Module.Basis.coe_mk]

/-- The intrinsic Bruhat–Tits lattice-counting `κ`-orbital integral linear functional on the full
spherical Hecke algebra `unitaryInertSatakeAlg ℚ 2` at any `γ ∈ GL_2(E)`. On each spherical Hecke
basis element `S(T_r)` (`r : ℕ`), it evaluates to
`|SelfDualHecke γ r| - |PiModularHecke γ r|`. -/
noncomputable def u11KappaOrbitalFunctional (D : UnramifiedQuadraticDVR)
    (γ : GL (Fin 2) D.quadField)
    [∀ r, Fintype (D.SelfDualHecke γ r)]
    [∀ r, Fintype (D.PiModularHecke γ r)] :
    unitaryInertSatakeAlg ℚ 2 →ₗ[ℚ] ℚ :=
  (u11HeckeBasis (D.residueCard : ℚ) (Nat.cast_ne_zero.mpr D.residueCard_ne_zero)).constr ℚ
    fun r ↦ (Fintype.card (D.SelfDualHecke γ r) : ℚ) - (Fintype.card (D.PiModularHecke γ r) : ℚ)

@[simp] theorem u11KappaOrbitalFunctional_one (D : UnramifiedQuadraticDVR)
    (γ : GL (Fin 2) D.quadField)
    [∀ r, Fintype (D.SelfDualHecke γ r)]
    [∀ r, Fintype (D.PiModularHecke γ r)] :
    u11KappaOrbitalFunctional D γ 1 =
      (Fintype.card (D.SelfDualHecke γ 0) : ℚ) - (Fintype.card (D.PiModularHecke γ 0) : ℚ) := by
  rw [← u11HeckeSatake_zero ℚ (D.residueCard : ℚ), u11KappaOrbitalFunctional,
    ← u11HeckeBasis_apply (D.residueCard : ℚ) (Nat.cast_ne_zero.mpr D.residueCard_ne_zero) 0,
    Module.Basis.constr_basis]

@[simp] theorem u11KappaOrbitalFunctional_succ (D : UnramifiedQuadraticDVR)
    (γ : GL (Fin 2) D.quadField)
    [∀ r, Fintype (D.SelfDualHecke γ r)]
    [∀ r, Fintype (D.PiModularHecke γ r)] (r : ℕ) :
    u11KappaOrbitalFunctional D γ (u11HeckeSatake ℚ D.residueCard (r + 1)) =
      (Fintype.card (D.SelfDualHecke γ (r + 1)) : ℚ) -
        (Fintype.card (D.PiModularHecke γ (r + 1)) : ℚ) := by
  rw [u11KappaOrbitalFunctional,
    ← u11HeckeBasis_apply (D.residueCard : ℚ) (Nat.cast_ne_zero.mpr D.residueCard_ne_zero) (r + 1),
    Module.Basis.constr_basis]

/-- **Full Spherical Hecke Algebra Fundamental Lemma for `U(1) × U(1) → U(1, 1)`**: for every
element `f` of the full spherical Hecke algebra `unitaryInertSatakeAlg ℚ 2`,
`Δ(γ_H, γ) · O_γ^κ(f) = b_H(f)`. -/
theorem u11_full_spherical_hecke_fundamental_lemma (D : UnramifiedQuadraticDVR)
    (γ₁ γ₂ : D.quadRing) (h₁ : γ₁.norm = 1) (h₂ : γ₂.norm = 1) {m : ℕ}
    (hm : Associated (γ₁ - γ₂) (D.ϖQuad ^ m))
    [∀ r, Fintype (D.SelfDualHecke (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) r)]
    [∀ r, Fintype (D.PiModularHecke (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) r)]
    (f : unitaryInertSatakeAlg ℚ 2) :
    u11TransferFactor D.residueCard m *
        u11KappaOrbitalFunctional D (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) f =
      endoscopicSatakeHomU11 ℚ f := by
  let γ := D.diagUnitaryGL γ₁ γ₂ h₁ h₂
  let lhs : unitaryInertSatakeAlg ℚ 2 →ₗ[ℚ] ℚ :=
    u11TransferFactor D.residueCard m • u11KappaOrbitalFunctional D γ
  let rhs : unitaryInertSatakeAlg ℚ 2 →ₗ[ℚ] ℚ := (endoscopicSatakeHomU11 ℚ).toLinearMap
  change lhs f = rhs f
  have hEq : lhs = rhs := by
    apply (u11HeckeBasis (D.residueCard : ℚ) (Nat.cast_ne_zero.mpr D.residueCard_ne_zero)).ext
    intro r
    rw [u11HeckeBasis_apply]
    cases r with
    | zero =>
      change u11TransferFactor D.residueCard m *
          u11KappaOrbitalFunctional D γ (u11HeckeSatake ℚ D.residueCard 0) =
        endoscopicSatakeHomU11 ℚ (u11HeckeSatake ℚ D.residueCard 0)
      rw [u11HeckeSatake_zero, u11KappaOrbitalFunctional_one, map_one]
      let eSD : D.SelfDualHecke γ 0 ≃ D.SelfDualFixed γ :=
        Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun _ ↦ D.isHeckePos_zero γ _
      let ePM : D.PiModularHecke γ 0 ≃ D.PiModularFixed γ :=
        Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun _ ↦ D.isHeckePos_zero γ _
      let _ : Fintype (D.SelfDualFixed γ) := Fintype.ofEquiv _ eSD
      let _ : Fintype (D.PiModularFixed γ) := Fintype.ofEquiv _ ePM
      rw [Fintype.card_congr eSD, Fintype.card_congr ePM]
      exact u11_endoscopic_fundamental_lemma_unit_lattice D γ₁ γ₂ h₁ h₂ hm
    | succ r =>
      change u11TransferFactor D.residueCard m *
          u11KappaOrbitalFunctional D γ (u11HeckeSatake ℚ D.residueCard (r + 1)) =
        endoscopicSatakeHomU11 ℚ (u11HeckeSatake ℚ D.residueCard (r + 1))
      rw [u11KappaOrbitalFunctional_succ,
        endoscopicSatakeHomU11_u11HeckeSatake ℚ (D.residueCard : ℚ) (Nat.succ_pos r)]
      simpa using u11_endoscopic_fundamental_lemma_hecke_lattice D γ₁ γ₂ h₁ h₂ hm r
  exact congrArg (fun L ↦ L f) hEq

end FullSphericalHeckeFL


/-! ## Section 2: General Unramified Base-Change Witness Family & Instantiation over `ℤ_[3]` -/

section PadicThreeWitness

/-- Explicit family of units `δ_m ∈ D.quadRingˣ` for any unramified quadratic DVR `D` and `m : ℕ`:
`δ_0 = √ε`, and `δ_m = 1 + ϖ^m √ε` for `m ≥ 1`. -/
noncomputable def UnramifiedQuadraticDVR.baseChangeWitnessUnit (D : UnramifiedQuadraticDVR)
    (m : ℕ) : D.quadRingˣ :=
  match m with
  | 0 =>
    (QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (by
      have h : (⟨0, 1⟩ : D.quadRing).norm = -(D.ε : D.A) := by
        simp [QuadraticAlgebra.norm_def]
      rw [h]
      exact D.ε.isUnit.neg)).unit
  | m + 1 =>
    (QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (by
      refine D.isUnit_of_not_dvd_ϖ fun hdvd ↦ ?_
      have hnorm : (⟨1, D.ϖ ^ (m + 1)⟩ : D.quadRing).norm =
          1 - (D.ε : D.A) * (D.ϖ ^ (m + 1)) ^ 2 := by
        simp [QuadraticAlgebra.norm_def]; ring
      rw [hnorm] at hdvd
      have hdiv2 : D.ϖ ∣ (D.ε : D.A) * (D.ϖ ^ (m + 1)) ^ 2 :=
        dvd_mul_of_dvd_right (dvd_pow (dvd_pow_self _ (Nat.succ_ne_zero m)) (by decide)) _
      have h1 : D.ϖ ∣ (1 : D.A) := by
        have := dvd_add hdvd hdiv2
        simpa using this
      exact D.irreducible_ϖ.not_isUnit (isUnit_of_dvd_one h1))).unit

/-- For any unramified quadratic DVR `D` and every `m : ℕ`, the unitary element
`γ_m = δ_m * (star δ_m)⁻¹ ∈ D.quadRing` has `Associated (1 - γ_m) (D.ϖQuad ^ m)`. -/
theorem UnramifiedQuadraticDVR.associated_one_sub_u1Norm_baseChangeWitnessUnit
    (D : UnramifiedQuadraticDVR) (m : ℕ) :
    Associated (D.u1NormOfUnit 1 - D.u1NormOfUnit (D.baseChangeWitnessUnit m)) (D.ϖQuad ^ m) := by
  have h1 : D.u1NormOfUnit 1 = 1 := by
    rw [UnramifiedQuadraticDVR.u1NormOfUnit_def]; simp
  rw [h1]
  cases m with
  | zero =>
    rw [pow_zero]
    have hγ0 : D.u1NormOfUnit (D.baseChangeWitnessUnit 0) = -1 := by
      rw [UnramifiedQuadraticDVR.u1NormOfUnit_def]
      have hval : (D.baseChangeWitnessUnit 0 : D.quadRing) = ⟨0, 1⟩ := rfl
      have hstar : star (D.baseChangeWitnessUnit 0 : D.quadRing) =
          -(D.baseChangeWitnessUnit 0 : D.quadRing) := by
        rw [hval]; exact QuadraticAlgebra.ext (by simp) (by simp)
      have hinv : star (((D.baseChangeWitnessUnit 0)⁻¹ : D.quadRingˣ) : D.quadRing) =
          -(((D.baseChangeWitnessUnit 0)⁻¹ : D.quadRingˣ) : D.quadRing) := by
        have hmul : (D.baseChangeWitnessUnit 0 : D.quadRing) *
            star (((D.baseChangeWitnessUnit 0)⁻¹ : D.quadRingˣ) : D.quadRing) = -1 := by
          have := congrArg star (Units.mul_inv (D.baseChangeWitnessUnit 0))
          rw [star_mul, star_one, mul_comm, hstar, neg_mul] at this
          exact neg_eq_iff_eq_neg.mp this
        calc star (((D.baseChangeWitnessUnit 0)⁻¹ : D.quadRingˣ) : D.quadRing)
            = (((D.baseChangeWitnessUnit 0)⁻¹ : D.quadRingˣ) : D.quadRing) *
              ((D.baseChangeWitnessUnit 0 : D.quadRing) *
                star (((D.baseChangeWitnessUnit 0)⁻¹ : D.quadRingˣ) : D.quadRing)) := by
                rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = _ := by rw [hmul, mul_neg, mul_one]
      rw [hinv, mul_neg, Units.mul_inv]
    rw [hγ0, sub_neg_eq_add, show (1 : D.quadRing) + 1 = algebraMap D.A D.quadRing 2 by
      rw [show (2 : D.A) = 1 + 1 by norm_num, map_add, map_one]]
    exact associated_one_iff_isUnit.mpr (D.two_isUnit.map (algebraMap D.A D.quadRing))
  | succ m =>
    let δ := D.baseChangeWitnessUnit (m + 1)
    let u_s : D.quadRingˣ := D.starUnits δ
    have hδval : (δ : D.quadRing) = ⟨1, D.ϖ ^ (m + 1)⟩ := rfl
    have hdiff : (1 : D.quadRing) - D.u1NormOfUnit δ =
        ((u_s⁻¹ : D.quadRingˣ) : D.quadRing) * (star (δ : D.quadRing) - (δ : D.quadRing)) := by
      rw [UnramifiedQuadraticDVR.u1NormOfUnit_def, mul_sub]
      have h1' : ((u_s⁻¹ : D.quadRingˣ) : D.quadRing) * star (δ : D.quadRing) = 1 := by
        rw [← D.coe_starUnits δ]; exact Units.inv_mul u_s
      have h2' : ((u_s⁻¹ : D.quadRingˣ) : D.quadRing) * (δ : D.quadRing) =
          (δ : D.quadRing) * star ((δ⁻¹ : D.quadRingˣ) : D.quadRing) := by
        rw [mul_comm, D.coe_inv_starUnits δ]
      rw [h1', h2']
    have hstar_sub : star (δ : D.quadRing) - (δ : D.quadRing) =
        D.ϖQuad ^ (m + 1) * ⟨0, -(2 : D.A)⟩ := by
      refine QuadraticAlgebra.ext ?_ ?_
      · simp [hδval, QuadraticAlgebra.re_mul, D.pow_ϖQuad_re, D.pow_ϖQuad_im]
      · simp only [hδval, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_star,
          QuadraticAlgebra.im_mul, D.pow_ϖQuad_re, D.pow_ϖQuad_im, zero_mul, add_zero]
        ring
    have hu_sq : IsUnit (⟨0, -(2 : D.A)⟩ : D.quadRing) := by
      rw [QuadraticAlgebra.isUnit_iff_norm_isUnit]
      have hn : (⟨0, -(2 : D.A)⟩ : D.quadRing).norm = -((D.ε : D.A) * (2 * 2)) := by
        simp [QuadraticAlgebra.norm_def]; ring
      rw [hn]
      exact (D.ε.isUnit.mul (D.two_isUnit.mul D.two_isUnit)).neg
    refine ⟨u_s * hu_sq.unit⁻¹, ?_⟩
    rw [hdiff, hstar_sub, Units.val_mul]
    calc ((u_s⁻¹ : D.quadRingˣ) : D.quadRing) * (D.ϖQuad ^ (m + 1) * ⟨0, -(2 : D.A)⟩) *
          ((u_s : D.quadRing) * ((hu_sq.unit⁻¹ : D.quadRingˣ) : D.quadRing))
        = D.ϖQuad ^ (m + 1) *
            (((u_s⁻¹ : D.quadRingˣ) : D.quadRing) * (u_s : D.quadRing)) *
            ((hu_sq.unit : D.quadRing) * ((hu_sq.unit⁻¹ : D.quadRingˣ) : D.quadRing)) := by
          rw [IsUnit.unit_spec]; ring
      _ = D.ϖQuad ^ (m + 1) := by rw [Units.inv_mul, Units.mul_inv, mul_one, mul_one]

/-- **Mandatory Non-Vacuity & Instantiated Sanity Witness over `ℤ_[3]`**:
for every `m : ℕ`, the explicit regular elliptic pair `(1, γ_m)` in `ℤ_[3][√2]^1` with base-change
preimage `δ = diag(1, δ_m)` realizes exact Bruhat–Tits tree lattice counts matching both endoscopy
and base change, full spherical Hecke fundamental-lemma matching for all `f ∈ H(U(1,1))`, exact
numerical values at `m = 0, 1, 2`, and `U(1)` base-change unit matching (`card = 1` for even
valuation and `card = 0` for odd valuation). -/
theorem padicIntThree_u11_tree_and_baseChange_witness (m : ℕ) :
    let D := padicIntThreeUnramifiedDVR
    let δ₂ := D.baseChangeWitnessUnit m
    let γ₁ := D.u1NormOfUnit 1
    let γ₂ := D.u1NormOfUnit δ₂
    let h₁ := D.norm_u1NormOfUnit 1
    let h₂ := D.norm_u1NormOfUnit δ₂
    let hm := D.associated_one_sub_u1Norm_baseChangeWitnessUnit m
    let _ : Fintype (D.SelfDualFixed (D.diagUnitaryGL γ₁ γ₂ h₁ h₂)) :=
      Fintype.ofEquiv _ (D.selfDualFixedEquiv γ₁ γ₂ h₁ h₂ hm)
    let _ : Fintype (D.PiModularFixed (D.diagUnitaryGL γ₁ γ₂ h₁ h₂)) :=
      Fintype.ofEquiv _ (D.piModularFixedEquiv γ₁ γ₂ h₁ h₂ hm)
    let _ : ∀ r, Fintype (D.SelfDualHecke (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) r) := fun r ↦
      match r with
      | 0 => Fintype.ofEquiv _
          ((D.selfDualFixedEquiv γ₁ γ₂ h₁ h₂ hm).trans
            (Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun _ ↦
              (D.isHeckePos_zero _ _).symm))
      | r + 1 =>
        if h : Even (m + (r + 1)) then
          Fintype.ofEquiv _ (D.selfDualHeckeEquivOfEven γ₁ γ₂ h₁ h₂ hm r h)
        else
          @Fintype.ofIsEmpty _
            (D.selfDualHecke_isEmpty_of_odd γ₁ γ₂ h₁ h₂ hm r (Nat.not_even_iff_odd.mp h))
    let _ : ∀ r, Fintype (D.PiModularHecke (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) r) := fun r ↦
      match r with
      | 0 => Fintype.ofEquiv _
          ((D.piModularFixedEquiv γ₁ γ₂ h₁ h₂ hm).trans
            (Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun _ ↦
              (D.isHeckePos_zero _ _).symm))
      | r + 1 =>
        if h : Even (m + (r + 1)) then
          @Fintype.ofIsEmpty _ (D.piModularHecke_isEmpty_of_even γ₁ γ₂ h₁ h₂ hm r h)
        else
          Fintype.ofEquiv _
            (D.piModularHeckeEquivOfOdd γ₁ γ₂ h₁ h₂ hm r (Nat.not_even_iff_odd.mp h))
    let _ : Fintype (D.BaseChangeEvenFixed (D.diagGLOfUnits 1 δ₂)) :=
      Fintype.ofEquiv _ (D.baseChangeEvenFixedEquiv 1 δ₂ hm)
    let _ : Fintype (D.BaseChangeOddFixed (D.diagGLOfUnits 1 δ₂)) :=
      Fintype.ofEquiv _ (D.baseChangeOddFixedEquiv 1 δ₂ hm)
    Fintype.card (D.SelfDualFixed (D.diagUnitaryGL γ₁ γ₂ h₁ h₂)) = u11EvenOrbitCount 3 m ∧
    Fintype.card (D.PiModularFixed (D.diagUnitaryGL γ₁ γ₂ h₁ h₂)) = u11OddOrbitCount 3 m ∧
    Fintype.card (D.BaseChangeEvenFixed (D.diagGLOfUnits 1 δ₂)) = u11EvenOrbitCount 3 m ∧
    Fintype.card (D.BaseChangeOddFixed (D.diagGLOfUnits 1 δ₂)) = u11OddOrbitCount 3 m ∧
    u11TransferFactor 3 m *
      ((Fintype.card (D.SelfDualFixed (D.diagUnitaryGL γ₁ γ₂ h₁ h₂)) : ℚ) -
        (Fintype.card (D.PiModularFixed (D.diagUnitaryGL γ₁ γ₂ h₁ h₂)) : ℚ)) = 1 ∧
    (∀ f : unitaryInertSatakeAlg ℚ 2,
      u11TransferFactor 3 m * u11KappaOrbitalFunctional D (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) f =
        endoscopicSatakeHomU11 ℚ f) ∧
    (u11EvenOrbitCount 3 0 = 1 ∧ u11OddOrbitCount 3 0 = 0 ∧
      u11EvenOrbitCount 3 1 = 1 ∧ u11OddOrbitCount 3 1 = 4 ∧
      u11EvenOrbitCount 3 2 = 13 ∧ u11OddOrbitCount 3 2 = 4) ∧
    (Nonempty (D.U1BaseChangeOrbit 1 ≃ Unit) ∧ IsEmpty (D.U1BaseChangeOrbit D.ϖUnit)) := by
  intro D δ₂ γ₁ γ₂ h₁ h₂ hm
  let _ : Fintype (D.SelfDualFixed (D.diagUnitaryGL γ₁ γ₂ h₁ h₂)) :=
    Fintype.ofEquiv _ (D.selfDualFixedEquiv γ₁ γ₂ h₁ h₂ hm)
  let _ : Fintype (D.PiModularFixed (D.diagUnitaryGL γ₁ γ₂ h₁ h₂)) :=
    Fintype.ofEquiv _ (D.piModularFixedEquiv γ₁ γ₂ h₁ h₂ hm)
  let _ : ∀ r, Fintype (D.SelfDualHecke (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) r) := fun r ↦
    match r with
    | 0 => Fintype.ofEquiv _
        ((D.selfDualFixedEquiv γ₁ γ₂ h₁ h₂ hm).trans
          (Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun _ ↦
            (D.isHeckePos_zero _ _).symm))
    | r + 1 =>
      if h : Even (m + (r + 1)) then
        Fintype.ofEquiv _ (D.selfDualHeckeEquivOfEven γ₁ γ₂ h₁ h₂ hm r h)
      else
        @Fintype.ofIsEmpty _
          (D.selfDualHecke_isEmpty_of_odd γ₁ γ₂ h₁ h₂ hm r (Nat.not_even_iff_odd.mp h))
  let _ : ∀ r, Fintype (D.PiModularHecke (D.diagUnitaryGL γ₁ γ₂ h₁ h₂) r) := fun r ↦
    match r with
    | 0 => Fintype.ofEquiv _
        ((D.piModularFixedEquiv γ₁ γ₂ h₁ h₂ hm).trans
          (Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun _ ↦
            (D.isHeckePos_zero _ _).symm))
    | r + 1 =>
      if h : Even (m + (r + 1)) then
        @Fintype.ofIsEmpty _ (D.piModularHecke_isEmpty_of_even γ₁ γ₂ h₁ h₂ hm r h)
      else
        Fintype.ofEquiv _
          (D.piModularHeckeEquivOfOdd γ₁ γ₂ h₁ h₂ hm r (Nat.not_even_iff_odd.mp h))
  let _ : Fintype (D.BaseChangeEvenFixed (D.diagGLOfUnits 1 δ₂)) :=
    Fintype.ofEquiv _ (D.baseChangeEvenFixedEquiv 1 δ₂ hm)
  let _ : Fintype (D.BaseChangeOddFixed (D.diagGLOfUnits 1 δ₂)) :=
    Fintype.ofEquiv _ (D.baseChangeOddFixedEquiv 1 δ₂ hm)
  have hq : D.residueCard = 3 := padicIntThreeUnramifiedDVR_residueCard
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_selfDualFixed D γ₁ γ₂ h₁ h₂ hm, hq]
  · rw [card_piModularFixed D γ₁ γ₂ h₁ h₂ hm, hq]
  · rw [card_baseChangeEvenFixed D 1 δ₂ hm, hq]
  · rw [card_baseChangeOddFixed D 1 δ₂ hm, hq]
  · have hfl := u11_endoscopic_fundamental_lemma_unit_lattice D γ₁ γ₂ h₁ h₂ hm
    rwa [hq] at hfl
  · intro f
    have hfl := u11_full_spherical_hecke_fundamental_lemma D γ₁ γ₂ h₁ h₂ hm f
    rwa [hq] at hfl
  · refine ⟨by rw [u11EvenOrbitCount_def]; decide, by rw [u11OddOrbitCount_def]; decide,
      by rw [u11EvenOrbitCount_def]; decide, by rw [u11OddOrbitCount_def]; decide,
      by rw [u11EvenOrbitCount_def]; decide, by rw [u11OddOrbitCount_def]; decide⟩
  · refine ⟨⟨D.u1BaseChangeOrbitEquivUnit 1 0 1 (by simp)⟩,
      D.u1BaseChangeOrbit_isEmpty_of_odd D.ϖUnit 0 1 (by simp)⟩

end PadicThreeWitness

end UnitaryEndoscopy

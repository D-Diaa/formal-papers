module

public import PaperLib.RepresentationTheory.Langlands.DualGroup
public import PaperLib.RepresentationTheory.Langlands.LFactor
public import PaperLib.RepresentationTheory.Reductive.Satake

import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Langlands Dual Tori, Satake Parameter Rigidity, and Automorphic L-Polynomials

For an unramified reductive group with coweight monoid or lattice `Λ` and Weyl group `W`, the
Satake isomorphism identifies the spherical Hecke algebra with the Weyl-invariant monoid algebra
`HeckeCosetModule.wInvariantSubalgebra W k Λ`. Dual-torus points `χ : Λ →* kˣ` carry the
contragredient `W`-action `HeckeCosetModule.wOrbitChar` by group automorphisms, descending to the
Satake parameter quotient `HeckeCosetModule.SatakeParameter W Λ k = (Λ →* kˣ) / W` and the Satake
character map `HeckeCosetModule.satakeCharHom`.

This module establishes the bijection between split unramified `L`-parameters
`Multiplicative ℤ →* (Λ →* kˣ) ⋊[1] Unit` and dual-torus points, proves Weyl-orbit rigidity of
`HeckeCosetModule.wOrbitAlgHom` over any integral domain `k` via prime avoidance on `W`-norms in
`MonoidAlgebra k Λ` (hence injectivity of `HeckeCosetModule.satakeCharHom` and
`HeckeCosetModule.sphericalSatakeCharHom`), and proves Weyl invariance, Euler multiplicativity, and
exact unramified Weil–Deligne local `L`-factor matching for automorphic Satake inverse
`L`-polynomials `HeckeCosetModule.satakeInvLPoly`.

## Main declarations

* `HeckeCosetModule.dualTorusMulAut`, `HeckeCosetModule.satakeOrbitSetoid`,
  `HeckeCosetModule.SatakeParameter`, `HeckeCosetModule.satakeCharHom`,
  `HeckeCosetModule.sphericalSatakeCharHom`: contragredient `W`-action by group automorphisms on
  `Λ →* Sˣ`, Satake parameter quotient, and Satake algebra-character maps.
* `SemidirectProduct.unramifiedLHomEquivDualTorus`: bijection between split unramified
  `L`-homomorphisms `Multiplicative ℤ →* (Λ →* kˣ) ⋊[1] Unit` and dual-torus points `Λ →* kˣ`.
* `HeckeCosetModule.wOrbitAlgHom_eq_iff`, `HeckeCosetModule.satakeCharHom_injective`,
  `HeckeCosetModule.comp_satakeCharHom_injective`,
  `HeckeCosetModule.sphericalSatakeCharHom_injective`: Satake parameter Weyl-orbit rigidity over an
  integral domain `k` and injectivity into spherical Hecke algebra characters.
* `HeckeCosetModule.satakeInvLPoly`, `HeckeCosetModule.satakeInvLPoly_sumElim`,
  `HeckeCosetModule.satakeInvLPoly_inv`, `HeckeCosetModule.satakeInvLPoly_wOrbitChar`,
  `HeckeCosetModule.satakeParameterInvLPoly`: automorphic Satake inverse `L`-polynomials, Euler
  multiplicativity, and `W`-orbit descent.
* `HeckeCosetModule.unramifiedSatakeRep`,
  `HeckeCosetModule.isWeilDeligne_unramifiedSatakeRep_zero`,
  `HeckeCosetModule.unramifiedMonodromySubmodule_unramifiedSatakeRep_eq_top`,
  `HeckeCosetModule.unramifiedSatakeSubmoduleLinearEquiv`,
  `HeckeCosetModule.weilDeligneInvLFactor_unramifiedSatakeRep`: diagonal unramified Galois/Weil
  representation on `I → k` and exact matching of Weil–Deligne and Satake inverse `L`-polynomials.
* `HeckeCosetModule.exists_nontrivial_satakeOrbit_and_separation`,
  `HeckeCosetModule.satakeInvLPoly_pgl2Witness`,
  `HeckeCosetModule.weilDeligneInvLFactor_pgl2Witness`: domain-authentic `[Nontrivial]` witnesses
  for Satake orbit equivalence, orbit separation, and degree-`2` `L`-factor matching.
-/

public section

open Polynomial
open scoped HeckeCosetModule

/-! ### Split unramified L-parameters and dual-torus points -/

namespace SemidirectProduct

section UnramifiedLParam

/-- **Bijection between split unramified `L`-parameters and dual-torus points**: evaluating the
`(Λ →* kˣ)`-component at the generator `Multiplicative.ofAdd 1` identifies `L`-homomorphisms
`Multiplicative ℤ →* (Λ →* kˣ) ⋊[1] Unit` over `1 : Multiplicative ℤ →* Unit` with `Λ →* kˣ`. -/
def unramifiedLHomEquivDualTorus (Λ k : Type*) [Monoid Λ] [CommMonoid k] :
    {ξ : Multiplicative ℤ →* (Λ →* kˣ) ⋊[1] Unit //
      IsLHom (1 : Multiplicative ℤ →* Unit) ξ} ≃ (Λ →* kˣ) :=
  (lHomOneEquivMonoidHom (Λ →* kˣ) (1 : Multiplicative ℤ →* Unit)).trans
    (zpowersHom (Λ →* kˣ)).symm

theorem unramifiedLHomEquivDualTorus_def (Λ k : Type*) [Monoid Λ] [CommMonoid k] :
    unramifiedLHomEquivDualTorus Λ k =
      (lHomOneEquivMonoidHom (Λ →* kˣ) (1 : Multiplicative ℤ →* Unit)).trans
        (zpowersHom (Λ →* kˣ)).symm := (rfl)

@[simp, grind =]
theorem unramifiedLHomEquivDualTorus_apply {Λ k : Type*} [Monoid Λ] [CommMonoid k]
    (ξ : {ξ : Multiplicative ℤ →* (Λ →* kˣ) ⋊[1] Unit //
      IsLHom (1 : Multiplicative ℤ →* Unit) ξ}) :
    unramifiedLHomEquivDualTorus Λ k ξ = (ξ.1 (Multiplicative.ofAdd 1)).left := by
  simp [unramifiedLHomEquivDualTorus_def, zpowersHom_symm_apply]

@[simp, grind =]
theorem left_unramifiedLHomEquivDualTorus_symm_apply {Λ k : Type*} [Monoid Λ] [CommMonoid k]
    (χ : Λ →* kˣ) (n : Multiplicative ℤ) :
    (((unramifiedLHomEquivDualTorus Λ k).symm χ :
      Multiplicative ℤ →* (Λ →* kˣ) ⋊[1] Unit) n).left = χ ^ n.toAdd := by
  simp [unramifiedLHomEquivDualTorus_def, zpowersHom_apply]

@[simp, grind =]
theorem right_unramifiedLHomEquivDualTorus_symm_apply {Λ k : Type*} [Monoid Λ] [CommMonoid k]
    (χ : Λ →* kˣ) (n : Multiplicative ℤ) :
    (((unramifiedLHomEquivDualTorus Λ k).symm χ :
      Multiplicative ℤ →* (Λ →* kˣ) ⋊[1] Unit) n).right = () := by
  simp [unramifiedLHomEquivDualTorus_def]

end UnramifiedLParam

end SemidirectProduct

/-! ### Dual torus contragredient action, Satake parameter quotient, and orbit rigidity -/

namespace HeckeCosetModule

section DualTorusAndQuotient

variable (W Λ S : Type*) [Group W] [Monoid Λ] [MulDistribMulAction W Λ]

/-- Contragredient action of `W` by group automorphisms on the commutative dual-torus group
`Λ →* Sˣ`, sending `w` to `χ ↦ wOrbitChar w χ`. -/
def dualTorusMulAut [CommMonoid S] : W →* MulAut (Λ →* Sˣ) where
  toFun w :=
    { toFun χ := wOrbitChar w χ
      invFun χ := wOrbitChar w⁻¹ χ
      left_inv χ := by dsimp only; rw [← wOrbitChar_mul, inv_mul_cancel, wOrbitChar_one]
      right_inv χ := by dsimp only; rw [← wOrbitChar_mul, mul_inv_cancel, wOrbitChar_one]
      map_mul' _ _ := by ext; simp }
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [wOrbitChar_mul]

@[simp, grind =]
theorem dualTorusMulAut_apply [CommMonoid S] (w : W) (χ : Λ →* Sˣ) :
    dualTorusMulAut W Λ S w χ = wOrbitChar w χ := (rfl)

@[simp, grind =]
theorem dualTorusMulAut_symm_apply [CommMonoid S] (w : W) (χ : Λ →* Sˣ) :
    (dualTorusMulAut W Λ S w).symm χ = wOrbitChar w⁻¹ χ := (rfl)

/-- The `W`-orbit equivalence relation on `Λ →* Sˣ` defined by `∃ w : W, wOrbitChar w χ₁ = χ₂`. -/
def satakeOrbitSetoid [Monoid S] : Setoid (Λ →* Sˣ) where
  r χ₁ χ₂ := ∃ w : W, wOrbitChar w χ₁ = χ₂
  iseqv :=
    { refl χ := ⟨1, wOrbitChar_one χ⟩
      symm := fun ⟨w, hw⟩ ↦ ⟨w⁻¹, by rw [← hw, ← wOrbitChar_mul, inv_mul_cancel, wOrbitChar_one]⟩
      trans := fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦ ⟨w₂ * w₁, by rw [wOrbitChar_mul, hw₁, hw₂]⟩ }

/-- **The Satake parameter quotient** `Sat_W(Λ, S) = (Λ →* Sˣ) / W` of dual-torus points modulo
`HeckeCosetModule.wOrbitChar`. -/
def SatakeParameter [Monoid S] : Type _ := Quotient (satakeOrbitSetoid W Λ S)

namespace SatakeParameter

variable {W Λ S}

/-- Quotient projection `(Λ →* Sˣ) → SatakeParameter W Λ S`. -/
def mk [Monoid S] (χ : Λ →* Sˣ) : SatakeParameter W Λ S :=
  Quotient.mk (satakeOrbitSetoid W Λ S) χ

/-- The trivial character `1 : Λ →* Sˣ` furnishes a basepoint in `SatakeParameter W Λ S`. -/
instance instInhabited [Monoid S] : Inhabited (SatakeParameter W Λ S) := ⟨mk 1⟩

@[simp, grind =]
theorem mk_eq_mk_iff [Monoid S] {χ₁ χ₂ : Λ →* Sˣ} :
    mk (W := W) χ₁ = mk (W := W) χ₂ ↔ ∃ w : W, wOrbitChar w χ₁ = χ₂ :=
  Quotient.eq

@[simp, grind =]
theorem mk_wOrbitChar [Monoid S] (w : W) (χ : Λ →* Sˣ) :
    mk (W := W) (wOrbitChar w χ) = mk (W := W) χ :=
  mk_eq_mk_iff.mpr ⟨w⁻¹, by rw [← wOrbitChar_mul, inv_mul_cancel, wOrbitChar_one]⟩

/-- Quotient induction principle for `SatakeParameter W Λ S`. -/
theorem ind [Monoid S] {motive : SatakeParameter W Λ S → Prop}
    (h : ∀ χ : Λ →* Sˣ, motive (mk χ)) (s : SatakeParameter W Λ S) : motive s :=
  Quotient.ind h s

/-- The quotient projection `SatakeParameter.mk` is surjective. -/
theorem surjective_mk [Monoid S] :
    Function.Surjective (mk : (Λ →* Sˣ) → SatakeParameter W Λ S) :=
  Quotient.mk_surjective

end SatakeParameter

variable {W Λ S}

/-- **The Satake character map** descending `wOrbitAlgHom R` from `Λ →* Sˣ` to
`SatakeParameter W Λ S → (wInvariantSubalgebra W R Λ →ₐ[R] S)`. -/
noncomputable def satakeCharHom (R : Type*) [CommSemiring R] [Semiring S] [Algebra R S] :
    SatakeParameter W Λ S → (wInvariantSubalgebra W R Λ →ₐ[R] S) :=
  Quotient.lift (s := satakeOrbitSetoid W Λ S) (fun χ ↦ wOrbitAlgHom R (W := W) χ)
    fun χ₁ χ₂ hrel ↦ by
      obtain ⟨w, hw⟩ := hrel
      rw [← hw, wOrbitAlgHom_wOrbitChar]

@[simp, grind =]
theorem satakeCharHom_mk (R : Type*) [CommSemiring R] [Semiring S] [Algebra R S]
    (χ : Λ →* Sˣ) :
    satakeCharHom R (SatakeParameter.mk (W := W) χ) = wOrbitAlgHom R (W := W) χ := (rfl)

/-- **Spherical Hecke character map** transporting `satakeCharHom R` across a Satake isomorphism
`S_eqv : 𝕋 (⊤ : Submonoid G) K R ≃ₐ[R] wInvariantSubalgebra W R Λ`. -/
noncomputable def sphericalSatakeCharHom {G : Type*} [Group G] {K : Subgroup G}
    [IsHeckeTriple (⊤ : Submonoid G) K K] {R : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (S_eqv : 𝕋 (⊤ : Submonoid G) K R ≃ₐ[R] wInvariantSubalgebra W R Λ) :
    SatakeParameter W Λ S → (𝕋 (⊤ : Submonoid G) K R →ₐ[R] S) :=
  fun s ↦ satakeAlgHomEquiv S S_eqv (satakeCharHom R s)

@[simp, grind =]
theorem sphericalSatakeCharHom_apply {G : Type*} [Group G] {K : Subgroup G}
    [IsHeckeTriple (⊤ : Submonoid G) K K] {R : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (S_eqv : 𝕋 (⊤ : Submonoid G) K R ≃ₐ[R] wInvariantSubalgebra W R Λ)
    (s : SatakeParameter W Λ S) (f : 𝕋 (⊤ : Submonoid G) K R) :
    sphericalSatakeCharHom S_eqv s f = satakeCharHom R s (S_eqv f) := by
  simp [sphericalSatakeCharHom]

@[simp]
theorem sphericalSatakeCharHom_mk {G : Type*} [Group G] {K : Subgroup G}
    [IsHeckeTriple (⊤ : Submonoid G) K K] {R : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
    (S_eqv : 𝕋 (⊤ : Submonoid G) K R ≃ₐ[R] wInvariantSubalgebra W R Λ) (χ : Λ →* Sˣ) :
    sphericalSatakeCharHom S_eqv (SatakeParameter.mk (W := W) χ) =
      (wOrbitAlgHom R (W := W) χ).comp S_eqv.toAlgHom := by
  ext f; simp

end DualTorusAndQuotient

/-! ### Satake parameter Weyl-orbit rigidity -/

section OrbitNorm

private noncomputable def wNormMonoidAlgebra {W Λ k : Type*} [Group W] [Fintype W]
    [CommMonoid Λ] [MulDistribMulAction W Λ] [CommRing k] (x : MonoidAlgebra k Λ) :
    wInvariantSubalgebra W k Λ :=
  ⟨∏ w : W, MonoidAlgebra.domCongr k k (MulDistribMulAction.toMulEquiv Λ w⁻¹) x, by
    rw [mem_wInvariantSubalgebra_domCongr]
    intro u
    rw [map_prod]
    have hstep : ∀ w : W,
        MonoidAlgebra.domCongr k k (MulDistribMulAction.toMulEquiv Λ u)
          (MonoidAlgebra.domCongr k k (MulDistribMulAction.toMulEquiv Λ w⁻¹) x) =
        MonoidAlgebra.domCongr k k (MulDistribMulAction.toMulEquiv Λ (w * u⁻¹)⁻¹) x := fun w ↦ by
      have hhom :
          (MonoidAlgebra.domCongr k k (MulDistribMulAction.toMulEquiv Λ u)).toAlgHom.comp
            (MonoidAlgebra.domCongr k k (MulDistribMulAction.toMulEquiv Λ w⁻¹)).toAlgHom =
          (MonoidAlgebra.domCongr k k (MulDistribMulAction.toMulEquiv Λ (w * u⁻¹)⁻¹)).toAlgHom := by
        refine MonoidAlgebra.algHom_ext (fun ν ↦ ?_) (AlgHom.ext fun _ ↦ by simp)
        simp [mul_inv_rev, mul_smul]
      exact AlgHom.congr_fun hhom x
    simp_rw [hstep]
    exact Equiv.prod_comp (Equiv.mulRight u⁻¹)
      (fun g : W ↦ MonoidAlgebra.domCongr k k (MulDistribMulAction.toMulEquiv Λ g⁻¹) x)⟩

end OrbitNorm

section OrbitRigidity

variable {W Λ k : Type*} [Group W] [Finite W] [CommMonoid Λ] [MulDistribMulAction W Λ]
  [CommRing k] [IsDomain k]

/-- **Satake parameter Weyl-orbit rigidity**: over an integral domain `k`, for a finite group `W`
acting on a commutative monoid `Λ` by monoid automorphisms, two dual-torus characters
`χ₁, χ₂ : Λ →* kˣ` induce the same `k`-algebra homomorphism on `wInvariantSubalgebra W k Λ` if and
only if they lie in the same `W`-orbit. -/
theorem wOrbitAlgHom_eq_iff (χ₁ χ₂ : Λ →* kˣ) :
    wOrbitAlgHom k (W := W) χ₁ = wOrbitAlgHom k (W := W) χ₂ ↔
      ∃ w : W, wOrbitChar w χ₁ = χ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ↦ by rw [← hw, wOrbitAlgHom_wOrbitChar]⟩
  cases nonempty_fintype W
  let liftChar : (Λ →* kˣ) → (MonoidAlgebra k Λ →ₐ[k] k) :=
    fun χ ↦ MonoidAlgebra.lift k k Λ ((Units.coeHom k).comp χ)
  let φ₁ : MonoidAlgebra k Λ →ₐ[k] k := liftChar χ₁
  let φ₂ : MonoidAlgebra k Λ →ₐ[k] k := liftChar χ₂
  let θ : W → (MonoidAlgebra k Λ →ₐ[k] k) := fun w ↦ liftChar (wOrbitChar w χ₁)
  have hθ_eq : ∀ (w : W) (a : MonoidAlgebra k Λ),
      θ w a = φ₁ (MonoidAlgebra.domCongr k k (MulDistribMulAction.toMulEquiv Λ w⁻¹) a) := by
    intro w
    have hhom : θ w = φ₁.comp
        (MonoidAlgebra.domCongr k k (MulDistribMulAction.toMulEquiv Λ w⁻¹)).toAlgHom := by
      refine MonoidAlgebra.algHom_ext (fun ν ↦ ?_) (AlgHom.ext fun _ ↦ by simp [θ, φ₁, liftChar])
      simp [θ, φ₁, liftChar]
    exact fun a ↦ AlgHom.congr_fun hhom a
  have hsub : (RingHom.ker φ₂.toRingHom : Set (MonoidAlgebra k Λ)) ⊆
      ⋃ w ∈ (Finset.univ : Finset W), (RingHom.ker (θ w).toRingHom : Set (MonoidAlgebra k Λ)) := by
    intro x hx
    rw [SetLike.mem_coe, RingHom.mem_ker] at hx
    let N := wNormMonoidAlgebra (W := W) x
    have hφ₂N : φ₂ N.1 = 0 := by
      change φ₂ (∏ w : W, MonoidAlgebra.domCongr k k (MulDistribMulAction.toMulEquiv Λ w⁻¹) x) = 0
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ (1 : W)) ?_
      have h1 : MulDistribMulAction.toMulEquiv Λ (1 : W) = MulEquiv.refl Λ := by
        ext ν; simp
      simpa [h1, MonoidAlgebra.domCongr_refl] using hx
    have hφ₁N : φ₁ N.1 = 0 := by
      have hev : wOrbitAlgHom k (W := W) χ₁ N = wOrbitAlgHom k (W := W) χ₂ N :=
        AlgHom.congr_fun h N
      rw [wOrbitAlgHom_apply, wOrbitAlgHom_apply] at hev
      exact hev.trans hφ₂N
    have hprod : ∏ w : W, θ w x = 0 := by
      simp_rw [hθ_eq]
      rw [← map_prod]
      exact hφ₁N
    obtain ⟨w, -, hw0⟩ := Finset.prod_eq_zero_iff.mp hprod
    exact Set.mem_biUnion (Finset.mem_univ w) (RingHom.mem_ker.mpr hw0)
  have hprime : ∀ w ∈ (Finset.univ : Finset W), w ≠ 1 → w ≠ 1 →
      (RingHom.ker (θ w).toRingHom).IsPrime :=
    fun w _ _ _ ↦ RingHom.ker_isPrime (θ w).toRingHom
  obtain ⟨w₀, -, hw₀⟩ := (Ideal.subset_union_prime (1 : W) (1 : W) hprime).mp hsub
  refine ⟨w₀, MonoidHom.ext fun ν ↦ Units.ext ?_⟩
  let y : MonoidAlgebra k Λ :=
    MonoidAlgebra.single ν 1 - algebraMap k (MonoidAlgebra k Λ) (χ₂ ν : k)
  have hy₂ : y ∈ RingHom.ker φ₂.toRingHom := by
    rw [RingHom.mem_ker]
    change φ₂ (MonoidAlgebra.single ν 1 - algebraMap k (MonoidAlgebra k Λ) (χ₂ ν : k)) = 0
    simp [φ₂, liftChar]
  have hy₁ : θ w₀ y = 0 := RingHom.mem_ker.mp (hw₀ hy₂)
  change (wOrbitChar w₀ χ₁ ν : k) = (χ₂ ν : k)
  have hcalc : θ w₀ y = (wOrbitChar w₀ χ₁ ν : k) - (χ₂ ν : k) := by
    simp [y, θ, liftChar]
  exact sub_eq_zero.mp (hcalc ▸ hy₁)

/-- **Injectivity of the Satake character map** `satakeCharHom k` on `SatakeParameter W Λ k` over
an integral domain `k`. -/
theorem satakeCharHom_injective :
    Function.Injective
      (satakeCharHom k : SatakeParameter W Λ k → (wInvariantSubalgebra W k Λ →ₐ[k] k)) := by
  refine SatakeParameter.ind fun χ₁ ↦ SatakeParameter.ind fun χ₂ h ↦ ?_
  exact SatakeParameter.mk_eq_mk_iff.mpr ((wOrbitAlgHom_eq_iff (W := W) χ₁ χ₂).mp h)

/-- Composing `satakeCharHom k` with any `k`-algebra isomorphism
`S_eqv : H ≃ₐ[k] wInvariantSubalgebra W k Λ` yields an injection of `SatakeParameter W Λ k` into
`H →ₐ[k] k`. -/
theorem comp_satakeCharHom_injective {H : Type*} [Semiring H] [Algebra k H]
    (S_eqv : H ≃ₐ[k] wInvariantSubalgebra W k Λ) :
    Function.Injective
      (fun s : SatakeParameter W Λ k ↦ (satakeCharHom (S := k) k s).comp S_eqv.toAlgHom) := by
  intro s₁ s₂ h
  refine satakeCharHom_injective (AlgHom.ext fun p ↦ ?_)
  have hp := AlgHom.congr_fun h (S_eqv.symm p)
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, S_eqv.apply_symm_apply] using hp

/-- **Injectivity of `sphericalSatakeCharHom`** into `k`-algebra characters of a spherical Hecke
algebra `𝕋 (⊤ : Submonoid G) K k` equipped with a Satake isomorphism `S_eqv`. -/
theorem sphericalSatakeCharHom_injective {G : Type*} [Group G] {K : Subgroup G}
    [IsHeckeTriple (⊤ : Submonoid G) K K]
    (S_eqv : 𝕋 (⊤ : Submonoid G) K k ≃ₐ[k] wInvariantSubalgebra W k Λ) :
    Function.Injective (sphericalSatakeCharHom (R := k) (S := k) S_eqv) :=
  (satakeAlgHomEquiv k S_eqv).injective.comp satakeCharHom_injective

end OrbitRigidity

/-! ### Automorphic Satake inverse L-polynomials and Weil–Deligne matching -/

section SatakeLPoly

/-- **Automorphic Satake inverse `L`-polynomial**
`P_Sat(χ, μ; X) = ∏_{i : I} (1 - χ(μ i) X) ∈ k[X]` attached to a dual-torus character
`χ : Λ →* kˣ` and a finite weight family `μ : I → Λ`. -/
noncomputable def satakeInvLPoly {Λ k I : Type*} [Monoid Λ] [CommRing k] [Fintype I]
    (χ : Λ →* kˣ) (μ : I → Λ) : k[X] :=
  ∏ i : I, (1 - C (χ (μ i) : k) * X)

theorem satakeInvLPoly_def {Λ k I : Type*} [Monoid Λ] [CommRing k] [Fintype I]
    (χ : Λ →* kˣ) (μ : I → Λ) :
    satakeInvLPoly χ μ = ∏ i : I, (1 - C (χ (μ i) : k) * X) := (rfl)

@[simp]
theorem satakeInvLPoly_empty {Λ k I : Type*} [Monoid Λ] [CommRing k] [Fintype I] [IsEmpty I]
    (χ : Λ →* kˣ) (μ : I → Λ) : satakeInvLPoly χ μ = 1 := by
  simp [satakeInvLPoly_def]

/-- Evaluating `satakeInvLPoly χ μ` at `0` yields `1`. -/
@[simp]
theorem eval_zero_satakeInvLPoly {Λ k I : Type*} [Monoid Λ] [CommRing k] [Fintype I]
    (χ : Λ →* kˣ) (μ : I → Λ) : (satakeInvLPoly χ μ).eval 0 = 1 := by
  simp [satakeInvLPoly_def, eval_prod]

/-- The constant coefficient of `satakeInvLPoly χ μ` is `1`. -/
@[simp]
theorem coeff_satakeInvLPoly_zero {Λ k I : Type*} [Monoid Λ] [CommRing k] [Fintype I]
    (χ : Λ →* kˣ) (μ : I → Λ) : (satakeInvLPoly χ μ).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_zero_satakeInvLPoly]

/-- Viewed in `PowerSeries k`, `satakeInvLPoly χ μ` is a unit. -/
theorem isUnit_coe_powerSeries_satakeInvLPoly {Λ k I : Type*} [Monoid Λ] [CommRing k] [Fintype I]
    (χ : Λ →* kˣ) (μ : I → Λ) :
    IsUnit ((satakeInvLPoly χ μ : k[X]) : PowerSeries k) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.constantCoeff_coe,
    coeff_satakeInvLPoly_zero]
  exact isUnit_one

/-- **Euler multiplicativity on disjoint unions of weight families**:
`satakeInvLPoly χ (Sum.elim μ₁ μ₂) = satakeInvLPoly χ μ₁ * satakeInvLPoly χ μ₂`. -/
@[simp]
theorem satakeInvLPoly_sumElim {Λ k I₁ I₂ : Type*} [Monoid Λ] [CommRing k]
    [Fintype I₁] [Fintype I₂] (χ : Λ →* kˣ) (μ₁ : I₁ → Λ) (μ₂ : I₂ → Λ) :
    satakeInvLPoly χ (Sum.elim μ₁ μ₂) = satakeInvLPoly χ μ₁ * satakeInvLPoly χ μ₂ := by
  simp [satakeInvLPoly_def, Fintype.prod_sum_type]

/-- **Duality of weight inversion**: when `Λ` is a group, inverting the weight family matches
inverting the dual-torus character `χ`. -/
theorem satakeInvLPoly_inv {Λ k I : Type*} [Group Λ] [CommRing k] [Fintype I]
    (χ : Λ →* kˣ) (μ : I → Λ) :
    satakeInvLPoly χ (fun i ↦ (μ i)⁻¹) = satakeInvLPoly χ⁻¹ μ := by
  simp only [satakeInvLPoly_def, map_inv, MonoidHom.inv_apply]

/-- **Weyl invariance of `satakeInvLPoly`**: if `W` acts on `I` so that `μ (w • i) = w • μ i`,
then `satakeInvLPoly (wOrbitChar w χ) μ = satakeInvLPoly χ μ` for every `w : W`. -/
theorem satakeInvLPoly_wOrbitChar {W Λ k I : Type*} [Group W] [Monoid Λ]
    [MulDistribMulAction W Λ] [CommRing k] [Fintype I] [MulAction W I] {μ : I → Λ}
    (hμ : ∀ (w : W) (i : I), μ (w • i) = w • μ i) (w : W) (χ : Λ →* kˣ) :
    satakeInvLPoly (wOrbitChar w χ) μ = satakeInvLPoly χ μ := by
  rw [satakeInvLPoly_def, satakeInvLPoly_def]
  have hterm : ∀ i : I,
      1 - C (wOrbitChar w χ (μ i) : k) * X =
        1 - C (χ (μ ((MulAction.toPerm w⁻¹) i)) : k) * X := fun i ↦ by
    rw [wOrbitChar_apply, MulAction.toPerm_apply, hμ w⁻¹ i]
  simp_rw [hterm]
  exact Equiv.prod_comp (MulAction.toPerm w⁻¹) fun j : I ↦ 1 - C (χ (μ j) : k) * X

/-- Descent of `satakeInvLPoly` along `SatakeParameter.mk` for a `W`-equivariant weight family
`μ : I → Λ`. -/
noncomputable def satakeParameterInvLPoly {W Λ k I : Type*} [Group W] [Monoid Λ]
    [MulDistribMulAction W Λ] [CommRing k] [Fintype I] [MulAction W I] {μ : I → Λ}
    (hμ : ∀ (w : W) (i : I), μ (w • i) = w • μ i) :
    SatakeParameter W Λ k → k[X] :=
  Quotient.lift (s := satakeOrbitSetoid W Λ k) (fun χ ↦ satakeInvLPoly χ μ)
    fun χ₁ χ₂ hrel ↦ by
      obtain ⟨w, hw⟩ := hrel
      rw [← hw, satakeInvLPoly_wOrbitChar hμ]

@[simp, grind =]
theorem satakeParameterInvLPoly_mk {W Λ k I : Type*} [Group W] [Monoid Λ]
    [MulDistribMulAction W Λ] [CommRing k] [Fintype I] [MulAction W I] {μ : I → Λ}
    (hμ : ∀ (w : W) (i : I), μ (w • i) = w • μ i) (χ : Λ →* kˣ) :
    satakeParameterInvLPoly (W := W) hμ (SatakeParameter.mk (W := W) χ) =
      satakeInvLPoly χ μ := (rfl)

end SatakeLPoly

section UnramifiedSatakeRep

variable {Λ k I Γ : Type*} [Monoid Λ] [CommRing k] [Group Γ]

/-- **Diagonal unramified representation attached to `(χ, μ, d)`** on `I → k`, sending
`(γ, v, i)` to `(χ (μ i))^(d γ) * v i`. -/
def unramifiedSatakeRep (χ : Λ →* kˣ) (μ : I → Λ) (d : Γ →* Multiplicative ℤ) :
    Representation k Γ (I → k) where
  toFun γ :=
    { toFun v i := (((χ (μ i)) ^ (d γ).toAdd : kˣ) : k) * v i
      map_add' v₁ v₂ := funext fun i ↦ _root_.mul_add _ (v₁ i) (v₂ i)
      map_smul' c v := funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm] }
  map_one' := LinearMap.ext fun v ↦ funext fun i ↦ by simp
  map_mul' γ₁ γ₂ := LinearMap.ext fun v ↦ funext fun i ↦ by
    simp only [map_mul, toAdd_mul, zpow_add, Units.val_mul, mul_apply_eq_comp,
      LinearMap.coe_mk, AddHom.coe_mk, _root_.mul_assoc]

@[simp, grind =]
theorem unramifiedSatakeRep_apply (χ : Λ →* kˣ) (μ : I → Λ) (d : Γ →* Multiplicative ℤ)
    (γ : Γ) (v : I → k) (i : I) :
    unramifiedSatakeRep χ μ d γ v i = (((χ (μ i)) ^ (d γ).toAdd : kˣ) : k) * v i := (rfl)

/-- `(unramifiedSatakeRep χ μ d, 0)` is a Weil–Deligne representation relative to any scale
character `ω : Γ →* kˣ`. -/
theorem isWeilDeligne_unramifiedSatakeRep_zero (χ : Λ →* kˣ) (μ : I → Λ)
    (d : Γ →* Multiplicative ℤ) (ω : Γ →* kˣ) :
    (unramifiedSatakeRep χ μ d).IsWeilDeligne ω 0 :=
  Representation.isWeilDeligne_zero ω (unramifiedSatakeRep χ μ d)

/-- When `I₀ ≤ d.ker`, every vector of `I → k` is `I₀`-invariant and killed by `0`, so
`unramifiedMonodromySubmodule I₀ (unramifiedSatakeRep χ μ d) 0 = ⊤`. -/
theorem unramifiedMonodromySubmodule_unramifiedSatakeRep_eq_top {I₀ : Subgroup Γ}
    {d : Γ →* Multiplicative ℤ} (hI₀ : I₀ ≤ d.ker) (χ : Λ →* kˣ) (μ : I → Λ) :
    Representation.unramifiedMonodromySubmodule I₀ (unramifiedSatakeRep χ μ d) 0 = ⊤ := by
  ext v
  simp only [Representation.mem_unramifiedMonodromySubmodule_iff, LinearMap.zero_apply,
    and_true, Submodule.mem_top, iff_true]
  intro σ hσ
  have hd : d σ = 1 := hI₀ hσ
  ext i
  simp [hd]

/-- Canonical `k`-linear isomorphism `(I → k)^{I₀}_{0=0} ≃ₗ[k] (I → k)` when `I₀ ≤ d.ker`. -/
noncomputable def unramifiedSatakeSubmoduleLinearEquiv {I₀ : Subgroup Γ}
    {d : Γ →* Multiplicative ℤ} (hI₀ : I₀ ≤ d.ker) (χ : Λ →* kˣ) (μ : I → Λ) :
    Representation.unramifiedMonodromySubmodule I₀ (unramifiedSatakeRep χ μ d) 0 ≃ₗ[k] (I → k) :=
  (LinearEquiv.ofEq _ _ (unramifiedMonodromySubmodule_unramifiedSatakeRep_eq_top hI₀ χ μ)).trans
    Submodule.topEquiv

@[simp, grind =]
theorem unramifiedSatakeSubmoduleLinearEquiv_apply {I₀ : Subgroup Γ}
    {d : Γ →* Multiplicative ℤ} (hI₀ : I₀ ≤ d.ker) (χ : Λ →* kˣ) (μ : I → Λ)
    (v : Representation.unramifiedMonodromySubmodule I₀ (unramifiedSatakeRep χ μ d) 0) :
    unramifiedSatakeSubmoduleLinearEquiv hI₀ χ μ v = v.1 := (rfl)

@[simp, grind =]
theorem coe_unramifiedSatakeSubmoduleLinearEquiv_symm_apply {I₀ : Subgroup Γ}
    {d : Γ →* Multiplicative ℤ} (hI₀ : I₀ ≤ d.ker) (χ : Λ →* kˣ) (μ : I → Λ) (v : I → k) :
    ((unramifiedSatakeSubmoduleLinearEquiv hI₀ χ μ).symm v : I → k) = v := (rfl)

end UnramifiedSatakeRep

section FiniteUnramifiedSatakeRep

variable {Λ k I Γ : Type*} [Monoid Λ] [CommRing k] [Finite I] [Group Γ]

/-- Finite generation of `(I → k)^{I₀}_{0=0}` when `I₀ ≤ d.ker`. -/
theorem moduleFinite_unramifiedSatakeRep {I₀ : Subgroup Γ} {d : Γ →* Multiplicative ℤ}
    (hI₀ : I₀ ≤ d.ker) (χ : Λ →* kˣ) (μ : I → Λ) :
    Module.Finite k
      (Representation.unramifiedMonodromySubmodule I₀ (unramifiedSatakeRep χ μ d) 0) :=
  Module.Finite.equiv (unramifiedSatakeSubmoduleLinearEquiv hI₀ χ μ).symm

/-- Freeness of `(I → k)^{I₀}_{0=0}` over `k` when `I₀ ≤ d.ker`. -/
theorem moduleFree_unramifiedSatakeRep {I₀ : Subgroup Γ} {d : Γ →* Multiplicative ℤ}
    (hI₀ : I₀ ≤ d.ker) (χ : Λ →* kˣ) (μ : I → Λ) :
    Module.Free k
      (Representation.unramifiedMonodromySubmodule I₀ (unramifiedSatakeRep χ μ d) 0) :=
  Module.Free.of_equiv (unramifiedSatakeSubmoduleLinearEquiv hI₀ χ μ).symm

/-- Projectivity of `(I → k)^{I₀}_{0=0}` over `k` when `I₀ ≤ d.ker`. -/
theorem moduleProjective_unramifiedSatakeRep {I₀ : Subgroup Γ} {d : Γ →* Multiplicative ℤ}
    (hI₀ : I₀ ≤ d.ker) (χ : Λ →* kˣ) (μ : I → Λ) :
    Module.Projective k
      (Representation.unramifiedMonodromySubmodule I₀ (unramifiedSatakeRep χ μ d) 0) := by
  have := moduleFree_unramifiedSatakeRep hI₀ χ μ
  infer_instance

end FiniteUnramifiedSatakeRep

section WeilDeligneMatching

variable {Λ k I Γ : Type*} [Monoid Λ] [CommRing k] [Fintype I] [Group Γ]

/-- **Unramified Weil–Deligne and Satake inverse `L`-polynomial matching**: when `I₀ ◁ Γ` satisfies
`I₀ ≤ d.ker` and `d Φ = Multiplicative.ofAdd 1`, the Weil–Deligne inverse local `L`-polynomial of
`(unramifiedSatakeRep χ μ d, 0)` at `Φ` equals `satakeInvLPoly χ μ`. -/
theorem weilDeligneInvLFactor_unramifiedSatakeRep {I₀ : Subgroup Γ} [I₀.Normal]
    {d : Γ →* Multiplicative ℤ} (hI₀ : I₀ ≤ d.ker) {Φ : Γ}
    (hΦ : d Φ = Multiplicative.ofAdd 1) (χ : Λ →* kˣ) (μ : I → Λ) (ω : Γ →* kˣ)
    [Module.Finite k
      (Representation.unramifiedMonodromySubmodule I₀ (unramifiedSatakeRep χ μ d) 0)]
    [Module.Projective k
      (Representation.unramifiedMonodromySubmodule I₀ (unramifiedSatakeRep χ μ d) 0)] :
    Representation.weilDeligneInvLFactor I₀
      (Representation.isMonodromy_zero ω (unramifiedSatakeRep χ μ d)) Φ =
      satakeInvLPoly χ μ := by
  let e := unramifiedSatakeSubmoduleLinearEquiv hI₀ χ μ
  have hcomp : ∀ v : Representation.unramifiedMonodromySubmodule I₀ (unramifiedSatakeRep χ μ d) 0,
      unramifiedSatakeRep χ μ d Φ (e v) =
        e (Representation.frobeniusUnramifiedEndo I₀
          (Representation.isMonodromy_zero ω (unramifiedSatakeRep χ μ d)) Φ v) := by
    intro v
    simp [e]
  have hmap := LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq
    (θ := RingHom.id k) (θ' := RingHom.id k) e
    (f := Representation.frobeniusUnramifiedEndo I₀
      (Representation.isMonodromy_zero ω (unramifiedSatakeRep χ μ d)) Φ)
    (g := unramifiedSatakeRep χ μ d Φ) hcomp
  rw [Polynomial.map_id] at hmap
  rw [Representation.weilDeligneInvLFactor_def, ← hmap,
    LinearMap.projectiveCharpolyRev_eq_reverse_charpoly,
    (Pi.basisFun k I).reverse_charpoly_of_apply _ (fun i ↦ (χ (μ i) : k)) (fun i ↦ by
      classical
      ext j
      by_cases h : j = i <;> simp [hΦ, h]),
    satakeInvLPoly_def]

end WeilDeligneMatching

/-! ### Domain-authentic `[Nontrivial]` witnesses for Satake parameters and L-polynomials -/

section Witnesses

private def intUnitsCoweightAut : ℤˣ →* MulAut (Multiplicative ℤ) where
  toFun u :=
    { toFun x := Multiplicative.ofAdd ((u : ℤ) * Multiplicative.toAdd x)
      invFun x := Multiplicative.ofAdd ((↑u⁻¹ : ℤ) * Multiplicative.toAdd x)
      left_inv x := Multiplicative.toAdd.injective (by simp [← _root_.mul_assoc])
      right_inv x := Multiplicative.toAdd.injective (by simp [← _root_.mul_assoc])
      map_mul' x y := Multiplicative.toAdd.injective (by simp [_root_.mul_add]) }
  map_one' := by ext x; exact Multiplicative.toAdd.injective (by simp)
  map_mul' _ _ := by ext x; exact Multiplicative.toAdd.injective (by simp [_root_.mul_assoc])

private def ratScaleChar (r : ℚˣ) : Multiplicative ℤ →* ℚˣ := zpowersHom ℚˣ r

/-- Nontrivial witness for `HeckeCosetModule.SatakeParameter` and
`HeckeCosetModule.wOrbitAlgHom_eq_iff` on `Λ = Multiplicative ℤ` under the inversion action of
`W = ℤˣ` over `ℚ`: exhibits two distinct characters (`2^n` and `2^(-n)`) in the same `W`-orbit that
induce identical `ℚ`-algebra characters on `ℚ[Λ]^W`, alongside a character (`3^n`) in a distinct
`W`-orbit that induces a distinct `ℚ`-algebra character on `ℚ[Λ]^W`. -/
theorem exists_nontrivial_satakeOrbit_and_separation :
    ∃ (W Λ : Type) (_ : Group W) (_ : Finite W) (_ : Nontrivial W)
      (_ : CommGroup Λ) (_ : Nontrivial Λ) (_ : MulDistribMulAction W Λ)
      (χ₁ χ₂ χ₃ : Λ →* ℚˣ),
      χ₁ ≠ χ₂ ∧
      SatakeParameter.mk (W := W) χ₁ = SatakeParameter.mk (W := W) χ₂ ∧
      wOrbitAlgHom ℚ (W := W) χ₁ = wOrbitAlgHom ℚ (W := W) χ₂ ∧
      SatakeParameter.mk (W := W) χ₁ ≠ SatakeParameter.mk (W := W) χ₃ ∧
      wOrbitAlgHom ℚ (W := W) χ₁ ≠ wOrbitAlgHom ℚ (W := W) χ₃ := by
  let act : MulDistribMulAction ℤˣ (Multiplicative ℤ) :=
    MulDistribMulAction.compHom (Multiplicative ℤ) intUnitsCoweightAut
  have hntW : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
  let u2 : ℚˣ := Units.mk0 2 (by norm_num)
  let u3 : ℚˣ := Units.mk0 3 (by norm_num)
  let χ₁ := ratScaleChar u2
  let χ₂ := ratScaleChar u2⁻¹
  let χ₃ := ratScaleChar u3
  have horb12 : @wOrbitChar ℤˣ (Multiplicative ℤ) ℚ _ _ act _ (-1) χ₁ = χ₂ := by
    ext
    rw [@wOrbitChar_apply ℤˣ (Multiplicative ℤ) ℚ _ _ act _]
    change (χ₁ (Multiplicative.ofAdd (-1)) : ℚ) = (χ₂ (Multiplicative.ofAdd 1) : ℚ)
    simp [χ₁, χ₂, ratScaleChar, u2, zpowersHom_apply]
  have hnot13 : ¬ ∃ w : ℤˣ, @wOrbitChar ℤˣ (Multiplicative ℤ) ℚ _ _ act _ w χ₁ = χ₃ := by
    rintro ⟨w, hw⟩
    have hval := congrArg (fun f : Multiplicative ℤ →* ℚˣ ↦ (f (Multiplicative.ofAdd 1) : ℚ)) hw
    rcases Int.units_eq_one_or w with rfl | rfl
    · have h1 : (χ₁ (Multiplicative.ofAdd 1) : ℚ) = (χ₃ (Multiplicative.ofAdd 1) : ℚ) := by
        simpa [act, intUnitsCoweightAut] using hval
      simp [χ₁, χ₃, ratScaleChar, u2, u3, zpowersHom_apply] at h1
    · rw [@wOrbitChar_apply ℤˣ (Multiplicative ℤ) ℚ _ _ act _] at hval
      change (χ₁ (Multiplicative.ofAdd (-1)) : ℚ) = (χ₃ (Multiplicative.ofAdd 1) : ℚ) at hval
      simp [χ₁, χ₃, ratScaleChar, u2, u3, zpowersHom_apply] at hval
      norm_num at hval
  refine ⟨ℤˣ, Multiplicative ℤ, inferInstance, inferInstance, hntW,
    inferInstance, inferInstance, act, χ₁, χ₂, χ₃, ?_,
    (@SatakeParameter.mk_eq_mk_iff ℤˣ (Multiplicative ℤ) ℚ _ _ act _ χ₁ χ₂).mpr ⟨-1, horb12⟩,
    (@wOrbitAlgHom_eq_iff ℤˣ (Multiplicative ℤ) ℚ _ _ _ act _ _ χ₁ χ₂).mpr ⟨-1, horb12⟩,
    fun h ↦ hnot13 ((@SatakeParameter.mk_eq_mk_iff ℤˣ (Multiplicative ℤ) ℚ _ _ act _ χ₁ χ₃).mp h),
    fun h ↦ hnot13 ((@wOrbitAlgHom_eq_iff ℤˣ (Multiplicative ℤ) ℚ _ _ _ act _ _ χ₁ χ₃).mp h)⟩
  intro h12
  have hval := congrArg (fun f : Multiplicative ℤ →* ℚˣ ↦ (f (Multiplicative.ofAdd 1) : ℚ)) h12
  simp [χ₁, χ₂, ratScaleChar, u2, zpowersHom_apply] at hval
  norm_num at hval

/-- Scale character `χ : Multiplicative ℤ →* ℚˣ` sending `ofAdd n ↦ 2^n` for the `PGL₂` witness. -/
def pgl2WitnessChar : Multiplicative ℤ →* ℚˣ := Representation.steinbergScaleChar

/-- Two-weight family `μ = (+1, -1) : Fin 2 → Multiplicative ℤ` of the standard `2`-dimensional
representation of `SL₂ = PGL₂^∨`. -/
def pgl2WitnessWeights : Fin 2 → Multiplicative ℤ :=
  ![Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)]

/-- Finite-generation instance on the unramified monodromy submodule of the `PGL₂` witness. -/
private instance instModuleFinitePgl2Witness :
    Module.Finite ℚ
      (Representation.unramifiedMonodromySubmodule (⊥ : Subgroup (Multiplicative ℤ))
        (unramifiedSatakeRep pgl2WitnessChar pgl2WitnessWeights
          (MonoidHom.id (Multiplicative ℤ))) 0) :=
  moduleFinite_unramifiedSatakeRep bot_le pgl2WitnessChar pgl2WitnessWeights

/-- Projectivity instance on the unramified monodromy submodule of the `PGL₂` witness. -/
private instance instModuleProjectivePgl2Witness :
    Module.Projective ℚ
      (Representation.unramifiedMonodromySubmodule (⊥ : Subgroup (Multiplicative ℤ))
        (unramifiedSatakeRep pgl2WitnessChar pgl2WitnessWeights
          (MonoidHom.id (Multiplicative ℤ))) 0) :=
  moduleProjective_unramifiedSatakeRep bot_le pgl2WitnessChar pgl2WitnessWeights

/-- **Degree-`2` Satake inverse `L`-polynomial witness**: for `pgl2WitnessChar` and
`pgl2WitnessWeights`, `satakeInvLPoly` evaluates to `(1 - 2 X)(1 - 2⁻¹ X)` of degree `2`. -/
theorem satakeInvLPoly_pgl2Witness :
    satakeInvLPoly pgl2WitnessChar pgl2WitnessWeights =
      (1 - C (2 : ℚ) * X) * (1 - C (2⁻¹ : ℚ) * X) ∧
    (satakeInvLPoly pgl2WitnessChar pgl2WitnessWeights).natDegree = 2 := by
  have hpoly : satakeInvLPoly pgl2WitnessChar pgl2WitnessWeights =
      (1 - C (2 : ℚ) * X) * (1 - C (2⁻¹ : ℚ) * X) := by
    rw [satakeInvLPoly_def, Fin.prod_univ_two]
    simp [pgl2WitnessChar, pgl2WitnessWeights]
  refine ⟨hpoly, ?_⟩
  rw [hpoly]
  compute_degree!

/-- **Concrete unramified Weil–Deligne and Satake `L`-polynomial matching witness**: on the `PGL₂`
two-weight representation over `ℚ`, `weilDeligneInvLFactor` equals `satakeInvLPoly`. -/
theorem weilDeligneInvLFactor_pgl2Witness :
    Representation.weilDeligneInvLFactor (⊥ : Subgroup (Multiplicative ℤ))
      (Representation.isMonodromy_zero 1
        (unramifiedSatakeRep pgl2WitnessChar pgl2WitnessWeights
          (MonoidHom.id (Multiplicative ℤ))))
      (Multiplicative.ofAdd 1) =
    satakeInvLPoly pgl2WitnessChar pgl2WitnessWeights :=
  weilDeligneInvLFactor_unramifiedSatakeRep (I₀ := ⊥) (d := MonoidHom.id _)
    bot_le rfl pgl2WitnessChar pgl2WitnessWeights 1

end Witnesses

end HeckeCosetModule

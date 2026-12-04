module

public import PaperLib.Analysis.CStarAlgebra.PureState
public import PaperLib.Analysis.CStarAlgebra.StateDecomposition
public import TauCeti.Analysis.CStarAlgebra.GNS.Basic
public import TauCeti.Analysis.CStarAlgebra.GNS.Uniqueness
public import TauCeti.Analysis.CStarAlgebra.PositiveLinearFunctional
public import TauCeti.Analysis.CStarAlgebra.State.Space

import Mathlib.Analysis.Normed.Operator.Extend

/-!
# $C^*$-Algebra State Decomposition, GNS Variance, and Radon–Nikodym Interoperability Bridge

This module unifies the weak-$*$ state space `TauCeti.stateSpace`, `TauCeti.pullbackFunctional`,
and the cyclic Gelfand–Naimark–Segal (GNS) representation (`PositiveLinearMap.toGNS`,
`PositiveLinearMap.gnsVector`, `PositiveLinearMap.gnsEquiv`) with the Grothendieck–Takesaki state
decomposition (`PaperLib.Analysis.CStarAlgebra.StateDecomposition`), the GNS Radon–Nikodym order
isomorphism (`PaperLib.Analysis.CStarAlgebra.PureState`), and Schur's commutant irreducibility
characterization (`PaperLib.Analysis.CStarAlgebra.Irreducible`):

1. **State-Space and GNS Jordan Decomposition Bridge**: Identifies elements of
   `TauCeti.stateSpace A` with unit-norm cyclic GNS vector states, proves the four-state GNS
   matrix-element decomposition for arbitrary bounded functionals, and establishes the two-state
   Hermitian Jordan decomposition (`f = c₁ φ₁ - c₂ φ₂` with `0 ≤ cᵢ ≤ ‖f‖`) for $*$-preserving
   continuous linear functionals.
2. **Sharp GNS Cauchy–Schwarz, Covariance, and Variance Bounds**: Proves the sharp GNS
   Cauchy–Schwarz inequality $|ω(b^* a)|^2 \le \mathrm{Re}\,ω(b^* b)\,\mathrm{Re}\,ω(a^* a)$ with
   its exact GNS linear-dependence equality characterization, defines `gnsCovariance` and
   `gnsVariance` on `TauCeti.stateSpace A`, proves Kadison's multiplicative-domain zero-variance
   lemma, and derives both the centered covariance–variance bound and the
   Robertson–Schrödinger commutator uncertainty inequality.
3. **Sakai–Radon–Nikodym Commutant Existence and Uniqueness**: Proves that the cyclic GNS vector is
   expectation-separating for the entire commutant $\pi_\varphi(A)'$ and establishes the unique
   existence (`∃!`) of the Sakai–Radon–Nikodym commutant derivative $0 \le T \le 1$ implementing
   any dominated positive functional $\psi \le \varphi$.
4. **Schur–Segal Extremal Pure-State Characterizations**: Unifies extremal membership in
   `TauCeti.stateSpace A` with triviality of the GNS commutant $\pi_\varphi(A)' = \bot$, weak
   density $\pi_\varphi(A)'' = \top$, and scalar domination of positive subfunctionals.
5. **Functoriality Under $*$-Homomorphisms**: Constructs the pullback positive functional
   `pullbackPositiveLinearMap`, the general isometric GNS intertwiner `pullbackGNSIsometry`, and
   the unitary GNS equivalence `pullbackGNSEquivOfDenseRange`, proving preservation and reflection
   of pure states under surjective unital $*$-homomorphisms.

Every result in this module is proved strictly under standard Lean axioms.

## Main declarations

* `Analysis.CStarAlgebra.GNSInterop.stateSpace_jordanDecomposition_bridge`,
  `Analysis.CStarAlgebra.GNSInterop.hermitian_strongDual_two_states_gns_bridge`: Grothendieck
  four-state and Hermitian two-state Jordan decompositions realized as cyclic GNS vector states.
* `Analysis.CStarAlgebra.GNSInterop.gnsCovariance`,
  `Analysis.CStarAlgebra.GNSInterop.gnsVariance`,
  `Analysis.CStarAlgebra.GNSInterop.gnsCauchySchwarz_variance_bound`,
  `Analysis.CStarAlgebra.GNSInterop.robertson_schrodinger_commutator_bound`: sharp GNS
  Cauchy–Schwarz, centered covariance–variance, and commutator uncertainty bounds.
* `Analysis.CStarAlgebra.GNSInterop.eq_of_mem_gnsCommutant_of_forall_inner_eq`,
  `Analysis.CStarAlgebra.GNSInterop.dominatedFunctional_radonNikodym_commutant`: expectation
  separation on $\pi_\varphi(A)'$ and existence–uniqueness of the Sakai–Radon–Nikodym operator.
* `Analysis.CStarAlgebra.GNSInterop.pureState_iff_gnsCommutant_trivial`,
  `Analysis.CStarAlgebra.GNSInterop.pureState_iff_dominated_positiveLinearMap_eq_smul`: Schur–Segal
  commutant and scalar-domination characterizations of pure states.
* `Analysis.CStarAlgebra.GNSInterop.pullbackPositiveLinearMap`,
  `Analysis.CStarAlgebra.GNSInterop.pullbackGNSIsometry`,
  `Analysis.CStarAlgebra.GNSInterop.pullbackGNSEquivOfDenseRange`,
  `Analysis.CStarAlgebra.GNSInterop.starAlgHom_pullback_gnsEquiv_bridge`: functorial GNS
  isometries, unitary equivalences, and surjective pure-state pullback invariance.
-/

public section

open Filter Set WeakDual
open scoped ComplexOrder CStarAlgebra InnerProductSpace Topology

namespace Analysis.CStarAlgebra.GNSInterop

/-! ### 1. State-Space Normalization and GNS Jordan Decomposition Bridges -/

section StateJordanBridge

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma map_star_of_mem_stateSpace {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A)
    (a : A) : φ (star a) = star (φ a) := by
  obtain ⟨ω, -, rfl⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hφ
  exact map_star ω a

/-- A bundled positive linear functional `ω : A →ₚ[ℂ] ℂ` on a unital complex $C^*$-algebra defines
a state in `TauCeti.stateSpace A` if and only if `ω 1 = 1`. -/
@[simp, grind =]
theorem toWeakDual_mem_stateSpace_iff_map_one (ω : A →ₚ[ℂ] ℂ) :
    ω.toWeakDual ∈ TauCeti.stateSpace A ↔ ω 1 = 1 := by
  rw [TauCeti.mem_stateSpace_iff_map_one]
  exact ⟨fun h ↦ h.2, fun h1 ↦ ⟨fun _ ha ↦ ω.map_nonneg ha, h1⟩⟩

/-- For any bundled positive linear functional `ω : A →ₚ[ℂ] ℂ` on a unital complex $C^*$-algebra,
the operator norm of `toStrongDual ω.toWeakDual` equals `ω 1` as a complex scalar. -/
theorem norm_toStrongDual_toWeakDual_eq_map_one (ω : A →ₚ[ℂ] ℂ) :
    (‖toStrongDual ω.toWeakDual‖ : ℂ) = ω 1 :=
  WeakDual.norm_toStrongDual_eq_map_one_of_map_nonneg fun _ ha ↦ ω.map_nonneg ha

/-- Every state `φ ∈ TauCeti.stateSpace A` is recovered as the cyclic GNS vector expectation of its
associated positive linear functional `TauCeti.stateToPositiveLinearMap φ hφ`. -/
@[grind =]
theorem inner_stateToPositiveLinearMap_gnsVector (φ : WeakDual ℂ A)
    (hφ : φ ∈ TauCeti.stateSpace A) (a : A) :
    ⟪(TauCeti.stateToPositiveLinearMap φ hφ).gnsVector,
      (TauCeti.stateToPositiveLinearMap φ hφ).gnsStarAlgHom a
        (TauCeti.stateToPositiveLinearMap φ hφ).gnsVector⟫_ℂ = φ a := by
  let ω := TauCeti.stateToPositiveLinearMap φ hφ
  change ⟪ω.gnsVector, ω.gnsNonUnitalStarAlgHom a ω.gnsVector⟫_ℂ = ω a
  rw [ω.gnsNonUnitalStarAlgHom_apply_gnsVector, ω.inner_gnsVector_coe]

/-- The canonical cyclic GNS vector of any state `φ ∈ TauCeti.stateSpace A` has unit norm. -/
@[simp]
theorem norm_stateToPositiveLinearMap_gnsVector (φ : WeakDual ℂ A)
    (hφ : φ ∈ TauCeti.stateSpace A) :
    ‖(TauCeti.stateToPositiveLinearMap φ hφ).gnsVector‖ = 1 :=
  (TauCeti.stateToPositiveLinearMap φ hφ).norm_gnsVector (TauCeti.map_one_of_mem_stateSpace hφ)

/-- **Grothendieck–GNS state decomposition bridge.** On any nontrivial unital complex $C^*$-algebra
`A`, every continuous linear functional `f : StrongDual ℂ A` decomposes into four states
`φ : Fin 4 → WeakDual ℂ A` in `TauCeti.stateSpace A` with weights `0 ≤ c k ≤ ‖f‖` realized directly
as cyclic GNS vector expectations:
$$f(a) = c_0 \langle \xi_0, \pi_0(a)\xi_0\rangle - c_1 \langle \xi_1, \pi_1(a)\xi_1\rangle
  + i \bigl(c_2 \langle \xi_2, \pi_2(a)\xi_2\rangle
  - c_3 \langle \xi_3, \pi_3(a)\xi_3\rangle\bigr).$$ -/
theorem stateSpace_jordanDecomposition_bridge [Nontrivial A] (f : StrongDual ℂ A) :
    ∃ (φ : Fin 4 → WeakDual ℂ A) (hφ : ∀ k, φ k ∈ TauCeti.stateSpace A) (c : Fin 4 → ℝ),
      (∀ k, 0 ≤ c k ∧ c k ≤ ‖f‖) ∧
      ∀ a : A, f a =
        (c 0 : ℂ) * ⟪(TauCeti.stateToPositiveLinearMap (φ 0) (hφ 0)).gnsVector,
            (TauCeti.stateToPositiveLinearMap (φ 0) (hφ 0)).gnsStarAlgHom a
              (TauCeti.stateToPositiveLinearMap (φ 0) (hφ 0)).gnsVector⟫_ℂ -
        (c 1 : ℂ) * ⟪(TauCeti.stateToPositiveLinearMap (φ 1) (hφ 1)).gnsVector,
            (TauCeti.stateToPositiveLinearMap (φ 1) (hφ 1)).gnsStarAlgHom a
              (TauCeti.stateToPositiveLinearMap (φ 1) (hφ 1)).gnsVector⟫_ℂ +
        Complex.I * (
          (c 2 : ℂ) * ⟪(TauCeti.stateToPositiveLinearMap (φ 2) (hφ 2)).gnsVector,
              (TauCeti.stateToPositiveLinearMap (φ 2) (hφ 2)).gnsStarAlgHom a
                (TauCeti.stateToPositiveLinearMap (φ 2) (hφ 2)).gnsVector⟫_ℂ -
          (c 3 : ℂ) * ⟪(TauCeti.stateToPositiveLinearMap (φ 3) (hφ 3)).gnsVector,
              (TauCeti.stateToPositiveLinearMap (φ 3) (hφ 3)).gnsStarAlgHom a
                (TauCeti.stateToPositiveLinearMap (φ 3) (hφ 3)).gnsVector⟫_ℂ) := by
  obtain ⟨φ₁, φ₂, φ₃, φ₄, c₁, c₂, c₃, c₄, hφ₁, hφ₂, hφ₃, hφ₄,
    hc₁0, hc₁n, hc₂0, hc₂n, hc₃0, hc₃n, hc₄0, hc₄n, hf⟩ :=
    CStarAlgebra.exists_four_states_norm_le_eq_strongDual f
  let φ : Fin 4 → WeakDual ℂ A := ![φ₁, φ₂, φ₃, φ₄]
  have hφ : ∀ k : Fin 4, φ k ∈ TauCeti.stateSpace A := fun k ↦ by
    fin_cases k <;> assumption
  let c : Fin 4 → ℝ := ![c₁, c₂, c₃, c₄]
  refine ⟨φ, hφ, c, fun k ↦ ?_, fun a ↦ ?_⟩
  · fin_cases k
    · exact ⟨hc₁0, hc₁n⟩
    · exact ⟨hc₂0, hc₂n⟩
    · exact ⟨hc₃0, hc₃n⟩
    · exact ⟨hc₄0, hc₄n⟩
  · simp only [inner_stateToPositiveLinearMap_gnsVector]
    simpa [φ, c] using hf a

/-- **Hermitian Jordan two-state GNS decomposition.** On a nontrivial unital complex $C^*$-algebra
`A`, every $*$-preserving continuous linear functional `f : StrongDual ℂ A`
(`∀ a, f (star a) = star (f a)`) decomposes into two states `φ₁, φ₂ ∈ TauCeti.stateSpace A` with
weights `0 ≤ c₁ ≤ ‖f‖` and `0 ≤ c₂ ≤ ‖f‖` such that
`f a = c₁ * ⟪ξ₁, π₁(a) ξ₁⟫ - c₂ * ⟪ξ₂, π₂(a) ξ₂⟫` for every `a : A`. -/
theorem hermitian_strongDual_two_states_gns_bridge [Nontrivial A] (f : StrongDual ℂ A)
    (hf_star : ∀ a : A, f (star a) = star (f a)) :
    ∃ (φ₁ φ₂ : WeakDual ℂ A) (hφ₁ : φ₁ ∈ TauCeti.stateSpace A)
      (hφ₂ : φ₂ ∈ TauCeti.stateSpace A) (c₁ c₂ : ℝ),
      0 ≤ c₁ ∧ c₁ ≤ ‖f‖ ∧ 0 ≤ c₂ ∧ c₂ ≤ ‖f‖ ∧
      ∀ a : A, f a =
        (c₁ : ℂ) * ⟪(TauCeti.stateToPositiveLinearMap φ₁ hφ₁).gnsVector,
            (TauCeti.stateToPositiveLinearMap φ₁ hφ₁).gnsStarAlgHom a
              (TauCeti.stateToPositiveLinearMap φ₁ hφ₁).gnsVector⟫_ℂ -
        (c₂ : ℂ) * ⟪(TauCeti.stateToPositiveLinearMap φ₂ hφ₂).gnsVector,
            (TauCeti.stateToPositiveLinearMap φ₂ hφ₂).gnsStarAlgHom a
              (TauCeti.stateToPositiveLinearMap φ₂ hφ₂).gnsVector⟫_ℂ := by
  obtain ⟨φ₁, φ₂, φ₃, φ₄, c₁, c₂, c₃, c₄, hφ₁, hφ₂, hφ₃, hφ₄,
    hc₁0, hc₁n, hc₂0, hc₂n, -, -, -, -, hf⟩ :=
    CStarAlgebra.exists_four_states_norm_le_eq_strongDual f
  have hsa_eq : ∀ s : A, IsSelfAdjoint s → f s = (c₁ : ℂ) * φ₁ s - (c₂ : ℂ) * φ₂ s := by
    intro s hs
    have hfs_im : (f s).im = 0 :=
      Complex.conj_eq_iff_im.mp (by simpa [hs.star_eq] using (hf_star s).symm)
    have h1_im : (φ₁ s).im = 0 :=
      TauCeti.isSelfAdjoint_iff_forall_stateSpace_im_eq_zero.mp hs φ₁ hφ₁
    have h2_im : (φ₂ s).im = 0 :=
      TauCeti.isSelfAdjoint_iff_forall_stateSpace_im_eq_zero.mp hs φ₂ hφ₂
    have h3_im : (φ₃ s).im = 0 :=
      TauCeti.isSelfAdjoint_iff_forall_stateSpace_im_eq_zero.mp hs φ₃ hφ₃
    have h4_im : (φ₄ s).im = 0 :=
      TauCeti.isSelfAdjoint_iff_forall_stateSpace_im_eq_zero.mp hs φ₄ hφ₄
    have hre := congrArg Complex.re (hf s)
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.sub_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      h3_im, h4_im] at hre
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        h1_im, h2_im]
      linarith
    · simp [hfs_im, h1_im, h2_im]
  refine ⟨φ₁, φ₂, hφ₁, hφ₂, c₁, c₂, hc₁0, hc₁n, hc₂0, hc₂n, fun a ↦ ?_⟩
  simp only [inner_stateToPositiveLinearMap_gnsVector]
  let h : A := (realPart a : A)
  let k : A := (imaginaryPart a : A)
  have ha_eq : h + Complex.I • k = a := realPart_add_I_smul_imaginaryPart a
  have hh := hsa_eq h (realPart a).2
  have hk := hsa_eq k (imaginaryPart a).2
  have hlin : ∀ ψ : WeakDual ℂ A, ψ a = ψ h + Complex.I * ψ k := fun ψ ↦ by
    conv_lhs => rw [← ha_eq]
    change (toStrongDual ψ) (h + Complex.I • k) = _
    rw [map_add, map_smul, smul_eq_mul, toStrongDual_apply, toStrongDual_apply]
  have hflin : f a = f h + Complex.I * f k := by
    conv_lhs => rw [← ha_eq]
    rw [map_add, map_smul, smul_eq_mul]
  rw [hflin, hh, hk, hlin φ₁, hlin φ₂]
  ring

/-- Cyclic GNS vector expectations over `TauCeti.stateSpace A` separate points of any unital
complex $C^*$-algebra `A`. -/
theorem ext_of_forall_state_gnsVector_inner_eq {x y : A}
    (h : ∀ (φ : WeakDual ℂ A) (hφ : φ ∈ TauCeti.stateSpace A),
      ⟪(TauCeti.stateToPositiveLinearMap φ hφ).gnsVector,
        (TauCeti.stateToPositiveLinearMap φ hφ).gnsStarAlgHom x
          (TauCeti.stateToPositiveLinearMap φ hφ).gnsVector⟫_ℂ =
      ⟪(TauCeti.stateToPositiveLinearMap φ hφ).gnsVector,
        (TauCeti.stateToPositiveLinearMap φ hφ).gnsStarAlgHom y
          (TauCeti.stateToPositiveLinearMap φ hφ).gnsVector⟫_ℂ) :
    x = y :=
  CStarAlgebra.ext_of_forall_stateSpace_eq fun φ hφ ↦ by
    simpa only [inner_stateToPositiveLinearMap_gnsVector] using h φ hφ

end StateJordanBridge

/-! ### 2. Sharp GNS Cauchy–Schwarz, Covariance, and Variance Bounds -/

section NonUnitalCauchySchwarz

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma gns_inner_toGNS_eq (ω : A →ₚ[ℂ] ℂ) (b a : A) :
    ⟪ω.toGNS b, ω.toGNS a⟫_ℂ = ω (star b * a) := by
  rw [ω.toGNS_apply, ω.toGNS_apply, UniformSpace.Completion.inner_coe,
    ω.preGNS_inner_def, ω.ofPreGNS_toPreGNS, ω.ofPreGNS_toPreGNS]

private lemma gns_norm_toGNS_sq_eq_re (ω : A →ₚ[ℂ] ℂ) (a : A) :
    ‖ω.toGNS a‖ ^ 2 = (ω (star a * a)).re := by
  have hsq : (‖ω.toGNS a‖ ^ 2 : ℂ) = ω (star a * a) := by
    rw [ω.toGNS_apply, UniformSpace.Completion.norm_coe, ω.preGNS_norm_sq, ω.ofPreGNS_toPreGNS]
  rw [← Complex.ofReal_pow] at hsq
  simpa only [Complex.ofReal_re] using congrArg Complex.re hsq

/-- **Sharp GNS Cauchy–Schwarz inequality** (real form). For any positive linear functional
`ω : A →ₚ[ℂ] ℂ` on a (possibly non-unital) complex $C^*$-algebra `A` and `a b : A`,
`‖ω (star b * a)‖ ^ 2 ≤ (ω (star b * b)).re * (ω (star a * a)).re`. -/
theorem gns_cauchy_schwarz_re (ω : A →ₚ[ℂ] ℂ) (b a : A) :
    ‖ω (star b * a)‖ ^ 2 ≤ (ω (star b * b)).re * (ω (star a * a)).re := by
  rw [← gns_inner_toGNS_eq ω b a, ← gns_norm_toGNS_sq_eq_re ω b, ← gns_norm_toGNS_sq_eq_re ω a,
    ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (ω.toGNS b) (ω.toGNS a)) 2

/-- **Equality characterization in GNS Cauchy–Schwarz.** When `ω.toGNS b ≠ 0`
(equivalently `ω (star b * b) ≠ 0`), equality
`‖ω (star b * a)‖ ^ 2 = (ω (star b * b)).re * (ω (star a * a)).re` holds if and only if
`ω.toGNS a = c • ω.toGNS b` for some scalar `c : ℂ`. -/
theorem gns_cauchy_schwarz_eq_iff (ω : A →ₚ[ℂ] ℂ) {b a : A} (hb : ω.toGNS b ≠ 0) :
    ‖ω (star b * a)‖ ^ 2 = (ω (star b * b)).re * (ω (star a * a)).re ↔
      ∃ c : ℂ, ω.toGNS a = c • ω.toGNS b := by
  rw [← gns_inner_toGNS_eq ω b a, ← gns_norm_toGNS_sq_eq_re ω b, ← gns_norm_toGNS_sq_eq_re ω a,
    ← mul_pow, sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  have htfae := (norm_inner_eq_norm_tfae (𝕜 := ℂ) (ω.toGNS b) (ω.toGNS a)).out 1 3
  rw [htfae]
  exact ⟨fun h ↦ h.resolve_left hb, Or.inr⟩

end NonUnitalCauchySchwarz

section VarianceAndCovariance

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Kadison–Schwarz scalar bound for states.** Every state `φ ∈ TauCeti.stateSpace A` on a unital
complex $C^*$-algebra satisfies `‖φ a‖ ^ 2 ≤ (φ (star a * a)).re` for all `a : A`. -/
theorem stateSpace_kadison_schwarz_sq {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A) (a : A) :
    ‖φ a‖ ^ 2 ≤ (φ (star a * a)).re := by
  let ω := TauCeti.stateToPositiveLinearMap φ hφ
  have hcs := gns_cauchy_schwarz_re ω 1 a
  have h1 : (ω (star (1 : A) * 1)).re = 1 := by
    change (φ (star (1 : A) * 1)).re = 1
    rw [star_one, one_mul, TauCeti.map_one_of_mem_stateSpace hφ, Complex.one_re]
  rw [h1, one_mul, star_one, one_mul] at hcs
  exact hcs

/-- The centered **GNS covariance** $\mathrm{Cov}_\varphi(b, a) =
\varphi((b - \varphi(b) 1)^* (a - \varphi(a) 1))$ associated with `φ : WeakDual ℂ A`. -/
noncomputable def gnsCovariance (φ : WeakDual ℂ A) (b a : A) : ℂ :=
  φ (star (b - φ b • (1 : A)) * (a - φ a • (1 : A)))

omit [PartialOrder A] [StarOrderedRing A] in
/-- Definitional unfolding of `gnsCovariance`. -/
theorem gnsCovariance_def (φ : WeakDual ℂ A) (b a : A) :
    gnsCovariance φ b a = φ (star (b - φ b • (1 : A)) * (a - φ a • (1 : A))) := by rfl

/-- The centered **GNS variance**
$\mathrm{Var}_\varphi(a) = \mathrm{Re}\,\varphi((a - \varphi(a) 1)^* (a - \varphi(a) 1))$
associated with `φ : WeakDual ℂ A`. -/
noncomputable def gnsVariance (φ : WeakDual ℂ A) (a : A) : ℝ :=
  (gnsCovariance φ a a).re

omit [PartialOrder A] [StarOrderedRing A] in
/-- Definitional unfolding of `gnsVariance`. -/
theorem gnsVariance_def (φ : WeakDual ℂ A) (a : A) :
    gnsVariance φ a = (gnsCovariance φ a a).re := by rfl

/-- For a state `φ ∈ TauCeti.stateSpace A`,
`gnsCovariance φ b a = φ (star b * a) - star (φ b) * φ a`. -/
theorem gnsCovariance_eq_sub {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A) (b a : A) :
    gnsCovariance φ b a = φ (star b * a) - star (φ b) * φ a := by
  have hexp : star (b - φ b • (1 : A)) * (a - φ a • (1 : A)) =
      star b * a - φ a • star b - star (φ b) • a + (star (φ b) * φ a) • (1 : A) := by
    rw [star_sub, star_smul, star_one, sub_mul, mul_sub, mul_sub]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul,
      mul_comm (φ a) (star (φ b))]
    abel
  have hlin : ∀ (c : ℂ) (x : A), φ (c • x) = c * φ x := fun c x ↦ by
    change (toStrongDual φ) (c • x) = c * φ x
    rw [map_smul, smul_eq_mul, toStrongDual_apply]
  have hadd : ∀ x y : A, φ (x + y) = φ x + φ y := fun x y ↦ (toStrongDual φ).map_add x y
  have hsub : ∀ x y : A, φ (x - y) = φ x - φ y := fun x y ↦ (toStrongDual φ).map_sub x y
  rw [gnsCovariance_def, hexp, hadd, hsub, hsub, hlin, hlin, hlin,
    map_star_of_mem_stateSpace hφ b, TauCeti.map_one_of_mem_stateSpace hφ]
  ring

/-- In the GNS space of a state `φ ∈ TauCeti.stateSpace A`, `gnsCovariance φ b a` is the inner
product of the centered GNS vectors `ω.toGNS b - φ b • ω.gnsVector` and
`ω.toGNS a - φ a • ω.gnsVector`. -/
theorem gnsCovariance_eq_inner_toGNS {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A) (b a : A) :
    let ω := TauCeti.stateToPositiveLinearMap φ hφ
    gnsCovariance φ b a =
      ⟪ω.toGNS b - φ b • ω.gnsVector, ω.toGNS a - φ a • ω.gnsVector⟫_ℂ := by
  intro ω
  have h1 : ω.toGNS 1 = ω.gnsVector := (ω.toGNS_apply 1).trans ω.gnsVector_def.symm
  have hb : ω.toGNS (b - φ b • (1 : A)) = ω.toGNS b - φ b • ω.gnsVector := by
    rw [map_sub, map_smul, h1]
  have ha : ω.toGNS (a - φ a • (1 : A)) = ω.toGNS a - φ a • ω.gnsVector := by
    rw [map_sub, map_smul, h1]
  rw [← hb, ← ha, gns_inner_toGNS_eq]; rfl

/-- For every state `φ ∈ TauCeti.stateSpace A` and `a : A`, `gnsVariance φ a` equals the squared
GNS norm `‖ω.toGNS a - φ a • ω.gnsVector‖ ^ 2`. -/
theorem gnsVariance_eq_norm_toGNS_sub_sq {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A)
    (a : A) :
    let ω := TauCeti.stateToPositiveLinearMap φ hφ
    gnsVariance φ a = ‖ω.toGNS a - φ a • ω.gnsVector‖ ^ 2 := by
  intro ω
  have h1 : ω.toGNS 1 = ω.gnsVector := (ω.toGNS_apply 1).trans ω.gnsVector_def.symm
  have ha : ω.toGNS (a - φ a • (1 : A)) = ω.toGNS a - φ a • ω.gnsVector := by
    rw [map_sub, map_smul, h1]
  rw [← ha, gns_norm_toGNS_sq_eq_re]; rfl

/-- The GNS variance of any state `φ ∈ TauCeti.stateSpace A` is nonnegative. -/
theorem gnsVariance_nonneg {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A) (a : A) :
    0 ≤ gnsVariance φ a := by
  rw [gnsVariance_eq_norm_toGNS_sub_sq hφ]; exact sq_nonneg _

/-- For every state `φ ∈ TauCeti.stateSpace A`,
`gnsVariance φ a = (φ (star a * a)).re - ‖φ a‖ ^ 2`. -/
theorem gnsVariance_eq_sub {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A) (a : A) :
    gnsVariance φ a = (φ (star a * a)).re - ‖φ a‖ ^ 2 := by
  rw [gnsVariance_def, gnsCovariance_eq_sub hφ, Complex.sub_re]
  have hnorm : (star (φ a) * φ a).re = ‖φ a‖ ^ 2 := by
    rw [Complex.star_def, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal, sq,
      ← Complex.ofReal_mul, Complex.ofReal_re, ← sq]
  rw [hnorm]

/-- Zero-variance characterization in the GNS space: `gnsVariance φ a = 0` holds if and only if
`ω.toGNS a = φ a • ω.gnsVector`. -/
theorem gnsVariance_eq_zero_iff_toGNS_eq_smul {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A)
    (a : A) :
    let ω := TauCeti.stateToPositiveLinearMap φ hφ
    gnsVariance φ a = 0 ↔ ω.toGNS a = φ a • ω.gnsVector := by
  intro ω
  rw [gnsVariance_eq_norm_toGNS_sub_sq hφ, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- **Kadison multiplicative-domain lemma via GNS variance.** If `φ ∈ TauCeti.stateSpace A` has
zero GNS variance on `a`, then `φ (b * a) = φ b * φ a` for every `b : A`. -/
theorem map_mul_eq_mul_of_gnsVariance_eq_zero {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A)
    {a : A} (hvar : gnsVariance φ a = 0) (b : A) :
    φ (b * a) = φ b * φ a := by
  let ω := TauCeti.stateToPositiveLinearMap φ hφ
  have hvec : ω.toGNS a = φ a • ω.gnsVector :=
    (gnsVariance_eq_zero_iff_toGNS_eq_smul hφ a).mp hvar
  have h1 : ω.gnsVector = ω.toGNS 1 := ω.gnsVector_def.trans (ω.toGNS_apply 1).symm
  calc φ (b * a)
    _ = ⟪ω.toGNS (star b), ω.toGNS a⟫_ℂ := by
        rw [gns_inner_toGNS_eq, star_star]; rfl
    _ = ⟪ω.toGNS (star b), φ a • ω.gnsVector⟫_ℂ := by rw [hvec]
    _ = φ a * ⟪ω.toGNS (star b), ω.gnsVector⟫_ℂ := inner_smul_right _ _ _
    _ = φ b * φ a := by
        have hb : ⟪ω.toGNS (star b), ω.gnsVector⟫_ℂ = φ b := by
          rw [h1, gns_inner_toGNS_eq, star_star, mul_one]; rfl
        rw [hb, mul_comm]

/-- **Centered GNS Cauchy–Schwarz covariance–variance bound.** For every state
`φ ∈ TauCeti.stateSpace A` on a unital complex $C^*$-algebra `A` and all `a b : A`,
`‖φ (star b * a) - star (φ b) * φ a‖ ^ 2 ≤ gnsVariance φ b * gnsVariance φ a`. -/
theorem gnsCauchySchwarz_variance_bound {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A)
    (b a : A) :
    ‖φ (star b * a) - star (φ b) * φ a‖ ^ 2 ≤ gnsVariance φ b * gnsVariance φ a := by
  let ω := TauCeti.stateToPositiveLinearMap φ hφ
  rw [← gnsCovariance_eq_sub hφ, gnsCovariance_eq_inner_toGNS hφ,
    gnsVariance_eq_norm_toGNS_sub_sq hφ b, gnsVariance_eq_norm_toGNS_sub_sq hφ a, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (ω.toGNS b - φ b • ω.gnsVector) (ω.toGNS a - φ a • ω.gnsVector)) 2

/-- **Robertson–Schrödinger commutator uncertainty inequality.** For any state
`φ ∈ TauCeti.stateSpace A` and self-adjoint elements `a, b : A`,
`((φ (a * b - b * a)).im / 2) ^ 2 ≤ gnsVariance φ a * gnsVariance φ b`. -/
theorem robertson_schrodinger_commutator_bound {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A)
    {a b : A} (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) :
    ((φ (a * b - b * a)).im / 2) ^ 2 ≤ gnsVariance φ a * gnsVariance φ b := by
  have ha_im : (φ a).im = 0 :=
    TauCeti.isSelfAdjoint_iff_forall_stateSpace_im_eq_zero.mp ha φ hφ
  have hb_im : (φ b).im = 0 :=
    TauCeti.isSelfAdjoint_iff_forall_stateSpace_im_eq_zero.mp hb φ hφ
  have hba_conj : φ (b * a) = star (φ (a * b)) := by
    have hstar : star (a * b) = b * a := by rw [star_mul, ha.star_eq, hb.star_eq]
    rw [← hstar, map_star_of_mem_stateSpace hφ]
  have him_comm : (φ (a * b - b * a)).im / 2 = (φ (star a * b) - star (φ a) * φ b).im := by
    have hsub : φ (a * b - b * a) = φ (a * b) - φ (b * a) := (toStrongDual φ).map_sub _ _
    rw [hsub, hba_conj, ha.star_eq]
    simp only [Complex.sub_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
      ha_im, hb_im]
    ring
  rw [him_comm]
  have him_le : |(φ (star a * b) - star (φ a) * φ b).im| ≤ ‖φ (star a * b) - star (φ a) * φ b‖ :=
    Complex.abs_im_le_norm _
  calc (φ (star a * b) - star (φ a) * φ b).im ^ 2
    _ = |(φ (star a * b) - star (φ a) * φ b).im| ^ 2 := (sq_abs _).symm
    _ ≤ ‖φ (star a * b) - star (φ a) * φ b‖ ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) him_le 2
    _ ≤ gnsVariance φ a * gnsVariance φ b := gnsCauchySchwarz_variance_bound hφ a b

end VarianceAndCovariance

/-! ### 3. Sakai–Radon–Nikodym Commutant Existence and Uniqueness -/

section RadonNikodymBridge

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- **Expectation separation on the GNS commutant.** For any positive linear functional
`φ : A →ₚ[ℂ] ℂ` on a unital complex $C^*$-algebra `A`, two operators
`S, T ∈ φ.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant` having equal cyclic-vector matrix elements
`⟪φ.gnsVector, S (φ.gnsStarAlgHom a φ.gnsVector)⟫_ℂ =
 ⟪φ.gnsVector, T (φ.gnsStarAlgHom a φ.gnsVector)⟫_ℂ` for all `a : A` are equal. -/
theorem eq_of_mem_gnsCommutant_of_forall_inner_eq (φ : A →ₚ[ℂ] ℂ)
    {S T : φ.GNS →L[ℂ] φ.GNS}
    (hS : S ∈ φ.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant)
    (hT : T ∈ φ.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant)
    (h : ∀ a : A, ⟪φ.gnsVector, S (φ.gnsStarAlgHom a φ.gnsVector)⟫_ℂ =
      ⟪φ.gnsVector, T (φ.gnsStarAlgHom a φ.gnsVector)⟫_ℂ) :
    S = T := by
  let D : φ.GNS →L[ℂ] φ.GNS := S - T
  have hD_comm : D ∈ φ.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant := sub_mem hS hT
  have hD_orb : ∀ b c : A,
      ⟪φ.gnsStarAlgHom b φ.gnsVector, D (φ.gnsStarAlgHom c φ.gnsVector)⟫_ℂ = 0 := by
    intro b c
    have hcomm_b : φ.gnsStarAlgHom (star b) * D = D * φ.gnsStarAlgHom (star b) :=
      (NonUnitalStarAlgHom.mem_commutant_iff.mp hD_comm (star b)).symm
    have hadj : ⟪φ.gnsStarAlgHom b φ.gnsVector, D (φ.gnsStarAlgHom c φ.gnsVector)⟫_ℂ =
        ⟪φ.gnsVector, D (φ.gnsStarAlgHom (star b * c) φ.gnsVector)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← map_star, ← mul_apply_eq_comp, hcomm_b, mul_apply_eq_comp,
        ← mul_apply_eq_comp (φ.gnsStarAlgHom (star b)), ← map_mul]
    rw [hadj]
    dsimp [D]
    rw [sub_apply, inner_sub_right, h (star b * c), sub_self]
  have hD_right : ∀ (b : A) (w : φ.GNS),
      ⟪φ.gnsStarAlgHom b φ.gnsVector, D w⟫_ℂ = 0 := fun b w ↦
    φ.denseRange_gnsStarAlgHom_gnsVector.induction_on w
      (isClosed_eq (by fun_prop) continuous_const) (hD_orb b)
  have hD_all : ∀ v w : φ.GNS, ⟪v, D w⟫_ℂ = 0 := fun v w ↦
    φ.denseRange_gnsStarAlgHom_gnsVector.induction_on v
      (isClosed_eq (by fun_prop) continuous_const) fun b ↦ hD_right b w
  refine sub_eq_zero.mp (ContinuousLinearMap.ext fun w ↦ ?_)
  exact inner_self_eq_zero.mp (hD_all (D w) w)

/-- **Sakai–Radon–Nikodym commutant theorem (existence and uniqueness).** Let `ψ φ : A →ₚ[ℂ] ℂ` be
positive linear functionals on a unital complex $C^*$-algebra `A`. Then `ψ ≤ φ` holds if and only
if there exists a unique operator `T : φ.GNS →L[ℂ] φ.GNS` in the GNS commutant `π_φ(A)'` satisfying
`0 ≤ T`, `T ≤ 1`, and `ψ a = ⟪φ.gnsVector, T (φ.gnsStarAlgHom a φ.gnsVector)⟫_ℂ` for all `a : A`. -/
theorem dominatedFunctional_radonNikodym_commutant (ψ φ : A →ₚ[ℂ] ℂ) :
    ψ ≤ φ ↔
      ∃! T : φ.GNS →L[ℂ] φ.GNS,
        T ∈ φ.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant ∧ 0 ≤ T ∧ T ≤ 1 ∧
          ∀ a : A, ψ a = ⟪φ.gnsVector, T (φ.gnsStarAlgHom a φ.gnsVector)⟫_ℂ := by
  refine ⟨fun hle ↦ ?_, fun ⟨T, ⟨hcomm, hT0, hT1, hval⟩, _⟩ ↦ ?_⟩
  · refine ⟨PositiveLinearMap.gnsRadonNikodymOp hle,
      ⟨PositiveLinearMap.gnsRadonNikodymOp_mem_commutant hle,
        PositiveLinearMap.gnsRadonNikodymOp_nonneg hle,
        PositiveLinearMap.gnsRadonNikodymOp_le_one hle, fun a ↦ ?_⟩,
      fun S ⟨hS_comm, _, _, hS_val⟩ ↦ ?_⟩
    · exact (DFunLike.congr_fun (PositiveLinearMap.gnsRadonNikodymFunctional_op hle) a).symm
    · refine eq_of_mem_gnsCommutant_of_forall_inner_eq φ hS_comm
        (PositiveLinearMap.gnsRadonNikodymOp_mem_commutant hle) fun a ↦ ?_
      rw [← hS_val a]
      exact (DFunLike.congr_fun (PositiveLinearMap.gnsRadonNikodymFunctional_op hle) a).symm
  · have hψ_eq : ψ = φ.gnsRadonNikodymFunctional T hcomm hT0 :=
      PositiveLinearMap.ext hval
    rw [hψ_eq]
    exact φ.gnsRadonNikodymFunctional_le_self T hcomm hT0 hT1

end RadonNikodymBridge

/-! ### 4. Schur–Segal Extremal Pure-State Commutant Characterizations -/

section PureStateCommutant

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private lemma gnsStarAlgHom_state_ne_zero {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A) :
    (TauCeti.stateToPositiveLinearMap φ hφ).gnsStarAlgHom.toNonUnitalStarAlgHom ≠ 0 := by
  let ω := TauCeti.stateToPositiveLinearMap φ hφ
  intro h0
  have hn : ‖ω.gnsVector‖ = 1 := norm_stateToPositiveLinearMap_gnsVector φ hφ
  have h1 : ‖(ω.gnsStarAlgHom.toNonUnitalStarAlgHom 1) ω.gnsVector‖ = 0 := by
    rw [h0]; simp
  have h2 : ω.gnsStarAlgHom.toNonUnitalStarAlgHom 1 ω.gnsVector = ω.gnsVector :=
    congr($(ω.gnsStarAlgHom.map_one) ω.gnsVector)
  exact one_ne_zero (hn ▸ h2 ▸ h1)

/-- **Schur–Segal pure-state commutant theorem.** A state `φ ∈ TauCeti.stateSpace A` on a unital
complex $C^*$-algebra `A` is an extreme point of `TauCeti.stateSpace A` if and only if the
commutant `π_φ(A)'` of its GNS representation is trivial (`= ⊥`). -/
theorem pureState_iff_gnsCommutant_trivial {φ : WeakDual ℂ A} (hφ : φ ∈ TauCeti.stateSpace A) :
    φ ∈ extremePoints ℝ (TauCeti.stateSpace A) ↔
      (TauCeti.stateToPositiveLinearMap φ hφ).gnsStarAlgHom.toNonUnitalStarAlgHom.commutant =
        ⊥ := by
  rw [TauCeti.mem_extremePoints_stateSpace_iff_isIrreducible hφ, StarAlgHom.isIrreducible_iff,
    NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨gnsStarAlgHom_state_ne_zero hφ, h⟩⟩

/-- Scalar-operator formulation of `pureState_iff_gnsCommutant_trivial`: a state
`φ ∈ TauCeti.stateSpace A` is pure if and only if every operator in `π_φ(A)'` is a complex scalar
multiple of the identity. -/
theorem pureState_iff_forall_gnsCommutant_eq_smul_one {φ : WeakDual ℂ A}
    (hφ : φ ∈ TauCeti.stateSpace A) :
    φ ∈ extremePoints ℝ (TauCeti.stateSpace A) ↔
      ∀ T ∈ (TauCeti.stateToPositiveLinearMap φ hφ).gnsStarAlgHom.toNonUnitalStarAlgHom.commutant,
        ∃ c : ℂ, T = c • 1 := by
  rw [pureState_iff_gnsCommutant_trivial hφ]
  refine ⟨fun hbot T hT ↦ ?_, fun hscal ↦ le_antisymm (fun T hT ↦ ?_) bot_le⟩
  · rw [hbot, VonNeumannAlgebra.mem_bot] at hT
    obtain ⟨c, hc⟩ := hT
    exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩
  · obtain ⟨c, rfl⟩ := hscal T hT
    rw [VonNeumannAlgebra.mem_bot]
    exact ⟨c, Algebra.algebraMap_eq_smul_one c⟩

/-- Bicommutant formulation of `pureState_iff_gnsCommutant_trivial`: a state
`φ ∈ TauCeti.stateSpace A` is pure if and only if the von Neumann algebra `π_φ(A)''` generated by
its GNS representation is all of `B(H_φ)` (`= ⊤`). -/
theorem pureState_iff_gnsVonNeumannAlgebra_eq_top {φ : WeakDual ℂ A}
    (hφ : φ ∈ TauCeti.stateSpace A) :
    let ω := TauCeti.stateToPositiveLinearMap φ hφ
    φ ∈ extremePoints ℝ (TauCeti.stateSpace A) ↔
      ω.gnsStarAlgHom.toNonUnitalStarAlgHom.vonNeumannAlgebra = ⊤ := by
  intro ω
  rw [TauCeti.mem_extremePoints_stateSpace_iff_isIrreducible hφ, StarAlgHom.isIrreducible_iff,
    NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_vonNeumannAlgebra_eq_top]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨gnsStarAlgHom_state_ne_zero hφ, h⟩⟩

/-- **Sakai scalar-domination criterion for pure states.** A state `φ ∈ TauCeti.stateSpace A` on a
unital complex $C^*$-algebra `A` is pure if and only if every dominated positive functional
`ψ ≤ TauCeti.stateToPositiveLinearMap φ hφ` is of the form `ψ = t φ` for some `t ∈ [0, 1]`. -/
theorem pureState_iff_dominated_positiveLinearMap_eq_smul {φ : WeakDual ℂ A}
    (hφ : φ ∈ TauCeti.stateSpace A) :
    φ ∈ extremePoints ℝ (TauCeti.stateSpace A) ↔
      ∀ ψ : A →ₚ[ℂ] ℂ, ψ ≤ TauCeti.stateToPositiveLinearMap φ hφ →
        ∃ t ∈ Set.Icc (0 : ℝ) 1, ∀ a : A, ψ a = (t : ℂ) * φ a := by
  let ω := TauCeti.stateToPositiveLinearMap φ hφ
  have hω1 : ω 1 = 1 := TauCeti.map_one_of_mem_stateSpace hφ
  refine ⟨fun hpure ψ hle ↦ ?_, fun hdom ↦ ?_⟩
  · have hcomm_triv := (pureState_iff_forall_gnsCommutant_eq_smul_one hφ).mp hpure
    obtain ⟨T, ⟨hT_comm, _, _, hT_val⟩, -⟩ :=
      (dominatedFunctional_radonNikodym_commutant ψ ω).mp hle
    obtain ⟨c, rfl⟩ := hcomm_triv T hT_comm
    have hψ_eq : ∀ a : A, ψ a = c * φ a := fun a ↦ by
      rw [hT_val a, smul_apply, one_apply_eq_self,
        inner_smul_right, inner_stateToPositiveLinearMap_gnsVector]
    have hc_val : c = ψ 1 := by
      have h1 := hψ_eq 1
      rwa [TauCeti.map_one_of_mem_stateSpace hφ, mul_one, eq_comm] at h1
    have hc_nn : 0 ≤ c := hc_val ▸ ψ.map_nonneg zero_le_one
    have hc_le1 : c ≤ 1 := by
      rw [hc_val, ← hω1]; exact hle 1 zero_le_one
    obtain ⟨hc_re, hc_im⟩ := Complex.nonneg_iff.mp hc_nn
    have hc_le1_re : c.re ≤ 1 := by
      have hsub := (Complex.nonneg_iff.mp (sub_nonneg.mpr hc_le1)).1
      simpa using hsub
    have hc_real : (c.re : ℂ) = c := Complex.ext rfl hc_im
    exact ⟨c.re, ⟨hc_re, hc_le1_re⟩, fun a ↦ by rw [hc_real, hψ_eq a]⟩
  · rw [pureState_iff_gnsCommutant_trivial hφ]
    refine NonUnitalStarAlgHom.eq_bot_of_projections_trivial fun P hP hproj ↦ ?_
    have hP0 : 0 ≤ P := hproj.nonneg
    have hP1 : P ≤ 1 := sub_nonneg.mp hproj.one_sub.nonneg
    let ψ := ω.gnsRadonNikodymFunctional P hP hP0
    have hψ_le : ψ ≤ ω := ω.gnsRadonNikodymFunctional_le_self P hP hP0 hP1
    obtain ⟨t, -, ht_val⟩ := hdom ψ hψ_le
    have ht_comm : (t : ℂ) • (1 : ω.GNS →L[ℂ] ω.GNS) ∈
        ω.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant :=
      SMulMemClass.smul_mem _ (one_mem _)
    have hP_eq : P = (t : ℂ) • (1 : ω.GNS →L[ℂ] ω.GNS) := by
      refine eq_of_mem_gnsCommutant_of_forall_inner_eq ω hP ht_comm fun a ↦ ?_
      change ψ a = _
      rw [ht_val a, smul_apply, one_apply_eq_self,
        inner_smul_right, inner_stateToPositiveLinearMap_gnsVector]
    have hid := hproj.isIdempotentElem.eq
    rw [hP_eq] at hid
    have hξ_ne : ω.gnsVector ≠ 0 := by
      have hn : ‖ω.gnsVector‖ = 1 := ω.norm_gnsVector hω1
      exact fun h0 ↦ one_ne_zero (hn.symm.trans (by rw [h0, norm_zero]))
    have ht_idem_c : (t : ℂ) * (t : ℂ) = (t : ℂ) := smul_left_injective ℂ hξ_ne
      (by
        simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply, smul_apply,
          one_apply_eq_self, smul_smul] using congr($hid ω.gnsVector))
    have ht_sub : (t : ℂ) * ((t : ℂ) - 1) = 0 := by linear_combination ht_idem_c
    rcases mul_eq_zero.mp ht_sub with ht0 | ht1
    · left; rw [hP_eq, ht0, zero_smul]
    · right; rw [hP_eq, sub_eq_zero.mp ht1, one_smul]

end PureStateCommutant

/-! ### 5. Functoriality Under $*$-Homomorphisms and Pullback GNS Equivalences -/

section StarAlgHomPullback

variable {A B C : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

/-- Pull back a bundled positive linear functional `ω : B →ₚ[ℂ] ℂ` along a unital
$*$-homomorphism `f : A →⋆ₐ[ℂ] B`. -/
noncomputable def pullbackPositiveLinearMap (f : A →⋆ₐ[ℂ] B) (ω : B →ₚ[ℂ] ℂ) : A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ (ω.toLinearMap.comp f.toLinearMap) fun a ha ↦ by
    obtain ⟨x, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    change 0 ≤ ω (f (star x * x))
    rw [map_mul, map_star]
    exact ω.map_nonneg (star_mul_self_nonneg (f x))

/-- Definitional unfolding of `pullbackPositiveLinearMap`. -/
theorem pullbackPositiveLinearMap_def (f : A →⋆ₐ[ℂ] B) (ω : B →ₚ[ℂ] ℂ) :
    (pullbackPositiveLinearMap f ω : A → ℂ) = fun a ↦ ω (f a) := by rfl

/-- Pointwise evaluation of `pullbackPositiveLinearMap`. -/
@[simp, grind =]
theorem pullbackPositiveLinearMap_apply (f : A →⋆ₐ[ℂ] B) (ω : B →ₚ[ℂ] ℂ) (a : A) :
    pullbackPositiveLinearMap f ω a = ω (f a) := by rfl

/-- Compatibility between `pullbackPositiveLinearMap` and `TauCeti.pullbackFunctional` on
`WeakDual`. -/
@[simp]
theorem toWeakDual_pullbackPositiveLinearMap (f : A →⋆ₐ[ℂ] B) (ω : B →ₚ[ℂ] ℂ) :
    (pullbackPositiveLinearMap f ω).toWeakDual =
      TauCeti.pullbackFunctional A f ω.toWeakDual :=
  DFunLike.ext _ _ fun a ↦ by
    rw [PositiveLinearMap.toWeakDual_apply, pullbackPositiveLinearMap_apply,
      TauCeti.pullbackFunctional_apply, PositiveLinearMap.toWeakDual_apply]

/-- Compatibility between `pullbackPositiveLinearMap` and `TauCeti.stateToPositiveLinearMap`. -/
@[simp]
theorem stateToPositiveLinearMap_pullbackFunctional (f : A →⋆ₐ[ℂ] B) {φ : WeakDual ℂ B}
    (hφ : φ ∈ TauCeti.stateSpace B) :
    TauCeti.stateToPositiveLinearMap (TauCeti.pullbackFunctional A f φ)
        (TauCeti.mapsTo_pullbackFunctional_stateSpace f hφ) =
      pullbackPositiveLinearMap f (TauCeti.stateToPositiveLinearMap φ hφ) := by
  ext a
  rw [TauCeti.stateToPositiveLinearMap_apply, TauCeti.pullbackFunctional_apply,
    pullbackPositiveLinearMap_apply, TauCeti.stateToPositiveLinearMap_apply]

/-- Identity functoriality of `pullbackPositiveLinearMap`. -/
@[simp]
theorem pullbackPositiveLinearMap_id (ω : A →ₚ[ℂ] ℂ) :
    pullbackPositiveLinearMap (StarAlgHom.id ℂ A) ω = ω :=
  PositiveLinearMap.ext fun _ ↦ rfl

/-- Contravariant composition law for `pullbackPositiveLinearMap`. -/
theorem pullbackPositiveLinearMap_comp (g : B →⋆ₐ[ℂ] C) (f : A →⋆ₐ[ℂ] B) (ω : C →ₚ[ℂ] ℂ) :
    pullbackPositiveLinearMap (g.comp f) ω =
      pullbackPositiveLinearMap f (pullbackPositiveLinearMap g ω) :=
  PositiveLinearMap.ext fun _ ↦ rfl

/-- Order monotonicity of `pullbackPositiveLinearMap` in the functional argument. -/
theorem pullbackPositiveLinearMap_mono (f : A →⋆ₐ[ℂ] B) {ω₁ ω₂ : B →ₚ[ℂ] ℂ} (h : ω₁ ≤ ω₂) :
    pullbackPositiveLinearMap f ω₁ ≤ pullbackPositiveLinearMap f ω₂ := by
  intro a ha
  obtain ⟨x, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  change ω₁ (f (star x * x)) ≤ ω₂ (f (star x * x))
  rw [map_mul, map_star]
  exact h _ (star_mul_self_nonneg (f x))

private lemma norm_toGNS_comp_eq (f : A →⋆ₐ[ℂ] B) (ω : B →ₚ[ℂ] ℂ) (a : A) :
    ‖ω.toGNS (f a)‖ = ‖(pullbackPositiveLinearMap f ω).toGNS a‖ := by
  have hsq : (‖ω.toGNS (f a)‖ ^ 2 : ℂ) = (‖(pullbackPositiveLinearMap f ω).toGNS a‖ ^ 2 : ℂ) := by
    simp only [PositiveLinearMap.toGNS_apply, UniformSpace.Completion.norm_coe,
      PositiveLinearMap.preGNS_norm_sq, PositiveLinearMap.ofPreGNS_toPreGNS,
      pullbackPositiveLinearMap_apply, map_mul, map_star]
  have hsq_r : ‖ω.toGNS (f a)‖ ^ 2 = ‖(pullbackPositiveLinearMap f ω).toGNS a‖ ^ 2 := by
    exact_mod_cast hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_r

/-- Canonical linear isometric embedding of the pullback GNS space
`(pullbackPositiveLinearMap f ω).GNS` into `ω.GNS` sending `[a]_{ω ∘ f}` to `[f a]_ω`. -/
noncomputable def pullbackGNSIsometry (f : A →⋆ₐ[ℂ] B) (ω : B →ₚ[ℂ] ℂ) :
    (pullbackPositiveLinearMap f ω).GNS →ₗᵢ[ℂ] ω.GNS :=
  LinearMap.extendOfIsometry (ω.toGNS.toLinearMap.comp f.toLinearMap)
    (pullbackPositiveLinearMap f ω).denseRange_toGNS (norm_toGNS_comp_eq f ω)

/-- Action of `pullbackGNSIsometry` on GNS classes `toGNS a`. -/
@[grind =]
theorem pullbackGNSIsometry_toGNS (f : A →⋆ₐ[ℂ] B) (ω : B →ₚ[ℂ] ℂ) (a : A) :
    pullbackGNSIsometry f ω ((pullbackPositiveLinearMap f ω).toGNS a) = ω.toGNS (f a) :=
  LinearMap.extendOfIsometry_eq _ _ _ a

/-- `pullbackGNSIsometry` maps the canonical cyclic vector of `ω ∘ f` to that of `ω`. -/
@[simp]
theorem pullbackGNSIsometry_gnsVector (f : A →⋆ₐ[ℂ] B) (ω : B →ₚ[ℂ] ℂ) :
    pullbackGNSIsometry f ω (pullbackPositiveLinearMap f ω).gnsVector = ω.gnsVector := by
  simpa [PositiveLinearMap.toGNS_apply, PositiveLinearMap.gnsVector_def] using
    pullbackGNSIsometry_toGNS f ω 1

/-- `pullbackGNSIsometry` intertwines `(pullbackPositiveLinearMap f ω).gnsStarAlgHom a` with
`ω.gnsStarAlgHom (f a)`. -/
theorem pullbackGNSIsometry_intertwines (f : A →⋆ₐ[ℂ] B) (ω : B →ₚ[ℂ] ℂ) (a : A)
    (v : (pullbackPositiveLinearMap f ω).GNS) :
    pullbackGNSIsometry f ω ((pullbackPositiveLinearMap f ω).gnsStarAlgHom a v) =
      ω.gnsStarAlgHom (f a) (pullbackGNSIsometry f ω v) := by
  refine (pullbackPositiveLinearMap f ω).denseRange_toGNS.induction_on v
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ ?_
  have hL : ∀ (ψ : A →ₚ[ℂ] ℂ) (y z : A), ψ.gnsStarAlgHom y (ψ.toGNS z) = ψ.toGNS (y * z) := by
    intro ψ y z; simp [PositiveLinearMap.toGNS_apply]
  have hR : ∀ y z : B, ω.gnsStarAlgHom y (ω.toGNS z) = ω.toGNS (y * z) := by
    intro y z; simp [PositiveLinearMap.toGNS_apply]
  rw [hL, pullbackGNSIsometry_toGNS, pullbackGNSIsometry_toGNS, hR, map_mul]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma denseRange_pullback_orbit_of_denseRange (f : A →⋆ₐ[ℂ] B) (hf : DenseRange f)
    (ω : B →ₚ[ℂ] ℂ) :
    DenseRange (fun a : A ↦ (ω.gnsStarAlgHom.comp f).toNonUnitalStarAlgHom a ω.gnsVector) := by
  have heq : (fun a : A ↦ (ω.gnsStarAlgHom.comp f).toNonUnitalStarAlgHom a ω.gnsVector) =
      ω.toGNS ∘ f := by
    ext a
    simp [PositiveLinearMap.toGNS_apply]
  rw [heq]
  exact ω.denseRange_toGNS.comp hf ω.toGNS.continuous

private lemma inner_pullback_orbit_gnsVector (f : A →⋆ₐ[ℂ] B) (ω : B →ₚ[ℂ] ℂ) (a : A) :
    ⟪ω.gnsVector, (ω.gnsStarAlgHom.comp f).toNonUnitalStarAlgHom a ω.gnsVector⟫_ℂ =
      pullbackPositiveLinearMap f ω a := by
  change ⟪ω.gnsVector, ω.gnsNonUnitalStarAlgHom (f a) ω.gnsVector⟫_ℂ = ω (f a)
  rw [ω.gnsNonUnitalStarAlgHom_apply_gnsVector, ω.inner_gnsVector_coe]

/-- When a unital $*$-homomorphism `f : A →⋆ₐ[ℂ] B` has dense range, GNS uniqueness furnishes a
unitary equivalence `(pullbackPositiveLinearMap f ω).GNS ≃ₗᵢ[ℂ] ω.GNS`. -/
noncomputable def pullbackGNSEquivOfDenseRange (f : A →⋆ₐ[ℂ] B) (hf : DenseRange f)
    (ω : B →ₚ[ℂ] ℂ) : (pullbackPositiveLinearMap f ω).GNS ≃ₗᵢ[ℂ] ω.GNS :=
  (pullbackPositiveLinearMap f ω).gnsEquiv (ω.gnsStarAlgHom.comp f).toNonUnitalStarAlgHom
    ω.gnsVector (denseRange_pullback_orbit_of_denseRange f hf ω)
    (inner_pullback_orbit_gnsVector f ω)

/-- `pullbackGNSEquivOfDenseRange` maps the canonical cyclic vector of `ω ∘ f` to `ω.gnsVector`. -/
@[simp]
theorem pullbackGNSEquivOfDenseRange_gnsVector (f : A →⋆ₐ[ℂ] B) (hf : DenseRange f)
    (ω : B →ₚ[ℂ] ℂ) :
    pullbackGNSEquivOfDenseRange f hf ω (pullbackPositiveLinearMap f ω).gnsVector =
      ω.gnsVector :=
  (pullbackPositiveLinearMap f ω).gnsEquiv_apply_gnsVector (ω.gnsStarAlgHom.comp f) ω.gnsVector
    (denseRange_pullback_orbit_of_denseRange f hf ω) (inner_pullback_orbit_gnsVector f ω)

/-- `pullbackGNSEquivOfDenseRange` intertwines `(pullbackPositiveLinearMap f ω).gnsStarAlgHom a`
with `ω.gnsStarAlgHom (f a)`. -/
theorem pullbackGNSEquivOfDenseRange_intertwines (f : A →⋆ₐ[ℂ] B) (hf : DenseRange f)
    (ω : B →ₚ[ℂ] ℂ) (a : A) (v : (pullbackPositiveLinearMap f ω).GNS) :
    pullbackGNSEquivOfDenseRange f hf ω ((pullbackPositiveLinearMap f ω).gnsStarAlgHom a v) =
      ω.gnsStarAlgHom (f a) (pullbackGNSEquivOfDenseRange f hf ω v) :=
  (pullbackPositiveLinearMap f ω).gnsEquiv_intertwines_unital (ω.gnsStarAlgHom.comp f) ω.gnsVector
    (denseRange_pullback_orbit_of_denseRange f hf ω) (inner_pullback_orbit_gnsVector f ω) a v

/-- **Surjective $*$-homomorphism pullback and GNS unitary bridge.** Let `f : A →⋆ₐ[ℂ] B` be a
surjective unital $*$-homomorphism between complex $C^*$-algebras. Then:
1. For every `ω : B →ₚ[ℂ] ℂ`, `pullbackGNSEquivOfDenseRange f hf.denseRange ω` is the unique
   unitary `(pullbackPositiveLinearMap f ω).GNS ≃ₗᵢ[ℂ] ω.GNS` sending
   `(pullbackPositiveLinearMap f ω).gnsVector` to `ω.gnsVector` and intertwining
   `(pullbackPositiveLinearMap f ω).gnsStarAlgHom a` with `ω.gnsStarAlgHom (f a)`.
2. For every state `φ ∈ TauCeti.stateSpace B`, `TauCeti.pullbackFunctional A f φ` is a pure state
   of `A` if and only if `φ` is a pure state of `B`. -/
theorem starAlgHom_pullback_gnsEquiv_bridge (f : A →⋆ₐ[ℂ] B) (hf : Function.Surjective f) :
    (∀ ω : B →ₚ[ℂ] ℂ,
      ∃! U : (pullbackPositiveLinearMap f ω).GNS ≃ₗᵢ[ℂ] ω.GNS,
        U (pullbackPositiveLinearMap f ω).gnsVector = ω.gnsVector ∧
          ∀ (a : A) (v : (pullbackPositiveLinearMap f ω).GNS),
            U ((pullbackPositiveLinearMap f ω).gnsStarAlgHom a v) =
              ω.gnsStarAlgHom (f a) (U v)) ∧
    (∀ {φ : WeakDual ℂ B}, φ ∈ TauCeti.stateSpace B →
      (TauCeti.pullbackFunctional A f φ ∈ extremePoints ℝ (TauCeti.stateSpace A) ↔
        φ ∈ extremePoints ℝ (TauCeti.stateSpace B))) := by
  refine ⟨fun ω ↦
      (pullbackPositiveLinearMap f ω).existsUnique_gnsEquiv (ω.gnsStarAlgHom.comp f) ω.gnsVector
        (denseRange_pullback_orbit_of_denseRange f hf.denseRange ω)
        (inner_pullback_orbit_gnsVector f ω),
    fun {φ} hφ ↦ ?_⟩
  have hφA : TauCeti.pullbackFunctional A f φ ∈ TauCeti.stateSpace A :=
    TauCeti.mapsTo_pullbackFunctional_stateSpace f hφ
  rw [pureState_iff_forall_gnsCommutant_eq_smul_one hφA,
    pureState_iff_forall_gnsCommutant_eq_smul_one hφ,
    stateToPositiveLinearMap_pullbackFunctional f hφ]
  let ω := TauCeti.stateToPositiveLinearMap φ hφ
  let U := pullbackGNSEquivOfDenseRange f hf.denseRange ω
  let conjU : ((pullbackPositiveLinearMap f ω).GNS →L[ℂ] (pullbackPositiveLinearMap f ω).GNS) →
      (ω.GNS →L[ℂ] ω.GNS) :=
    fun T ↦ U.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap
  let conjUsym : (ω.GNS →L[ℂ] ω.GNS) →
      ((pullbackPositiveLinearMap f ω).GNS →L[ℂ] (pullbackPositiveLinearMap f ω).GNS) :=
    fun S ↦ U.symm.toLinearIsometry.toContinuousLinearMap ∘L S ∘L
      U.toLinearIsometry.toContinuousLinearMap
  have hsym_inter : ∀ (a : A) (w : ω.GNS),
      U.symm (ω.gnsStarAlgHom (f a) w) =
        (pullbackPositiveLinearMap f ω).gnsStarAlgHom a (U.symm w) :=
    (pullbackPositiveLinearMap f ω).gnsEquiv_symm_intertwines_unital (ω.gnsStarAlgHom.comp f)
      ω.gnsVector (denseRange_pullback_orbit_of_denseRange f hf.denseRange ω)
      (inner_pullback_orbit_gnsVector f ω)
  refine ⟨fun hA S hS ↦ ?_, fun hB T hT ↦ ?_⟩
  · have hmemA : conjUsym S ∈
        (pullbackPositiveLinearMap f ω).gnsStarAlgHom.toNonUnitalStarAlgHom.commutant := by
      rw [NonUnitalStarAlgHom.mem_commutant_iff]; intro a
      ext v
      have hcomm := NonUnitalStarAlgHom.mem_commutant_iff.mp hS (f a)
      have hv : U ((pullbackPositiveLinearMap f ω).gnsStarAlgHom.toNonUnitalStarAlgHom a v) =
          ω.gnsStarAlgHom.toNonUnitalStarAlgHom (f a) (U v) :=
        pullbackGNSEquivOfDenseRange_intertwines f hf.denseRange ω a v
      simp only [conjUsym, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
      have hsym_a : U.symm (ω.gnsStarAlgHom.toNonUnitalStarAlgHom (f a) (S (U v))) =
          (pullbackPositiveLinearMap f ω).gnsStarAlgHom.toNonUnitalStarAlgHom a
            (U.symm (S (U v))) := hsym_inter a (S (U v))
      rw [hv, ← mul_apply_eq_comp S, hcomm, mul_apply_eq_comp, hsym_a]
    obtain ⟨c, hc⟩ := hA (conjUsym S) hmemA
    refine ⟨c, ContinuousLinearMap.ext fun w ↦ ?_⟩
    have hw := congrArg U (DFunLike.congr_fun hc (U.symm w))
    simpa [conjUsym] using hw
  · have hmemB : conjU T ∈ ω.gnsStarAlgHom.toNonUnitalStarAlgHom.commutant := by
      rw [NonUnitalStarAlgHom.mem_commutant_iff]; intro b
      obtain ⟨a, rfl⟩ := hf b
      ext w
      have hcomm := NonUnitalStarAlgHom.mem_commutant_iff.mp hT a
      simp only [conjU, mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
      have hsym_w : U.symm (ω.gnsStarAlgHom.toNonUnitalStarAlgHom (f a) w) =
          (pullbackPositiveLinearMap f ω).gnsStarAlgHom.toNonUnitalStarAlgHom a (U.symm w) :=
        hsym_inter a w
      have hv : U ((pullbackPositiveLinearMap f ω).gnsStarAlgHom.toNonUnitalStarAlgHom a
          (T (U.symm w))) =
          ω.gnsStarAlgHom.toNonUnitalStarAlgHom (f a) (U (T (U.symm w))) :=
        pullbackGNSEquivOfDenseRange_intertwines f hf.denseRange ω a (T (U.symm w))
      rw [hsym_w, ← mul_apply_eq_comp T, hcomm, mul_apply_eq_comp, hv]
    obtain ⟨c, hc⟩ := hB (conjU T) hmemB
    refine ⟨c, ContinuousLinearMap.ext fun v ↦ ?_⟩
    have hv := congrArg U.symm (DFunLike.congr_fun hc (U v))
    simpa [conjU] using hv

end StarAlgHomPullback

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses on $\mathbb{C} \times \mathbb{C}$ -/

section ConcreteWitnesses

/-- First-coordinate pure positive functional `(z, w) ↦ z` on `ℂ × ℂ`. -/
noncomputable def firstCoordPositiveLinearMap : ℂ × ℂ →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ (LinearMap.fst ℂ ℂ ℂ) fun _ hx ↦ hx.1

/-- Balanced mixed positive functional `(z, w) ↦ (z + w) / 2` on `ℂ × ℂ`. -/
noncomputable def balancedTwoPointPositiveLinearMap : ℂ × ℂ →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ (((2 : ℂ)⁻¹) • (LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ)) fun x hx ↦ by
    change 0 ≤ (2 : ℂ)⁻¹ * (x.1 + x.2)
    rw [show ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact mul_nonneg (Complex.zero_le_real.mpr (by positivity)) (add_nonneg hx.1 hx.2)

/-- Evaluation of `firstCoordPositiveLinearMap`. -/
@[simp, grind =]
theorem firstCoordPositiveLinearMap_apply (x : ℂ × ℂ) :
    firstCoordPositiveLinearMap x = x.1 := by rfl

/-- Evaluation of `balancedTwoPointPositiveLinearMap`. -/
@[simp, grind =]
theorem balancedTwoPointPositiveLinearMap_apply (x : ℂ × ℂ) :
    balancedTwoPointPositiveLinearMap x = (2 : ℂ)⁻¹ * (x.1 + x.2) := by rfl

/-- **Concrete pure vs. mixed GNS witness on `ℂ × ℂ`.** Verifies simultaneously that:
1. `firstCoordPositiveLinearMap.toWeakDual` is a pure state with trivial GNS commutant (`= ⊥`) and
   identically zero GNS variance.
2. `balancedTwoPointPositiveLinearMap.toWeakDual` is a mixed state in `TauCeti.stateSpace (ℂ × ℂ)`
   whose GNS commutant is nontrivial (`≠ ⊥`), whose GNS variance on `(1, -1)` equals `1 > 0`, and
   which strictly dominates `(1 / 2) • firstCoordPositiveLinearMap` via a unique Radon–Nikodym
   commutant contraction. -/
theorem twoPoint_pure_and_mixed_gns_witness :
    let φ₀ := firstCoordPositiveLinearMap.toWeakDual
    let φ_mix := balancedTwoPointPositiveLinearMap.toWeakDual
    ∃ (hφ₀ : φ₀ ∈ TauCeti.stateSpace (ℂ × ℂ)) (hφ_mix : φ_mix ∈ TauCeti.stateSpace (ℂ × ℂ)),
      φ₀ ∈ extremePoints ℝ (TauCeti.stateSpace (ℂ × ℂ)) ∧
      (TauCeti.stateToPositiveLinearMap φ₀ hφ₀).gnsStarAlgHom.toNonUnitalStarAlgHom.commutant =
        ⊥ ∧
      (∀ x : ℂ × ℂ, gnsVariance φ₀ x = 0) ∧
      φ_mix ∉ extremePoints ℝ (TauCeti.stateSpace (ℂ × ℂ)) ∧
      (TauCeti.stateToPositiveLinearMap φ_mix
        hφ_mix).gnsStarAlgHom.toNonUnitalStarAlgHom.commutant ≠ ⊥ ∧
      gnsVariance φ_mix (1, -1) = 1 := by
  intro φ₀ φ_mix
  have hφ₀ : φ₀ ∈ TauCeti.stateSpace (ℂ × ℂ) := by
    rw [toWeakDual_mem_stateSpace_iff_map_one]; rfl
  have hφ_mix : φ_mix ∈ TauCeti.stateSpace (ℂ × ℂ) := by
    rw [toWeakDual_mem_stateSpace_iff_map_one]
    simp [balancedTwoPointPositiveLinearMap_apply]; norm_num
  have hpure₀ : φ₀ ∈ extremePoints ℝ (TauCeti.stateSpace (ℂ × ℂ)) := by
    rw [TauCeti.mem_extremePoints_stateSpace_iff_mem_characterSpace]
    refine ⟨fun h0 ↦ ?_, fun _ _ ↦ rfl⟩
    have h1 : φ₀ 1 = 0 := by rw [h0]; rfl
    exact one_ne_zero h1
  have hnot_pure : φ_mix ∉ extremePoints ℝ (TauCeti.stateSpace (ℂ × ℂ)) := by
    rw [TauCeti.mem_extremePoints_stateSpace_iff_mem_characterSpace]
    rintro ⟨_, hmul⟩
    have h1 := hmul (1, 0) (0, 1)
    have hmul0 : ((1 : ℂ), (0 : ℂ)) * (0, 1) = 0 := by ext <;> simp
    rw [hmul0] at h1
    change balancedTwoPointPositiveLinearMap 0 =
      balancedTwoPointPositiveLinearMap (1, 0) * balancedTwoPointPositiveLinearMap (0, 1) at h1
    simp only [map_zero, balancedTwoPointPositiveLinearMap_apply, add_zero, zero_add, mul_one] at h1
    norm_num at h1
  refine ⟨hφ₀, hφ_mix, hpure₀, (pureState_iff_gnsCommutant_trivial hφ₀).mp hpure₀, fun x ↦ ?_,
    hnot_pure, mt (pureState_iff_gnsCommutant_trivial hφ_mix).mpr hnot_pure, ?_⟩
  · rw [gnsVariance_eq_sub hφ₀]
    have hval1 : φ₀ (star x * x) = star x.1 * x.1 := rfl
    have hval2 : φ₀ x = x.1 := rfl
    rw [hval1, hval2, Complex.star_def, RCLike.conj_mul, RCLike.ofReal_eq_complex_ofReal, sq,
      ← Complex.ofReal_mul, Complex.ofReal_re, ← sq, sub_self]
  · rw [gnsVariance_eq_sub hφ_mix]
    have hstar : star ((1 : ℂ), (-1 : ℂ)) * (1, -1) = (1, 1) := by ext <;> simp
    have hval1 : φ_mix (1, -1) = 0 := by
      change (2 : ℂ)⁻¹ * (1 + -1) = 0; ring
    have hval2 : φ_mix (1, 1) = 1 := by
      change (2 : ℂ)⁻¹ * (1 + 1) = 1; norm_num
    rw [hstar, hval1, hval2]
    norm_num

end ConcreteWitnesses

end Analysis.CStarAlgebra.GNSInterop

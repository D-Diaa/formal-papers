module

public import PaperLib.AlgebraicGeometry.EtaleCohomology.SmoothPurityPair
public import Mathlib.GroupTheory.Index

/-!
# Long Exact Gysin Localization Sequence, Self-Intersection, and Geometric Residue Models

Substituting Grothendieck–Deligne cohomological purity
$\mathrm{pur}_{Z/X} : H^{i-2c}(Z, i^*\mathcal{F}(-c)) \xrightarrow{\sim} H^i_Z(X, \mathcal{F})$
into the localization sequence for $Z \hookrightarrow X \hookleftarrow U = X \setminus Z$ yields
the covariant long exact Gysin sequence of étale cohomology (Milne, *Étale Cohomology*, Ch. VI,
Corollary 5.3 and §11, and Deligne, SGA 4½, *Cycle*, §§2.2–2.3). This module develops:

1. **The long exact Gysin localization sequence and low-degree purity vanishing**:
   defining the Gysin residue homomorphism `SmoothPurityPair.gysinResidue`, proving low-degree
   bijectivity `HX i ≃ₗ HU i` for `i + 1 < 2 * c` (specializing to codimension-`≥ 2` invariance of
   `H^0` and `H^1`) and threshold injectivity for `i < 2 * c`, and establishing exactness at all
   three spots (`exact_at_ambient`, `exact_at_open`, `exact_at_closed`).
2. **Normal Euler classes, self-intersection, Cartesian base change, and Euler–Poincaré excision**:
   defining `normalEulerClass = i^*([Z])`, proving the self-intersection formula
   `i^*(i_*^PD(y)) = e(N_{Z/X}) ⌣ y` and cup-product formula `i_* y₁ ⌣ i_* y₂ = i_*(y₁ ⌣ e ⌣ y₂)`,
   establishing transverse and excess Cartesian base-change laws (`TransverseCartesianSquare`,
   `ExcessCartesianSquare`), and proving short-exact cardinality multiplicativity
   `shortExact_card_mul` and additive Euler–Poincaré excision `excision_euler_characteristic_add`.
3. **Three complete geometric ground models and singular-locus sharpness**:
   hyperplane complement `ℙ^d ↪ ℙ^(d+1) ↩ 𝔸^(d+1)` (`hyperplaneComplementAffineSpaceGysin`),
   punctured affine line `{0} ↪ 𝔸^1 ↩ 𝔾_m` (`puncturedAffineLineGmGysin`) with residue isomorphism
   `H^1(𝔾_m, Λ_n(1)) ≃ₗ Λ_n`, and smooth projective curves of genus `g` punctured at `m ≥ 1` points
   (`smoothCurvePuncturedDivisorGysin`) proving the global residue theorem
   `∑_r (∂ ω)_r = 0`, cohomological affineness `H^2(C \ D) = 0`, and `Nat.card H^1(C \ D) =
   (ℓ^n)^(2g + m - 1)`, together with singular-node failure of sub-`2c` purity.

## Main declarations

- `AlgebraicGeometry.EtaleCohomology.SmoothPurityPair.gysinResidue`,
  `AlgebraicGeometry.EtaleCohomology.SmoothPurityPair.injective_restrict_of_lt_codim_threshold`,
  `AlgebraicGeometry.EtaleCohomology.SmoothPurityPair.bijective_restrict_of_lt_two_mul_codim`,
  `AlgebraicGeometry.EtaleCohomology.SmoothPurityPair.restrictLinearEquivOfLt`,
  `AlgebraicGeometry.EtaleCohomology.SmoothPurityPair.bijective_restrict_of_codim_ge_two`,
  `AlgebraicGeometry.EtaleCohomology.SmoothPurityPair.restrict_comp_gysinPurity`,
  `AlgebraicGeometry.EtaleCohomology.SmoothPurityPair.exact_at_ambient`,
  `AlgebraicGeometry.EtaleCohomology.SmoothPurityPair.gysinResidue_comp_restrict`,
  `AlgebraicGeometry.EtaleCohomology.SmoothPurityPair.exact_at_open`,
  `AlgebraicGeometry.EtaleCohomology.SmoothPurityPair.gysinPurity_comp_gysinResidue`,
  `AlgebraicGeometry.EtaleCohomology.SmoothPurityPair.exact_at_closed`
- `AlgebraicGeometry.EtaleCohomology.SmoothPurityPair.normalEulerClass`,
  `AlgebraicGeometry.EtaleCohomology.SmoothPurityPair.self_intersection_on_pullback`,
  `AlgebraicGeometry.EtaleCohomology.SmoothPurityPair.self_intersection_thom_module`,
  `AlgebraicGeometry.EtaleCohomology.SmoothPurityPair.cup_gysinPoincareAdjoint`,
  `AlgebraicGeometry.EtaleCohomology.SmoothPurityPair.cup_gysinPoincareAdjoint_euler`,
  `AlgebraicGeometry.EtaleCohomology.TransverseCartesianSquare`,
  `AlgebraicGeometry.EtaleCohomology.TransverseCartesianSquare.pullback_fundamentalClass`,
  `AlgebraicGeometry.EtaleCohomology.ExcessCartesianSquare`,
  `AlgebraicGeometry.EtaleCohomology.ExcessCartesianSquare.pullback_fundamentalClass_eq_euler`,
  `AlgebraicGeometry.EtaleCohomology.shortExact_card_mul`,
  `AlgebraicGeometry.EtaleCohomology.excision_euler_characteristic_add`
- `AlgebraicGeometry.EtaleCohomology.hyperplaneComplementAffineSpaceGysin`,
  `AlgebraicGeometry.EtaleCohomology.GmCohomMod`,
  `AlgebraicGeometry.EtaleCohomology.puncturedAffineLineGmGysin`,
  `AlgebraicGeometry.EtaleCohomology.puncturedAffineLineIdTransverseSquare`,
  `AlgebraicGeometry.EtaleCohomology.hyperplaneSliceExcessSquare`,
  `AlgebraicGeometry.EtaleCohomology.puncturedAffineLineResidueEquiv`,
  `AlgebraicGeometry.EtaleCohomology.PuncturedCurveCohomMod`,
  `AlgebraicGeometry.EtaleCohomology.smoothCurvePuncturedDivisorGysin`,
  `AlgebraicGeometry.EtaleCohomology.curve_sum_of_residues_eq_zero`,
  `AlgebraicGeometry.EtaleCohomology.curve_punctured_H2_subsingleton`,
  `AlgebraicGeometry.EtaleCohomology.curve_punctured_H1_card`,
  `AlgebraicGeometry.EtaleCohomology.singularNode_purity_failure_degree_one`
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.EtaleCohomology

open scoped TateTwistMod FiniteEtaleCohomMod ProjCohomMod CurveCohomMod PureDegreeStalk
  HyperplaneLocalMod

universe u v

/-! ### 1. The Long Exact Gysin Localization Sequence and Low-Degree Purity Vanishing -/

namespace SmoothPurityPair

variable {ℓ n c : ℕ}
  {HZ HX HZloc HU Hstalk : ℕ → Type v}
  [∀ i, AddCommGroup (HZ i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZ i)]
  [∀ i, AddCommGroup (HX i)] [∀ i, Module (ZMod (ℓ ^ n)) (HX i)]
  [∀ i, AddCommGroup (HZloc i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZloc i)]
  [∀ i, AddCommGroup (HU i)] [∀ i, Module (ZMod (ℓ ^ n)) (HU i)]
  [∀ q, AddCommGroup (Hstalk q)] [∀ q, Module (ZMod (ℓ ^ n)) (Hstalk q)]
  (S : SmoothPurityPair ℓ n c HZ HX HZloc HU Hstalk)

/-- **Gysin Residue / Connecting Homomorphism** `∂_{i,k} : H^i(U) →ₗ H^k(Z)` (`k + 2 * c = i + 1`),
defined as `pur_{k, i+1}⁻¹ ∘ δ^i`. -/
def gysinResidue {i k : ℕ} (h : k + 2 * c = i + 1) :
    HU i →ₗ[ZMod (ℓ ^ n)] HZ k :=
  (S.purityEquiv k (i + 1) h).symm.toLinearMap.comp (S.supportComplex.excisionConnecting i)

/-- Explicit evaluation of `S.gysinResidue`. -/
@[scoped simp]
theorem gysinResidue_apply {i k : ℕ} (h : k + 2 * c = i + 1) (u : HU i) :
    S.gysinResidue h u =
      (S.purityEquiv k (i + 1) h).symm (S.supportComplex.excisionConnecting i u) :=
  rfl

/-- **Threshold Purity Injectivity**: for every `i < 2 * c`, open restriction
`j^{*,i} : H^i(X) → H^i(U)` is injective. -/
theorem injective_restrict_of_lt_codim_threshold {i : ℕ} (hi : i < 2 * c) :
    Function.Injective (S.supportComplex.restrictOpen i) := by
  rw [← LinearMap.ker_eq_bot, ← S.supportComplex.exact_ambient i, Submodule.eq_bot_iff]
  rintro x ⟨z, rfl⟩
  have hsub : Subsingleton (HZloc i) := S.local_vanish_below i hi
  rw [hsub.elim z 0, map_zero]

/-- **Low-Degree Purity Bijectivity**: for every `i` with `i + 1 < 2 * c`, open restriction
`j^{*,i} : H^i(X) → H^i(U)` is bijective. -/
theorem bijective_restrict_of_lt_two_mul_codim {i : ℕ} (hi : i + 1 < 2 * c) :
    Function.Bijective (S.supportComplex.restrictOpen i) := by
  refine ⟨S.injective_restrict_of_lt_codim_threshold (by omega), ?_⟩
  rw [← LinearMap.range_eq_top, S.supportComplex.exact_open i, LinearMap.ker_eq_top]
  ext u
  have hsub : Subsingleton (HZloc (i + 1)) := S.local_vanish_below (i + 1) hi
  exact hsub.elim _ 0

/-- Linear equivalence `H^i(X) ≃ₗ H^i(U)` below degree `2 * c - 1`. -/
def restrictLinearEquivOfLt {i : ℕ} (hi : i + 1 < 2 * c) :
    HX i ≃ₗ[ZMod (ℓ ^ n)] HU i :=
  LinearEquiv.ofBijective (S.supportComplex.restrictOpen i)
    (S.bijective_restrict_of_lt_two_mul_codim hi)

/-- **Algebraic Hartogs / Purity Invariance in Codimension `≥ 2`**: removing a smooth closed
subvariety of codimension `c ≥ 2` induces isomorphisms on both `H^0` and `H^1`. -/
theorem bijective_restrict_of_codim_ge_two (hc : 2 ≤ c) :
    Function.Bijective (S.supportComplex.restrictOpen 0) ∧
      Function.Bijective (S.supportComplex.restrictOpen 1) :=
  ⟨S.bijective_restrict_of_lt_two_mul_codim (by omega),
   S.bijective_restrict_of_lt_two_mul_codim (by omega)⟩

/-- Gysin complex vanishing at `H^i(X)` (`k + 2 * c = i`): `j^{*,i} ∘ i_*^pur = 0`. -/
@[scoped simp]
theorem restrict_comp_gysinPurity {k i : ℕ} (h : k + 2 * c = i) :
    (S.supportComplex.restrictOpen i).comp (S.gysinPurity h) = 0 := by
  ext y
  simp only [LinearMap.comp_apply, gysinPurity_apply,
    LocalSupportComplex.restrictOpen_forgetSupport_apply, LinearMap.zero_apply]

/-- **Gysin Exactness at `H^i(X)`**: `im(i_*^pur) = ker(j^{*,i})` for `k + 2 * c = i`. -/
theorem exact_at_ambient {k i : ℕ} (h : k + 2 * c = i) :
    LinearMap.range (S.gysinPurity h) = LinearMap.ker (S.supportComplex.restrictOpen i) := by
  rw [← S.supportComplex.exact_ambient i]
  ext x
  simp only [LinearMap.mem_range, gysinPurity_apply]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨S.purityEquiv k i h y, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(S.purityEquiv k i h).symm z, by rw [LinearEquiv.apply_symm_apply]⟩

/-- Gysin complex vanishing at `H^i(U)` (`k + 2 * c = i + 1`): `∂_{i,k} ∘ j^{*,i} = 0`. -/
@[scoped simp]
theorem gysinResidue_comp_restrict {i k : ℕ} (h : k + 2 * c = i + 1) :
    (S.gysinResidue h).comp (S.supportComplex.restrictOpen i) = 0 := by
  ext x
  simp only [LinearMap.comp_apply, gysinResidue_apply,
    LocalSupportComplex.excisionConnecting_restrictOpen_apply, map_zero, LinearMap.zero_apply]

/-- **Gysin Exactness at `H^i(U)`**: `im(j^{*,i}) = ker(∂_{i,k})` for `k + 2 * c = i + 1`. -/
theorem exact_at_open {i k : ℕ} (h : k + 2 * c = i + 1) :
    LinearMap.range (S.supportComplex.restrictOpen i) = LinearMap.ker (S.gysinResidue h) := by
  rw [S.supportComplex.exact_open i]
  ext u
  simp only [LinearMap.mem_ker, gysinResidue_apply, LinearEquiv.map_eq_zero_iff]

/-- Gysin complex vanishing at `H^k(Z)` (`k + 2 * c = i + 1`): `i_*^pur ∘ ∂_{i,k} = 0`. -/
@[scoped simp]
theorem gysinPurity_comp_gysinResidue {i k : ℕ} (h : k + 2 * c = i + 1) :
    (S.gysinPurity h).comp (S.gysinResidue h) = 0 := by
  ext u
  simp only [LinearMap.comp_apply, gysinResidue_apply, gysinPurity_apply,
    LinearEquiv.apply_symm_apply, LocalSupportComplex.forgetSupport_excisionConnecting_apply,
    LinearMap.zero_apply]

/-- **Gysin Exactness at `H^k(Z)`**: `im(∂_{i,k}) = ker(i_*^pur : H^k(Z) → H^(i+1)(X))` for
`k + 2 * c = i + 1`. -/
theorem exact_at_closed {i k : ℕ} (h : k + 2 * c = i + 1) :
    LinearMap.range (S.gysinResidue h) = LinearMap.ker (S.gysinPurity h) := by
  ext y
  simp only [LinearMap.mem_range, LinearMap.mem_ker, gysinResidue_apply, gysinPurity_apply]
  rw [← LinearMap.mem_ker, ← S.supportComplex.exact_local i, LinearMap.mem_range]
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, by rw [LinearEquiv.apply_symm_apply]⟩
  · rintro ⟨u, hu⟩
    refine ⟨u, ?_⟩
    rw [hu, LinearEquiv.symm_apply_apply]

/-- **Normal Bundle Euler Class** `e(N_{Z/X}) := i^*([Z]) ∈ H^(2c)(Z)`. -/
def normalEulerClass : HZ (2 * c) :=
  S.pullbackClosed (2 * c) S.fundamentalClass

/-- **Self-Intersection Formula on Restricted Classes**: under Poincaré trace adjointness, every
restricted class `i^*(x) ∈ H^m(Z)` satisfies
`i^*(i_*^PD(i^*(x))) = i^*([Z]_PD) ⌣_Z i^*(x)`. -/
theorem self_intersection_on_pullback
    {dX dZ : ℕ}
    (PX : PoincareTracePairing ℓ n dX HX HX)
    (PZ : PoincareTracePairing ℓ n dZ HZ HZ)
    (hPX : PX.cmod = PX.alg.toCompactCupModule)
    (hPZ : PZ.cmod = PZ.alg.toCompactCupModule)
    (hd : dX = dZ + c)
    (hXalg : PX.alg = S.algX) (hZalg : PZ.alg = S.algZ)
    {j m r : ℕ} (hij : 2 * c + j = 2 * dX)
    (himr : (2 * c + m) + r = 2 * dX) (hmr : m + r = j) (x : HX m) :
    S.pullbackClosed (2 * c + m)
        (gysinPoincareAdjoint PX PZ hd S.pullbackClosed (by omega) himr (S.pullbackClosed m x)) =
      PZ.alg.cup (2 * c) m (2 * c + m) rfl
        (S.pullbackClosed (2 * c)
          (gysinPoincareAdjoint PX PZ hd S.pullbackClosed (zero_add (2 * c)) hij PZ.alg.one))
        (S.pullbackClosed m x) := by
  have hiCup : ∀ {a b ab : ℕ} (h : a + b = ab) (x₁ : HX a) (x₂ : HX b),
      S.pullbackClosed ab (PX.alg.cup a b ab h x₁ x₂) =
        PZ.alg.cup a b ab h (S.pullbackClosed a x₁) (S.pullbackClosed b x₂) := by
    intro a b ab h x₁ x₂
    rw [hXalg, hZalg]
    exact S.pullbackClosed_cup h x₁ x₂
  rw [gysinPoincareAdjoint_pullback_eq_cup_fundamental PX PZ hPX hPZ hd S.pullbackClosed hiCup
    hij himr hmr x, hiCup rfl]

/-- **Self-Intersection Formula under Surjective Restriction / Normal-Cone Retraction**: whenever
`S.pullbackClosed k : H^k(X) → H^k(Z)` is surjective (as holds for zero sections of vector bundles
and linear subspaces `ℙ^(d-c) ↪ ℙ^d`), every `y ∈ H^k(Z)` obeys
`i^*(i_*^PD(y)) = i^*([Z]_PD) ⌣_Z y`. -/
theorem self_intersection_thom_module
    {dX dZ : ℕ}
    (PX : PoincareTracePairing ℓ n dX HX HX)
    (PZ : PoincareTracePairing ℓ n dZ HZ HZ)
    (hPX : PX.cmod = PX.alg.toCompactCupModule)
    (hPZ : PZ.cmod = PZ.alg.toCompactCupModule)
    (hd : dX = dZ + c)
    (hXalg : PX.alg = S.algX) (hZalg : PZ.alg = S.algZ)
    {j k r : ℕ} (hij : 2 * c + j = 2 * dX)
    (hikr : (2 * c + k) + r = 2 * dX) (hkr : k + r = j)
    (hsurj : Function.Surjective (S.pullbackClosed k)) (y : HZ k) :
    S.pullbackClosed (2 * c + k)
        (gysinPoincareAdjoint PX PZ hd S.pullbackClosed (by omega) hikr y) =
      PZ.alg.cup (2 * c) k (2 * c + k) rfl
        (S.pullbackClosed (2 * c)
          (gysinPoincareAdjoint PX PZ hd S.pullbackClosed (zero_add (2 * c)) hij PZ.alg.one))
        y := by
  obtain ⟨x, rfl⟩ := hsurj y
  exact S.self_intersection_on_pullback PX PZ hPX hPZ hd hXalg hZalg hij hikr hkr x

/-- **Unconditional Cup-of-Pushforwards Formula**: for all `y₁ ∈ H^k₁(Z)` and `y₂ ∈ H^k₂(Z)`,
`i_*^PD(y₁) ⌣_X i_*^PD(y₂) = i_*^PD(y₁ ⌣_Z i^*(i_*^PD(y₂)))`. -/
theorem cup_gysinPoincareAdjoint
    {dX dZ : ℕ}
    (PX : PoincareTracePairing ℓ n dX HX HX)
    (PZ : PoincareTracePairing ℓ n dZ HZ HZ)
    (hPX : PX.cmod = PX.alg.toCompactCupModule)
    (hPZ : PZ.cmod = PZ.alg.toCompactCupModule)
    (hd : dX = dZ + c)
    (hXalg : PX.alg = S.algX) (hZalg : PZ.alg = S.algZ)
    {k₁ i₁ j₁ k₂ i₂ j₂ km im r : ℕ}
    (hk₁ : k₁ + 2 * c = i₁) (hi₁j₁ : i₁ + j₁ = 2 * dX)
    (hk₂ : k₂ + 2 * c = i₂) (hi₂j₂ : i₂ + j₂ = 2 * dX)
    (hk₁i₂ : k₁ + i₂ = km) (hi₁i₂ : i₁ + i₂ = im)
    (hkmc : km + 2 * c = im) (himr : im + r = 2 * dX) (hi₂r : i₂ + r = j₁)
    (y₁ : HZ k₁) (y₂ : HZ k₂) :
    PX.alg.cup i₁ i₂ im hi₁i₂
        (gysinPoincareAdjoint PX PZ hd S.pullbackClosed hk₁ hi₁j₁ y₁)
        (gysinPoincareAdjoint PX PZ hd S.pullbackClosed hk₂ hi₂j₂ y₂) =
      gysinPoincareAdjoint PX PZ hd S.pullbackClosed hkmc himr
        (PZ.alg.cup k₁ i₂ km hk₁i₂ y₁
          (S.pullbackClosed i₂
            (gysinPoincareAdjoint PX PZ hd S.pullbackClosed hk₂ hi₂j₂ y₂))) := by
  have hiCup : ∀ {a b ab : ℕ} (h : a + b = ab) (x₁ : HX a) (x₂ : HX b),
      S.pullbackClosed ab (PX.alg.cup a b ab h x₁ x₂) =
        PZ.alg.cup a b ab h (S.pullbackClosed a x₁) (S.pullbackClosed b x₂) := by
    intro a b ab h x₁ x₂
    rw [hXalg, hZalg]
    exact S.pullbackClosed_cup h x₁ x₂
  exact (gysinPoincareAdjoint_projection_formula PX PZ hPX hPZ hd S.pullbackClosed hiCup
    hk₁ hi₁j₁ hk₁i₂ hi₁i₂ hkmc himr hi₂r y₁
    (gysinPoincareAdjoint PX PZ hd S.pullbackClosed hk₂ hi₂j₂ y₂)).symm

/-- **Excess Cup-of-Pushforwards Formula with Normal Euler Class**: whenever
`S.pullbackClosed k₂ : H^k₂(X) → H^k₂(Z)` is surjective,
`i_*^PD(y₁) ⌣_X i_*^PD(y₂) = i_*^PD(y₁ ⌣_Z (i^*([Z]_PD) ⌣_Z y₂))`. -/
theorem cup_gysinPoincareAdjoint_euler
    {dX dZ : ℕ}
    (PX : PoincareTracePairing ℓ n dX HX HX)
    (PZ : PoincareTracePairing ℓ n dZ HZ HZ)
    (hPX : PX.cmod = PX.alg.toCompactCupModule)
    (hPZ : PZ.cmod = PZ.alg.toCompactCupModule)
    (hd : dX = dZ + c)
    (hXalg : PX.alg = S.algX) (hZalg : PZ.alg = S.algZ)
    {k₁ i₁ j₁ k₂ j₀ r₀ km im r : ℕ}
    (hk₁ : k₁ + 2 * c = i₁) (hi₁j₁ : i₁ + j₁ = 2 * dX)
    (hij₀ : 2 * c + j₀ = 2 * dX) (hk₂r₀ : k₂ + r₀ = j₀)
    (hi₂j₂ : (2 * c + k₂) + r₀ = 2 * dX)
    (hk₁i₂ : k₁ + (2 * c + k₂) = km) (hi₁i₂ : i₁ + (2 * c + k₂) = im)
    (hkmc : km + 2 * c = im) (himr : im + r = 2 * dX) (hi₂r : (2 * c + k₂) + r = j₁)
    (hsurj : Function.Surjective (S.pullbackClosed k₂))
    (y₁ : HZ k₁) (y₂ : HZ k₂) :
    PX.alg.cup i₁ (2 * c + k₂) im hi₁i₂
        (gysinPoincareAdjoint PX PZ hd S.pullbackClosed hk₁ hi₁j₁ y₁)
        (gysinPoincareAdjoint PX PZ hd S.pullbackClosed (by omega) hi₂j₂ y₂) =
      gysinPoincareAdjoint PX PZ hd S.pullbackClosed hkmc himr
        (PZ.alg.cup k₁ (2 * c + k₂) km hk₁i₂ y₁
          (PZ.alg.cup (2 * c) k₂ (2 * c + k₂) rfl
            (S.pullbackClosed (2 * c)
              (gysinPoincareAdjoint PX PZ hd S.pullbackClosed (zero_add (2 * c)) hij₀ PZ.alg.one))
            y₂)) := by
  rw [S.cup_gysinPoincareAdjoint PX PZ hPX hPZ hd hXalg hZalg
    hk₁ hi₁j₁ (by omega) hi₂j₂ hk₁i₂ hi₁i₂ hkmc himr hi₂r y₁ y₂,
    S.self_intersection_thom_module PX PZ hPX hPZ hd hXalg hZalg hij₀ hi₂j₂ hk₂r₀ hsurj y₂]

end SmoothPurityPair

/-! ### 2. Transverse & Excess Base Change, Multiplicative Cardinality, and Euler–Poincaré -/

/-- A **transverse Cartesian square** of smooth purity pairs of equal codimension `c` intertwines
ambient pullback `f^* : HX → HX'` and subvariety pullback `g^* : HZ → HZ'` with Gysin pushforward
`f^* ∘ i_* = i'_* ∘ g^*`. -/
structure TransverseCartesianSquare {ℓ n c : ℕ}
    {HZ HX HZloc HU Hstalk : ℕ → Type v}
    {HZ' HX' HZloc' HU' Hstalk' : ℕ → Type v}
    [∀ i, AddCommGroup (HZ i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZ i)]
    [∀ i, AddCommGroup (HX i)] [∀ i, Module (ZMod (ℓ ^ n)) (HX i)]
    [∀ i, AddCommGroup (HZloc i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZloc i)]
    [∀ i, AddCommGroup (HU i)] [∀ i, Module (ZMod (ℓ ^ n)) (HU i)]
    [∀ q, AddCommGroup (Hstalk q)] [∀ q, Module (ZMod (ℓ ^ n)) (Hstalk q)]
    [∀ i, AddCommGroup (HZ' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZ' i)]
    [∀ i, AddCommGroup (HX' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HX' i)]
    [∀ i, AddCommGroup (HZloc' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZloc' i)]
    [∀ i, AddCommGroup (HU' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HU' i)]
    [∀ q, AddCommGroup (Hstalk' q)] [∀ q, Module (ZMod (ℓ ^ n)) (Hstalk' q)]
    (S : SmoothPurityPair ℓ n c HZ HX HZloc HU Hstalk)
    (S' : SmoothPurityPair ℓ n c HZ' HX' HZloc' HU' Hstalk') : Type v where
  /-- Ambient pullback `f^* : H^i(X) →ₗ H^i(X')`. -/
  pullbackAmbient : ∀ i : ℕ, HX i →ₗ[ZMod (ℓ ^ n)] HX' i
  /-- Subvariety pullback `g^* : H^k(Z) →ₗ H^k(Z')`. -/
  pullbackSubvariety : ∀ k : ℕ, HZ k →ₗ[ZMod (ℓ ^ n)] HZ' k
  /-- Unitality `g^*(1_Z) = 1_{Z'}`. -/
  pullbackSubvariety_one : pullbackSubvariety 0 S.algZ.one = S'.algZ.one
  /-- Transverse base-change law `f^*(i_*(y)) = i'_*(g^*(y))`. -/
  base_change :
    ∀ {k i : ℕ} (h : k + 2 * c = i) (y : HZ k),
      pullbackAmbient i (S.gysinPurity h y) = S'.gysinPurity h (pullbackSubvariety k y)

namespace TransverseCartesianSquare

/-- **Transverse Fundamental-Class Pullback**: `f^*([Z]) = [Z']`. -/
theorem pullback_fundamentalClass {ℓ n c : ℕ}
    {HZ HX HZloc HU Hstalk : ℕ → Type v}
    {HZ' HX' HZloc' HU' Hstalk' : ℕ → Type v}
    [∀ i, AddCommGroup (HZ i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZ i)]
    [∀ i, AddCommGroup (HX i)] [∀ i, Module (ZMod (ℓ ^ n)) (HX i)]
    [∀ i, AddCommGroup (HZloc i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZloc i)]
    [∀ i, AddCommGroup (HU i)] [∀ i, Module (ZMod (ℓ ^ n)) (HU i)]
    [∀ q, AddCommGroup (Hstalk q)] [∀ q, Module (ZMod (ℓ ^ n)) (Hstalk q)]
    [∀ i, AddCommGroup (HZ' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZ' i)]
    [∀ i, AddCommGroup (HX' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HX' i)]
    [∀ i, AddCommGroup (HZloc' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZloc' i)]
    [∀ i, AddCommGroup (HU' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HU' i)]
    [∀ q, AddCommGroup (Hstalk' q)] [∀ q, Module (ZMod (ℓ ^ n)) (Hstalk' q)]
    {S : SmoothPurityPair ℓ n c HZ HX HZloc HU Hstalk}
    {S' : SmoothPurityPair ℓ n c HZ' HX' HZloc' HU' Hstalk'}
    (T : TransverseCartesianSquare S S') :
    T.pullbackAmbient (2 * c) S.fundamentalClass = S'.fundamentalClass := by
  rw [S.fundamentalClass_def, S'.fundamentalClass_def,
    T.base_change (zero_add (2 * c)) S.algZ.one, T.pullbackSubvariety_one]

end TransverseCartesianSquare

/-- Ground realization 1 for `TransverseCartesianSquare`: identity Cartesian square on any
`SmoothPurityPair`. -/
def idTransverseCartesianSquare {ℓ n c : ℕ}
    {HZ HX HZloc HU Hstalk : ℕ → Type v}
    [∀ i, AddCommGroup (HZ i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZ i)]
    [∀ i, AddCommGroup (HX i)] [∀ i, Module (ZMod (ℓ ^ n)) (HX i)]
    [∀ i, AddCommGroup (HZloc i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZloc i)]
    [∀ i, AddCommGroup (HU i)] [∀ i, Module (ZMod (ℓ ^ n)) (HU i)]
    [∀ q, AddCommGroup (Hstalk q)] [∀ q, Module (ZMod (ℓ ^ n)) (Hstalk q)]
    (S : SmoothPurityPair ℓ n c HZ HX HZloc HU Hstalk) :
    TransverseCartesianSquare S S where
  pullbackAmbient _ := LinearMap.id
  pullbackSubvariety _ := LinearMap.id
  pullbackSubvariety_one := rfl
  base_change _ _ := rfl

/-- Ground realization 2 for `TransverseCartesianSquare`: transverse hyperplane restriction from
`(ℙ^(d+2), ℙ^(d+1))` to `(ℙ^(d+1), ℙ^d)` (`c = 1`). -/
def hyperplaneSliceTransverseSquare (ℓ n d : ℕ) :
    TransverseCartesianSquare (hyperplanePurityPair ℓ n (d + 1)) (hyperplanePurityPair ℓ n d) where
  pullbackAmbient := (hyperplanePurityPair ℓ n (d + 1)).pullbackClosed
  pullbackSubvariety := (hyperplanePurityPair ℓ n d).pullbackClosed
  pullbackSubvariety_one := (hyperplanePurityPair ℓ n d).pullbackClosed_one
  base_change {k i} h y := by
    apply ProjCohomMod.ext
    change (if i % 2 = 0 ∧ i ≤ 2 * (d + 1) then y.coeff else 0) =
      (if k % 2 = 0 ∧ k ≤ 2 * d then y.coeff else 0)
    by_cases hk : k % 2 = 0 ∧ k ≤ 2 * d
    · have hi : i % 2 = 0 ∧ i ≤ 2 * (d + 1) := ⟨by omega, by omega⟩
      simp only [hk, hi, and_self, ite_true]
    · have hnoti : ¬ (i % 2 = 0 ∧ i ≤ 2 * (d + 1)) := by omega
      simp only [hk, hnoti, ite_false]

/-- An **excess Cartesian square** between smooth purity pairs of codimensions `c' ≤ c` carries an
excess normal bundle Euler class `excessEuler ∈ HZ' (2 * (c - c'))` governing `f^* ∘ i_* =
i'_* (excessEuler ⌣ g^*(-))` (Deligne, SGA 4½, *Cycle*, §2.3). -/
structure ExcessCartesianSquare {ℓ n c c' : ℕ}
    {HZ HX HZloc HU Hstalk : ℕ → Type v}
    {HZ' HX' HZloc' HU' Hstalk' : ℕ → Type v}
    [∀ i, AddCommGroup (HZ i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZ i)]
    [∀ i, AddCommGroup (HX i)] [∀ i, Module (ZMod (ℓ ^ n)) (HX i)]
    [∀ i, AddCommGroup (HZloc i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZloc i)]
    [∀ i, AddCommGroup (HU i)] [∀ i, Module (ZMod (ℓ ^ n)) (HU i)]
    [∀ q, AddCommGroup (Hstalk q)] [∀ q, Module (ZMod (ℓ ^ n)) (Hstalk q)]
    [∀ i, AddCommGroup (HZ' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZ' i)]
    [∀ i, AddCommGroup (HX' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HX' i)]
    [∀ i, AddCommGroup (HZloc' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZloc' i)]
    [∀ i, AddCommGroup (HU' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HU' i)]
    [∀ q, AddCommGroup (Hstalk' q)] [∀ q, Module (ZMod (ℓ ^ n)) (Hstalk' q)]
    (S : SmoothPurityPair ℓ n c HZ HX HZloc HU Hstalk)
    (S' : SmoothPurityPair ℓ n c' HZ' HX' HZloc' HU' Hstalk')
    (hle : c' ≤ c) : Type v where
  /-- Ambient pullback `f^* : H^i(X) →ₗ H^i(X')`. -/
  pullbackAmbient : ∀ i : ℕ, HX i →ₗ[ZMod (ℓ ^ n)] HX' i
  /-- Subvariety pullback `g^* : H^k(Z) →ₗ H^k(Z')`. -/
  pullbackSubvariety : ∀ k : ℕ, HZ k →ₗ[ZMod (ℓ ^ n)] HZ' k
  /-- Unitality `g^*(1_Z) = 1_{Z'}`. -/
  pullbackSubvariety_one : pullbackSubvariety 0 S.algZ.one = S'.algZ.one
  /-- Excess normal-bundle Euler class `e(E) ∈ H^(2(c - c'))(Z')`. -/
  excessEuler : HZ' (2 * (c - c'))
  /-- Excess intersection formula `f^*(i_*(y)) = i'_*(e(E) ⌣ g^*(y))`. -/
  excess_formula :
    ∀ {k m i : ℕ} (hm : 2 * (c - c') + k = m) (hi : k + 2 * c = i) (y : HZ k),
      pullbackAmbient i (S.gysinPurity hi y) =
        S'.gysinPurity (by omega : m + 2 * c' = i)
          (S'.algZ.cup (2 * (c - c')) k m hm excessEuler (pullbackSubvariety k y))

namespace ExcessCartesianSquare

/-- **Excess Fundamental-Class Formula**: `f^*([Z]) = i'_*(e(E))`. -/
theorem pullback_fundamentalClass_eq_euler {ℓ n c c' : ℕ}
    {HZ HX HZloc HU Hstalk : ℕ → Type v}
    {HZ' HX' HZloc' HU' Hstalk' : ℕ → Type v}
    [∀ i, AddCommGroup (HZ i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZ i)]
    [∀ i, AddCommGroup (HX i)] [∀ i, Module (ZMod (ℓ ^ n)) (HX i)]
    [∀ i, AddCommGroup (HZloc i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZloc i)]
    [∀ i, AddCommGroup (HU i)] [∀ i, Module (ZMod (ℓ ^ n)) (HU i)]
    [∀ q, AddCommGroup (Hstalk q)] [∀ q, Module (ZMod (ℓ ^ n)) (Hstalk q)]
    [∀ i, AddCommGroup (HZ' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZ' i)]
    [∀ i, AddCommGroup (HX' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HX' i)]
    [∀ i, AddCommGroup (HZloc' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZloc' i)]
    [∀ i, AddCommGroup (HU' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HU' i)]
    [∀ q, AddCommGroup (Hstalk' q)] [∀ q, Module (ZMod (ℓ ^ n)) (Hstalk' q)]
    {S : SmoothPurityPair ℓ n c HZ HX HZloc HU Hstalk}
    {S' : SmoothPurityPair ℓ n c' HZ' HX' HZloc' HU' Hstalk'}
    {hle : c' ≤ c}
    (E : ExcessCartesianSquare S S' hle) :
    E.pullbackAmbient (2 * c) S.fundamentalClass =
      S'.gysinPurity (by omega : 2 * (c - c') + 2 * c' = 2 * c) E.excessEuler := by
  rw [S.fundamentalClass_def,
    E.excess_formula (add_zero (2 * (c - c'))) (zero_add (2 * c)) S.algZ.one,
    E.pullbackSubvariety_one, S'.algZ.cup_one]

end ExcessCartesianSquare

/-- Helper evaluating `gysinPurity` on a cast unit cup product when the degree `q` vanishes. -/
theorem SmoothPurityPair.gysinPurity_cup_cast_one {ℓ n c : ℕ}
    {HZ' HX' HZloc' HU' Hstalk' : ℕ → Type v}
    [∀ i, AddCommGroup (HZ' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZ' i)]
    [∀ i, AddCommGroup (HX' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HX' i)]
    [∀ i, AddCommGroup (HZloc' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZloc' i)]
    [∀ i, AddCommGroup (HU' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HU' i)]
    [∀ q, AddCommGroup (Hstalk' q)] [∀ q, Module (ZMod (ℓ ^ n)) (Hstalk' q)]
    (S' : SmoothPurityPair ℓ n c HZ' HX' HZloc' HU' Hstalk')
    {q k m i : ℕ} (hq : q = 0) (hp : 0 = q) (hm : q + k = m)
    (hi : k + 2 * c = i) (him : m + 2 * c = i) (z : HZ' k) :
    S'.gysinPurity him (S'.algZ.cup q k m hm (cast (congrArg HZ' hp) S'.algZ.one) z) =
      S'.gysinPurity hi z := by
  subst hq
  have hmk : k = m := by omega
  subst hmk
  exact congrArg (S'.gysinPurity hi) (S'.algZ.one_cup k z)

/-- Ground realization 1 for `ExcessCartesianSquare`: every `TransverseCartesianSquare` (`c' = c`)
is an `ExcessCartesianSquare` with trivial excess bundle (`excessEuler = 1_{Z'}`). -/
def TransverseCartesianSquare.toExcessCartesianSquare {ℓ n c : ℕ}
    {HZ HX HZloc HU Hstalk : ℕ → Type v}
    {HZ' HX' HZloc' HU' Hstalk' : ℕ → Type v}
    [∀ i, AddCommGroup (HZ i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZ i)]
    [∀ i, AddCommGroup (HX i)] [∀ i, Module (ZMod (ℓ ^ n)) (HX i)]
    [∀ i, AddCommGroup (HZloc i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZloc i)]
    [∀ i, AddCommGroup (HU i)] [∀ i, Module (ZMod (ℓ ^ n)) (HU i)]
    [∀ q, AddCommGroup (Hstalk q)] [∀ q, Module (ZMod (ℓ ^ n)) (Hstalk q)]
    [∀ i, AddCommGroup (HZ' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZ' i)]
    [∀ i, AddCommGroup (HX' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HX' i)]
    [∀ i, AddCommGroup (HZloc' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZloc' i)]
    [∀ i, AddCommGroup (HU' i)] [∀ i, Module (ZMod (ℓ ^ n)) (HU' i)]
    [∀ q, AddCommGroup (Hstalk' q)] [∀ q, Module (ZMod (ℓ ^ n)) (Hstalk' q)]
    {S : SmoothPurityPair ℓ n c HZ HX HZloc HU Hstalk}
    {S' : SmoothPurityPair ℓ n c HZ' HX' HZloc' HU' Hstalk'}
    (T : TransverseCartesianSquare S S') :
    ExcessCartesianSquare S S' (le_refl c) where
  pullbackAmbient := T.pullbackAmbient
  pullbackSubvariety := T.pullbackSubvariety
  pullbackSubvariety_one := T.pullbackSubvariety_one
  excessEuler := cast (congrArg HZ' (by omega : 0 = 2 * (c - c))) S'.algZ.one
  excess_formula {k m i} hm hi y :=
    (T.base_change hi y).trans
      (S'.gysinPurity_cup_cast_one (by omega) (by omega) hm hi (by omega)
        (T.pullbackSubvariety k y)).symm

/-- Ground realization 2 for `ExcessCartesianSquare`: self-intersection square of a hyperplane
`ℙ^d ↪ ℙ^(d+1)` pulled back along itself (`(X', Z') = (ℙ^d, ℙ^d)`, `c' = 0 < c = 1`, with empty
open complement `HU' = 0` and nontrivial excess normal Euler class `h ∈ H^2(ℙ^d)` for `d ≥ 1`). -/
def hyperplaneSelfExcessSquare (ℓ n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ExcessCartesianSquare
      (hyperplanePurityPair ℓ n d)
      (clopenSummandPurityPair ℓ n (projectiveCupAlgebra (ZMod (ℓ ^ n)) d)
        (finiteEtaleCupAlgebra (ZMod (ℓ ^ n)) 0))
      (Nat.zero_le 1) where
  pullbackAmbient i :=
    (LinearMap.inl (ZMod (ℓ ^ n))
      (ProjCohomMod (ZMod (ℓ ^ n)) d i) (FiniteEtaleCohomMod (ZMod (ℓ ^ n)) 0 i)).comp
      ((hyperplanePurityPair ℓ n d).pullbackClosed i)
  pullbackSubvariety _ := LinearMap.id
  pullbackSubvariety_one := rfl
  excessEuler := projectiveHyperplaneClass (ZMod (ℓ ^ n)) hd
  excess_formula {k m i} hm hi y := by
    have hmi : m = i := by omega
    subst hmi
    apply Prod.ext
    · apply ProjCohomMod.ext
      change (if m % 2 = 0 ∧ m ≤ 2 * d then y.coeff else 0) =
        (if m % 2 = 0 ∧ m ≤ 2 * d then 1 * y.coeff else 0)
      simp only [one_mul]
    · rfl

/-- **Short-Exact Multiplicative Cardinality Law**: for any short exact sequence
`0 → A →[α] B →[β] C → 0` of `R`-modules (`Injective α`, `Surjective β`, `range α = ker β`),
`Nat.card B = Nat.card A * Nat.card C`. -/
theorem shortExact_card_mul {R : Type u} [CommRing R]
    {A B C : Type v} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (α : A →ₗ[R] B) (β : B →ₗ[R] C)
    (hα : Function.Injective α) (hβ : Function.Surjective β)
    (hexact : LinearMap.range α = LinearMap.ker β) :
    Nat.card B = Nat.card A * Nat.card C := by
  have hlag := AddSubgroup.card_ker_mul_card_of_surjective (f := β.toAddMonoidHom) hβ
  change Nat.card (LinearMap.ker β) * Nat.card C = Nat.card B at hlag
  have hrange : Nat.card A = Nat.card (LinearMap.range α) :=
    Nat.card_congr (LinearEquiv.ofInjective α hα).toEquiv
  have hker : Nat.card (LinearMap.range α) = Nat.card (LinearMap.ker β) :=
    congrArg (fun S : Submodule R B ↦ Nat.card S) hexact
  rw [← hlag, hrange, hker]

/-- **Euler–Poincaré Excision Additivity**: along any bounded Gysin localization sequence of
codimension `c`, the even degree shift `2 * c` preserves signs `(-1)^(k + 2c) = (-1)^k`, and for
degree-wise rank tuples `bX, bU, bZ : ℕ → ℤ` satisfying `bX i - bU i - bZ k = 0` on each Gysin
slice, the alternating Euler characteristic satisfies `χ(X) = χ(U) + χ(Z)`. -/
theorem excision_euler_characteristic_add (c N : ℕ) (bX bU bZ : ℕ → ℤ)
    (hvanZ : ∀ k : ℕ, N < k + 2 * c → bZ k = 0)
    (hvanXU : ∀ i : ℕ, i < 2 * c → bX i = bU i)
    (hslice : ∀ k : ℕ, k + 2 * c ≤ N → bX (k + 2 * c) = bU (k + 2 * c) + bZ k) :
    (∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * bX i) =
      (∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * bU i) +
        ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * bZ k := by
  have hdiff :
      (∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * bX i) -
        (∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * bU i) =
      ∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * (bX i - bU i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  suffices hgoal :
      (∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * (bX i - bU i)) =
        ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * bZ k by
    linarith
  by_cases hcN : 2 * c ≤ N + 1
  · have hsplit := Finset.sum_range_add
      (fun i ↦ (-1 : ℤ) ^ i * (bX i - bU i)) (2 * c) (N + 1 - 2 * c)
    rw [Nat.add_sub_of_le hcN] at hsplit
    rw [hsplit]
    have hlow : (∑ i ∈ Finset.range (2 * c), (-1 : ℤ) ^ i * (bX i - bU i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [hvanXU i hi, sub_self, mul_zero]
    rw [hlow, zero_add]
    have hsplitZ := Finset.sum_range_add
      (fun k ↦ (-1 : ℤ) ^ k * bZ k) (N + 1 - 2 * c) (2 * c)
    rw [Nat.sub_add_cancel hcN] at hsplitZ
    rw [hsplitZ]
    have hhighZ :
        (∑ x ∈ Finset.range (2 * c), (-1 : ℤ) ^ (N + 1 - 2 * c + x) * bZ (N + 1 - 2 * c + x)) =
          0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [hvanZ _ (by omega), mul_zero]
    rw [hhighZ, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hle : k + 2 * c ≤ N := by omega
    have hsign : (-1 : ℤ) ^ (2 * c + k) = (-1 : ℤ) ^ k := by
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hsign, Nat.add_comm (2 * c) k, hslice k hle]
    ring
  · have hlow : (∑ i ∈ Finset.range (N + 1), (-1 : ℤ) ^ i * (bX i - bU i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [hvanXU i (by omega), sub_self, mul_zero]
    have hZ0 : (∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * bZ k) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hvanZ k (by omega), mul_zero]
    rw [hlow, hZ0]

/-! ### 3. Three Geometric Ground Models and Singular-Locus Sharpness -/

/-- **Geometric Model 1 (`ℙ^d ↪ ℙ^(d+1) ↩ 𝔸^(d+1)`)**: Gysin pushforward on the hyperplane pair is
bijective in all positive degrees `i ≥ 2`, recovering acyclicity `Subsingleton (H^i(𝔸^(d+1)))` for
`i ≥ 1`, self-intersection `i^*([H]) = h_{ℙ^d}` for `d ≥ 1`, and top self-intersection trace
`tr_{ℙ^(d+1)}([H]^[d + 1]) = 1`. -/
theorem hyperplaneComplementAffineSpaceGysin (ℓ n d : ℕ) :
    (∀ {k i : ℕ} (hk : k + 2 * 1 = i),
      Function.Bijective ((hyperplanePurityPair ℓ n d).gysinPurity hk)) ∧
    (∀ i : ℕ, 1 ≤ i → Subsingleton (FiniteEtaleCohomMod (ZMod (ℓ ^ n)) 1 i)) ∧
    (∀ hd : 1 ≤ d,
      (hyperplanePurityPair ℓ n d).normalEulerClass =
        projectiveHyperplaneClass (ZMod (ℓ ^ n)) hd) ∧
    (projectiveTraceForm (ZMod (ℓ ^ n)) (d + 1)).trace
      ((projectiveCupAlgebra (ZMod (ℓ ^ n)) (d + 1)).cupPow
        (hyperplanePurityPair ℓ n d).fundamentalClass (d + 1)) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i hk
    refine ⟨?_, ?_⟩
    · intro y₁ y₂ h
      have hc := congrArg ProjCohomMod.coeff h
      exact ProjCohomMod.ext hc
    · intro x
      refine ⟨⟨x.coeff, fun hnot ↦ x.vanish fun hx ↦ hnot ⟨by omega, by omega⟩⟩,
        ProjCohomMod.ext rfl⟩
  · intro i hi
    exact ⟨fun u₁ u₂ ↦ FiniteEtaleCohomMod.ext
      ((u₁.vanish (by omega)).trans (u₂.vanish (by omega)).symm)⟩
  · intro hd
    apply ProjCohomMod.ext
    change (if 2 % 2 = 0 ∧ 2 ≤ 2 * d then (1 : ZMod (ℓ ^ n)) else 0) = 1
    have hcond : 2 % 2 = 0 ∧ 2 ≤ 2 * d := ⟨by decide, by omega⟩
    simp only [hcond, and_self, ite_true]
  · have hfund : (hyperplanePurityPair ℓ n d).fundamentalClass =
        projectiveHyperplaneClass (ZMod (ℓ ^ n)) (by omega : 1 ≤ d + 1) :=
      ProjCohomMod.ext rfl
    rw [hfund]
    exact coeff_cupPow_projectiveHyperplaneClass (ZMod (ℓ ^ n)) (by omega : 1 ≤ d + 1)
      (le_refl (d + 1))

/-- Cohomology carrier of the multiplicative group `𝔾_m = 𝔸^1 \ {0}` over `R`: equal to `R` in
degrees `0` and `1` and `0` in all degrees `i ≥ 2`. -/
structure GmCohomMod (R : Type u) [CommRing R] (i : ℕ) : Type u where
  /-- Scalar cohomology value in degrees `0, 1` (forced to `0` for `2 ≤ i`). -/
  val : R
  /-- Vanishing in all degrees `i ≥ 2`. -/
  vanish : 2 ≤ i → val = 0

namespace GmCohomMod

/-- Extensionality for `GmCohomMod`. -/
theorem ext {R : Type u} [CommRing R] {i : ℕ} {x y : GmCohomMod R i} (h : x.val = y.val) :
    x = y := by
  cases x
  cases y
  congr

/-- Scoped `AddCommGroup` on `GmCohomMod`. -/
scoped instance instAddCommGroup (R : Type u) [CommRing R] (i : ℕ) :
    AddCommGroup (GmCohomMod R i) where
  zero := ⟨0, fun _ ↦ rfl⟩
  add x y := ⟨x.val + y.val, fun h ↦ by rw [x.vanish h, y.vanish h, add_zero]⟩
  neg x := ⟨-x.val, fun h ↦ by rw [x.vanish h, neg_zero]⟩
  sub x y := ⟨x.val - y.val, fun h ↦ by rw [x.vanish h, y.vanish h, sub_zero]⟩
  nsmul k x := ⟨k • x.val, fun h ↦ by rw [x.vanish h, smul_zero]⟩
  zsmul k x := ⟨k • x.val, fun h ↦ by rw [x.vanish h, smul_zero]⟩
  add_assoc x y z := ext (add_assoc x.val y.val z.val)
  zero_add x := ext (zero_add x.val)
  add_zero x := ext (add_zero x.val)
  nsmul_zero x := ext (zero_nsmul x.val)
  nsmul_succ k x := ext (succ_nsmul x.val k)
  zsmul_zero' x := ext (zero_zsmul x.val)
  zsmul_succ' k x := ext (SubNegMonoid.zsmul_succ' k x.val)
  zsmul_neg' k x := ext (SubNegMonoid.zsmul_neg' k x.val)
  neg_add_cancel x := ext (neg_add_cancel x.val)
  add_comm x y := ext (add_comm x.val y.val)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.val y.val)

/-- Scoped `Module R` on `GmCohomMod`. -/
scoped instance instModule (R : Type u) [CommRing R] (i : ℕ) :
    Module R (GmCohomMod R i) where
  smul a x := ⟨a * x.val, fun h ↦ by rw [x.vanish h, mul_zero]⟩
  one_smul x := ext (one_mul x.val)
  mul_smul a b x := ext (mul_assoc a b x.val)
  smul_zero a := ext (mul_zero a)
  smul_add a x y := ext (mul_add a x.val y.val)
  add_smul a b x := ext (right_distrib a b x.val)
  zero_smul x := ext (zero_mul x.val)

end GmCohomMod

open scoped GmCohomMod

/-- **Geometric Model 2 (`{0} ↪ 𝔸^1 ↩ 𝔾_m`, `c = 1`)**: `SmoothPurityPair` for the origin inside
the affine line `𝔸^1` with complement `𝔾_m = 𝔸^1 \ {0}`. -/
def puncturedAffineLineGmGysin (ℓ n : ℕ) :
    SmoothPurityPair ℓ n 1
      (FiniteEtaleCohomMod (ZMod (ℓ ^ n)) 1)
      (FiniteEtaleCohomMod (ZMod (ℓ ^ n)) 1)
      (HyperplaneLocalMod (ZMod (ℓ ^ n)) 0)
      (GmCohomMod (ZMod (ℓ ^ n)))
      (PureDegreeStalk ℓ n 2 (-1)) where
  algX := finiteEtaleCupAlgebra (ZMod (ℓ ^ n)) 1
  algZ := finiteEtaleCupAlgebra (ZMod (ℓ ^ n)) 1
  pullbackClosed _ := LinearMap.id
  pullbackClosed_one := rfl
  pullbackClosed_cup _ _ _ := rfl
  supportComplex :=
    { forgetSupport := fun _ ↦ 0
      restrictOpen := fun i ↦
        { toFun := fun x ↦ ⟨if i = 0 then x.vec 0 else 0, fun hi ↦ by
            have hi0 : i ≠ 0 := by omega
            simp only [hi0, ite_false]⟩
          map_add' := fun x₁ x₂ ↦ by
            apply GmCohomMod.ext
            change (if i = 0 then x₁.vec 0 + x₂.vec 0 else 0) =
              (if i = 0 then x₁.vec 0 else 0) + (if i = 0 then x₂.vec 0 else 0)
            split_ifs
            · rfl
            · exact (add_zero 0).symm
          map_smul' := fun a x ↦ by
            apply GmCohomMod.ext
            change (if i = 0 then a * x.vec 0 else 0) =
              a * (if i = 0 then x.vec 0 else 0)
            split_ifs
            · rfl
            · exact (mul_zero a).symm }
      excisionConnecting := fun i ↦
        { toFun := fun u ↦ ⟨if i = 1 then u.val else 0, fun hnot ↦ by
            have hi1 : i ≠ 1 := by omega
            simp only [hi1, ite_false]⟩
          map_add' := fun u₁ u₂ ↦ by
            apply HyperplaneLocalMod.ext
            change (if i = 1 then u₁.val + u₂.val else 0) =
              (if i = 1 then u₁.val else 0) + (if i = 1 then u₂.val else 0)
            split_ifs
            · rfl
            · exact (add_zero 0).symm
          map_smul' := fun a u ↦ by
            apply HyperplaneLocalMod.ext
            change (if i = 1 then a * u.val else 0) = a * (if i = 1 then u.val else 0)
            split_ifs
            · rfl
            · exact (mul_zero a).symm }
      injective_forget_zero := fun z₁ z₂ _ ↦
        HyperplaneLocalMod.ext ((z₁.vanish (by omega)).trans (z₂.vanish (by omega)).symm)
      exact_ambient := fun i ↦ by
        rw [LinearMap.range_zero]
        ext x
        simp only [Submodule.mem_bot, LinearMap.mem_ker]
        constructor
        · rintro rfl
          exact map_zero _
        · intro hx
          by_cases hi0 : i = 0
          · subst hi0
            apply FiniteEtaleCohomMod.ext
            ext s
            rw [Fin.eq_zero s]
            have hv : (if (0 : ℕ) = 0 then x.vec 0 else 0) = 0 :=
              congrArg GmCohomMod.val hx
            exact (by simpa only [ite_true] using hv : x.vec 0 = 0)
          · exact FiniteEtaleCohomMod.ext (x.vanish hi0)
      exact_open := fun i ↦ by
        ext u
        simp only [LinearMap.mem_range, LinearMap.mem_ker]
        constructor
        · rintro ⟨x, rfl⟩
          apply HyperplaneLocalMod.ext
          change (if i = 1 then (if i = 0 then x.vec 0 else 0) else 0) = 0
          by_cases hi1 : i = 1
          · subst hi1
            simp only [ite_true, show (1 : ℕ) ≠ 0 by decide, ite_false]
          · simp only [hi1, ite_false]
        · intro hu
          by_cases hi0 : i = 0
          · subst hi0
            refine ⟨⟨fun _ ↦ u.val, fun h ↦ False.elim (h rfl)⟩, GmCohomMod.ext rfl⟩
          · by_cases hi1 : i = 1
            · subst hi1
              have hv : u.val = 0 := by
                have hc : (if (1 : ℕ) = 1 then u.val else 0) = 0 :=
                  congrArg HyperplaneLocalMod.coeff hu
                simpa only [ite_true] using hc
              exact ⟨0, GmCohomMod.ext (by
                change (if (1 : ℕ) = 0 then (0 : ZMod (ℓ ^ n)) else 0) = u.val
                simp only [ite_self, hv])⟩
            · refine ⟨0, GmCohomMod.ext ?_⟩
              change (if i = 0 then (0 : ZMod (ℓ ^ n)) else 0) = u.val
              simp only [ite_self, u.vanish (by omega)]
      exact_local := fun i ↦ by
        rw [LinearMap.ker_zero]
        ext z
        simp only [Submodule.mem_top, iff_true, LinearMap.mem_range]
        by_cases hi1 : i = 1
        · subst hi1
          exact ⟨⟨z.coeff, fun h ↦ False.elim (by omega)⟩, HyperplaneLocalMod.ext rfl⟩
        · refine ⟨0, HyperplaneLocalMod.ext ?_⟩
          have hz : z.coeff = 0 := z.vanish (by omega)
          change (if i = 1 then (0 : ZMod (ℓ ^ n)) else 0) = z.coeff
          rw [hz]
          simp only [ite_self] }
  purityStalk_vanish q hq := ⟨fun x y ↦ PureDegreeStalk.ext
    ((x.vanish hq).trans (y.vanish hq).symm)⟩
  purityStalkEquiv := PureDegreeStalk.atDegEquiv ℓ n 2 (-1)
  local_vanish_below i hi := ⟨fun x y ↦ HyperplaneLocalMod.ext
    ((x.vanish (by omega)).trans (y.vanish (by omega)).symm)⟩
  purityEquiv k i h :=
    { toFun := fun y ↦ ⟨if k = 0 then y.vec 0 else 0, fun hnot ↦ by
        have hk0 : k ≠ 0 := by omega
        simp only [hk0, ite_false]⟩
      map_add' := fun y₁ y₂ ↦ by
        apply HyperplaneLocalMod.ext
        change (if k = 0 then y₁.vec 0 + y₂.vec 0 else 0) =
          (if k = 0 then y₁.vec 0 else 0) + (if k = 0 then y₂.vec 0 else 0)
        split_ifs
        · rfl
        · exact (add_zero 0).symm
      map_smul' := fun a y ↦ by
        apply HyperplaneLocalMod.ext
        change (if k = 0 then a * y.vec 0 else 0) = a * (if k = 0 then y.vec 0 else 0)
        split_ifs
        · rfl
        · exact (mul_zero a).symm
      invFun := fun z ↦ ⟨fun _ ↦ if k = 0 then z.coeff else 0, fun hk0 ↦ by
        ext _
        simp only [hk0, ite_false]
        rfl⟩
      left_inv := fun y ↦ by
        apply FiniteEtaleCohomMod.ext
        by_cases hk0 : k = 0
        · subst hk0
          ext ⟨s, hs⟩
          have hs0 : s = 0 := by omega
          subst hs0
          rfl
        · rw [y.vanish hk0]
          ext _
          simp only [hk0, ite_false]
          rfl
      right_inv := fun z ↦ by
        apply HyperplaneLocalMod.ext
        by_cases hk0 : k = 0
        · subst hk0
          rfl
        · have hz : z.coeff = 0 := z.vanish (by omega)
          change (if k = 0 then (if k = 0 then z.coeff else 0) else 0) = z.coeff
          simp only [hk0, ite_false, hz] }

/-- General Gysin residue isomorphism for any codimension-`1` smooth purity pair whose ambient
cohomology vanishes in degrees `1` and `2`: `∂_{1,0} : H^1(U) ≃ₗ H^0(Z)` (derived purely from
`exact_at_open` and `exact_at_closed`). -/
def gysinResidueEquivOfAmbientAcyclic {ℓ n : ℕ}
    {HZ HX HZloc HU Hstalk : ℕ → Type v}
    [∀ i, AddCommGroup (HZ i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZ i)]
    [∀ i, AddCommGroup (HX i)] [∀ i, Module (ZMod (ℓ ^ n)) (HX i)]
    [∀ i, AddCommGroup (HZloc i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZloc i)]
    [∀ i, AddCommGroup (HU i)] [∀ i, Module (ZMod (ℓ ^ n)) (HU i)]
    [∀ q, AddCommGroup (Hstalk q)] [∀ q, Module (ZMod (ℓ ^ n)) (Hstalk q)]
    (S : SmoothPurityPair ℓ n 1 HZ HX HZloc HU Hstalk)
    (h1 : Subsingleton (HX 1)) (h2 : Subsingleton (HX 2)) :
    HU 1 ≃ₗ[ZMod (ℓ ^ n)] HZ 0 :=
  LinearEquiv.ofBijective (S.gysinResidue (by omega : 0 + 2 * 1 = 1 + 1))
    ⟨by
      rw [← LinearMap.ker_eq_bot, ← S.exact_at_open (by omega), Submodule.eq_bot_iff]
      rintro u ⟨x, rfl⟩
      rw [h1.elim x 0, map_zero],
     by
      rw [← LinearMap.range_eq_top, S.exact_at_closed (by omega), LinearMap.ker_eq_top]
      ext y
      exact h2.elim _ 0⟩

/-- **Punctured Affine Line Gysin Residue Isomorphism**:
`∂_{1,0} : H^1(𝔾_m, Λ_n(1)) ≃ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n)`. -/
def puncturedAffineLineResidueEquiv (ℓ n : ℕ) :
    GmCohomMod (ZMod (ℓ ^ n)) 1 ≃ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n) :=
  (gysinResidueEquivOfAmbientAcyclic (puncturedAffineLineGmGysin ℓ n)
    ⟨fun x y ↦ FiniteEtaleCohomMod.ext ((x.vanish (by decide)).trans (y.vanish (by decide)).symm)⟩
    ⟨fun x y ↦ FiniteEtaleCohomMod.ext
      ((x.vanish (by decide)).trans (y.vanish (by decide)).symm)⟩).trans
    (pointTraceForm (ZMod (ℓ ^ n))).traceEquiv

/-- Ground realization 3 for `TransverseCartesianSquare`: identity Cartesian square on the
punctured affine line pair `puncturedAffineLineGmGysin ℓ n`. -/
def puncturedAffineLineIdTransverseSquare (ℓ n : ℕ) :
    TransverseCartesianSquare (puncturedAffineLineGmGysin ℓ n) (puncturedAffineLineGmGysin ℓ n) :=
  idTransverseCartesianSquare (puncturedAffineLineGmGysin ℓ n)

/-- Ground realization 3 for `ExcessCartesianSquare`: transverse hyperplane slice square viewed as
a zero-excess `ExcessCartesianSquare` (`c' = c = 1`). -/
def hyperplaneSliceExcessSquare (ℓ n d : ℕ) :
    ExcessCartesianSquare (hyperplanePurityPair ℓ n (d + 1)) (hyperplanePurityPair ℓ n d)
      (le_refl 1) :=
  (hyperplaneSliceTransverseSquare ℓ n d).toExcessCartesianSquare

/-! ### 4. Geometric Model 3: Punctured Smooth Projective Curve `C \ {P₁, …, P_m}` -/

/-- Cohomology carrier of a smooth projective curve `C` of genus `g` punctured at `m ≥ 1` distinct
points: `H^0 = R`, `H^1 = ((Fin g → R) × (Fin g → R)) × {v : Fin m → R // ∑ r, v r = 0}`, and
`H^i = 0` for `i ≥ 2`. -/
structure PuncturedCurveCohomMod (R : Type u) [CommRing R] (g m i : ℕ) : Type u where
  /-- Degree-`0` constant-function component (`0` when `i ≠ 0`). -/
  c0 : R
  /-- Smooth ambient `H^1(C)` `A`-cycle component (`0` when `i ≠ 1`). -/
  a1 : Fin g → R
  /-- Smooth ambient `H^1(C)` `B`-cycle component (`0` when `i ≠ 1`). -/
  b1 : Fin g → R
  /-- Local Gysin residue tuple at the `m` punctures (`0` when `i ≠ 1`). -/
  res1 : Fin m → R
  /-- Global residue-sum relation `∑ r, res1 r = 0` in `H^1(C \ D)`. -/
  sum_res_eq_zero : ∑ r : Fin m, res1 r = 0
  /-- Concentration guard in degree `0`. -/
  vanish0 : i ≠ 0 → c0 = 0
  /-- Concentration guard on `a1` in degree `1`. -/
  vanish1a : i ≠ 1 → a1 = 0
  /-- Concentration guard on `b1` in degree `1`. -/
  vanish1b : i ≠ 1 → b1 = 0
  /-- Concentration guard on `res1` in degree `1`. -/
  vanish1r : i ≠ 1 → res1 = 0

namespace PuncturedCurveCohomMod

/-- Extensionality for `PuncturedCurveCohomMod`. -/
theorem ext {R : Type u} [CommRing R] {g m i : ℕ} {x y : PuncturedCurveCohomMod R g m i}
    (h0 : x.c0 = y.c0) (ha : x.a1 = y.a1) (hb : x.b1 = y.b1) (hr : x.res1 = y.res1) :
    x = y := by
  cases x
  cases y
  congr

/-- Scoped `AddCommGroup` on `PuncturedCurveCohomMod`. -/
scoped instance instAddCommGroup (R : Type u) [CommRing R] (g m i : ℕ) :
    AddCommGroup (PuncturedCurveCohomMod R g m i) where
  zero := ⟨0, 0, 0, 0, Finset.sum_const_zero, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  add x y := ⟨x.c0 + y.c0, x.a1 + y.a1, x.b1 + y.b1, x.res1 + y.res1,
    by
      change (∑ r : Fin m, (x.res1 r + y.res1 r)) = 0
      rw [Finset.sum_add_distrib, x.sum_res_eq_zero, y.sum_res_eq_zero, add_zero],
    fun h ↦ by rw [x.vanish0 h, y.vanish0 h, add_zero],
    fun h ↦ by rw [x.vanish1a h, y.vanish1a h, add_zero],
    fun h ↦ by rw [x.vanish1b h, y.vanish1b h, add_zero],
    fun h ↦ by rw [x.vanish1r h, y.vanish1r h, add_zero]⟩
  neg x := ⟨-x.c0, -x.a1, -x.b1, -x.res1,
    by
      change (∑ r : Fin m, -x.res1 r) = 0
      rw [Finset.sum_neg_distrib, x.sum_res_eq_zero, neg_zero],
    fun h ↦ by rw [x.vanish0 h, neg_zero],
    fun h ↦ by rw [x.vanish1a h, neg_zero],
    fun h ↦ by rw [x.vanish1b h, neg_zero],
    fun h ↦ by rw [x.vanish1r h, neg_zero]⟩
  sub x y := ⟨x.c0 - y.c0, x.a1 - y.a1, x.b1 - y.b1, x.res1 - y.res1,
    by
      change (∑ r : Fin m, (x.res1 r - y.res1 r)) = 0
      rw [Finset.sum_sub_distrib, x.sum_res_eq_zero, y.sum_res_eq_zero, sub_zero],
    fun h ↦ by rw [x.vanish0 h, y.vanish0 h, sub_zero],
    fun h ↦ by rw [x.vanish1a h, y.vanish1a h, sub_zero],
    fun h ↦ by rw [x.vanish1b h, y.vanish1b h, sub_zero],
    fun h ↦ by rw [x.vanish1r h, y.vanish1r h, sub_zero]⟩
  nsmul k x := ⟨k • x.c0, k • x.a1, k • x.b1, k • x.res1,
    by
      change (∑ r : Fin m, k • x.res1 r) = 0
      rw [← Finset.smul_sum, x.sum_res_eq_zero, smul_zero],
    fun h ↦ by rw [x.vanish0 h, smul_zero],
    fun h ↦ by rw [x.vanish1a h, smul_zero],
    fun h ↦ by rw [x.vanish1b h, smul_zero],
    fun h ↦ by rw [x.vanish1r h, smul_zero]⟩
  zsmul k x := ⟨k • x.c0, k • x.a1, k • x.b1, k • x.res1,
    by
      change (∑ r : Fin m, k • x.res1 r) = 0
      rw [← Finset.smul_sum, x.sum_res_eq_zero, smul_zero],
    fun h ↦ by rw [x.vanish0 h, smul_zero],
    fun h ↦ by rw [x.vanish1a h, smul_zero],
    fun h ↦ by rw [x.vanish1b h, smul_zero],
    fun h ↦ by rw [x.vanish1r h, smul_zero]⟩
  add_assoc x y z := ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero x := ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  nsmul_zero x := ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ k x := ext (succ_nsmul _ k) (succ_nsmul _ k) (succ_nsmul _ k) (succ_nsmul _ k)
  zsmul_zero' x := ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' k x := ext (SubNegMonoid.zsmul_succ' k _) (SubNegMonoid.zsmul_succ' k _)
    (SubNegMonoid.zsmul_succ' k _) (SubNegMonoid.zsmul_succ' k _)
  zsmul_neg' k x := ext (SubNegMonoid.zsmul_neg' k _) (SubNegMonoid.zsmul_neg' k _)
    (SubNegMonoid.zsmul_neg' k _) (SubNegMonoid.zsmul_neg' k _)
  neg_add_cancel x := ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _)
  add_comm x y := ext (add_comm _ _) (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg x y := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _)

/-- Scoped `Module R` on `PuncturedCurveCohomMod`. -/
scoped instance instModule (R : Type u) [CommRing R] (g m i : ℕ) :
    Module R (PuncturedCurveCohomMod R g m i) where
  smul a x := ⟨a * x.c0, a • x.a1, a • x.b1, a • x.res1,
    by
      change (∑ r : Fin m, a * x.res1 r) = 0
      rw [← Finset.mul_sum, x.sum_res_eq_zero, mul_zero],
    fun h ↦ by rw [x.vanish0 h, mul_zero],
    fun h ↦ by rw [x.vanish1a h, smul_zero],
    fun h ↦ by rw [x.vanish1b h, smul_zero],
    fun h ↦ by rw [x.vanish1r h, smul_zero]⟩
  one_smul x := ext (one_mul _) (one_smul R _) (one_smul R _) (one_smul R _)
  mul_smul a b x := ext (mul_assoc _ _ _) (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero a := ext (mul_zero a) (smul_zero a) (smul_zero a) (smul_zero a)
  smul_add a x y := ext (mul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
  add_smul a b x := ext (right_distrib _ _ _) (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
  zero_smul x := ext (zero_mul _) (zero_smul R _) (zero_smul R _) (zero_smul R _)

end PuncturedCurveCohomMod

open scoped PuncturedCurveCohomMod

/-- Local cohomology carrier `H^i_D(C, R)` of `m` closed points on a smooth curve: equal to
`Fin m → R` in degree `2` and `0` in all degrees `i ≠ 2`. -/
structure DivisorLocalMod (R : Type u) [CommRing R] (m i : ℕ) : Type u where
  /-- Tuple of local classes at the `m` points (`0` when `i ≠ 2`). -/
  vec : Fin m → R
  /-- Concentration in cohomological degree `2 = 2 * c`. -/
  vanish : i ≠ 2 → vec = 0

namespace DivisorLocalMod

/-- Extensionality for `DivisorLocalMod`. -/
theorem ext {R : Type u} [CommRing R] {m i : ℕ} {x y : DivisorLocalMod R m i}
    (h : x.vec = y.vec) : x = y := by
  cases x
  cases y
  congr

/-- Scoped `AddCommGroup` on `DivisorLocalMod`. -/
scoped instance instAddCommGroup (R : Type u) [CommRing R] (m i : ℕ) :
    AddCommGroup (DivisorLocalMod R m i) where
  zero := ⟨0, fun _ ↦ rfl⟩
  add x y := ⟨x.vec + y.vec, fun h ↦ by rw [x.vanish h, y.vanish h, add_zero]⟩
  neg x := ⟨-x.vec, fun h ↦ by rw [x.vanish h, neg_zero]⟩
  sub x y := ⟨x.vec - y.vec, fun h ↦ by rw [x.vanish h, y.vanish h, sub_zero]⟩
  nsmul k x := ⟨k • x.vec, fun h ↦ by rw [x.vanish h, smul_zero]⟩
  zsmul k x := ⟨k • x.vec, fun h ↦ by rw [x.vanish h, smul_zero]⟩
  add_assoc x y z := ext (add_assoc x.vec y.vec z.vec)
  zero_add x := ext (zero_add x.vec)
  add_zero x := ext (add_zero x.vec)
  nsmul_zero x := ext (zero_nsmul x.vec)
  nsmul_succ k x := ext (succ_nsmul x.vec k)
  zsmul_zero' x := ext (zero_zsmul x.vec)
  zsmul_succ' k x := ext (SubNegMonoid.zsmul_succ' k x.vec)
  zsmul_neg' k x := ext (SubNegMonoid.zsmul_neg' k x.vec)
  neg_add_cancel x := ext (neg_add_cancel x.vec)
  add_comm x y := ext (add_comm x.vec y.vec)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.vec y.vec)

/-- Scoped `Module R` on `DivisorLocalMod`. -/
scoped instance instModule (R : Type u) [CommRing R] (m i : ℕ) :
    Module R (DivisorLocalMod R m i) where
  smul a x := ⟨a • x.vec, fun h ↦ by rw [x.vanish h, smul_zero]⟩
  one_smul x := ext (one_smul R x.vec)
  mul_smul a b x := ext (mul_smul a b x.vec)
  smul_zero a := ext (smul_zero a)
  smul_add a x y := ext (smul_add a x.vec y.vec)
  add_smul a b x := ext (add_smul a b x.vec)
  zero_smul x := ext (zero_smul R x.vec)

end DivisorLocalMod

open scoped DivisorLocalMod

/-- Summation over `Fin m` of a single-point indicator vector `Pi.single p₀ c` equals `c`. -/
theorem sum_pi_single_univ {R : Type*} [AddCommMonoid R] {m : ℕ}
    (p₀ : Fin m) (c : R) :
    (∑ r : Fin m, Pi.single p₀ c r) = c := by
  rw [Fintype.sum_eq_single p₀ (fun _ hr ↦ by rw [Pi.single_eq_of_ne hr])]
  rw [Pi.single_eq_same]

/-- **Geometric Model 3 (`D = {P₁, …, P_m} ↪ C ↩ C \ D`, `1 ≤ m`)**: `SmoothPurityPair` of a
smooth projective curve `C` of genus `g` punctured at `m ≥ 1` distinct points. -/
def smoothCurvePuncturedDivisorGysin (ℓ n g m : ℕ) (hm : 1 ≤ m) :
    SmoothPurityPair ℓ n 1
      (FiniteEtaleCohomMod (ZMod (ℓ ^ n)) m)
      (CurveCohomMod (ZMod (ℓ ^ n)) g)
      (DivisorLocalMod (ZMod (ℓ ^ n)) m)
      (PuncturedCurveCohomMod (ZMod (ℓ ^ n)) g m)
      (PureDegreeStalk ℓ n 2 (-1)) where
  algX := smoothCurveCupAlgebra (ZMod (ℓ ^ n)) g
  algZ := finiteEtaleCupAlgebra (ZMod (ℓ ^ n)) m
  pullbackClosed j :=
    { toFun := fun x ↦ ⟨fun _ ↦ if j = 0 then x.c0 else 0, fun hj ↦ by
        ext _
        simp only [hj, ite_false]
        rfl⟩
      map_add' := fun x₁ x₂ ↦ by
        apply FiniteEtaleCohomMod.ext
        ext _
        change (if j = 0 then x₁.c0 + x₂.c0 else 0) =
          (if j = 0 then x₁.c0 else 0) + (if j = 0 then x₂.c0 else 0)
        split_ifs
        · rfl
        · exact (add_zero 0).symm
      map_smul' := fun a x ↦ by
        apply FiniteEtaleCohomMod.ext
        ext _
        change (if j = 0 then a * x.c0 else 0) = a * (if j = 0 then x.c0 else 0)
        split_ifs
        · rfl
        · exact (mul_zero a).symm }
  pullbackClosed_one := FiniteEtaleCohomMod.ext rfl
  pullbackClosed_cup {i j k} h x₁ x₂ := by
    apply FiniteEtaleCohomMod.ext
    ext _
    change (if k = 0 then (if k = 0 then x₁.c0 * x₂.c0 else 0) else 0) =
      (if i = 0 then x₁.c0 else 0) * (if j = 0 then x₂.c0 else 0)
    by_cases hk0 : k = 0
    · have hi0 : i = 0 := by omega
      have hj0 : j = 0 := by omega
      simp only [hk0, hi0, hj0, ite_true]
    · rcases (show i ≠ 0 ∨ j ≠ 0 by omega) with hi | hj
      · simp only [hk0, hi, ite_false, zero_mul]
      · simp only [hk0, hj, ite_false, mul_zero]
  supportComplex :=
    { forgetSupport := fun i ↦
        { toFun := fun z ↦
            ⟨0, 0, 0, if i = 2 then ∑ r : Fin m, z.vec r else 0,
              fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun h2 ↦ by simp only [h2, ite_false]⟩
          map_add' := fun z₁ z₂ ↦ by
            refine CurveCohomMod.ext (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm ?_
            change (if i = 2 then ∑ r : Fin m, (z₁.vec r + z₂.vec r) else 0) =
              (if i = 2 then ∑ r : Fin m, z₁.vec r else 0) +
                (if i = 2 then ∑ r : Fin m, z₂.vec r else 0)
            split_ifs
            · exact Finset.sum_add_distrib
            · exact (add_zero 0).symm
          map_smul' := fun a z ↦ by
            refine CurveCohomMod.ext (mul_zero a).symm (smul_zero a).symm (smul_zero a).symm ?_
            change (if i = 2 then ∑ r : Fin m, a * z.vec r else 0) =
              a * (if i = 2 then ∑ r : Fin m, z.vec r else 0)
            split_ifs
            · exact (Finset.mul_sum Finset.univ (fun r ↦ z.vec r) a).symm
            · exact (mul_zero a).symm }
      restrictOpen := fun i ↦
        { toFun := fun x ↦
            ⟨x.c0, x.a1, x.b1, 0, Finset.sum_const_zero,
              x.vanish0, x.vanish1a, x.vanish1b, fun _ ↦ rfl⟩
          map_add' := fun _ _ ↦ PuncturedCurveCohomMod.ext rfl rfl rfl (add_zero 0).symm
          map_smul' := fun a _ ↦ PuncturedCurveCohomMod.ext rfl rfl rfl (smul_zero a).symm }
      excisionConnecting := fun i ↦
        { toFun := fun u ↦
            ⟨if i = 1 then u.res1 else 0, fun hi1 ↦ by
              have hnot : i ≠ 1 := by omega
              simp only [hnot, ite_false]⟩
          map_add' := fun u₁ u₂ ↦ by
            apply DivisorLocalMod.ext
            change (if i = 1 then u₁.res1 + u₂.res1 else 0) =
              (if i = 1 then u₁.res1 else 0) + (if i = 1 then u₂.res1 else 0)
            split_ifs
            · rfl
            · exact (add_zero 0).symm
          map_smul' := fun a u ↦ by
            apply DivisorLocalMod.ext
            change (if i = 1 then a • u.res1 else 0) = a • (if i = 1 then u.res1 else 0)
            split_ifs
            · rfl
            · exact (smul_zero a).symm }
      injective_forget_zero := fun z₁ z₂ _ ↦
        DivisorLocalMod.ext ((z₁.vanish (by decide)).trans (z₂.vanish (by decide)).symm)
      exact_ambient := fun i ↦ by
        ext x
        simp only [LinearMap.mem_range, LinearMap.mem_ker]
        constructor
        · rintro ⟨z, rfl⟩
          exact PuncturedCurveCohomMod.ext rfl rfl rfl rfl
        · intro hx
          have hc0 : x.c0 = 0 := congrArg PuncturedCurveCohomMod.c0 hx
          have ha1 : x.a1 = 0 := congrArg PuncturedCurveCohomMod.a1 hx
          have hb1 : x.b1 = 0 := congrArg PuncturedCurveCohomMod.b1 hx
          by_cases hi2 : i = 2
          · subst hi2
            classical
            let p₀ : Fin m := ⟨0, hm⟩
            refine ⟨⟨Pi.single p₀ x.c2, fun h ↦ False.elim (h rfl)⟩, ?_⟩
            refine CurveCohomMod.ext hc0.symm ha1.symm hb1.symm ?_
            change (if (2 : ℕ) = 2 then ∑ r : Fin m, Pi.single p₀ x.c2 r else 0) = x.c2
            simp only [ite_true]
            exact sum_pi_single_univ p₀ x.c2
          · refine ⟨0, ?_⟩
            rw [map_zero]
            exact CurveCohomMod.ext hc0.symm ha1.symm hb1.symm (x.vanish2 hi2).symm
      exact_open := fun i ↦ by
        ext u
        simp only [LinearMap.mem_range, LinearMap.mem_ker]
        constructor
        · rintro ⟨x, rfl⟩
          apply DivisorLocalMod.ext
          change (if i = 1 then (0 : Fin m → ZMod (ℓ ^ n)) else 0) = 0
          simp only [ite_self]
        · intro hu
          have hres0 : u.res1 = 0 := by
            by_cases hi1 : i = 1
            · subst hi1
              have hv : (if (1 : ℕ) = 1 then u.res1 else 0) = 0 :=
                congrArg DivisorLocalMod.vec hu
              simpa only [ite_true] using hv
            · exact u.vanish1r hi1
          refine ⟨⟨u.c0, u.a1, u.b1, 0, u.vanish0, u.vanish1a, u.vanish1b, fun _ ↦ rfl⟩,
            PuncturedCurveCohomMod.ext rfl rfl rfl hres0.symm⟩
      exact_local := fun i ↦ by
        ext z
        simp only [LinearMap.mem_range, LinearMap.mem_ker]
        constructor
        · rintro ⟨u, rfl⟩
          refine CurveCohomMod.ext rfl rfl rfl ?_
          change (if i + 1 = 2 then ∑ r : Fin m, (if i = 1 then u.res1 else 0) r else 0) = 0
          by_cases hi1 : i = 1
          · subst hi1
            simp only [ite_true, u.sum_res_eq_zero]
          · have hnot2 : i + 1 ≠ 2 := by omega
            simp only [hnot2, ite_false]
        · intro hz
          by_cases hi1 : i = 1
          · subst hi1
            have hsum : ∑ r : Fin m, z.vec r = 0 := by
              have hc : (if (1 : ℕ) + 1 = 2 then ∑ r : Fin m, z.vec r else 0) = 0 :=
                congrArg CurveCohomMod.c2 hz
              simpa only [ite_true] using hc
            refine ⟨⟨0, 0, 0, z.vec, hsum, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
              fun h ↦ False.elim (h rfl)⟩, DivisorLocalMod.ext rfl⟩
          · refine ⟨0, DivisorLocalMod.ext ?_⟩
            have hzv : z.vec = 0 := z.vanish (by omega)
            rw [hzv]
            change (if i = 1 then (0 : Fin m → ZMod (ℓ ^ n)) else 0) = 0
            simp only [ite_self] }
  purityStalk_vanish q hq := ⟨fun x y ↦ PureDegreeStalk.ext
    ((x.vanish hq).trans (y.vanish hq).symm)⟩
  purityStalkEquiv := PureDegreeStalk.atDegEquiv ℓ n 2 (-1)
  local_vanish_below i hi := ⟨fun x y ↦ DivisorLocalMod.ext
    ((x.vanish (by omega)).trans (y.vanish (by omega)).symm)⟩
  purityEquiv k i h :=
    { toFun := fun y ↦ ⟨if k = 0 then y.vec else 0, fun hi2 ↦ by
        have hk0 : k ≠ 0 := by omega
        simp only [hk0, ite_false]⟩
      map_add' := fun y₁ y₂ ↦ by
        apply DivisorLocalMod.ext
        change (if k = 0 then y₁.vec + y₂.vec else 0) =
          (if k = 0 then y₁.vec else 0) + (if k = 0 then y₂.vec else 0)
        split_ifs
        · rfl
        · exact (add_zero 0).symm
      map_smul' := fun a y ↦ by
        apply DivisorLocalMod.ext
        change (if k = 0 then a • y.vec else 0) = a • (if k = 0 then y.vec else 0)
        split_ifs
        · rfl
        · exact (smul_zero a).symm
      invFun := fun z ↦ ⟨if k = 0 then z.vec else 0, fun hk0 ↦ by simp only [hk0, ite_false]⟩
      left_inv := fun y ↦ by
        apply FiniteEtaleCohomMod.ext
        by_cases hk0 : k = 0
        · simp only [hk0, ite_true]
        · simp only [hk0, ite_false, y.vanish hk0]
      right_inv := fun z ↦ by
        apply DivisorLocalMod.ext
        by_cases hk0 : k = 0
        · simp only [hk0, ite_true]
        · have hzv : z.vec = 0 := z.vanish (by omega)
          simp only [hk0, ite_false, hzv] }

/-- **Global Residue Theorem on a Punctured Smooth Projective Curve**: derived directly from the
Gysin complex identity `i_* ∘ ∂_{1,0} = 0`, for every class `ω ∈ H^1(C \ D, Λ_n(1))` the sum of its
local Gysin residues across all `m` punctures vanishes. -/
theorem curve_sum_of_residues_eq_zero {ℓ n g m : ℕ} (hm : 1 ≤ m)
    (ω : PuncturedCurveCohomMod (ZMod (ℓ ^ n)) g m 1) :
    ∑ r : Fin m,
      ((smoothCurvePuncturedDivisorGysin ℓ n g m hm).gysinResidue
        (by omega : 0 + 2 * 1 = 1 + 1) ω).vec r = 0 := by
  have hcomp := LinearMap.congr_fun
    ((smoothCurvePuncturedDivisorGysin ℓ n g m hm).gysinPurity_comp_gysinResidue
      (by omega : 0 + 2 * 1 = 1 + 1)) ω
  rw [LinearMap.comp_apply, LinearMap.zero_apply] at hcomp
  have hc2 :
      (if (2 : ℕ) = 2 then
        ∑ r : Fin m,
          (if (0 : ℕ) = 0 then
            ((smoothCurvePuncturedDivisorGysin ℓ n g m hm).gysinResidue
              (by omega : 0 + 2 * 1 = 1 + 1) ω).vec
          else 0) r
      else 0) = 0 :=
    congrArg CurveCohomMod.c2 hcomp
  simpa only [ite_true] using hc2

/-- **Cohomological Affineness of a Punctured Smooth Projective Curve (`1 ≤ m`)**: derived from
`exact_at_ambient` and `exact_at_open`, `H^2(C \ D)` vanishes (`Subsingleton`). -/
theorem curve_punctured_H2_subsingleton (ℓ n g : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Subsingleton (PuncturedCurveCohomMod (ZMod (ℓ ^ n)) g m 2) := by
  let S := smoothCurvePuncturedDivisorGysin ℓ n g m hm
  have hsurj_i : Function.Surjective (S.gysinPurity (by omega : 0 + 2 * 1 = 2)) := by
    intro x
    classical
    let p₀ : Fin m := ⟨0, hm⟩
    refine ⟨⟨Pi.single p₀ x.c2, fun h ↦ False.elim (h rfl)⟩, ?_⟩
    refine CurveCohomMod.ext (x.vanish0 (by decide)).symm (x.vanish1a (by decide)).symm
      (x.vanish1b (by decide)).symm ?_
    change (if (2 : ℕ) = 2 then
      ∑ r : Fin m, (if (0 : ℕ) = 0 then Pi.single p₀ x.c2 else 0) r else 0) = x.c2
    simp only [ite_true]
    exact sum_pi_single_univ p₀ x.c2
  have hker_top : LinearMap.ker (S.supportComplex.restrictOpen 2) = ⊤ := by
    rw [← S.exact_at_ambient (by omega : 0 + 2 * 1 = 2)]
    exact LinearMap.range_eq_top.mpr hsurj_i
  have hsubZ1 : Subsingleton (FiniteEtaleCohomMod (ZMod (ℓ ^ n)) m 1) :=
    ⟨fun a b ↦ FiniteEtaleCohomMod.ext ((a.vanish (by decide)).trans (b.vanish (by decide)).symm)⟩
  refine ⟨fun u₁ u₂ ↦ sub_eq_zero.mp ?_⟩
  have hmem : u₁ - u₂ ∈ LinearMap.ker (S.gysinResidue (by omega : 1 + 2 * 1 = 2 + 1)) :=
    hsubZ1.elim _ 0
  rw [← S.exact_at_open (by omega : 1 + 2 * 1 = 2 + 1)] at hmem
  obtain ⟨x, hx⟩ := hmem
  have hx0 : S.supportComplex.restrictOpen 2 x = 0 := by
    have hkx : x ∈ LinearMap.ker (S.supportComplex.restrictOpen 2) := by
      rw [hker_top]
      trivial
    exact hkx
  exact hx.symm.trans hx0

/-- **Exact Cardinality of `H^1(C \ D, ZMod (ℓ ^ n))`**: for `ℓ ≠ 0` and `1 ≤ m`,
`Nat.card H^1(C \ D) = (ℓ ^ n) ^ (2 * g + (m - 1))`. -/
theorem curve_punctured_H1_card (ℓ n : ℕ) [NeZero ℓ] (g : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (PuncturedCurveCohomMod (ZMod (ℓ ^ n)) g m 1) =
      (ℓ ^ n) ^ (2 * g + (m - 1)) := by
  let sumHom : (Fin m → ZMod (ℓ ^ n)) →+ ZMod (ℓ ^ n) :=
    { toFun := fun v ↦ ∑ r : Fin m, v r
      map_zero' := Finset.sum_const_zero
      map_add' := fun _ _ ↦ Finset.sum_add_distrib }
  have hsurj_sum : Function.Surjective sumHom := by
    intro c
    classical
    let p₀ : Fin m := ⟨0, hm⟩
    exact ⟨Pi.single p₀ c, sum_pi_single_univ p₀ c⟩
  have hlag := AddSubgroup.card_ker_mul_card_of_surjective hsurj_sum
  rw [Nat.card_zmod, Nat.card_pi] at hlag
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.card_zmod] at hlag
  have hpow : (ℓ ^ n) ^ m = (ℓ ^ n) ^ (m - 1) * (ℓ ^ n) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
  rw [hpow] at hlag
  have hker_card : Nat.card sumHom.ker = (ℓ ^ n) ^ (m - 1) :=
    Nat.mul_right_cancel (Nat.pos_of_ne_zero (NeZero.ne (ℓ ^ n))) hlag
  let e : PuncturedCurveCohomMod (ZMod (ℓ ^ n)) g m 1 ≃
      ((Fin g → ZMod (ℓ ^ n)) × (Fin g → ZMod (ℓ ^ n))) × sumHom.ker :=
    { toFun := fun u ↦ ((u.a1, u.b1), ⟨u.res1, u.sum_res_eq_zero⟩)
      invFun := fun q ↦ ⟨0, q.1.1, q.1.2, q.2.1, q.2.2,
        fun _ ↦ rfl, fun h ↦ False.elim (h rfl), fun h ↦ False.elim (h rfl),
        fun h ↦ False.elim (h rfl)⟩
      left_inv := fun u ↦ PuncturedCurveCohomMod.ext (u.vanish0 (by decide)).symm rfl rfl rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_prod, Nat.card_pi, hker_card]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.card_zmod]
  rw [← pow_add, ← two_mul, ← pow_add]

/-- **Sharpness Counterexample (Failure of Sub-`2c` Purity at a Singular Node)**: in any
`LocalSupportComplex` over `ZMod (ℓ ^ n)` (`1 < ℓ ^ n`) where removing a codimension-`1` point `P`
disconnects `X \ {P}` so `j^{*,0} : ZMod (ℓ ^ n) → ZMod (ℓ ^ n) × ZMod (ℓ ^ n)` is the diagonal
map `a ↦ (a, a)` (as on the reducible nodal curve `L₁ ∪_P L₂`), `H^1_{P}(X)` is NOT `Subsingleton`
(`δ^0(1, 0) ≠ 0` in degree `1 < 2c = 2`), refuting smooth codimension-`1` purity on singular
schemes. -/
theorem singularNode_purity_failure_degree_one {ℓ n : ℕ} (hcard : 1 < ℓ ^ n)
    {HZloc HX HU : ℕ → Type}
    [∀ i, AddCommGroup (HZloc i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZloc i)]
    [∀ i, AddCommGroup (HX i)] [∀ i, Module (ZMod (ℓ ^ n)) (HX i)]
    [∀ i, AddCommGroup (HU i)] [∀ i, Module (ZMod (ℓ ^ n)) (HU i)]
    (C : LocalSupportComplex (ZMod (ℓ ^ n)) HZloc HX HU)
    (eX : HX 0 ≃ₗ[ZMod (ℓ ^ n)] ZMod (ℓ ^ n))
    (eU : HU 0 ≃ₗ[ZMod (ℓ ^ n)] (ZMod (ℓ ^ n) × ZMod (ℓ ^ n)))
    (hdiag : ∀ x : HX 0, eU (C.restrictOpen 0 x) = (eX x, eX x)) :
    ¬ Subsingleton (HZloc 1) := by
  intro hsub
  let u₀ : HU 0 := eU.symm (1, 0)
  have hker : u₀ ∈ LinearMap.ker (C.excisionConnecting 0) := hsub.elim _ 0
  rw [← C.exact_open 0] at hker
  obtain ⟨x, hx⟩ := hker
  have heq := congrArg eU hx
  rw [hdiag x, LinearEquiv.apply_symm_apply] at heq
  have h1 : eX x = 1 := congrArg Prod.fst heq
  have h0 : eX x = 0 := congrArg Prod.snd heq
  have hval : (1 : ZMod (ℓ ^ n)).val = (0 : ZMod (ℓ ^ n)).val :=
    congrArg ZMod.val (h1.symm.trans h0)
  rw [@ZMod.val_one (ℓ ^ n) ⟨hcard⟩, ZMod.val_zero] at hval
  exact Nat.one_ne_zero hval

end AlgebraicGeometry.EtaleCohomology

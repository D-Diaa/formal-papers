module

public import PaperLib.AlgebraicGeometry.EtaleCohomology.EtalePoincareTrace

/-!
# Local Cohomology with Supports, Cohomological Purity, and Dual Gysin Constructions

For a closed immersion $i : Z \hookrightarrow X$ with open complement $j : U = X \setminus Z
\hookrightarrow X$, local cohomology with closed supports $H^i_Z(X, \mathcal{F})$ fits into a long
exact localization sequence with $H^i(X, \mathcal{F})$ and $H^i(U, \mathcal{F}|_U)$ (Milne,
*Étale Cohomology*, Ch. III, Proposition 1.25 and Ch. VI, §§5–6, and Deligne, SGA 4½, *Cycle*,
§§2.1–2.3). When $(X, Z)$ is a smooth pair of pure codimension $c$ ($d_X = d_Z + c$) and $\ell$ is
invertible on $X$, Grothendieck–Deligne cohomological purity gives $R^q i^!\Lambda_n = 0$ for
$q \ne 2c$ and $R^{2c}i^!\Lambda_n \cong \Lambda_n(-c)$, inducing the purity isomorphism
$\mathrm{pur}_{Z/X} : H^{i-2c}(Z, i^*\mathcal{F}(-c)) \xrightarrow{\sim} H^i_Z(X, \mathcal{F})$.
This module develops:

1. **Local cohomology complexes with supports (`LocalSupportComplex`) and smooth purity pairs
   (`SmoothPurityPair`)**:
   three-term exactness at ambient, open, and local-support spots, derived purity stalk vanishing
   outside degree `2 * c`, sub-codimension vanishing `H^i_Z(X) = 0` for `i < 2 * c`, the purity
   Gysin pushforward `gysinPurity`, localized Thom class `thomClass`, and fundamental cycle class
   `fundamentalClass = [Z]`.
2. **Covariant Gysin pushforward via Poincaré trace adjointness (`gysinPoincareAdjoint`)**:
   existence and uniqueness of `i_*^PD` characterized by `tr_X(i_* y ⌣ x) = tr_Z(y ⌣ i^* x)`, exact
   agreement `gysinPurity = gysinPoincareAdjoint` under trace compatibility, and first-principles
   derivations of the projection formula `i_*(y ⌣ i^* x) = i_* y ⌣ x`, cup-with-fundamental-class
   `i_*(i^* x) = [Z] ⌣ x`, and nested transitivity `(i ∘ k)_* = i_* ∘ k_*` purely from trace
   nondegeneracy.
3. **Two non-isomorphic ground realizations (`clopenSummandPurityPair`, `hyperplanePurityPair`)**:
   codimension-`0` clopen direct-sum decompositions `Z ↪ Z ⊔ U` and codimension-`1` projective
   hyperplane pairs `ℙ^d ↪ ℙ^(d+1)` with affine complement `𝔸^(d+1)`, proving exact trace agreement
   and nontriviality `[H] ≠ 0`.

## Main declarations

- `AlgebraicGeometry.EtaleCohomology.LocalSupportComplex`,
  `AlgebraicGeometry.EtaleCohomology.LocalSupportComplex.restrictOpen_comp_forgetSupport`,
  `AlgebraicGeometry.EtaleCohomology.LocalSupportComplex.excisionConnecting_comp_restrictOpen`,
  `AlgebraicGeometry.EtaleCohomology.LocalSupportComplex.forgetSupport_comp_excisionConnecting`
- `AlgebraicGeometry.EtaleCohomology.SmoothPurityPair`,
  `AlgebraicGeometry.EtaleCohomology.SmoothPurityPair.gysinPurity`,
  `AlgebraicGeometry.EtaleCohomology.SmoothPurityPair.thomClass`,
  `AlgebraicGeometry.EtaleCohomology.SmoothPurityPair.fundamentalClass`,
  `AlgebraicGeometry.EtaleCohomology.SmoothPurityPair.forgetSupport_thomClass`
- `AlgebraicGeometry.EtaleCohomology.gysinPoincareAdjoint`,
  `AlgebraicGeometry.EtaleCohomology.eval_gysinPoincareAdjoint`,
  `AlgebraicGeometry.EtaleCohomology.eq_gysinPoincareAdjoint_of_trace_adj`,
  `AlgebraicGeometry.EtaleCohomology.SmoothPurityPair.gysinPurity_eq_gysinPoincareAdjoint`,
  `AlgebraicGeometry.EtaleCohomology.gysinPoincareAdjoint_projection_formula`,
  `AlgebraicGeometry.EtaleCohomology.gysinPoincareAdjoint_pullback_eq_cup_fundamental`,
  `AlgebraicGeometry.EtaleCohomology.gysinPoincareAdjoint_comp`
- `AlgebraicGeometry.EtaleCohomology.clopenSummandSupportComplex`,
  `AlgebraicGeometry.EtaleCohomology.clopenSummandPurityPair`,
  `AlgebraicGeometry.EtaleCohomology.HyperplaneLocalMod`,
  `AlgebraicGeometry.EtaleCohomology.hyperplaneSupportComplex`,
  `AlgebraicGeometry.EtaleCohomology.hyperplanePurityPair`,
  `AlgebraicGeometry.EtaleCohomology.hyperplanePurityPair_trace_agreement`,
  `AlgebraicGeometry.EtaleCohomology.hyperplanePurityPair_fundamentalClass_ne_zero`
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.EtaleCohomology

open scoped TateTwistMod FiniteEtaleCohomMod ProjCohomMod

universe u v

/-! ### 1. Local Cohomology Complexes with Supports and Smooth Purity Pairs -/

/-- A **local cohomology complex with supports** over `R` links local-support cohomology `HZloc`,
ambient cohomology `HX`, and open-complement cohomology `HU` by `R`-linear maps
`forgetSupport : HZloc i →ₗ HX i`, `restrictOpen : HX i →ₗ HU i`, and
`excisionConnecting : HU i →ₗ HZloc (i + 1)` exact at every spot (with `forgetSupport 0` injective
since `HU` vanishes in negative degrees). -/
structure LocalSupportComplex (R : Type u) [CommRing R]
    (HZloc HX HU : ℕ → Type v)
    [∀ i, AddCommGroup (HZloc i)] [∀ i, Module R (HZloc i)]
    [∀ i, AddCommGroup (HX i)] [∀ i, Module R (HX i)]
    [∀ i, AddCommGroup (HU i)] [∀ i, Module R (HU i)] : Type (max u v) where
  /-- Forget-supports homomorphism `fg^i : H^i_Z(X) →ₗ[R] H^i(X)`. -/
  forgetSupport : ∀ i : ℕ, HZloc i →ₗ[R] HX i
  /-- Open restriction homomorphism `j^{*,i} : H^i(X) →ₗ[R] H^i(U)`. -/
  restrictOpen : ∀ i : ℕ, HX i →ₗ[R] HU i
  /-- Excision connecting homomorphism `δ^i : H^i(U) →ₗ[R] H^(i+1)_Z(X)`. -/
  excisionConnecting : ∀ i : ℕ, HU i →ₗ[R] HZloc (i + 1)
  /-- Injectivity of `fg^0 : H^0_Z(X) → H^0(X)` (reflecting `H^(-1)(U) = 0`). -/
  injective_forget_zero : Function.Injective (forgetSupport 0)
  /-- Exactness at `H^i(X)`: `im(fg^i) = ker(j^{*,i})`. -/
  exact_ambient : ∀ i : ℕ, LinearMap.range (forgetSupport i) = LinearMap.ker (restrictOpen i)
  /-- Exactness at `H^i(U)`: `im(j^{*,i}) = ker(δ^i)`. -/
  exact_open : ∀ i : ℕ, LinearMap.range (restrictOpen i) = LinearMap.ker (excisionConnecting i)
  /-- Exactness at `H^(i+1)_Z(X)`: `im(δ^i) = ker(fg^(i+1))`. -/
  exact_local :
    ∀ i : ℕ, LinearMap.range (excisionConnecting i) = LinearMap.ker (forgetSupport (i + 1))

namespace LocalSupportComplex

variable {R : Type u} [CommRing R]
  {HZloc HX HU : ℕ → Type v}
  [∀ i, AddCommGroup (HZloc i)] [∀ i, Module R (HZloc i)]
  [∀ i, AddCommGroup (HX i)] [∀ i, Module R (HX i)]
  [∀ i, AddCommGroup (HU i)] [∀ i, Module R (HU i)]
  (C : LocalSupportComplex R HZloc HX HU)

/-- Complex property `j^{*,i} ∘ fg^i = 0`. -/
@[scoped simp]
theorem restrictOpen_comp_forgetSupport (i : ℕ) :
    (C.restrictOpen i).comp (C.forgetSupport i) = 0 :=
  LinearMap.range_le_ker_iff.mp (le_of_eq (C.exact_ambient i))

/-- Pointwise vanishing `j^{*,i}(fg^i(z)) = 0`. -/
@[scoped simp]
theorem restrictOpen_forgetSupport_apply (i : ℕ) (z : HZloc i) :
    C.restrictOpen i (C.forgetSupport i z) = 0 :=
  congr($(C.restrictOpen_comp_forgetSupport i) z)

/-- Complex property `δ^i ∘ j^{*,i} = 0`. -/
@[scoped simp]
theorem excisionConnecting_comp_restrictOpen (i : ℕ) :
    (C.excisionConnecting i).comp (C.restrictOpen i) = 0 :=
  LinearMap.range_le_ker_iff.mp (le_of_eq (C.exact_open i))

/-- Pointwise vanishing `δ^i(j^{*,i}(x)) = 0`. -/
@[scoped simp]
theorem excisionConnecting_restrictOpen_apply (i : ℕ) (x : HX i) :
    C.excisionConnecting i (C.restrictOpen i x) = 0 :=
  congr($(C.excisionConnecting_comp_restrictOpen i) x)

/-- Complex property `fg^(i+1) ∘ δ^i = 0`. -/
@[scoped simp]
theorem forgetSupport_comp_excisionConnecting (i : ℕ) :
    (C.forgetSupport (i + 1)).comp (C.excisionConnecting i) = 0 :=
  LinearMap.range_le_ker_iff.mp (le_of_eq (C.exact_local i))

/-- Pointwise vanishing `fg^(i+1)(δ^i(u)) = 0`. -/
@[scoped simp]
theorem forgetSupport_excisionConnecting_apply (i : ℕ) (u : HU i) :
    C.forgetSupport (i + 1) (C.excisionConnecting i u) = 0 :=
  congr($(C.forgetSupport_comp_excisionConnecting i) u)

end LocalSupportComplex

/-- A **smooth purity pair** `(X, Z)` of pure codimension `c` over `ZMod (ℓ ^ n)` packages graded
cup algebras `algX`, `algZ` with closed-restriction ring homomorphism `pullbackClosed : HX → HZ`,
an exact `LocalSupportComplex`, derived purity stalks `Hstalk` concentrated in degree `2 * c` with
`Hstalk (2 * c) ≃ₗ TateTwistMod ℓ n (-c)`, sub-codimension vanishing `HZloc i = 0` for `i < 2 * c`,
and the fundamental purity isomorphism `purityEquiv : HZ k ≃ₗ HZloc i` (`k + 2 * c = i`). -/
structure SmoothPurityPair (ℓ n c : ℕ)
    (HZ HX HZloc HU Hstalk : ℕ → Type v)
    [∀ i, AddCommGroup (HZ i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZ i)]
    [∀ i, AddCommGroup (HX i)] [∀ i, Module (ZMod (ℓ ^ n)) (HX i)]
    [∀ i, AddCommGroup (HZloc i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZloc i)]
    [∀ i, AddCommGroup (HU i)] [∀ i, Module (ZMod (ℓ ^ n)) (HU i)]
    [∀ q, AddCommGroup (Hstalk q)] [∀ q, Module (ZMod (ℓ ^ n)) (Hstalk q)] :
    Type v where
  /-- Ambient graded étale cohomology cup algebra `H^•(X)`. -/
  algX : GradedCupAlgebra (ZMod (ℓ ^ n)) HX
  /-- Closed-subvariety graded étale cohomology cup algebra `H^•(Z)`. -/
  algZ : GradedCupAlgebra (ZMod (ℓ ^ n)) HZ
  /-- Closed restriction homomorphism `i^* : H^j(X) →ₗ H^j(Z)`. -/
  pullbackClosed : ∀ j : ℕ, HX j →ₗ[ZMod (ℓ ^ n)] HZ j
  /-- Unitality `i^*(1_X) = 1_Z`. -/
  pullbackClosed_one : pullbackClosed 0 algX.one = algZ.one
  /-- Multiplicativity `i^*(x₁ ⌣ x₂) = i^*(x₁) ⌣ i^*(x₂)`. -/
  pullbackClosed_cup :
    ∀ {i j k : ℕ} (h : i + j = k) (x₁ : HX i) (x₂ : HX j),
      pullbackClosed k (algX.cup i j k h x₁ x₂) =
        algZ.cup i j k h (pullbackClosed i x₁) (pullbackClosed j x₂)
  /-- Exact localization sequence `⋯ → H^i_Z(X) → H^i(X) → H^i(U) → H^(i+1)_Z(X) → ⋯`. -/
  supportComplex : LocalSupportComplex (ZMod (ℓ ^ n)) HZloc HX HU
  /-- Derived right-adjoint purity vanishing `R^q i^! Λ_n = 0` for `q ≠ 2 * c`. -/
  purityStalk_vanish : ∀ q : ℕ, q ≠ 2 * c → Subsingleton (Hstalk q)
  /-- Fundamental sheaf-level purity isomorphism `R^(2c) i^! Λ_n ≃ₗ Λ_n(-c)`. -/
  purityStalkEquiv : Hstalk (2 * c) ≃ₗ[ZMod (ℓ ^ n)] TateTwistMod ℓ n (-(c : ℤ))
  /-- Sub-codimension local cohomology vanishing `H^i_Z(X) = 0` for `i < 2 * c`. -/
  local_vanish_below : ∀ i : ℕ, i < 2 * c → Subsingleton (HZloc i)
  /-- Fundamental cohomological purity isomorphism `pur_{k,i} : H^k(Z) ≃ₗ H^i_Z(X)`
  (`k + 2 * c = i`). -/
  purityEquiv : ∀ (k i : ℕ), k + 2 * c = i → (HZ k ≃ₗ[ZMod (ℓ ^ n)] HZloc i)

namespace SmoothPurityPair

variable {ℓ n c : ℕ}
  {HZ HX HZloc HU Hstalk : ℕ → Type v}
  [∀ i, AddCommGroup (HZ i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZ i)]
  [∀ i, AddCommGroup (HX i)] [∀ i, Module (ZMod (ℓ ^ n)) (HX i)]
  [∀ i, AddCommGroup (HZloc i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZloc i)]
  [∀ i, AddCommGroup (HU i)] [∀ i, Module (ZMod (ℓ ^ n)) (HU i)]
  [∀ q, AddCommGroup (Hstalk q)] [∀ q, Module (ZMod (ℓ ^ n)) (Hstalk q)]
  (S : SmoothPurityPair ℓ n c HZ HX HZloc HU Hstalk)

/-- **Covariant Purity Gysin Pushforward** `i_*^pur : H^k(Z) →ₗ H^i(X)` (`k + 2 * c = i`), defined
as `fg^i ∘ pur_{k,i}`. -/
def gysinPurity {k i : ℕ} (h : k + 2 * c = i) :
    HZ k →ₗ[ZMod (ℓ ^ n)] HX i :=
  (S.supportComplex.forgetSupport i).comp (S.purityEquiv k i h).toLinearMap

/-- Explicit evaluation of `S.gysinPurity`. -/
@[scoped simp]
theorem gysinPurity_apply {k i : ℕ} (h : k + 2 * c = i) (y : HZ k) :
    S.gysinPurity h y = S.supportComplex.forgetSupport i (S.purityEquiv k i h y) := rfl

/-- **Localized Thom Class** `u_{Z/X} := pur_{0, 2c}(1_Z) ∈ H^(2c)_Z(X)`. -/
def thomClass : HZloc (2 * c) :=
  S.purityEquiv 0 (2 * c) (zero_add (2 * c)) S.algZ.one

/-- **Fundamental Cycle Class** `[Z] := i_*^pur(1_Z) ∈ H^(2c)(X)`. -/
def fundamentalClass : HX (2 * c) :=
  S.gysinPurity (zero_add (2 * c)) S.algZ.one

/-- Defining unfolding equation `[Z] = i_*^pur(1_Z)` for `S.fundamentalClass`. -/
theorem fundamentalClass_def :
    S.fundamentalClass = S.gysinPurity (zero_add (2 * c)) S.algZ.one := rfl

/-- Forgetting supports sends the localized Thom class `u_{Z/X}` to the fundamental class `[Z]`. -/
@[scoped simp]
theorem forgetSupport_thomClass :
    S.supportComplex.forgetSupport (2 * c) S.thomClass = S.fundamentalClass := rfl

end SmoothPurityPair

/-! ### 2. Poincaré-Adjoint Gysin Map, Agreement, Projection Formula, and Transitivity -/

section PoincareAdjointGysin

variable {ℓ n dX dZ c : ℕ}
  {HX HZ : ℕ → Type v}
  [∀ i, AddCommGroup (HX i)] [∀ i, Module (ZMod (ℓ ^ n)) (HX i)]
  [∀ i, AddCommGroup (HZ i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZ i)]

/-- **Covariant Poincaré-Adjoint Gysin Pushforward** `i_*^PD : H^k(Z) →ₗ H^i(X)` (`k + 2 * c = i`,
`i + j = 2 * dX`, `dX = dZ + c`), constructed as `(Φ^{L,X}_{i,j})⁻¹ ∘ (i^{*,j})^∨ ∘ Φ^{L,Z}_{k,j}`
using the automatically deduced identity `k + j = 2 * dZ`. -/
def gysinPoincareAdjoint
    (PX : PoincareTracePairing ℓ n dX HX HX)
    (PZ : PoincareTracePairing ℓ n dZ HZ HZ)
    (hd : dX = dZ + c)
    (iStar : ∀ m : ℕ, HX m →ₗ[ZMod (ℓ ^ n)] HZ m)
    {k i j : ℕ} (hk : k + 2 * c = i) (hij : i + j = 2 * dX) :
    HZ k →ₗ[ZMod (ℓ ^ n)] HX i :=
  have hkj : k + j = 2 * dZ := by omega
  (PX.leftDualityEquiv hij).symm.toLinearMap.comp
    ((iStar j).dualMap.comp (PZ.leftDualityEquiv hkj).toLinearMap)

/-- **Defining Trace-Adjointness Identity**:
`⟨i_*^PD(y), x⟩_X = ⟨y, i^*(x)⟩_Z` for all `y ∈ H^k(Z)` and `x ∈ H^j(X)`. -/
@[scoped simp]
theorem eval_gysinPoincareAdjoint
    (PX : PoincareTracePairing ℓ n dX HX HX)
    (PZ : PoincareTracePairing ℓ n dZ HZ HZ)
    (hd : dX = dZ + c)
    (iStar : ∀ m : ℕ, HX m →ₗ[ZMod (ℓ ^ n)] HZ m)
    {k i j : ℕ} (hk : k + 2 * c = i) (hij : i + j = 2 * dX)
    (y : HZ k) (x : HX j) :
    PX.eval hij (gysinPoincareAdjoint PX PZ hd iStar hk hij y) x =
      PZ.eval (by omega : k + j = 2 * dZ) y (iStar j x) := by
  change PX.leftDualityEquiv hij (gysinPoincareAdjoint PX PZ hd iStar hk hij y) x = _
  unfold gysinPoincareAdjoint
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    LinearMap.dualMap_apply, PoincareTracePairing.leftDualityEquiv_apply]

/-- **Uniqueness of Gysin Pushforward from Trace Adjointness**: any `f : H^k(Z) →ₗ H^i(X)`
satisfying `⟨f(y), x⟩_X = ⟨y, i^*(x)⟩_Z` for all `y, x` equals `gysinPoincareAdjoint`. -/
theorem eq_gysinPoincareAdjoint_of_trace_adj
    (PX : PoincareTracePairing ℓ n dX HX HX)
    (PZ : PoincareTracePairing ℓ n dZ HZ HZ)
    (hd : dX = dZ + c)
    (iStar : ∀ m : ℕ, HX m →ₗ[ZMod (ℓ ^ n)] HZ m)
    {k i j : ℕ} (hk : k + 2 * c = i) (hij : i + j = 2 * dX)
    (f : HZ k →ₗ[ZMod (ℓ ^ n)] HX i)
    (hf : ∀ (y : HZ k) (x : HX j),
      PX.eval hij (f y) x = PZ.eval (by omega : k + j = 2 * dZ) y (iStar j x)) :
    f = gysinPoincareAdjoint PX PZ hd iStar hk hij := by
  ext y
  rw [← sub_eq_zero]
  apply PX.nondeg_left hij (f y - gysinPoincareAdjoint PX PZ hd iStar hk hij y)
  intro x
  change PX.eval hij (f y - gysinPoincareAdjoint PX PZ hd iStar hk hij y) x = 0
  rw [map_sub, LinearMap.sub_apply, hf y x, eval_gysinPoincareAdjoint, sub_self]

/-- **Agreement of Purity-Forget-Supports Gysin Map and Poincaré-Adjoint Gysin Map**:
when `S.gysinPurity` satisfies trace compatibility with `S.pullbackClosed`, the two constructions
coincide identically. -/
theorem SmoothPurityPair.gysinPurity_eq_gysinPoincareAdjoint
    {HZloc HU Hstalk : ℕ → Type v}
    [∀ i, AddCommGroup (HZloc i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZloc i)]
    [∀ i, AddCommGroup (HU i)] [∀ i, Module (ZMod (ℓ ^ n)) (HU i)]
    [∀ q, AddCommGroup (Hstalk q)] [∀ q, Module (ZMod (ℓ ^ n)) (Hstalk q)]
    (S : SmoothPurityPair ℓ n c HZ HX HZloc HU Hstalk)
    (PX : PoincareTracePairing ℓ n dX HX HX)
    (PZ : PoincareTracePairing ℓ n dZ HZ HZ)
    (hd : dX = dZ + c)
    {k i j : ℕ} (hk : k + 2 * c = i) (hij : i + j = 2 * dX)
    (htrace : ∀ (y : HZ k) (x : HX j),
      PX.eval hij (S.gysinPurity hk y) x =
        PZ.eval (by omega : k + j = 2 * dZ) y (S.pullbackClosed j x)) :
    S.gysinPurity hk = gysinPoincareAdjoint PX PZ hd S.pullbackClosed hk hij :=
  eq_gysinPoincareAdjoint_of_trace_adj PX PZ hd S.pullbackClosed hk hij (S.gysinPurity hk) htrace

/-- **Gysin Projection Formula (Derived Purely from Trace Nondegeneracy)**:
for proper Poincaré spaces `PX`, `PZ` with `PX.cmod = PX.alg.toCompactCupModule` and
`PZ.cmod = PZ.alg.toCompactCupModule` and multiplicative `i^*`, every `y ∈ H^k(Z)` and `x ∈ H^m(X)`
satisfy `i_*^PD(y ⌣_Z i^*(x)) = i_*^PD(y) ⌣_X x`. -/
theorem gysinPoincareAdjoint_projection_formula
    (PX : PoincareTracePairing ℓ n dX HX HX)
    (PZ : PoincareTracePairing ℓ n dZ HZ HZ)
    (hPX : PX.cmod = PX.alg.toCompactCupModule)
    (hPZ : PZ.cmod = PZ.alg.toCompactCupModule)
    (hd : dX = dZ + c)
    (iStar : ∀ s : ℕ, HX s →ₗ[ZMod (ℓ ^ n)] HZ s)
    (hiCup : ∀ {a b ab : ℕ} (h : a + b = ab) (x₁ : HX a) (x₂ : HX b),
      iStar ab (PX.alg.cup a b ab h x₁ x₂) = PZ.alg.cup a b ab h (iStar a x₁) (iStar b x₂))
    {k i j m km im r : ℕ}
    (hk : k + 2 * c = i) (hij : i + j = 2 * dX)
    (hkm : k + m = km) (him : i + m = im)
    (hkmc : km + 2 * c = im) (himr : im + r = 2 * dX) (hmr : m + r = j)
    (y : HZ k) (x : HX m) :
    gysinPoincareAdjoint PX PZ hd iStar hkmc himr (PZ.alg.cup k m km hkm y (iStar m x)) =
      PX.alg.cup i m im him (gysinPoincareAdjoint PX PZ hd iStar hk hij y) x := by
  rw [← sub_eq_zero]
  apply PX.nondeg_left himr
    (gysinPoincareAdjoint PX PZ hd iStar hkmc himr (PZ.alg.cup k m km hkm y (iStar m x)) -
      PX.alg.cup i m im him (gysinPoincareAdjoint PX PZ hd iStar hk hij y) x)
  intro w
  change PX.eval himr _ w = 0
  rw [map_sub, LinearMap.sub_apply, eval_gysinPoincareAdjoint]
  have hL : PZ.eval (by omega : km + r = 2 * dZ) (PZ.alg.cup k m km hkm y (iStar m x)) (iStar r w) =
      PZ.traceForm.trace (PZ.alg.cup km r (2 * dZ) (by omega)
        (PZ.alg.cup k m km hkm y (iStar m x)) (iStar r w)) := by
    simp only [PoincareTracePairing.eval_apply, hPZ]
    rfl
  have hR : PX.eval himr (PX.alg.cup i m im him
        (gysinPoincareAdjoint PX PZ hd iStar hk hij y) x) w =
      PX.traceForm.trace (PX.alg.cup im r (2 * dX) himr
        (PX.alg.cup i m im him (gysinPoincareAdjoint PX PZ hd iStar hk hij y) x) w) := by
    simp only [PoincareTracePairing.eval_apply, hPX]
    rfl
  rw [hL, hR, PZ.alg.cup_assoc hkm (by omega) hmr (by omega), ← hiCup hmr x w,
    PX.alg.cup_assoc him himr hmr hij]
  have hmid :
      PX.traceForm.trace (PX.alg.cup i j (2 * dX) hij
        (gysinPoincareAdjoint PX PZ hd iStar hk hij y) (PX.alg.cup m r j hmr x w)) =
      PX.eval hij (gysinPoincareAdjoint PX PZ hd iStar hk hij y) (PX.alg.cup m r j hmr x w) := by
    simp only [PoincareTracePairing.eval_apply, hPX]
    rfl
  rw [hmid, eval_gysinPoincareAdjoint]
  simp only [PoincareTracePairing.eval_apply, hPZ]
  exact sub_self _

/-- **Cup-with-Fundamental-Class Formula**: `i_*^PD(i^*(x)) = [Z]_PD ⌣_X x` for all `x ∈ H^m(X)`,
where `[Z]_PD := i_*^PD(1_Z) ∈ H^(2c)(X)`. -/
theorem gysinPoincareAdjoint_pullback_eq_cup_fundamental
    (PX : PoincareTracePairing ℓ n dX HX HX)
    (PZ : PoincareTracePairing ℓ n dZ HZ HZ)
    (hPX : PX.cmod = PX.alg.toCompactCupModule)
    (hPZ : PZ.cmod = PZ.alg.toCompactCupModule)
    (hd : dX = dZ + c)
    (iStar : ∀ s : ℕ, HX s →ₗ[ZMod (ℓ ^ n)] HZ s)
    (hiCup : ∀ {a b ab : ℕ} (h : a + b = ab) (x₁ : HX a) (x₂ : HX b),
      iStar ab (PX.alg.cup a b ab h x₁ x₂) = PZ.alg.cup a b ab h (iStar a x₁) (iStar b x₂))
    {j m r : ℕ} (hij : 2 * c + j = 2 * dX) (himr : (2 * c + m) + r = 2 * dX) (hmr : m + r = j)
    (x : HX m) :
    gysinPoincareAdjoint PX PZ hd iStar (by omega : m + 2 * c = 2 * c + m) himr (iStar m x) =
      PX.alg.cup (2 * c) m (2 * c + m) rfl
        (gysinPoincareAdjoint PX PZ hd iStar (zero_add (2 * c)) hij PZ.alg.one) x := by
  have h1 : iStar m x = PZ.alg.cup 0 m m (zero_add m) PZ.alg.one (iStar m x) :=
    (PZ.alg.one_cup m (iStar m x)).symm
  conv_lhs => rw [h1]
  exact gysinPoincareAdjoint_projection_formula PX PZ hPX hPZ hd iStar hiCup
    (zero_add (2 * c)) hij (zero_add m) rfl (by omega) himr hmr PZ.alg.one x

/-- **Functorial Transitivity `(i ∘ k)_*^PD = i_*^PD ∘ k_*^PD`** along nested smooth closed
immersions `W ↪ Z ↪ X` of codimensions `c₂, c₁` (`dX = dZ + c₁`, `dZ = dW + c₂`). -/
theorem gysinPoincareAdjoint_comp
    {dW c₁ c₂ : ℕ} {HW : ℕ → Type v}
    [∀ i, AddCommGroup (HW i)] [∀ i, Module (ZMod (ℓ ^ n)) (HW i)]
    (PX : PoincareTracePairing ℓ n dX HX HX)
    (PZ : PoincareTracePairing ℓ n dZ HZ HZ)
    (PW : PoincareTracePairing ℓ n dW HW HW)
    (hdXZ : dX = dZ + c₁) (hdZW : dZ = dW + c₂)
    (iStar : ∀ s : ℕ, HX s →ₗ[ZMod (ℓ ^ n)] HZ s)
    (kStar : ∀ s : ℕ, HZ s →ₗ[ZMod (ℓ ^ n)] HW s)
    {k m i j : ℕ} (hk : k + 2 * c₂ = m) (hm : m + 2 * c₁ = i) (hij : i + j = 2 * dX) :
    (gysinPoincareAdjoint PX PZ hdXZ iStar hm hij).comp
        (gysinPoincareAdjoint PZ PW hdZW kStar hk (by omega : m + j = 2 * dZ)) =
      gysinPoincareAdjoint PX PW (by omega : dX = dW + (c₁ + c₂))
        (fun s ↦ (kStar s).comp (iStar s)) (by omega : k + 2 * (c₁ + c₂) = i) hij := by
  apply eq_gysinPoincareAdjoint_of_trace_adj
  intro y x
  simp only [LinearMap.comp_apply, eval_gysinPoincareAdjoint]

end PoincareAdjointGysin

/-! ### 3. Ground Realization 1: Codimension-`0` Clopen Summand `Z ↪ Z ⊔ U` -/

/-- Ground realization 1 for `LocalSupportComplex`: direct-sum clopen decomposition
`HX i = HZ i × HU i` with split short exact sequences `0 → HZ i → HZ i × HU i → HU i → 0` and
zero connecting maps `δ^i = 0`. -/
def clopenSummandSupportComplex (R : Type u) [CommRing R]
    (HZ HU : ℕ → Type v)
    [∀ i, AddCommGroup (HZ i)] [∀ i, Module R (HZ i)]
    [∀ i, AddCommGroup (HU i)] [∀ i, Module R (HU i)] :
    LocalSupportComplex R HZ (fun i ↦ HZ i × HU i) HU where
  forgetSupport i := LinearMap.inl R (HZ i) (HU i)
  restrictOpen i := LinearMap.snd R (HZ i) (HU i)
  excisionConnecting _ := 0
  injective_forget_zero x₁ x₂ h := congrArg Prod.fst h
  exact_ambient i := LinearMap.range_inl R (HZ i) (HU i)
  exact_open i := by
    rw [LinearMap.ker_zero]
    exact LinearMap.range_eq_top.mpr fun u ↦ ⟨(0, u), rfl⟩
  exact_local i := by
    rw [LinearMap.range_zero]
    ext z
    simp only [Submodule.mem_bot, LinearMap.mem_ker, LinearMap.inl_apply, Prod.mk_eq_zero,
      and_true]

/-- Direct-product graded cup algebra `(A_Z × A_U)` modeling `H^•(Z ⊔ U) = H^•(Z) × H^•(U)`. -/
def prodCupAlgebra {R : Type u} [CommRing R]
    {HZ HU : ℕ → Type v}
    [∀ i, AddCommGroup (HZ i)] [∀ i, Module R (HZ i)]
    [∀ i, AddCommGroup (HU i)] [∀ i, Module R (HU i)]
    (AZ : GradedCupAlgebra R HZ) (AU : GradedCupAlgebra R HU) :
    GradedCupAlgebra R (fun i ↦ HZ i × HU i) where
  one := (AZ.one, AU.one)
  cup i j k h :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (AZ.cup i j k h x.1 y.1, AU.cup i j k h x.2 y.2)
          map_add' := fun _ _ ↦ Prod.ext (map_add _ _ _) (map_add _ _ _)
          map_smul' := fun _ _ ↦ Prod.ext (map_smul _ _ _) (map_smul _ _ _) }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ Prod.ext
        (congrArg (fun f : HZ j →ₗ[R] HZ k ↦ f y.1) (map_add (AZ.cup i j k h) x₁.1 x₂.1))
        (congrArg (fun f : HU j →ₗ[R] HU k ↦ f y.2) (map_add (AU.cup i j k h) x₁.2 x₂.2))
      map_smul' := fun a x ↦ LinearMap.ext fun y ↦ Prod.ext
        (congrArg (fun f : HZ j →ₗ[R] HZ k ↦ f y.1) (map_smul (AZ.cup i j k h) a x.1))
        (congrArg (fun f : HU j →ₗ[R] HU k ↦ f y.2) (map_smul (AU.cup i j k h) a x.2)) }
  one_cup j x := Prod.ext (AZ.one_cup j x.1) (AU.one_cup j x.2)
  cup_one i x := Prod.ext (AZ.cup_one i x.1) (AU.cup_one i x.2)
  cup_assoc h₁ h₂ h₃ h₄ x y z :=
    Prod.ext (AZ.cup_assoc h₁ h₂ h₃ h₄ x.1 y.1 z.1) (AU.cup_assoc h₁ h₂ h₃ h₄ x.2 y.2 z.2)
  cup_comm h₁ h₂ x y :=
    Prod.ext (AZ.cup_comm h₁ h₂ x.1 y.1) (AU.cup_comm h₁ h₂ x.2 y.2)

/-- Purity stalk carrier concentrated in a single degree `q₀` with value `TateTwistMod ℓ n r`. -/
structure PureDegreeStalk (ℓ n q₀ : ℕ) (r : ℤ) (q : ℕ) : Type where
  /-- Underlying Tate-twist value (forced to `0` when `q ≠ q₀`). -/
  val : TateTwistMod ℓ n r
  /-- Vanishing outside degree `q₀`. -/
  vanish : q ≠ q₀ → val = 0

namespace PureDegreeStalk

/-- Extensionality for `PureDegreeStalk`. -/
theorem ext {ℓ n q₀ : ℕ} {r : ℤ} {q : ℕ} {x y : PureDegreeStalk ℓ n q₀ r q}
    (h : x.val = y.val) : x = y := by
  cases x
  cases y
  congr

/-- Scoped `AddCommGroup` on `PureDegreeStalk`. -/
scoped instance instAddCommGroup (ℓ n q₀ : ℕ) (r : ℤ) (q : ℕ) :
    AddCommGroup (PureDegreeStalk ℓ n q₀ r q) where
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

/-- Scoped `Module (ZMod (ℓ ^ n))` on `PureDegreeStalk`. -/
scoped instance instModule (ℓ n q₀ : ℕ) (r : ℤ) (q : ℕ) :
    Module (ZMod (ℓ ^ n)) (PureDegreeStalk ℓ n q₀ r q) where
  smul a x := ⟨a • x.val, fun h ↦ by rw [x.vanish h, smul_zero]⟩
  one_smul x := ext (one_smul _ x.val)
  mul_smul a b x := ext (mul_smul a b x.val)
  smul_zero a := ext (smul_zero a)
  smul_add a x y := ext (smul_add a x.val y.val)
  add_smul a b x := ext (add_smul a b x.val)
  zero_smul x := ext (zero_smul _ x.val)

/-- Isomorphism `PureDegreeStalk ℓ n q₀ r q₀ ≃ₗ TateTwistMod ℓ n r` at the concentrated degree. -/
def atDegEquiv (ℓ n q₀ : ℕ) (r : ℤ) :
    PureDegreeStalk ℓ n q₀ r q₀ ≃ₗ[ZMod (ℓ ^ n)] TateTwistMod ℓ n r where
  toFun x := x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v, fun h ↦ False.elim (h rfl)⟩
  left_inv _ := ext rfl
  right_inv _ := rfl

end PureDegreeStalk

open scoped PureDegreeStalk

/-- Ground realization 1 for `SmoothPurityPair`: codimension-`0` clopen summand `Z ↪ Z ⊔ U` for any
graded cup algebras `AZ`, `AU` over `ZMod (ℓ ^ n)` (specialized to level `0` universes). -/
def clopenSummandPurityPair (ℓ n : ℕ)
    {HZ HU : ℕ → Type}
    [∀ i, AddCommGroup (HZ i)] [∀ i, Module (ZMod (ℓ ^ n)) (HZ i)]
    [∀ i, AddCommGroup (HU i)] [∀ i, Module (ZMod (ℓ ^ n)) (HU i)]
    (AZ : GradedCupAlgebra (ZMod (ℓ ^ n)) HZ)
    (AU : GradedCupAlgebra (ZMod (ℓ ^ n)) HU) :
    SmoothPurityPair ℓ n 0 HZ (fun i ↦ HZ i × HU i) HZ HU (PureDegreeStalk ℓ n 0 0) where
  algX := prodCupAlgebra AZ AU
  algZ := AZ
  pullbackClosed i := LinearMap.fst (ZMod (ℓ ^ n)) (HZ i) (HU i)
  pullbackClosed_one := rfl
  pullbackClosed_cup _ _ _ := rfl
  supportComplex := clopenSummandSupportComplex (ZMod (ℓ ^ n)) HZ HU
  purityStalk_vanish q hq := ⟨fun x y ↦ PureDegreeStalk.ext
    ((x.vanish hq).trans (y.vanish hq).symm)⟩
  purityStalkEquiv := PureDegreeStalk.atDegEquiv ℓ n 0 0
  local_vanish_below i hi := False.elim (Nat.not_lt_zero i hi)
  purityEquiv k i h := by
    have hk : k = i := by omega
    subst hk
    exact LinearEquiv.refl (ZMod (ℓ ^ n)) (HZ k)

/-! ### 4. Ground Realization 2: Projective Hyperplane `ℙ^d ↪ ℙ^(d+1)` (`c = 1`) -/

/-- Local cohomology carrier `H^i_{ℙ^d}(ℙ^(d+1), R)`: equal to `R` in even degrees
`2 ≤ i ≤ 2 * (d + 1)` and `0` otherwise. -/
structure HyperplaneLocalMod (R : Type u) [CommRing R] (d i : ℕ) : Type u where
  /-- Scalar coefficient (forced to `0` when `i < 2`, `i` odd, or `i > 2 * (d + 1)`). -/
  coeff : R
  /-- Purity vanishing below degree `2`, in odd degrees, and above `2 * (d + 1)`. -/
  vanish : ¬ (2 ≤ i ∧ i % 2 = 0 ∧ i ≤ 2 * (d + 1)) → coeff = 0

namespace HyperplaneLocalMod

/-- Extensionality for `HyperplaneLocalMod`. -/
theorem ext {R : Type u} [CommRing R] {d i : ℕ} {x y : HyperplaneLocalMod R d i}
    (h : x.coeff = y.coeff) : x = y := by
  cases x
  cases y
  congr

/-- Scoped `AddCommGroup` on `HyperplaneLocalMod`. -/
scoped instance instAddCommGroup (R : Type u) [CommRing R] (d i : ℕ) :
    AddCommGroup (HyperplaneLocalMod R d i) where
  zero := ⟨0, fun _ ↦ rfl⟩
  add x y := ⟨x.coeff + y.coeff, fun h ↦ by rw [x.vanish h, y.vanish h, add_zero]⟩
  neg x := ⟨-x.coeff, fun h ↦ by rw [x.vanish h, neg_zero]⟩
  sub x y := ⟨x.coeff - y.coeff, fun h ↦ by rw [x.vanish h, y.vanish h, sub_zero]⟩
  nsmul k x := ⟨k • x.coeff, fun h ↦ by rw [x.vanish h, smul_zero]⟩
  zsmul k x := ⟨k • x.coeff, fun h ↦ by rw [x.vanish h, smul_zero]⟩
  add_assoc x y z := ext (add_assoc x.coeff y.coeff z.coeff)
  zero_add x := ext (zero_add x.coeff)
  add_zero x := ext (add_zero x.coeff)
  nsmul_zero x := ext (zero_nsmul x.coeff)
  nsmul_succ k x := ext (succ_nsmul x.coeff k)
  zsmul_zero' x := ext (zero_zsmul x.coeff)
  zsmul_succ' k x := ext (SubNegMonoid.zsmul_succ' k x.coeff)
  zsmul_neg' k x := ext (SubNegMonoid.zsmul_neg' k x.coeff)
  neg_add_cancel x := ext (neg_add_cancel x.coeff)
  add_comm x y := ext (add_comm x.coeff y.coeff)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.coeff y.coeff)

/-- Scoped `Module R` on `HyperplaneLocalMod`. -/
scoped instance instModule (R : Type u) [CommRing R] (d i : ℕ) :
    Module R (HyperplaneLocalMod R d i) where
  smul a x := ⟨a * x.coeff, fun h ↦ by rw [x.vanish h, mul_zero]⟩
  one_smul x := ext (one_mul x.coeff)
  mul_smul a b x := ext (mul_assoc a b x.coeff)
  smul_zero a := ext (mul_zero a)
  smul_add a x y := ext (mul_add a x.coeff y.coeff)
  add_smul a b x := ext (right_distrib a b x.coeff)
  zero_smul x := ext (zero_mul x.coeff)

end HyperplaneLocalMod

open scoped HyperplaneLocalMod

/-- Ground realization 2 for `LocalSupportComplex`: hyperplane pair `(ℙ^(d+1), ℙ^d)` with affine
complement `U = 𝔸^(d+1)` (`H^0(𝔸^(d+1)) = R`, `H^{>0}(𝔸^(d+1)) = 0`). -/
def hyperplaneSupportComplex (R : Type u) [CommRing R] (d : ℕ) :
    LocalSupportComplex R (HyperplaneLocalMod R d)
      (ProjCohomMod R (d + 1)) (FiniteEtaleCohomMod R 1) where
  forgetSupport i :=
    { toFun := fun z ↦ ⟨z.coeff, fun hnot ↦ z.vanish fun h ↦ hnot ⟨h.2.1, h.2.2⟩⟩
      map_add' := fun _ _ ↦ ProjCohomMod.ext rfl
      map_smul' := fun _ _ ↦ ProjCohomMod.ext rfl }
  restrictOpen i :=
    { toFun := fun x ↦ ⟨fun _ ↦ if i = 0 then x.coeff else 0, fun hi ↦ by
        ext _
        simp only [hi, ite_false]
        rfl⟩
      map_add' := fun x₁ x₂ ↦ by
        apply FiniteEtaleCohomMod.ext
        ext _
        change (if i = 0 then x₁.coeff + x₂.coeff else 0) =
          (if i = 0 then x₁.coeff else 0) + (if i = 0 then x₂.coeff else 0)
        split_ifs
        · rfl
        · exact (add_zero 0).symm
      map_smul' := fun a x ↦ by
        apply FiniteEtaleCohomMod.ext
        ext _
        change (if i = 0 then a * x.coeff else 0) = a * (if i = 0 then x.coeff else 0)
        split_ifs
        · rfl
        · exact (mul_zero a).symm }
  excisionConnecting _ := 0
  injective_forget_zero z₁ z₂ h := HyperplaneLocalMod.ext (congrArg ProjCohomMod.coeff h)
  exact_ambient i := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨z, rfl⟩
      apply FiniteEtaleCohomMod.ext
      ext _
      change (if i = 0 then z.coeff else 0) = 0
      by_cases hi0 : i = 0
      · subst hi0
        simp only [ite_true]
        exact z.vanish (by omega)
      · simp only [hi0, ite_false]
    · intro hx
      by_cases hi0 : i = 0
      · subst hi0
        have hx0 : x.coeff = 0 := by
          have hv : (if (0 : ℕ) = 0 then x.coeff else 0) = 0 :=
            congrFun (congrArg FiniteEtaleCohomMod.vec hx) 0
          simpa only [ite_true] using hv
        refine ⟨0, ProjCohomMod.ext hx0.symm⟩
      · refine ⟨⟨x.coeff, fun hnot ↦ x.vanish fun h ↦ hnot ⟨by omega, h.1, h.2⟩⟩,
          ProjCohomMod.ext rfl⟩
  exact_open i := by
    rw [LinearMap.ker_zero]
    ext u
    simp only [Submodule.mem_top, iff_true, LinearMap.mem_range]
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨⟨u.vec 0, fun h ↦ False.elim (h ⟨rfl, Nat.zero_le _⟩)⟩, ?_⟩
      apply FiniteEtaleCohomMod.ext
      ext ⟨s, hs⟩
      have hs0 : s = 0 := by omega
      subst hs0
      rfl
    · refine ⟨0, ?_⟩
      apply FiniteEtaleCohomMod.ext
      rw [u.vanish hi0]
      ext _
      simp only [hi0, ite_false]
      rfl
  exact_local i := by
    rw [LinearMap.range_zero]
    ext z
    simp only [Submodule.mem_bot, LinearMap.mem_ker]
    constructor
    · rintro rfl
      rfl
    · intro hz
      exact HyperplaneLocalMod.ext (congrArg ProjCohomMod.coeff hz)

/-- Ground realization 2 for `SmoothPurityPair`: codimension-`1` hyperplane inclusion
`ℙ^d ↪ ℙ^(d+1)` over `ZMod (ℓ ^ n)` with affine complement `𝔸^(d+1)`. -/
def hyperplanePurityPair (ℓ n d : ℕ) :
    SmoothPurityPair ℓ n 1
      (ProjCohomMod (ZMod (ℓ ^ n)) d)
      (ProjCohomMod (ZMod (ℓ ^ n)) (d + 1))
      (HyperplaneLocalMod (ZMod (ℓ ^ n)) d)
      (FiniteEtaleCohomMod (ZMod (ℓ ^ n)) 1)
      (PureDegreeStalk ℓ n 2 (-1)) where
  algX := projectiveCupAlgebra (ZMod (ℓ ^ n)) (d + 1)
  algZ := projectiveCupAlgebra (ZMod (ℓ ^ n)) d
  pullbackClosed j :=
    { toFun := fun x ↦ ⟨if j % 2 = 0 ∧ j ≤ 2 * d then x.coeff else 0,
        fun hnot ↦ by simp only [hnot, ite_false]⟩
      map_add' := fun x₁ x₂ ↦ by
        apply ProjCohomMod.ext
        change (if j % 2 = 0 ∧ j ≤ 2 * d then x₁.coeff + x₂.coeff else 0) =
          (if j % 2 = 0 ∧ j ≤ 2 * d then x₁.coeff else 0) +
            (if j % 2 = 0 ∧ j ≤ 2 * d then x₂.coeff else 0)
        split_ifs
        · rfl
        · exact (add_zero 0).symm
      map_smul' := fun a x ↦ by
        apply ProjCohomMod.ext
        change (if j % 2 = 0 ∧ j ≤ 2 * d then a * x.coeff else 0) =
          a * (if j % 2 = 0 ∧ j ≤ 2 * d then x.coeff else 0)
        split_ifs
        · rfl
        · exact (mul_zero a).symm }
  pullbackClosed_one := by
    apply ProjCohomMod.ext
    change (if 0 % 2 = 0 ∧ 0 ≤ 2 * d then (1 : ZMod (ℓ ^ n)) else 0) = 1
    simp only [Nat.zero_mod, Nat.zero_le, and_self, ite_true]
  pullbackClosed_cup {i j k} h x₁ x₂ := by
    apply ProjCohomMod.ext
    change (if k % 2 = 0 ∧ k ≤ 2 * d then
        (if k % 2 = 0 ∧ k ≤ 2 * (d + 1) then x₁.coeff * x₂.coeff else 0) else 0) =
      (if k % 2 = 0 ∧ k ≤ 2 * d then
        (if i % 2 = 0 ∧ i ≤ 2 * d then x₁.coeff else 0) *
          (if j % 2 = 0 ∧ j ≤ 2 * d then x₂.coeff else 0)
      else 0)
    by_cases hk : k % 2 = 0 ∧ k ≤ 2 * d
    · have hk1 : k % 2 = 0 ∧ k ≤ 2 * (d + 1) := ⟨hk.1, by omega⟩
      simp only [hk, hk1, and_self, ite_true]
      by_cases hi : i % 2 = 0
      · have hi_cond : i % 2 = 0 ∧ i ≤ 2 * d := ⟨hi, by omega⟩
        have hj_cond : j % 2 = 0 ∧ j ≤ 2 * d := ⟨by omega, by omega⟩
        simp only [hi_cond, hj_cond, and_self, ite_true]
      · have hnoti1 : ¬ (i % 2 = 0 ∧ i ≤ 2 * (d + 1)) := fun hc ↦ hi hc.1
        have hnoti0 : ¬ (i % 2 = 0 ∧ i ≤ 2 * d) := fun hc ↦ hi hc.1
        rw [x₁.vanish hnoti1]
        simp only [hnoti0, ite_false, zero_mul]
    · simp only [hk, ite_false]
  supportComplex := hyperplaneSupportComplex (ZMod (ℓ ^ n)) d
  purityStalk_vanish q hq := ⟨fun x y ↦ PureDegreeStalk.ext
    ((x.vanish hq).trans (y.vanish hq).symm)⟩
  purityStalkEquiv := PureDegreeStalk.atDegEquiv ℓ n 2 (-1)
  local_vanish_below i hi := ⟨fun x y ↦ HyperplaneLocalMod.ext
    ((x.vanish (by omega)).trans (y.vanish (by omega)).symm)⟩
  purityEquiv k i h :=
    { toFun := fun y ↦ ⟨y.coeff, fun hnot ↦ y.vanish fun hy ↦ hnot ⟨by omega, by omega, by omega⟩⟩
      map_add' := fun _ _ ↦ HyperplaneLocalMod.ext rfl
      map_smul' := fun _ _ ↦ HyperplaneLocalMod.ext rfl
      invFun := fun z ↦ ⟨z.coeff, fun hnot ↦ z.vanish fun hz ↦ hnot ⟨by omega, by omega⟩⟩
      left_inv := fun _ ↦ ProjCohomMod.ext rfl
      right_inv := fun _ ↦ HyperplaneLocalMod.ext rfl }

/-- Exact trace agreement `gysinPurity = gysinPoincareAdjoint` on `hyperplanePurityPair`. -/
theorem hyperplanePurityPair_trace_agreement (ℓ n : ℕ) [NeZero ℓ] (d : ℕ)
    {k i j : ℕ} (hk : k + 2 * 1 = i) (hij : i + j = 2 * (d + 1)) :
    (hyperplanePurityPair ℓ n d).gysinPurity hk =
      gysinPoincareAdjoint
        (projectiveSpacePoincare ℓ n (d + 1)) (projectiveSpacePoincare ℓ n d)
        rfl (hyperplanePurityPair ℓ n d).pullbackClosed hk hij := by
  apply SmoothPurityPair.gysinPurity_eq_gysinPoincareAdjoint
  intro y x
  change (if (2 * (d + 1)) % 2 = 0 ∧ 2 * (d + 1) ≤ 2 * (d + 1) then y.coeff * x.coeff else 0) =
    (if (2 * d) % 2 = 0 ∧ 2 * d ≤ 2 * d then
      y.coeff * (if j % 2 = 0 ∧ j ≤ 2 * d then x.coeff else 0) else 0)
  have htop1 : (2 * (d + 1)) % 2 = 0 ∧ 2 * (d + 1) ≤ 2 * (d + 1) := ⟨by omega, le_refl _⟩
  have htop0 : (2 * d) % 2 = 0 ∧ 2 * d ≤ 2 * d := ⟨by omega, le_refl _⟩
  simp only [htop1, htop0, and_self, ite_true]
  by_cases hy : k % 2 = 0 ∧ k ≤ 2 * d
  · have hj : j % 2 = 0 ∧ j ≤ 2 * d := ⟨by omega, by omega⟩
    simp only [hj, and_self, ite_true]
  · rw [y.vanish hy, zero_mul, zero_mul]

/-- Non-degeneracy witness on `hyperplanePurityPair`: for `1 < ℓ ^ n`, the fundamental hyperplane
class `[H] = (hyperplanePurityPair ℓ n d).fundamentalClass` equals `projectiveHyperplaneClass` and
is nonzero. -/
theorem hyperplanePurityPair_fundamentalClass_ne_zero {ℓ n : ℕ} (hcard : 1 < ℓ ^ n)
    (d : ℕ) :
    (hyperplanePurityPair ℓ n d).fundamentalClass =
      projectiveHyperplaneClass (ZMod (ℓ ^ n)) (by omega : 1 ≤ d + 1) ∧
      (hyperplanePurityPair ℓ n d).fundamentalClass ≠ 0 := by
  have heq : (hyperplanePurityPair ℓ n d).fundamentalClass =
      projectiveHyperplaneClass (ZMod (ℓ ^ n)) (by omega : 1 ≤ d + 1) :=
    ProjCohomMod.ext rfl
  refine ⟨heq, ?_⟩
  intro h0
  have h10 : (1 : ZMod (ℓ ^ n)) = 0 := congrArg ProjCohomMod.coeff (heq.symm.trans h0)
  have hval : (1 : ZMod (ℓ ^ n)).val = (0 : ZMod (ℓ ^ n)).val := congrArg ZMod.val h10
  rw [@ZMod.val_one (ℓ ^ n) ⟨hcard⟩, ZMod.val_zero] at hval
  exact Nat.one_ne_zero hval

end AlgebraicGeometry.EtaleCohomology

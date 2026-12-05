module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Prescription
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Corestriction.Transitivity
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Naturality
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Product
public import TauCeti.RepresentationTheory.Homological.ContCohomology.LongExact
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.ZModTwist

/-!
# Tate-Twisted Continuous Galois Cohomology and Projection Formulas

This module develops the general cohomological foundations used in Soulé's construction of
norm-compatible $p$-adic cohomology classes:

* **Projection formulas in degree $(1, 0)$**:
  `smul_subgroupInclusion_eq`, `explicitCor1_explicitCoeff1`, `explicitCor1Le_explicitCoeff1`,
  `explicitCor1_explicitCup10_explicitRes0`, and `explicitCor1Le_explicitCup10_explicitRes0Le`.
* **Tate-twisted coefficients and pairings**:
  `absCyclotomicChar`, `tateTwistChar`, `TateTwist`, `tateTwistPairing`, and
  `tateTwistPairingOneSub`.
* **Continuous $p$-adic inverse-limit cohomology**:
  `ContinuousH1ZpTwist`, its `AddCommGroup` and `Module ℤ_[p]` structures,
  `ContinuousH1ZpTwist.ofStepCompat`, and $\mathbb{Z}_p$-torsion-freeness under vanishing of
  $H^0$ modulo $p$ (`noZeroSMulDivisors_continuousH1ZpTwist_of_subsingleton_H0`).
* **Unramified cohomology outside a set of places**:
  `unramifiedH1Outside`, `unramifiedH1Outside_mono`, `explicitCoeff1_mem_unramifiedH1Outside`,
  and `explicitCup10_mem_unramifiedH1Outside`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open TauCeti TauCeti.ContCohomology

namespace NumberField.CyclotomicSoule

/-! ## Section 1: Degree-(1, 0) Projection Formula and Corestriction Naturality -/

section ProjectionFormula

section RestrictHom

variable {G M N : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]
  [AddCommGroup N] [DistribMulAction G N]

/-- Restrict a `G`-equivariant additive homomorphism to a subgroup `U ≤ G`. -/
def restrictDistribMulActionHom (U : Subgroup G) (f : M →+[G] N) : M →+[U] N where
  toAddMonoidHom := f.toAddMonoidHom
  map_smul' u m := f.map_smul (u : G) m

@[simp] theorem restrictDistribMulActionHom_apply (U : Subgroup G) (f : M →+[G] N) (m : M) :
    restrictDistribMulActionHom U f m = f m := by rfl

/-- Restrict a `U`-equivariant additive homomorphism to a smaller subgroup `V ≤ U`. -/
def restrictSubgroupDistribMulActionHom {U V : Subgroup G} (hVU : V ≤ U) (f : M →+[U] N) :
    M →+[V] N where
  toAddMonoidHom := f.toAddMonoidHom
  map_smul' v m := f.map_smul ⟨(v : G), hVU v.2⟩ m

@[simp] theorem restrictSubgroupDistribMulActionHom_apply {U V : Subgroup G} (hVU : V ≤ U)
    (f : M →+[U] N) (m : M) : restrictSubgroupDistribMulActionHom hVU f m = f m := by rfl

/-- Inclusion of subgroups `V ≤ U` is compatible with the identity map on any `G`-module. -/
theorem smul_subgroupInclusion_eq {U V : Subgroup G} (hVU : V ≤ U) (v : V) (n : N) :
    (AddMonoidHom.id N) (Subgroup.inclusion hVU v • n) = v • (AddMonoidHom.id N) n := by rfl

variable [TopologicalSpace M] [TopologicalSpace N]

/-- Restricting the group action of a continuous equivariant homomorphism preserves continuity. -/
@[simp] theorem continuous_restrictDistribMulActionHom (U : Subgroup G) (f : M →+[G] N)
    (hf : Continuous f) : Continuous (restrictDistribMulActionHom U f) :=
  hf.congr fun _ => rfl

/-- Restricting a continuous `U`-equivariant homomorphism to `V ≤ U` preserves continuity. -/
@[simp] theorem continuous_restrictSubgroupDistribMulActionHom {U V : Subgroup G} (hVU : V ≤ U)
    (f : M →+[U] N) (hf : Continuous f) : Continuous (restrictSubgroupDistribMulActionHom hVU f) :=
  hf.congr fun _ => rfl

end RestrictHom

variable {G M N P : Type*} [Group G] [TopologicalSpace G]
  [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M] [DistribMulAction G M]
  [ContinuousSMul G M] [AddCommGroup N] [TopologicalSpace N] [DistribMulAction G N]
  [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P] [DistribMulAction G P]
  [ContinuousSMul G P]

/-- Equality of coefficient maps induces equality on `explicitCoeff1`. -/
theorem explicitCoeff1_congr {H A B : Type*} [Group H] [TopologicalSpace H]
    [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [DistribMulAction H A]
    [ContinuousSMul H A] [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
    [DistribMulAction H B] [ContinuousSMul H B] {f₁ f₂ : A →+[H] B} (h : f₁ = f₂)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (x : H1 H A) :
    explicitCoeff1 H A f₁ hf₁ x = explicitCoeff1 H A f₂ hf₂ x := by subst h; rfl

/-- Corestriction in degree `1` commutes with equivariant continuous coefficient homomorphisms. -/
theorem explicitCor1_explicitCoeff1 [IsTopologicalAddGroup N] [ContinuousSMul G N]
    (U : Subgroup G) [U.FiniteIndex] [SeparatelyContinuousMul G]
    (hU : IsOpen (U : Set G)) (f : M →+[G] N) (hf : Continuous f) (x : H1 U M) :
    explicitCor1 G N U hU (explicitCoeff1 U M (restrictDistribMulActionHom U f)
        (continuous_restrictDistribMulActionHom U f hf) x) =
      explicitCoeff1 G M f hf (explicitCor1 G M U hU x) := by
  rw [explicitCoeff1_eq_explicitMap1, explicitCoeff1_eq_explicitMap1, DFunLike.congr_fun
    (explicitMap1_congr_of_eq U M U N (.id U) (.id U)
      ((restrictDistribMulActionHom U f : M →+[U] N) : M →+ N) (f : M →+ N)
      (hf := continuous_restrictDistribMulActionHom U f hf) (hq := hf)
      (hφ := fun g m => (restrictDistribMulActionHom U f).map_smul g m)
      (hψ := fun g m => f.map_smul (g : G) m) rfl (AddMonoidHom.ext fun _ => rfl)) x]
  exact explicitCor1_explicitMap1_id G M U hU (f : M →+ N) hf (fun g m => f.map_smul g m) x

/-- Naturality of `explicitCoeff1` with respect to `explicitMap1` along commuting squares. -/
theorem explicitCoeff1_explicitMap1_comm {G₁ G₂ M₁ M₂ N₁ N₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    [AddCommGroup M₁] [TopologicalSpace M₁] [IsTopologicalAddGroup M₁] [DistribMulAction G₁ M₁]
    [ContinuousSMul G₁ M₁] [AddCommGroup M₂] [TopologicalSpace M₂] [IsTopologicalAddGroup M₂]
    [DistribMulAction G₂ M₂] [ContinuousSMul G₂ M₂] [AddCommGroup N₁] [TopologicalSpace N₁]
    [IsTopologicalAddGroup N₁] [DistribMulAction G₁ N₁] [ContinuousSMul G₁ N₁] [AddCommGroup N₂]
    [TopologicalSpace N₂] [IsTopologicalAddGroup N₂] [DistribMulAction G₂ N₂]
    [ContinuousSMul G₂ N₂] (φ : G₂ →ₜ* G₁) (f : M₁ →+ M₂) (hf : Continuous f)
    (heqM : ∀ (g : G₂) (m : M₁), f (φ g • m) = g • f m) (f' : N₁ →+ N₂) (hf' : Continuous f')
    (heqN : ∀ (g : G₂) (n : N₁), f' (φ g • n) = g • f' n) (α₁ : M₁ →+[G₁] N₁) (hα₁ : Continuous α₁)
    (α₂ : M₂ →+[G₂] N₂) (hα₂ : Continuous α₂) (hsq : ∀ m : M₁, α₂ (f m) = f' (α₁ m))
    (x : H1 G₁ M₁) :
    explicitCoeff1 G₂ M₂ α₂ hα₂ (explicitMap1 G₁ M₁ G₂ M₂ φ f hf heqM x) =
      explicitMap1 G₁ N₁ G₂ N₂ φ f' hf' heqN (explicitCoeff1 G₁ M₁ α₁ hα₁ x) := by
  rw [explicitCoeff1_eq_explicitMap1, explicitCoeff1_eq_explicitMap1]
  have hL := (DFunLike.congr_fun (explicitMap1_comp G₁ M₁ G₂ M₂ φ f hf heqM G₂ N₂ (.id G₂)
    (α₂ : M₂ →+ N₂) hα₂ (fun g m => α₂.map_smul g m)) x).symm
  have hR := (DFunLike.congr_fun (explicitMap1_comp G₁ M₁ G₁ N₁ (.id G₁) (α₁ : M₁ →+ N₁) hα₁
    (fun g m => α₁.map_smul g m) G₂ N₂ φ f' hf' heqN) x).symm
  rw [AddMonoidHom.comp_apply] at hL hR; rw [hL, hR]
  exact DFunLike.congr_fun (explicitMap1_congr_of_eq G₁ M₁ G₂ N₂ _ _ _ _
    (ContinuousMonoidHom.ext fun _ => rfl) (AddMonoidHom.ext hsq)) x

/-- Compatibility of `subgroupOfContinuousMulEquivOfLe` with the restricted module action. -/
theorem smul_subgroupOf_eq {A : Type*} [AddCommGroup A]
    [DistribMulAction G A] {U V : Subgroup G} (hVU : V ≤ U) (v : V.subgroupOf U) (a : A) :
    (AddMonoidHom.id A)
      ((Subgroup.subgroupOfContinuousMulEquivOfLe hVU : V.subgroupOf U →ₜ* V) v • a) =
      v • (AddMonoidHom.id A) a := by
  simpa only [AddMonoidHom.id_apply, ContinuousMonoidHom.coe_coe, MonoidHom.coe_ofClass] using
    Subgroup.subgroupOfContinuousMulEquivOfLe_smul (M := A) hVU v a

/-- Express `explicitCor1Le` as `explicitCor1` composed with transport to `V.subgroupOf U`. -/
theorem explicitCor1Le_eq_explicitCor1_explicitMap1 {A : Type*}
    [SeparatelyContinuousMul G] [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [DistribMulAction G A] [ContinuousSMul G A]
    (U V : Subgroup G) (hVU : V ≤ U) [(V.subgroupOf U).FiniteIndex]
    (hV : IsOpen ((V.subgroupOf U : Subgroup U) : Set U)) (y : H1 V A) :
    explicitCor1Le G A U V hVU hV y = explicitCor1 U A (V.subgroupOf U) hV
      (explicitMap1 V A (V.subgroupOf U) A
        (Subgroup.subgroupOfContinuousMulEquivOfLe hVU : V.subgroupOf U →ₜ* V)
        (.id A) continuous_id (smul_subgroupOf_eq hVU) y) := by
  induction y using QuotientAddGroup.induction_on with
  | H _ => rw [explicitCor1Le_mk, explicitMap1_mk, explicitCor1_mk]

/-- Relative corestriction in degree `1` commutes with `U`-equivariant continuous coefficient
homomorphisms. -/
theorem explicitCor1Le_explicitCoeff1 [IsTopologicalAddGroup N] [ContinuousSMul G N]
    (U V : Subgroup G) (hVU : V ≤ U) [(V.subgroupOf U).FiniteIndex] [SeparatelyContinuousMul G]
    (hV : IsOpen ((V.subgroupOf U : Subgroup U) : Set U))
    (f : M →+[U] N) (hf : Continuous f) (x : H1 V M) :
    explicitCor1Le G N U V hVU hV (explicitCoeff1 V M (restrictSubgroupDistribMulActionHom hVU f)
        (continuous_restrictSubgroupDistribMulActionHom hVU f hf) x) =
      explicitCoeff1 U M f hf (explicitCor1Le G M U V hVU hV x) := by
  rw [explicitCor1Le_eq_explicitCor1_explicitMap1 U V hVU hV,
    explicitCor1Le_eq_explicitCor1_explicitMap1 U V hVU hV,
    ← explicitCoeff1_explicitMap1_comm
      (Subgroup.subgroupOfContinuousMulEquivOfLe hVU : V.subgroupOf U →ₜ* V)
      (.id M) continuous_id (smul_subgroupOf_eq hVU) (.id N) continuous_id
      (smul_subgroupOf_eq hVU) (restrictSubgroupDistribMulActionHom hVU f)
      (continuous_restrictSubgroupDistribMulActionHom hVU f hf)
      (restrictDistribMulActionHom (V.subgroupOf U) f)
      (continuous_restrictDistribMulActionHom (V.subgroupOf U) f hf) (fun _ => rfl) x]
  exact explicitCor1_explicitCoeff1 (G := U) (V.subgroupOf U) hV f hf _

/-- **Degree-(1, 0) projection formula for corestriction**: `cor¹(x ∪ res⁰(y)) = cor¹(x) ∪ y`. -/
theorem explicitCor1_explicitCup10_explicitRes0 (U : Subgroup G) [U.FiniteIndex]
    [SeparatelyContinuousMul G] (hU : IsOpen (U : Set G)) (μ : M →+ N →+ P)
    (hμ : Continuous (fun q : M × N => μ q.1 q.2))
    (hequiv : ∀ (g : G) (m : M) (n : N), μ (g • m) (g • n) = g • μ m n)
    (x : H1 U M) (y : H0 G N) :
    explicitCor1 G P U hU (explicitCup10 U M N P μ hμ (fun u m n => hequiv u m n) x
        (explicitRes0 G N U y)) =
      explicitCup10 G M N P μ hμ hequiv (explicitCor1 G M U hU x) y := by
  rw [explicitCup10_apply, explicitCup10_apply, explicitCoeff1_congr
    (by ext m; simp [pairingRight_apply, coe_explicitRes0] :
      pairingRight (G := U) μ (fun u m n => hequiv u m n) (explicitRes0 G N U y) =
        restrictDistribMulActionHom U (pairingRight (G := G) μ hequiv y))
    _ (continuous_restrictDistribMulActionHom U _ (continuous_pairingRight μ hequiv hμ y)) x]
  exact explicitCor1_explicitCoeff1 U hU _ (continuous_pairingRight μ hequiv hμ y) x

/-- **Relative degree-(1, 0) projection formula for `V ≤ U ≤ G`**:
`cor¹_{V/U}(x ∪ res⁰_{U/V}(y)) = cor¹_{V/U}(x) ∪ y`. -/
theorem explicitCor1Le_explicitCup10_explicitRes0Le (U V : Subgroup G) (hVU : V ≤ U)
    [(V.subgroupOf U).FiniteIndex] [SeparatelyContinuousMul G]
    (hV : IsOpen ((V.subgroupOf U : Subgroup U) : Set U)) (μ : M →+ N →+ P)
    (hμ : Continuous (fun q : M × N => μ q.1 q.2))
    (hequiv : ∀ (g : G) (m : M) (n : N), μ (g • m) (g • n) = g • μ m n)
    (x : H1 V M) (y : H0 U N) :
    explicitCor1Le G P U V hVU hV (explicitCup10 V M N P μ hμ (fun v m n => hequiv v m n) x
        (explicitMap0 U N (Subgroup.inclusion hVU) (.id N) (smul_subgroupInclusion_eq hVU) y)) =
      explicitCup10 U M N P μ hμ (fun u m n => hequiv u m n)
        (explicitCor1Le G M U V hVU hV x) y := by
  rw [explicitCup10_apply, explicitCup10_apply, explicitCoeff1_congr
    (by ext m; simp only [pairingRight_apply, restrictSubgroupDistribMulActionHom_apply]
        exact congrArg (μ m) (coe_explicitMap0 U N _ _ (smul_subgroupInclusion_eq hVU) y) :
      pairingRight (G := V) μ (fun v m n => hequiv v m n)
          (explicitMap0 U N (Subgroup.inclusion hVU) (.id N) (smul_subgroupInclusion_eq hVU) y) =
        restrictSubgroupDistribMulActionHom hVU
          (pairingRight (G := U) μ (fun u m n => hequiv u m n) y))
    _ (continuous_restrictSubgroupDistribMulActionHom hVU _
      (continuous_pairingRight (G := U) μ (fun u m n => hequiv u m n) hμ y)) x]
  exact explicitCor1Le_explicitCoeff1 U V hVU hV _
    (continuous_pairingRight (G := U) μ (fun u m n => hequiv u m n) hμ y) x

end ProjectionFormula

/-! ## Section 2: Tate-Twisted Coefficients and Equivariant Bilinear Pairing -/

section TateTwist

/-- The continuous $p$-adic cyclotomic character on `AbsoluteGaloisGroup K`. -/
noncomputable def absCyclotomicChar (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] :
    AbsoluteGaloisGroup K →ₜ* ℤ_[p]ˣ :=
  (continuousLocalCyclotomicCharacter p K).comp
    ((absoluteGaloisGroupRestrictEquiv K).symm :
      AbsoluteGaloisGroup K →ₜ* Field.absoluteGaloisGroup K)

@[simp] theorem absCyclotomicChar_apply (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    (τ : AbsoluteGaloisGroup K) :
    absCyclotomicChar K p τ =
      localCyclotomicCharacter p K ((absoluteGaloisGroupRestrictEquiv K).symm τ) :=
  continuousLocalCyclotomicCharacter_apply p K ((absoluteGaloisGroupRestrictEquiv K).symm τ)

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]

/-- The `i`-th integer power of a continuous $p$-adic character `χ : G →ₜ* ℤ_[p]ˣ`. -/
noncomputable def tateTwistChar (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) : G →ₜ* ℤ_[p]ˣ where
  toFun g := (χ g) ^ i
  map_one' := by simp
  map_mul' _ _ := by simp [mul_zpow]
  continuous_toFun := (continuous_zpow i).comp χ.continuous

@[simp] theorem tateTwistChar_apply (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (g : G) :
    tateTwistChar χ i g = (χ g) ^ i := by rfl

@[simp] theorem tateTwistChar_one (χ : G →ₜ* ℤ_[p]ˣ) : tateTwistChar χ 1 = χ := by ext g; simp

/-- The finite Tate-twisted module `(ℤ / p^n ℤ)(i)` as `ZModTwist (tateTwistChar χ i) n`. -/
abbrev TateTwist (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (n : ℕ) := ZModTwist (tateTwistChar χ i) n

private def tateTwistMul (χ : G →ₜ* ℤ_[p]ˣ) (i j k : ℤ) (n : ℕ) :
    TateTwist χ i n →+ TateTwist χ j n →+ TateTwist χ k n where
  toFun x := ⟨⟨fun y => ⟨x.val * y.val⟩, ZModTwist.ext (by simp [ZModTwist.val_zero])⟩,
    fun _ _ => ZModTwist.ext (by simp [ZModTwist.val_add, mul_add])⟩
  map_zero' := by ext y; simp [ZModTwist.val_zero]
  map_add' _ _ := by ext y; simp [ZModTwist.val_add, add_mul]

private theorem tateTwistMul_smul (χ : G →ₜ* ℤ_[p]ˣ) {i j k : ℤ} (h : i + j = k) (n : ℕ) (g : G)
    (x : TateTwist χ i n) (y : TateTwist χ j n) :
    tateTwistMul χ i j k n (g • x) (g • y) = g • tateTwistMul χ i j k n x y := by
  subst h; apply ZModTwist.ext
  change (charScalar (tateTwistChar χ i) n g * x.val) *
      (charScalar (tateTwistChar χ j) n g * y.val) =
    charScalar (tateTwistChar χ (i + j)) n g * (x.val * y.val)
  simp only [charScalar_apply, tateTwistChar_apply, zpow_add, Units.val_mul, map_mul]; ring

/-- Bilinear multiplication pairing `(ℤ / p^n ℤ)(i) × (ℤ / p^n ℤ)(j) → (ℤ / p^n ℤ)(i + j)`. -/
def tateTwistPairing (χ : G →ₜ* ℤ_[p]ˣ) (i j : ℤ) (n : ℕ) :
    TateTwist χ i n →+ TateTwist χ j n →+ TateTwist χ (i + j) n :=
  tateTwistMul χ i j (i + j) n

@[simp] theorem val_tateTwistPairing (χ : G →ₜ* ℤ_[p]ˣ) (i j : ℤ) (n : ℕ)
    (x : TateTwist χ i n) (y : TateTwist χ j n) :
    (tateTwistPairing χ i j n x y).val = x.val * y.val := by rfl

/-- The bilinear pairing on finite Tate twists is continuous (for the discrete topology). -/
theorem continuous_tateTwistPairing (χ : G →ₜ* ℤ_[p]ˣ) (i j : ℤ) (n : ℕ) :
    Continuous (fun q : TateTwist χ i n × TateTwist χ j n => tateTwistPairing χ i j n q.1 q.2) :=
  continuous_of_discreteTopology

/-- The bilinear pairing on finite Tate twists is `G`-equivariant. -/
theorem tateTwistPairing_smul (χ : G →ₜ* ℤ_[p]ˣ) (i j : ℤ) (n : ℕ) (g : G)
    (x : TateTwist χ i n) (y : TateTwist χ j n) :
    tateTwistPairing χ i j n (g • x) (g • y) = g • tateTwistPairing χ i j n x y :=
  tateTwistMul_smul χ rfl n g x y

/-- The bilinear pairing on finite Tate twists commutes with `ZModTwist.reduce`. -/
theorem reduce_tateTwistPairing (χ : G →ₜ* ℤ_[p]ˣ) (i j : ℤ) {m n : ℕ} (h : m ≤ n)
    (x : TateTwist χ i n) (y : TateTwist χ j n) :
    ZModTwist.reduce (tateTwistChar χ (i + j)) h (tateTwistPairing χ i j n x y) =
      tateTwistPairing χ i j m (ZModTwist.reduce (tateTwistChar χ i) h x)
        (ZModTwist.reduce (tateTwistChar χ j) h y) :=
  ZModTwist.ext (by simp [ZModTwist.val_reduce, map_mul])

/-- Bilinear multiplication pairing `(ℤ / p^n ℤ)(1) × (ℤ / p^n ℤ)(i - 1) → (ℤ / p^n ℤ)(i)`. -/
def tateTwistPairingOneSub (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (n : ℕ) :
    TateTwist χ 1 n →+ TateTwist χ (i - 1) n →+ TateTwist χ i n :=
  tateTwistMul χ 1 (i - 1) i n

@[simp] theorem val_tateTwistPairingOneSub (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (n : ℕ)
    (x : TateTwist χ 1 n) (y : TateTwist χ (i - 1) n) :
    (tateTwistPairingOneSub χ i n x y).val = x.val * y.val := by rfl

/-- The `(1, i - 1) → i` Tate-twist pairing is continuous (for the discrete topology). -/
theorem continuous_tateTwistPairingOneSub (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (n : ℕ) :
    Continuous (fun q : TateTwist χ 1 n × TateTwist χ (i - 1) n =>
      tateTwistPairingOneSub χ i n q.1 q.2) :=
  continuous_of_discreteTopology

/-- The `(1, i - 1) → i` Tate-twist pairing is `G`-equivariant. -/
theorem tateTwistPairingOneSub_smul (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) (n : ℕ) (g : G)
    (x : TateTwist χ 1 n) (y : TateTwist χ (i - 1) n) :
    tateTwistPairingOneSub χ i n (g • x) (g • y) = g • tateTwistPairingOneSub χ i n x y :=
  tateTwistMul_smul χ (add_sub_cancel 1 i) n g x y

/-- The `(1, i - 1) → i` Tate-twist pairing commutes with `ZModTwist.reduce`. -/
theorem reduce_tateTwistPairingOneSub (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) {m n : ℕ} (h : m ≤ n)
    (x : TateTwist χ 1 n) (y : TateTwist χ (i - 1) n) :
    ZModTwist.reduce (tateTwistChar χ i) h (tateTwistPairingOneSub χ i n x y) =
      tateTwistPairingOneSub χ i m (ZModTwist.reduce (tateTwistChar χ 1) h x)
        (ZModTwist.reduce (tateTwistChar χ (i - 1)) h y) :=
  ZModTwist.ext (by simp [ZModTwist.val_reduce, map_mul])

end TateTwist

/-! ## Section 3: Continuous $p$-adic Inverse-Limit Cohomology and Torsion-Freeness -/

section ContinuousH1

variable {p : ℕ} [Fact p.Prime]

/-- An element of `H¹_cont(G, ℤ_p(i)) = lim_← H¹(G, (ℤ/p^n ℤ)(i))`. -/
structure ContinuousH1ZpTwist (G : Type*) [Group G] [TopologicalSpace G]
    (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) where
  /-- The component at level `n` in `H¹(G, (ℤ/p^n ℤ)(i))`. -/
  level : ∀ n : ℕ, H1 G (TateTwist χ i n)
  /-- Compatibility along `ZModTwist.reduce`. -/
  compat : ∀ ⦃m n : ℕ⦄ (h : m ≤ n),
    explicitCoeff1 G (TateTwist χ i n) (ZModTwist.reduce (tateTwistChar χ i) h)
      continuous_of_discreteTopology (level n) = level m

namespace ContinuousH1ZpTwist

variable {G : Type*} [Group G] [TopologicalSpace G] {χ : G →ₜ* ℤ_[p]ˣ} {i : ℤ}

@[ext] theorem ext {x y : ContinuousH1ZpTwist G χ i} (h : ∀ n, x.level n = y.level n) : x = y := by
  cases x; cases y; congr; funext n; exact h n

private theorem nsmul_eq_of_zmod_eq {n a b : ℕ}
    (hab : (a : ZMod (p ^ n)) = (b : ZMod (p ^ n))) (y : H1 G (TateTwist χ i n)) :
    a • y = b • y := by
  have hkill := nsmul_H1_eq_zero (ZModTwist.pow_nsmul_eq_zero (tateTwistChar χ i) n) y
  have hrem : ∀ k : ℕ, k • y = (k % p ^ n) • y := fun k => by
    conv_lhs => rw [← Nat.div_add_mod k (p ^ n)]
    rw [add_nsmul, mul_comm (p ^ n), mul_nsmul', hkill, smul_zero, zero_add]
  rw [hrem a, hrem b, (ZMod.natCast_eq_natCast_iff a b (p ^ n)).mp hab]

noncomputable instance instAddCommGroup : AddCommGroup (ContinuousH1ZpTwist G χ i) where
  zero := ⟨fun _ => 0, fun _ _ _ => map_zero _⟩
  add x y := ⟨fun n => x.level n + y.level n, fun _ _ h => by rw [map_add, x.compat h, y.compat h]⟩
  neg x := ⟨fun n => -x.level n, fun _ _ h => by rw [map_neg, x.compat h]⟩
  sub x y := ⟨fun n => x.level n - y.level n, fun _ _ h => by rw [map_sub, x.compat h, y.compat h]⟩
  nsmul k x := ⟨fun n => k • x.level n, fun _ _ h => by rw [map_nsmul, x.compat h]⟩
  zsmul k x := ⟨fun n => k • x.level n, fun _ _ h => by rw [map_zsmul, x.compat h]⟩
  add_assoc _ _ _ := ext fun _ => add_assoc _ _ _; zero_add _ := ext fun _ => zero_add _
  add_zero _ := ext fun _ => add_zero _; nsmul_zero _ := ext fun _ => zero_nsmul _
  nsmul_succ _ _ := ext fun _ => succ_nsmul _ _; zsmul_zero' _ := ext fun _ => zero_zsmul _
  zsmul_succ' k x := ext fun n => by
    change ((k.succ : ℕ) : ℤ) • x.level n = ((k : ℕ) : ℤ) • x.level n + x.level n
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' k x := ext fun n => by
    change (Int.negSucc k) • x.level n = -(((k.succ : ℕ) : ℤ) • x.level n)
    rw [negSucc_zsmul, natCast_zsmul]
  neg_add_cancel _ := ext fun _ => neg_add_cancel _
  sub_eq_add_neg _ _ := ext fun _ => sub_eq_add_neg _ _; add_comm _ _ := ext fun _ => add_comm _ _

@[simp] theorem level_zero (n : ℕ) : (0 : ContinuousH1ZpTwist G χ i).level n = 0 := by rfl

@[simp] theorem level_add (x y : ContinuousH1ZpTwist G χ i) (n : ℕ) :
    (x + y).level n = x.level n + y.level n := by rfl

@[simp] theorem level_neg (x : ContinuousH1ZpTwist G χ i) (n : ℕ) :
    (-x).level n = -x.level n := by rfl

@[simp] theorem level_sub (x y : ContinuousH1ZpTwist G χ i) (n : ℕ) :
    (x - y).level n = x.level n - y.level n := by rfl

@[simp] theorem level_nsmul (k : ℕ) (x : ContinuousH1ZpTwist G χ i) (n : ℕ) :
    (k • x).level n = k • x.level n := by rfl

@[simp] theorem level_zsmul (k : ℤ) (x : ContinuousH1ZpTwist G χ i) (n : ℕ) :
    (k • x).level n = k • x.level n := by rfl

/-- Scalar action of `ℤ_[p]` on `ContinuousH1ZpTwist G χ i` via `PadicInt.toZModPow`. -/
noncomputable instance instModulePadicInt : Module ℤ_[p] (ContinuousH1ZpTwist G χ i) where
  smul a x := ⟨fun n => (PadicInt.toZModPow n a).val • x.level n, fun m n h => by
    rw [map_nsmul, x.compat h]; refine nsmul_eq_of_zmod_eq ?_ (x.level m)
    have hcast : ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) (PadicInt.toZModPow n a) =
        PadicInt.toZModPow m a := by
      rw [ZMod.castHom_apply]; exact PadicInt.cast_toZModPow m n h a
    rw [← ZMod.natCast_zmod_val (PadicInt.toZModPow n a), map_natCast] at hcast
    rw [hcast, ZMod.natCast_zmod_val]⟩
  one_smul x := ext fun n => by
    change (PadicInt.toZModPow n 1).val • x.level n = x.level n
    rw [nsmul_eq_of_zmod_eq (b := 1) (by simp), one_nsmul]
  mul_smul a b x := ext fun n => by
    change (PadicInt.toZModPow n (a * b)).val • x.level n =
      (PadicInt.toZModPow n a).val • ((PadicInt.toZModPow n b).val • x.level n)
    rw [← mul_nsmul]; exact nsmul_eq_of_zmod_eq (by simp [map_mul, mul_comm]) (x.level n)
  smul_zero a := ext fun n => smul_zero (PadicInt.toZModPow n a).val
  smul_add a x y := ext fun n => nsmul_add (x.level n) (y.level n) (PadicInt.toZModPow n a).val
  add_smul a b x := ext fun n => by
    change (PadicInt.toZModPow n (a + b)).val • x.level n =
      (PadicInt.toZModPow n a).val • x.level n + (PadicInt.toZModPow n b).val • x.level n
    rw [← add_nsmul]; exact nsmul_eq_of_zmod_eq (by simp [map_add]) (x.level n)
  zero_smul x := ext fun n => by
    change (PadicInt.toZModPow n 0).val • x.level n = 0; simp

@[simp] theorem level_smul (a : ℤ_[p]) (x : ContinuousH1ZpTwist G χ i) (n : ℕ) :
    (a • x).level n = (PadicInt.toZModPow n a).val • x.level n := by rfl

theorem level_prime_smul (x : ContinuousH1ZpTwist G χ i) (n : ℕ) :
    ((p : ℤ_[p]) • x).level n = p • x.level n := by
  rw [level_smul]; exact nsmul_eq_of_zmod_eq (by simp) (x.level n)

/-- Construct an element of `ContinuousH1ZpTwist G χ i` from one-step reduction compatibility. -/
def ofStepCompat (f : ∀ n : ℕ, H1 G (TateTwist χ i n))
    (hstep : ∀ n : ℕ, explicitCoeff1 G (TateTwist χ i (n + 1))
      (ZModTwist.reduce (tateTwistChar χ i) (Nat.le_succ n))
      continuous_of_discreteTopology (f (n + 1)) = f n) :
    ContinuousH1ZpTwist G χ i where
  level := f
  compat := fun m n h => by
    induction h with
    | refl =>
      rw [show ZModTwist.reduce (tateTwistChar χ i) (le_refl m) = DistribMulActionHom.id G by
        ext x; simp [ZModTwist.reduce_self], explicitCoeff1_id]; rfl
    | @step k hmk ih =>
      rw [← ZModTwist.explicitCoeff1_reduce_explicitCoeff1_reduce (tateTwistChar χ i)
        (Nat.le_succ k) hmk, hstep k, ih]

@[simp] theorem ofStepCompat_level (f : ∀ n : ℕ, H1 G (TateTwist χ i n))
    (hstep : ∀ n : ℕ, explicitCoeff1 G (TateTwist χ i (n + 1))
      (ZModTwist.reduce (tateTwistChar χ i) (Nat.le_succ n))
      continuous_of_discreteTopology (f (n + 1)) = f n) (n : ℕ) :
    (ofStepCompat f hstep).level n = f n := by rfl

end ContinuousH1ZpTwist

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- If `H⁰(G, (ℤ/pℤ)(i)) = 0`, multiplication by `p` on `H¹(G, (ℤ/p^n ℤ)(i))` is injective. -/
theorem explicitCoeff1_mulPow_injective_of_subsingleton_H0
    (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) [Subsingleton (H0 G (TateTwist χ i 1))] (n : ℕ) :
    Function.Injective (explicitCoeff1 G (TateTwist χ i n)
      (ZModTwist.mulPow (tateTwistChar χ i) (rfl : n + 1 = n + 1))
      continuous_of_discreteTopology) := by
  rw [← AddMonoidHom.ker_eq_bot_iff]
  have hexact :=
    (ZModTwist.shortExact (tateTwistChar χ i) (rfl : n + 1 = n + 1)).explicitLongExact_H1A
  rw [ZModTwist.shortExact_inclDistribMulActionHom (tateTwistChar χ i) rfl] at hexact
  rw [← hexact, eq_bot_iff]; rintro _ ⟨y, rfl⟩
  rw [Subsingleton.elim y 0, map_zero]; exact AddSubgroup.zero_mem _

/-- If `H⁰(G, (ℤ/pℤ)(i)) = 0`, then `p • x = 0` implies `x = 0` in `ContinuousH1ZpTwist G χ i`. -/
theorem eq_zero_of_prime_smul_eq_zero_of_subsingleton_H0
    (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) [Subsingleton (H0 G (TateTwist χ i 1))]
    {x : ContinuousH1ZpTwist G χ i} (hx : (p : ℤ_[p]) • x = 0) : x = 0 := by
  apply ContinuousH1ZpTwist.ext; intro n
  have h1 := congrFun (congrArg DFunLike.coe (explicitCoeff1_comp G (TateTwist χ i (n + 1))
    (ZModTwist.reduce (tateTwistChar χ i) (Nat.le_succ n))
    (ZModTwist.mulPow (tateTwistChar χ i) (rfl : n + 1 = n + 1))
    continuous_of_discreteTopology continuous_of_discreteTopology).symm) (x.level (n + 1))
  rw [AddMonoidHom.comp_apply] at h1
  have h2 :
      explicitCoeff1 G (TateTwist χ i (n + 1))
        ((ZModTwist.mulPow (tateTwistChar χ i) (rfl : n + 1 = n + 1)).comp
          (ZModTwist.reduce (tateTwistChar χ i) (Nat.le_succ n)))
        (continuous_of_discreteTopology.comp continuous_of_discreteTopology)
        (x.level (n + 1)) = p • x.level (n + 1) :=
    explicitCoeff1_eq_nsmul G (TateTwist χ i (n + 1)) _ _ (fun m => by
      change ZModTwist.mulPow (tateTwistChar χ i) (rfl : n + 1 = n + 1)
        (ZModTwist.reduce (tateTwistChar χ i) (Nat.le_succ n) m) = p • m
      simpa only [pow_one] using
        ZModTwist.mulPow_reduce (tateTwistChar χ i) (rfl : n + 1 = n + 1) m) (x.level (n + 1))
  have hstep : explicitCoeff1 G (TateTwist χ i n)
      (ZModTwist.mulPow (tateTwistChar χ i) (rfl : n + 1 = n + 1)) continuous_of_discreteTopology
      (x.level n) = 0 := by
    rw [← x.compat (Nat.le_succ n), h1, h2, ← ContinuousH1ZpTwist.level_prime_smul, hx,
      ContinuousH1ZpTwist.level_zero]
  exact explicitCoeff1_mulPow_injective_of_subsingleton_H0 χ i n (hstep.trans (map_zero _).symm)

/-- **$\mathbb{Z}_p$-torsion-freeness of `H¹_cont(G, ℤ_p(i))`**: if `H⁰(G, (ℤ/pℤ)(i)) = 0`, then
`ContinuousH1ZpTwist G χ i` has no nonzero `ℤ_[p]`-torsion. -/
theorem noZeroSMulDivisors_continuousH1ZpTwist_of_subsingleton_H0
    (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) [Subsingleton (H0 G (TateTwist χ i 1))] :
    NoZeroSMulDivisors ℤ_[p] (ContinuousH1ZpTwist G χ i) := by
  refine ⟨fun {a x} hax => ?_⟩
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have hpow : ∀ k : ℕ, ∀ y : ContinuousH1ZpTwist G χ i, ((p : ℤ_[p]) ^ k) • y = 0 → y = 0 := by
      intro k; induction k with
      | zero => intro y hy; simpa using hy
      | succ k ih =>
        intro y hy; rw [pow_succ', mul_smul] at hy
        exact ih y (eq_zero_of_prime_smul_eq_zero_of_subsingleton_H0 χ i hy)
    set u : ℤ_[p]ˣ := PadicInt.unitCoeff ha
    have h2 : (u : ℤ_[p]) • x = 0 := hpow a.valuation _ (by
      rw [← mul_smul, mul_comm, ← PadicInt.unitCoeff_spec ha, hax])
    rw [show x = ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • ((u : ℤ_[p]) • x) by
      rw [← mul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul], h2, smul_zero]

/-- Explicit $\mathbb{Z}_p$-torsion-freeness: when `H⁰ = 0`, `a • x = 0 ↔ a = 0 ∨ x = 0`. -/
theorem smul_eq_zero_iff_of_subsingleton_H0
    (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ) [Subsingleton (H0 G (TateTwist χ i 1))]
    (a : ℤ_[p]) (x : ContinuousH1ZpTwist G χ i) : a • x = 0 ↔ a = 0 ∨ x = 0 := by
  have := noZeroSMulDivisors_continuousH1ZpTwist_of_subsingleton_H0 χ i; exact smul_eq_zero

/-- If some `g ∈ G` acts nontrivially on `(ℤ/pℤ)(i)`, then `H⁰(G, (ℤ/pℤ)(i))` is a subsingleton. -/
theorem subsingleton_H0_tateTwist_one_of_exists_ne_one (χ : G →ₜ* ℤ_[p]ˣ) (i : ℤ)
    (hg : ∃ g : G, PadicInt.toZModPow 1 ((tateTwistChar χ i g : ℤ_[p]ˣ) : ℤ_[p]) ≠ 1) :
    Subsingleton (H0 G (TateTwist χ i 1)) := by
  rcases hg with ⟨g, hne⟩
  refine Subsingleton.intro fun x y => Subtype.ext (ZModTwist.ext ?_)
  have hfix : ∀ z : H0 G (TateTwist χ i 1),
      charScalar (tateTwistChar χ i) 1 g * (z : TateTwist χ i 1).val = (z : TateTwist χ i 1).val :=
    fun z => by simpa [ZModTwist.val_smul] using congrArg ZModTwist.val (z.2 g)
  have hdiff : (charScalar (tateTwistChar χ i) 1 g - 1) *
      ((x : TateTwist χ i 1).val - (y : TateTwist χ i 1).val) = 0 := by
    linear_combination hfix x - hfix y
  let e : ZMod (p ^ 1) ≃+* ZMod p := ZMod.ringEquivCongr (pow_one p)
  have hediff : (e (charScalar (tateTwistChar χ i) 1 g) - 1) *
      (e (x : TateTwist χ i 1).val - e (y : TateTwist χ i 1).val) = 0 := by
    simpa only [map_mul, map_sub, map_one, map_zero] using congrArg e hdiff
  exact e.injective (sub_eq_zero.mp ((mul_eq_zero.mp hediff).resolve_left fun h0 => hne (by
    rw [← charScalar_apply]; exact e.injective (by simpa [sub_eq_zero, map_one] using h0))))

end ContinuousH1

/-! ## Section 4: Unramified Cohomology Outside a Set of Places -/

section UnramifiedH1

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Classes in `H¹(G, M)` unramified outside `S` (trivial on `inertia v` for `v ∉ S`). -/
def unramifiedH1Outside (M : Type*) [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M] {ι : Type*} (inertia : ι → Subgroup G)
    (S : Set ι) : AddSubgroup (H1 G M) where
  carrier := {c : H1 G M | ∀ v ∈ Sᶜ, explicitRes1 G M (inertia v) c = 0}
  zero_mem' _ _ := map_zero _
  add_mem' ha hb v hv := by rw [map_add, ha v hv, hb v hv, add_zero]
  neg_mem' ha v hv := by rw [map_neg, ha v hv, neg_zero]

variable {M : Type*} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] [ContinuousSMul G M]

@[simp] theorem mem_unramifiedH1Outside_iff {ι : Type*} (inertia : ι → Subgroup G) (S : Set ι)
    (c : H1 G M) : c ∈ unramifiedH1Outside M inertia S ↔
      ∀ v ∈ Sᶜ, explicitRes1 G M (inertia v) c = 0 := Iff.rfl

/-- Enlarging the allowed ramification set `S` enlarges `unramifiedH1Outside`. -/
theorem unramifiedH1Outside_mono {ι : Type*} (inertia : ι → Subgroup G) {S₁ S₂ : Set ι}
    (hS : S₁ ⊆ S₂) : unramifiedH1Outside M inertia S₁ ≤ unramifiedH1Outside M inertia S₂ :=
  fun _ hc v hv => hc v (fun hv₁ => hv (hS hv₁))

variable {N P : Type*} [AddCommGroup N] [TopologicalSpace N] [IsTopologicalAddGroup N]
  [DistribMulAction G N] [ContinuousSMul G N] [AddCommGroup P] [TopologicalSpace P]
  [IsTopologicalAddGroup P] [DistribMulAction G P] [ContinuousSMul G P]

/-- Unramifiedness outside `S` is preserved by continuous `G`-equivariant coefficient maps. -/
theorem explicitCoeff1_mem_unramifiedH1Outside {ι : Type*} (inertia : ι → Subgroup G) (S : Set ι)
    (f : M →+[G] N) (hf : Continuous f) {c : H1 G M} (hc : c ∈ unramifiedH1Outside M inertia S) :
    explicitCoeff1 G M f hf c ∈ unramifiedH1Outside N inertia S := by
  intro v hv
  rw [show explicitRes1 G N (inertia v) (explicitCoeff1 G M f hf c) =
      explicitCoeff1 (inertia v) M (restrictDistribMulActionHom (inertia v) f)
        (continuous_restrictDistribMulActionHom (inertia v) f hf)
        (explicitRes1 G M (inertia v) c) by
      rw [explicitRes1_eq_explicitMap1, explicitRes1_eq_explicitMap1]
      exact (explicitCoeff1_explicitMap1_comm (ContinuousMonoidHom.subgroupSubtype (inertia v))
        (AddMonoidHom.id M) continuous_id (fun _ _ => rfl) (AddMonoidHom.id N) continuous_id
        (fun _ _ => rfl) f hf _ (continuous_restrictDistribMulActionHom (inertia v) f hf)
        (fun m => restrictDistribMulActionHom_apply (inertia v) f m) c).symm,
    hc v hv, map_zero]

omit [IsTopologicalAddGroup N] [ContinuousSMul G N] in
/-- Cup product of an `S`-unramified class in `H¹(G, M)` with `y ∈ H⁰(G, N)` stays unramified. -/
theorem explicitCup10_mem_unramifiedH1Outside {ι : Type*} (inertia : ι → Subgroup G) (S : Set ι)
    (μ : M →+ N →+ P) (hμ : Continuous (fun q : M × N => μ q.1 q.2))
    (hequiv : ∀ (g : G) (m : M) (n : N), μ (g • m) (g • n) = g • μ m n)
    {c : H1 G M} (hc : c ∈ unramifiedH1Outside M inertia S) (y : H0 G N) :
    explicitCup10 G M N P μ hμ hequiv c y ∈ unramifiedH1Outside P inertia S := by
  rw [explicitCup10_apply]
  exact explicitCoeff1_mem_unramifiedH1Outside inertia S
    (pairingRight μ hequiv y) (continuous_pairingRight μ hequiv hμ y) hc

end UnramifiedH1

end NumberField.CyclotomicSoule

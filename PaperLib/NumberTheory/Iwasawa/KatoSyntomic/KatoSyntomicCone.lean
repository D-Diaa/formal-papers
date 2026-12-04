module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Quotient.Basic

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Filtered Frobenius Dieudonné Modules, Fontaine–Messing Mapping Cones, and Syntomic Exponential

Under standard Lean axioms, this module develops the linear-algebraic foundation of Fontaine–Messing
syntomic cohomology for filtered Frobenius Dieudonné modules:

1. **Filtered Frobenius Dieudonné modules and Fontaine–Messing differentials**:
   `FilteredFrobeniusModule` carrying a decreasing Hodge filtration `fil : ℤ → Submodule K D`,
   a $K$-linear Frobenius endomorphism `phi : D →ₗ[K] D`, and an invertible prime scalar
   `pUnit : Kˣ`, together with `phiScaled`, `syntomicDiff` ($x \mapsto x - p^{-r}\varphi(x)$ on
   $\mathrm{Fil}^r D$), and `ambientSyntomicOp` ($1 - p^{-r}\varphi$ on $D$).
2. **Syntomic cohomology and the fundamental 4-term exact sequence**:
   `SyntomicH0`, `SyntomicH1`, `CrystallineH0` ($D^{\varphi = p^r}$), `CrystallineH1`, and
   `TangentSpace` ($D / \mathrm{Fil}^r D$), linked unconditionally over any commutative ring $K$ by
   $0 \to H^0_{\mathrm{syn}}(D, r) \to D^{\varphi = p^r} \to D / \mathrm{Fil}^r D
   \xrightarrow{\partial_r} H^1_{\mathrm{syn}}(D, r) \to H^1_{\mathrm{cris}}(D, r) \to 0$.
3. **Non-resonant Fontaine–Messing isomorphism and Euler–Poincaré syntomic index**:
   when $1 - p^{-r}\varphi$ is bijective on $D$ (`IsFrobeniusNonresonant`), $H^0_{\mathrm{syn}} = ⊥$
   and $\partial_r$ upgrades to `syntomicTangentEquiv` with inverse `fontaineMessingExp`. Over any
   field $K$ with `[FiniteDimensional K D]`, `finrank_syntomic_euler_poincare` and the defect
   formula `finrank (SyntomicH1) = finrank (D ⧸ fil r) + finrank (SyntomicH0)` hold unconditionally.
4. **Tate twists, functorial transport, and syntomic cup actions**:
   `twist`, `mapEquiv`, `syntomicCupH0H0`, and `syntomicCupH0H1`, with $\partial_r$-compatibility.
5. **Concrete rank-1 and non-diagonal rank-2 modular producers and sharpness suite**:
   `tateDieudonneQ` ($p = 5$ at $r = 1$ and resonant $r = 0$), `modularWeightTwoDieudonne`,
   `x0ElevenAtThree` ($p = 3$, $a_3 = -1$) and its $\mathbb{Q} \times \mathbb{Q}$ realization
   `x0ElevenProdQ` with irreducible charpoly $T^2 + T + 3$, resonant `resonantModularAtThree`
   ($a_3 = 4$), and non-stability of $\mathrm{Fil}^1 D$ under $\varphi$ and `syntomicDiff`.

## Main declarations

* `FilteredFrobeniusModule`, `FilteredFrobeniusModule.phiScaled`,
  `FilteredFrobeniusModule.syntomicDiff`, `FilteredFrobeniusModule.SyntomicH0`,
  `FilteredFrobeniusModule.SyntomicH1`.
* `FilteredFrobeniusModule.tangentToSyntomicH1`, `FilteredFrobeniusModule.syntomicTangentEquiv`,
  `FilteredFrobeniusModule.fontaineMessingExp`,
  `FilteredFrobeniusModule.finrank_syntomic_euler_poincare`.
* `FilteredFrobeniusModule.twist`, `FilteredFrobeniusModule.twistSyntomicH0Equiv`,
  `FilteredFrobeniusModule.twistSyntomicH1Equiv`, `syntomicCupH0H0`, `syntomicCupH0H1`.
* `tateDieudonneQ`, `modularWeightTwoDieudonne`, `x0ElevenAtThree`, `x0ElevenProdQ`,
  `resonantModularAtThree`.
-/

@[expose] public section

namespace NumberTheory.Iwasawa.KatoSyntomic.KatoSyntomicCone

open Polynomial

/-! ### 1. Filtered Frobenius Dieudonné modules and Fontaine–Messing syntomic differentials -/

/-- A filtered Frobenius Dieudonné module over a commutative ring $K$ on a $K$-module $D$,
carrying a decreasing Hodge filtration $\mathrm{Fil}^\bullet D$, a $K$-linear Frobenius
endomorphism $\varphi \colon D \to_K D$, and an invertible prime scalar $p \in K^\times$. -/
structure FilteredFrobeniusModule (K : Type*) (D : Type*)
    [CommRing K] [AddCommGroup D] [Module K D] where
  /-- Decreasing $\mathbb{Z}$-indexed Hodge filtration $\mathrm{Fil}^r D \subseteq D$. -/
  fil : ℤ → Submodule K D
  /-- Antitonicity $r \le s \implies \mathrm{Fil}^s D \le \mathrm{Fil}^r D$. -/
  fil_antitone : Antitone fil
  /-- Crystalline Frobenius $K$-linear endomorphism $\varphi \colon D \to_K D$. -/
  phi : D →ₗ[K] D
  /-- Invertible prime scalar $p \in K^\times$ governing divided Frobenius powers $p^{-r}$. -/
  pUnit : Kˣ

section CommRingFoundations

variable {K : Type*} {D : Type*} [CommRing K] [AddCommGroup D] [Module K D]

/-- Extensionality for filtered Frobenius Dieudonné modules. -/
theorem FilteredFrobeniusModule.ext {M₁ M₂ : FilteredFrobeniusModule K D}
    (hfil : ∀ r : ℤ, M₁.fil r = M₂.fil r) (hphi : M₁.phi = M₂.phi)
    (hp : M₁.pUnit = M₂.pUnit) : M₁ = M₂ := by
  cases M₁
  cases M₂
  congr
  funext r
  exact hfil r

namespace FilteredFrobeniusModule

/-- The scalar $p^{-r} \in K$ attached to `M.pUnit` at weight $r$. -/
def pPowInv (M : FilteredFrobeniusModule K D) (r : ℤ) : K :=
  ((M.pUnit ^ (-r) : Kˣ) : K)

@[scoped simp]
theorem pPowInv_zero (M : FilteredFrobeniusModule K D) : M.pPowInv 0 = 1 := by
  simp [pPowInv]

theorem pPowInv_add (M : FilteredFrobeniusModule K D) (r s : ℤ) :
    M.pPowInv (r + s) = M.pPowInv r * M.pPowInv s := by
  unfold pPowInv
  have hneg : -(r + s) = -r + -s := by omega
  rw [hneg, zpow_add, Units.val_mul]

theorem pPowInv_neg (M : FilteredFrobeniusModule K D) (r : ℤ) :
    M.pPowInv (-r) = ((M.pUnit ^ r : Kˣ) : K) := by
  simp [pPowInv]

theorem pPowInv_mul_zpow (M : FilteredFrobeniusModule K D) (r : ℤ) :
    M.pPowInv r * ((M.pUnit ^ r : Kˣ) : K) = 1 := by
  unfold pPowInv
  rw [← Units.val_mul, zpow_neg, inv_mul_cancel, Units.val_one]

theorem zpow_mul_pPowInv (M : FilteredFrobeniusModule K D) (r : ℤ) :
    ((M.pUnit ^ r : Kˣ) : K) * M.pPowInv r = 1 := by
  rw [mul_comm]
  exact M.pPowInv_mul_zpow r

/-- Canonical filtration inclusion $\mathrm{Fil}^s D \hookrightarrow \mathrm{Fil}^r D$
for $r \le s$. -/
def filInclusion (M : FilteredFrobeniusModule K D) {r s : ℤ} (hrs : r ≤ s) :
    M.fil s →ₗ[K] M.fil r :=
  Submodule.inclusion (M.fil_antitone hrs)

/-- Scaled Frobenius $\varphi_r \colon \mathrm{Fil}^r D \to_K D$, $x \mapsto p^{-r}\varphi(x)$. -/
def phiScaled (M : FilteredFrobeniusModule K D) (r : ℤ) : M.fil r →ₗ[K] D :=
  (((M.pUnit ^ (-r) : Kˣ) : K) • M.phi).comp (M.fil r).subtype

@[scoped simp]
theorem phiScaled_apply (M : FilteredFrobeniusModule K D) (r : ℤ) (x : M.fil r) :
    M.phiScaled r x = ((M.pUnit ^ (-r) : Kˣ) : K) • M.phi x.1 :=
  rfl

/-- Fontaine–Messing syntomic differential
$d_{\mathrm{syn}, r} = \iota_r - \varphi_r \colon \mathrm{Fil}^r D \to_K D$,
$x \mapsto x - p^{-r}\varphi(x)$. -/
def syntomicDiff (M : FilteredFrobeniusModule K D) (r : ℤ) : M.fil r →ₗ[K] D :=
  Submodule.subtype (M.fil r) - M.phiScaled r

@[scoped simp]
theorem syntomicDiff_apply (M : FilteredFrobeniusModule K D) (r : ℤ) (x : M.fil r) :
    M.syntomicDiff r x = (x : D) - ((M.pUnit ^ (-r) : Kˣ) : K) • M.phi x.1 :=
  rfl

/-- Ambient crystalline endomorphism $1 - p^{-r}\varphi \colon D \to_K D$ on $D$. -/
def ambientSyntomicOp (M : FilteredFrobeniusModule K D) (r : ℤ) : D →ₗ[K] D :=
  LinearMap.id - ((M.pUnit ^ (-r) : Kˣ) : K) • M.phi

@[scoped simp]
theorem ambientSyntomicOp_apply (M : FilteredFrobeniusModule K D) (r : ℤ) (d : D) :
    M.ambientSyntomicOp r d = d - ((M.pUnit ^ (-r) : Kˣ) : K) • M.phi d :=
  rfl

/-- Factorization $d_{\mathrm{syn}, r} = (1 - p^{-r}\varphi) \circ \iota_r$. -/
theorem syntomicDiff_eq_comp_subtype (M : FilteredFrobeniusModule K D) (r : ℤ) :
    M.syntomicDiff r = (M.ambientSyntomicOp r).comp (M.fil r).subtype := by
  ext x
  rfl

theorem syntomicDiff_apply_eq_ambient (M : FilteredFrobeniusModule K D) (r : ℤ) (x : M.fil r) :
    M.syntomicDiff r x = M.ambientSyntomicOp r x.1 :=
  rfl

/-- Image identity $\mathrm{im}(d_{\mathrm{syn}, r}) = (1 - p^{-r}\varphi)(\mathrm{Fil}^r D)$. -/
theorem range_syntomicDiff_eq_map (M : FilteredFrobeniusModule K D) (r : ℤ) :
    LinearMap.range (M.syntomicDiff r) = Submodule.map (M.ambientSyntomicOp r) (M.fil r) := by
  rw [M.syntomicDiff_eq_comp_subtype r, LinearMap.range_comp, Submodule.range_subtype]

/-- Every syntomic coboundary lies in the image of $1 - p^{-r}\varphi$ on $D$. -/
theorem range_syntomicDiff_le_range_ambient (M : FilteredFrobeniusModule K D) (r : ℤ) :
    LinearMap.range (M.syntomicDiff r) ≤ LinearMap.range (M.ambientSyntomicOp r) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨x.1, rfl⟩

/-! ### 2. Syntomic cohomology and the fundamental 4-term Bloch–Kato exact sequence -/

/-- Degree-$0$ syntomic cohomology $H^0_{\mathrm{syn}}(D, r) = \ker(d_{\mathrm{syn}, r})$. -/
abbrev SyntomicH0 (M : FilteredFrobeniusModule K D) (r : ℤ) : Submodule K (M.fil r) :=
  LinearMap.ker (M.syntomicDiff r)

/-- Degree-$1$ syntomic cohomology
$H^1_{\mathrm{syn}}(D, r) = D / \mathrm{im}(d_{\mathrm{syn}, r})$. -/
abbrev SyntomicH1 (M : FilteredFrobeniusModule K D) (r : ℤ) : Type _ :=
  D ⧸ LinearMap.range (M.syntomicDiff r)

/-- Degree-$0$ crystalline cohomology $H^0_{\mathrm{cris}}(D, r) = D^{\varphi = p^r}$. -/
abbrev CrystallineH0 (M : FilteredFrobeniusModule K D) (r : ℤ) : Submodule K D :=
  LinearMap.ker (M.ambientSyntomicOp r)

/-- Degree-$1$ crystalline cohomology $H^1_{\mathrm{cris}}(D, r) = D / (1 - p^{-r}\varphi)(D)$. -/
abbrev CrystallineH1 (M : FilteredFrobeniusModule K D) (r : ℤ) : Type _ :=
  D ⧸ LinearMap.range (M.ambientSyntomicOp r)

/-- Bloch–Kato de Rham tangent space $t_D(r) = D / \mathrm{Fil}^r D$. -/
abbrev TangentSpace (M : FilteredFrobeniusModule K D) (r : ℤ) : Type _ :=
  D ⧸ M.fil r

/-- Canonical quotient map $D \twoheadrightarrow H^1_{\mathrm{syn}}(D, r)$. -/
def syntomicH1Mk (M : FilteredFrobeniusModule K D) (r : ℤ) : D →ₗ[K] M.SyntomicH1 r :=
  Submodule.mkQ (LinearMap.range (M.syntomicDiff r))

theorem mem_crystallineH0_iff (M : FilteredFrobeniusModule K D) (r : ℤ) (d : D) :
    d ∈ M.CrystallineH0 r ↔ ((M.pUnit ^ (-r) : Kˣ) : K) • M.phi d = d := by
  rw [LinearMap.mem_ker, ambientSyntomicOp_apply, sub_eq_zero, eq_comm]

/-- Eigenspace characterization $H^0_{\mathrm{cris}}(D, r) = D^{\varphi = p^r}$. -/
theorem mem_crystallineH0_iff_phi_eq (M : FilteredFrobeniusModule K D) (r : ℤ) (d : D) :
    d ∈ M.CrystallineH0 r ↔ M.phi d = ((M.pUnit ^ r : Kˣ) : K) • d := by
  rw [M.mem_crystallineH0_iff r d]
  constructor
  · intro h
    calc M.phi d
        = (1 : K) • M.phi d := (one_smul K (M.phi d)).symm
      _ = (((M.pUnit ^ r : Kˣ) : K) * M.pPowInv r) • M.phi d := by rw [M.zpow_mul_pPowInv r]
      _ = ((M.pUnit ^ r : Kˣ) : K) • (((M.pUnit ^ (-r) : Kˣ) : K) • M.phi d) := by
          rw [mul_smul]
          rfl
      _ = ((M.pUnit ^ r : Kˣ) : K) • d := by rw [h]
  · intro h
    rw [h, ← mul_smul]
    change (M.pPowInv r * ((M.pUnit ^ r : Kˣ) : K)) • d = d
    rw [M.pPowInv_mul_zpow r, one_smul]

theorem mem_syntomicH0_iff (M : FilteredFrobeniusModule K D) (r : ℤ) (x : M.fil r) :
    x ∈ M.SyntomicH0 r ↔ ((M.pUnit ^ (-r) : Kˣ) : K) • M.phi x.1 = (x : D) := by
  rw [LinearMap.mem_ker, syntomicDiff_apply, sub_eq_zero, eq_comm]

/-- Eigenspace characterization $H^0_{\mathrm{syn}}(D, r) = (\mathrm{Fil}^r D)^{\varphi = p^r}$. -/
theorem mem_syntomicH0_iff_phi_eq (M : FilteredFrobeniusModule K D) (r : ℤ) (x : M.fil r) :
    x ∈ M.SyntomicH0 r ↔ M.phi x.1 = ((M.pUnit ^ r : Kˣ) : K) • (x : D) := by
  rw [← M.mem_crystallineH0_iff_phi_eq r x.1]
  rfl

theorem syntomicH1Mk_eq_zero_iff (M : FilteredFrobeniusModule K D) (r : ℤ) (d : D) :
    M.syntomicH1Mk r d = 0 ↔ d ∈ LinearMap.range (M.syntomicDiff r) :=
  Submodule.Quotient.mk_eq_zero _

@[scoped simp]
theorem syntomicH1Mk_syntomicDiff (M : FilteredFrobeniusModule K D) (r : ℤ) (x : M.fil r) :
    M.syntomicH1Mk r (M.syntomicDiff r x) = 0 := by
  rw [M.syntomicH1Mk_eq_zero_iff r]
  exact LinearMap.mem_range_self (M.syntomicDiff r) x

/-- Canonical inclusion $H^0_{\mathrm{syn}}(D, r) \to_K H^0_{\mathrm{cris}}(D, r)$. -/
def syntomicH0ToCrystallineH0 (M : FilteredFrobeniusModule K D) (r : ℤ) :
    M.SyntomicH0 r →ₗ[K] M.CrystallineH0 r where
  toFun z := ⟨z.1.1, z.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction of $D \twoheadrightarrow D / \mathrm{Fil}^r D$ to $H^0_{\mathrm{cris}}(D, r)$. -/
def crystallineH0ToTangent (M : FilteredFrobeniusModule K D) (r : ℤ) :
    M.CrystallineH0 r →ₗ[K] M.TangentSpace r :=
  (Submodule.mkQ (M.fil r)).comp (M.CrystallineH0 r).subtype

/-- Bloch–Kato / Fontaine–Messing connecting homomorphism
$\partial_r \colon D / \mathrm{Fil}^r D \to_K H^1_{\mathrm{syn}}(D, r)$ sending
$[d]_{\mathrm{Fil}^r D} \mapsto [(1 - p^{-r}\varphi)(d)]_{\mathrm{im}(d_{\mathrm{syn}, r})}$. -/
def tangentToSyntomicH1 (M : FilteredFrobeniusModule K D) (r : ℤ) :
    (D ⧸ M.fil r) →ₗ[K] M.SyntomicH1 r :=
  Submodule.liftQ (M.fil r) ((M.syntomicH1Mk r).comp (M.ambientSyntomicOp r)) (by
    intro d hd
    rw [LinearMap.mem_ker, LinearMap.comp_apply, M.syntomicH1Mk_eq_zero_iff r]
    exact ⟨⟨d, hd⟩, rfl⟩)

@[scoped simp]
theorem tangentToSyntomicH1_mk (M : FilteredFrobeniusModule K D) (r : ℤ) (d : D) :
    M.tangentToSyntomicH1 r (Submodule.Quotient.mk d) =
      M.syntomicH1Mk r (M.ambientSyntomicOp r d) :=
  rfl

/-- Quotient map $H^1_{\mathrm{syn}}(D, r) \twoheadrightarrow H^1_{\mathrm{cris}}(D, r)$
forgetting the Hodge filtration. -/
def syntomicH1ToCrystallineH1 (M : FilteredFrobeniusModule K D) (r : ℤ) :
    M.SyntomicH1 r →ₗ[K] M.CrystallineH1 r :=
  Submodule.factor (M.range_syntomicDiff_le_range_ambient r)

@[scoped simp]
theorem syntomicH1ToCrystallineH1_mk (M : FilteredFrobeniusModule K D) (r : ℤ) (d : D) :
    M.syntomicH1ToCrystallineH1 r (M.syntomicH1Mk r d) = Submodule.Quotient.mk d :=
  rfl

/-- Injectivity of $H^0_{\mathrm{syn}}(D, r) \to H^0_{\mathrm{cris}}(D, r)$. -/
theorem injective_syntomicH0ToCrystallineH0 (M : FilteredFrobeniusModule K D) (r : ℤ) :
    Function.Injective (M.syntomicH0ToCrystallineH0 r) := by
  intro x y hxy
  have hval : x.1.1 = y.1.1 := congrArg (Subtype.val : M.CrystallineH0 r → D) hxy
  exact Subtype.ext (Subtype.ext hval)

/-- Exactness of $H^0_{\mathrm{syn}}(D, r) \to D^{\varphi = p^r} \to D / \mathrm{Fil}^r D$. -/
theorem exact_syntomicH0_crystallineH0_tangent (M : FilteredFrobeniusModule K D) (r : ℤ) :
    Function.Exact (M.syntomicH0ToCrystallineH0 r) (M.crystallineH0ToTangent r) := by
  intro z
  rw [Set.mem_range]
  change Submodule.Quotient.mk z.1 = (0 : D ⧸ M.fil r) ↔ _
  rw [Submodule.Quotient.mk_eq_zero]
  exact ⟨fun hz ↦ ⟨⟨⟨z.1, hz⟩, z.2⟩, rfl⟩, fun ⟨x, hx⟩ ↦ hx ▸ x.1.2⟩

/-- Exactness of $D^{\varphi = p^r} \to D / \mathrm{Fil}^r D \xrightarrow{\partial_r}
H^1_{\mathrm{syn}}(D, r)$ at the Bloch–Kato tangent space. -/
theorem exact_crystallineH0_tangent_syntomicH1 (M : FilteredFrobeniusModule K D) (r : ℤ) :
    Function.Exact (M.crystallineH0ToTangent r) (M.tangentToSyntomicH1 r) := by
  intro q
  refine Quotient.inductionOn' q (fun d ↦ ?_)
  change M.tangentToSyntomicH1 r (Submodule.Quotient.mk d) = 0 ↔
    ∃ z : M.CrystallineH0 r, M.crystallineH0ToTangent r z = Submodule.Quotient.mk d
  rw [M.tangentToSyntomicH1_mk r d, M.syntomicH1Mk_eq_zero_iff r]
  constructor
  · rintro ⟨x, hx⟩
    have hker : d - x.1 ∈ M.CrystallineH0 r := by
      rw [LinearMap.mem_ker, map_sub, ← syntomicDiff_apply_eq_ambient, hx, sub_self]
    refine ⟨⟨d - x.1, hker⟩, ?_⟩
    change Submodule.Quotient.mk (d - x.1) = (Submodule.Quotient.mk d : D ⧸ M.fil r)
    rw [Submodule.Quotient.eq, sub_sub_cancel_left]
    exact neg_mem x.2
  · rintro ⟨z, hz⟩
    have hdmem : d - z.1 ∈ M.fil r := by
      simpa using neg_mem ((Submodule.Quotient.eq (M.fil r)).mp hz)
    refine ⟨⟨d - z.1, hdmem⟩, ?_⟩
    have hz0 : M.ambientSyntomicOp r z.1 = 0 := z.2
    rw [M.syntomicDiff_apply_eq_ambient r, map_sub, hz0, sub_zero]

/-- Exactness of $D / \mathrm{Fil}^r D \xrightarrow{\partial_r} H^1_{\mathrm{syn}}(D, r) \to
H^1_{\mathrm{cris}}(D, r)$ at $H^1_{\mathrm{syn}}(D, r)$. -/
theorem exact_tangent_syntomicH1_crystallineH1 (M : FilteredFrobeniusModule K D) (r : ℤ) :
    Function.Exact (M.tangentToSyntomicH1 r) (M.syntomicH1ToCrystallineH1 r) := by
  intro c
  refine Quotient.inductionOn' c (fun y ↦ ?_)
  change M.syntomicH1ToCrystallineH1 r (M.syntomicH1Mk r y) = 0 ↔
    ∃ q : D ⧸ M.fil r, M.tangentToSyntomicH1 r q = M.syntomicH1Mk r y
  rw [M.syntomicH1ToCrystallineH1_mk r y, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  constructor
  · rintro ⟨d, rfl⟩
    exact ⟨Submodule.Quotient.mk d, rfl⟩
  · rintro ⟨q, hq⟩
    refine Quotient.inductionOn' q (fun d hd ↦ ?_) hq
    rcases (Submodule.Quotient.eq _).mp hd with ⟨x, hx⟩
    refine ⟨d - x.1, ?_⟩
    rw [map_sub, ← M.syntomicDiff_apply_eq_ambient r x, hx, sub_sub_cancel]

/-- Surjectivity of $H^1_{\mathrm{syn}}(D, r) \twoheadrightarrow H^1_{\mathrm{cris}}(D, r)$. -/
theorem surjective_syntomicH1ToCrystallineH1 (M : FilteredFrobeniusModule K D) (r : ℤ) :
    Function.Surjective (M.syntomicH1ToCrystallineH1 r) :=
  fun c ↦ Quotient.inductionOn' c (fun d ↦ ⟨M.syntomicH1Mk r d, rfl⟩)

/-! ### 3. Non-resonant Fontaine–Messing isomorphism, syntomic exponential, and Euler–Poincaré -/

/-- Whenever $1 - p^{-r}\varphi$ is realized by $u \colon D \simeq_K D$, `syntomicDiff M r` is
injective. -/
theorem injective_syntomicDiff_of_ambientEquiv (M : FilteredFrobeniusModule K D) (r : ℤ)
    (u : D ≃ₗ[K] D) (hu : u.toLinearMap = M.ambientSyntomicOp r) :
    Function.Injective (M.syntomicDiff r) := by
  rw [M.syntomicDiff_eq_comp_subtype r, ← hu]
  exact u.injective.comp (Submodule.injective_subtype (M.fil r))

/-- Vanishing $H^0_{\mathrm{syn}}(D, r) = \bot$ when $1 - p^{-r}\varphi$ is invertible on $D$. -/
theorem syntomicH0_eq_bot_of_ambientEquiv (M : FilteredFrobeniusModule K D) (r : ℤ)
    (u : D ≃ₗ[K] D) (hu : u.toLinearMap = M.ambientSyntomicOp r) :
    M.SyntomicH0 r = ⊥ :=
  LinearMap.ker_eq_bot.mpr (M.injective_syntomicDiff_of_ambientEquiv r u hu)

/-- Fontaine–Messing tangent-to-syntomic $K$-linear equivalence
$(D / \mathrm{Fil}^r D) \simeq_K H^1_{\mathrm{syn}}(D, r)$ induced by $u \colon D \simeq_K D$
representing $1 - p^{-r}\varphi$. -/
def syntomicTangentEquivOfEquiv (M : FilteredFrobeniusModule K D) (r : ℤ)
    (u : D ≃ₗ[K] D) (hu : u.toLinearMap = M.ambientSyntomicOp r) :
    (D ⧸ M.fil r) ≃ₗ[K] M.SyntomicH1 r :=
  Submodule.Quotient.equiv (M.fil r) (LinearMap.range (M.syntomicDiff r)) u (by
    rw [M.range_syntomicDiff_eq_map r, ← hu])

theorem syntomicTangentEquivOfEquiv_toLinearMap (M : FilteredFrobeniusModule K D) (r : ℤ)
    (u : D ≃ₗ[K] D) (hu : u.toLinearMap = M.ambientSyntomicOp r) :
    (M.syntomicTangentEquivOfEquiv r u hu).toLinearMap = M.tangentToSyntomicH1 r := by
  refine LinearMap.ext (fun q ↦ Quotient.inductionOn' q (fun d ↦ ?_))
  change Submodule.Quotient.mk (u d) = M.syntomicH1Mk r (M.ambientSyntomicOp r d)
  have hud : u d = M.ambientSyntomicOp r d := congrFun (congrArg DFunLike.coe hu) d
  rw [hud]
  rfl

/-- Fontaine–Messing syntomic exponential isomorphism
$\exp_{\mathrm{FM}} \colon H^1_{\mathrm{syn}}(D, r) \simeq_K D / \mathrm{Fil}^r D$ inverting
$\partial_r$. -/
def fontaineMessingExpOfEquiv (M : FilteredFrobeniusModule K D) (r : ℤ)
    (u : D ≃ₗ[K] D) (hu : u.toLinearMap = M.ambientSyntomicOp r) :
    M.SyntomicH1 r ≃ₗ[K] (D ⧸ M.fil r) :=
  (M.syntomicTangentEquivOfEquiv r u hu).symm

theorem fontaineMessingExpOfEquiv_mk (M : FilteredFrobeniusModule K D) (r : ℤ)
    (u : D ≃ₗ[K] D) (hu : u.toLinearMap = M.ambientSyntomicOp r) (y : D) :
    M.fontaineMessingExpOfEquiv r u hu (M.syntomicH1Mk r y) =
      Submodule.Quotient.mk (u.symm y) := by
  apply (M.syntomicTangentEquivOfEquiv r u hu).injective
  rw [fontaineMessingExpOfEquiv, LinearEquiv.apply_symm_apply]
  change M.syntomicH1Mk r y = Submodule.Quotient.mk (u (u.symm y))
  rw [u.apply_symm_apply]
  rfl

/-- Frobenius non-resonance predicate at weight $r$: $1 - p^{-r}\varphi$ is bijective on $D$. -/
def IsFrobeniusNonresonant (M : FilteredFrobeniusModule K D) (r : ℤ) : Prop :=
  Function.Bijective (M.ambientSyntomicOp r)

theorem isFrobeniusNonresonant_iff (M : FilteredFrobeniusModule K D) (r : ℤ) :
    M.IsFrobeniusNonresonant r ↔ Function.Bijective (M.ambientSyntomicOp r) :=
  Iff.rfl

/-- Ambient $K$-linear equivalence $(1 - p^{-r}\varphi) \colon D \simeq_K D$ under non-resonance. -/
noncomputable def ambientSyntomicEquiv (M : FilteredFrobeniusModule K D) (r : ℤ)
    (h : M.IsFrobeniusNonresonant r) : D ≃ₗ[K] D :=
  LinearEquiv.ofBijective (M.ambientSyntomicOp r) h

theorem syntomicH0_eq_bot (M : FilteredFrobeniusModule K D) (r : ℤ)
    (h : M.IsFrobeniusNonresonant r) : M.SyntomicH0 r = ⊥ :=
  M.syntomicH0_eq_bot_of_ambientEquiv r (M.ambientSyntomicEquiv r h) rfl

theorem crystallineH0_eq_bot (M : FilteredFrobeniusModule K D) (r : ℤ)
    (h : M.IsFrobeniusNonresonant r) : M.CrystallineH0 r = ⊥ :=
  LinearMap.ker_eq_bot.mpr h.1

/-- Canonical Fontaine–Messing $K$-linear equivalence
$(D / \mathrm{Fil}^r D) \simeq_K H^1_{\mathrm{syn}}(D, r)$ under Frobenius non-resonance. -/
noncomputable def syntomicTangentEquiv (M : FilteredFrobeniusModule K D) (r : ℤ)
    (h : M.IsFrobeniusNonresonant r) : (D ⧸ M.fil r) ≃ₗ[K] M.SyntomicH1 r :=
  M.syntomicTangentEquivOfEquiv r (M.ambientSyntomicEquiv r h) rfl

theorem syntomicTangentEquiv_toLinearMap (M : FilteredFrobeniusModule K D) (r : ℤ)
    (h : M.IsFrobeniusNonresonant r) :
    (M.syntomicTangentEquiv r h).toLinearMap = M.tangentToSyntomicH1 r :=
  M.syntomicTangentEquivOfEquiv_toLinearMap r (M.ambientSyntomicEquiv r h) rfl

/-- Canonical Fontaine–Messing syntomic exponential isomorphism
$\exp_{\mathrm{FM}} \colon H^1_{\mathrm{syn}}(D, r) \simeq_K D / \mathrm{Fil}^r D$. -/
noncomputable def fontaineMessingExp (M : FilteredFrobeniusModule K D) (r : ℤ)
    (h : M.IsFrobeniusNonresonant r) : M.SyntomicH1 r ≃ₗ[K] (D ⧸ M.fil r) :=
  (M.syntomicTangentEquiv r h).symm

theorem fontaineMessingExp_comp_tangentToSyntomicH1 (M : FilteredFrobeniusModule K D) (r : ℤ)
    (h : M.IsFrobeniusNonresonant r) :
    (M.fontaineMessingExp r h).toLinearMap.comp (M.tangentToSyntomicH1 r) = LinearMap.id := by
  rw [← M.syntomicTangentEquiv_toLinearMap r h]
  exact LinearEquiv.symm_comp (M.syntomicTangentEquiv r h)

/-- Under Frobenius non-resonance, $\mathrm{finrank}_K H^1_{\mathrm{syn}}(D, r) =
\mathrm{finrank}_K (D / \mathrm{Fil}^r D)$. -/
theorem finrank_syntomicH1_eq_tangent_of_nonresonant
    (M : FilteredFrobeniusModule K D) (r : ℤ) (h : M.IsFrobeniusNonresonant r) :
    Module.finrank K (M.SyntomicH1 r) = Module.finrank K (D ⧸ M.fil r) :=
  (M.syntomicTangentEquiv r h).symm.finrank_eq

end FilteredFrobeniusModule

end CommRingFoundations

section FieldEulerPoincare

variable {K : Type*} {D : Type*} [Field K] [AddCommGroup D] [Module K D] [FiniteDimensional K D]

namespace FilteredFrobeniusModule

/-- Over a field $K$ in finite dimension, $1 - p^{-r}\varphi$ is bijective on $D$ if and only if
$D^{\varphi = p^r} = \bot$. -/
theorem isFrobeniusNonresonant_iff_crystallineH0_eq_bot
    (M : FilteredFrobeniusModule K D) (r : ℤ) :
    M.IsFrobeniusNonresonant r ↔ M.CrystallineH0 r = ⊥ := by
  rw [isFrobeniusNonresonant_iff, CrystallineH0, LinearMap.ker_eq_bot]
  exact ⟨fun h ↦ h.1, fun hinj ↦ ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩⟩

/-- **Euler–Poincaré syntomic index theorem** (unconditional on $1 - p^{-r}\varphi$): over any
field $K$ with `[FiniteDimensional K D]`,
$\dim_K H^1_{\mathrm{syn}}(D, r) + \dim_K \mathrm{Fil}^r D =
\dim_K D + \dim_K H^0_{\mathrm{syn}}(D, r)$. -/
theorem finrank_syntomic_euler_poincare (M : FilteredFrobeniusModule K D) (r : ℤ) :
    Module.finrank K (M.SyntomicH1 r) + Module.finrank K (M.fil r) =
      Module.finrank K D + Module.finrank K (M.SyntomicH0 r) := by
  dsimp only [SyntomicH1, SyntomicH0]
  have hrn := LinearMap.finrank_range_add_finrank_ker (M.syntomicDiff r)
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.range (M.syntomicDiff r))
  omega

/-- Universal syntomic dimension defect formula:
$\dim_K H^1_{\mathrm{syn}}(D, r) = \dim_K (D / \mathrm{Fil}^r D) +
\dim_K H^0_{\mathrm{syn}}(D, r)$. -/
theorem finrank_syntomicH1_eq_tangent_add_syntomicH0
    (M : FilteredFrobeniusModule K D) (r : ℤ) :
    Module.finrank K (M.SyntomicH1 r) =
      Module.finrank K (D ⧸ M.fil r) + Module.finrank K (M.SyntomicH0 r) := by
  have hep := M.finrank_syntomic_euler_poincare r
  have htan := Submodule.finrank_quotient_add_finrank (M.fil r)
  omega

/-- Lower bound $\dim_K (D / \mathrm{Fil}^r D) \le \dim_K H^1_{\mathrm{syn}}(D, r)$. -/
theorem finrank_tangent_le_finrank_syntomicH1 (M : FilteredFrobeniusModule K D) (r : ℤ) :
    Module.finrank K (D ⧸ M.fil r) ≤ Module.finrank K (M.SyntomicH1 r) := by
  rw [M.finrank_syntomicH1_eq_tangent_add_syntomicH0 r]
  exact Nat.le_add_right _ _

/-- Strict inequality $\dim_K (D / \mathrm{Fil}^r D) < \dim_K H^1_{\mathrm{syn}}(D, r)$ holds
if and only if $H^0_{\mathrm{syn}}(D, r) \neq \bot$. -/
theorem finrank_tangent_lt_finrank_syntomicH1_iff (M : FilteredFrobeniusModule K D) (r : ℤ) :
    Module.finrank K (D ⧸ M.fil r) < Module.finrank K (M.SyntomicH1 r) ↔
      M.SyntomicH0 r ≠ ⊥ := by
  rw [M.finrank_syntomicH1_eq_tangent_add_syntomicH0 r, ne_eq, ← Submodule.finrank_eq_zero]
  omega

/-- Under Frobenius non-resonance, $\dim_K H^1_{\mathrm{syn}}(D, r) =
\dim_K D - \dim_K \mathrm{Fil}^r D$. -/
theorem finrank_syntomicH1_eq_sub_of_nonresonant
    (M : FilteredFrobeniusModule K D) (r : ℤ) (h : M.IsFrobeniusNonresonant r) :
    Module.finrank K (M.SyntomicH1 r) = Module.finrank K D - Module.finrank K (M.fil r) := by
  rw [M.finrank_syntomicH1_eq_tangent_of_nonresonant r h]
  have htan := Submodule.finrank_quotient_add_finrank (M.fil r)
  omega

end FilteredFrobeniusModule

end FieldEulerPoincare

/-! ### 4. Tate twists, functorial transport, and syntomic cup action -/

section TwistsAndCup

variable {K : Type*} [CommRing K]

namespace FilteredFrobeniusModule

variable {D : Type*} [AddCommGroup D] [Module K D]

/-- The $j$-th Tate twist $M(j)$, with $\mathrm{Fil}^r(M(j)) = \mathrm{Fil}^{r + j} M$ and
$\varphi_{M(j)} = p^{-j} \varphi_M$. -/
def twist (M : FilteredFrobeniusModule K D) (j : ℤ) : FilteredFrobeniusModule K D where
  fil r := M.fil (r + j)
  fil_antitone := fun _ _ hrs ↦ M.fil_antitone (add_le_add_left hrs j)
  phi := ((M.pUnit ^ (-j) : Kˣ) : K) • M.phi
  pUnit := M.pUnit

@[scoped simp]
theorem twist_fil (M : FilteredFrobeniusModule K D) (j r : ℤ) :
    (M.twist j).fil r = M.fil (r + j) :=
  rfl

@[scoped simp]
theorem twist_phi (M : FilteredFrobeniusModule K D) (j : ℤ) :
    (M.twist j).phi = ((M.pUnit ^ (-j) : Kˣ) : K) • M.phi :=
  rfl

@[scoped simp]
theorem twist_pUnit (M : FilteredFrobeniusModule K D) (j : ℤ) :
    (M.twist j).pUnit = M.pUnit :=
  rfl

theorem twist_zero (M : FilteredFrobeniusModule K D) : M.twist 0 = M := by
  refine FilteredFrobeniusModule.ext (fun r ↦ ?_) ?_ rfl
  · simp [twist]
  · simp [twist]

theorem twist_twist (M : FilteredFrobeniusModule K D) (i j : ℤ) :
    (M.twist i).twist j = M.twist (j + i) := by
  refine FilteredFrobeniusModule.ext (fun r ↦ ?_) ?_ rfl
  · simp [twist, add_assoc]
  · ext d
    simp only [twist_phi, twist_pUnit, LinearMap.smul_apply, ← mul_smul]
    have hexp : -j + -i = -(j + i) := by omega
    rw [← Units.val_mul, ← zpow_add, hexp]

/-- Twist shift identity $(1 - p^{-r}\varphi_{M(j)}) = 1 - p^{-(r + j)}\varphi_M$ on $D$. -/
theorem ambientSyntomicOp_twist (M : FilteredFrobeniusModule K D) (j r : ℤ) :
    (M.twist j).ambientSyntomicOp r = M.ambientSyntomicOp (r + j) := by
  ext d
  simp only [ambientSyntomicOp_apply, twist_pUnit, twist_phi, LinearMap.smul_apply, ← mul_smul]
  have hexp : -r + -j = -(r + j) := by omega
  rw [← Units.val_mul, ← zpow_add, hexp]

/-- Twist shift identity $d_{\mathrm{syn}, r}^{M(j)} = d_{\mathrm{syn}, r + j}^M$. -/
theorem syntomicDiff_twist (M : FilteredFrobeniusModule K D) (j r : ℤ) :
    (M.twist j).syntomicDiff r = M.syntomicDiff (r + j) := by
  ext x
  change (M.twist j).ambientSyntomicOp r x.1 = M.ambientSyntomicOp (r + j) x.1
  rw [M.ambientSyntomicOp_twist j r]

theorem isFrobeniusNonresonant_twist_iff (M : FilteredFrobeniusModule K D) (j r : ℤ) :
    (M.twist j).IsFrobeniusNonresonant r ↔ M.IsFrobeniusNonresonant (r + j) := by
  rw [isFrobeniusNonresonant_iff, isFrobeniusNonresonant_iff, M.ambientSyntomicOp_twist j r]

/-- Canonical $K$-linear identification $H^0_{\mathrm{syn}}(M(j), r) \simeq_K
H^0_{\mathrm{syn}}(M, r + j)$. -/
def twistSyntomicH0Equiv (M : FilteredFrobeniusModule K D) (j r : ℤ) :
    (M.twist j).SyntomicH0 r ≃ₗ[K] M.SyntomicH0 (r + j) :=
  LinearEquiv.ofEq ((M.twist j).SyntomicH0 r) (M.SyntomicH0 (r + j))
    (congrArg LinearMap.ker (M.syntomicDiff_twist j r))

/-- Canonical $K$-linear identification $H^1_{\mathrm{syn}}(M(j), r) \simeq_K
H^1_{\mathrm{syn}}(M, r + j)$. -/
def twistSyntomicH1Equiv (M : FilteredFrobeniusModule K D) (j r : ℤ) :
    (M.twist j).SyntomicH1 r ≃ₗ[K] M.SyntomicH1 (r + j) :=
  Submodule.quotEquivOfEq (LinearMap.range ((M.twist j).syntomicDiff r))
    (LinearMap.range (M.syntomicDiff (r + j)))
    (congrArg LinearMap.range (M.syntomicDiff_twist j r))

/-- Compatibility of `twistSyntomicH1Equiv` with the Bloch–Kato tangent map $\partial_r$. -/
theorem twistSyntomicH1Equiv_comp_tangentToSyntomicH1
    (M : FilteredFrobeniusModule K D) (j r : ℤ) :
    (M.twistSyntomicH1Equiv j r).toLinearMap.comp ((M.twist j).tangentToSyntomicH1 r) =
      M.tangentToSyntomicH1 (r + j) := by
  refine LinearMap.ext (fun q ↦ Quotient.inductionOn' q (fun d ↦ ?_))
  change (M.twistSyntomicH1Equiv j r) ((M.twist j).syntomicH1Mk r
    ((M.twist j).ambientSyntomicOp r d)) = M.syntomicH1Mk (r + j) (M.ambientSyntomicOp (r + j) d)
  rw [M.ambientSyntomicOp_twist j r]
  rfl

/-- Transport of a filtered Frobenius Dieudonné module along $e \colon D \simeq_K D'$. -/
def mapEquiv {D' : Type*} [AddCommGroup D'] [Module K D']
    (M : FilteredFrobeniusModule K D) (e : D ≃ₗ[K] D') :
    FilteredFrobeniusModule K D' where
  fil r := Submodule.map e.toLinearMap (M.fil r)
  fil_antitone := fun _ _ hrs ↦ Submodule.map_mono (M.fil_antitone hrs)
  phi := e.toLinearMap.comp (M.phi.comp e.symm.toLinearMap)
  pUnit := M.pUnit

theorem ambientSyntomicOp_mapEquiv {D' : Type*} [AddCommGroup D'] [Module K D']
    (M : FilteredFrobeniusModule K D) (e : D ≃ₗ[K] D') (r : ℤ) :
    (M.mapEquiv e).ambientSyntomicOp r =
      e.toLinearMap.comp ((M.ambientSyntomicOp r).comp e.symm.toLinearMap) := by
  ext y
  simp [mapEquiv, ambientSyntomicOp]

theorem isFrobeniusNonresonant_mapEquiv_iff {D' : Type*} [AddCommGroup D'] [Module K D']
    (M : FilteredFrobeniusModule K D) (e : D ≃ₗ[K] D') (r : ℤ) :
    (M.mapEquiv e).IsFrobeniusNonresonant r ↔ M.IsFrobeniusNonresonant r := by
  rw [isFrobeniusNonresonant_iff, isFrobeniusNonresonant_iff, M.ambientSyntomicOp_mapEquiv e r]
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · apply e.injective
      apply hinj
      simp [LinearMap.comp_apply, hxy]
    · rcases hsurj (e y) with ⟨z, hz⟩
      refine ⟨e.symm z, e.injective ?_⟩
      simpa [LinearMap.comp_apply] using hz
  · exact fun h ↦ (e.bijective.comp h).comp e.symm.bijective

/-- Induced $K$-linear equivalence on $H^0_{\mathrm{syn}}$ under $e \colon D \simeq_K D'$. -/
def mapEquivSyntomicH0Equiv {D' : Type*} [AddCommGroup D'] [Module K D']
    (M : FilteredFrobeniusModule K D) (e : D ≃ₗ[K] D') (r : ℤ) :
    M.SyntomicH0 r ≃ₗ[K] (M.mapEquiv e).SyntomicH0 r where
  toFun z := ⟨⟨e z.1.1, Submodule.mem_map_of_mem z.1.2⟩, by
    rw [LinearMap.mem_ker, syntomicDiff_apply_eq_ambient, M.ambientSyntomicOp_mapEquiv e r]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.symm_apply_apply]
    have hz : M.ambientSyntomicOp r z.1.1 = 0 := z.2
    rw [hz, map_zero]⟩
  map_add' x y := Subtype.ext (Subtype.ext (map_add e x.1.1 y.1.1))
  map_smul' c x := Subtype.ext (Subtype.ext (map_smul e c x.1.1))
  invFun w := ⟨⟨e.symm w.1.1, by
    rcases w.1.2 with ⟨x, hx, hxe⟩
    have hsymm : e.symm w.1.1 = x := by
      rw [← hxe]
      exact e.symm_apply_apply x
    rwa [hsymm]⟩, by
    rw [LinearMap.mem_ker, syntomicDiff_apply_eq_ambient]
    have hw : (M.mapEquiv e).ambientSyntomicOp r w.1.1 = 0 := w.2
    rw [M.ambientSyntomicOp_mapEquiv e r, LinearMap.comp_apply, LinearMap.comp_apply] at hw
    exact e.injective (by simpa using hw)⟩
  left_inv z := Subtype.ext (Subtype.ext (e.symm_apply_apply z.1.1))
  right_inv w := Subtype.ext (Subtype.ext (e.apply_symm_apply w.1.1))

/-- Induced $K$-linear equivalence on $H^1_{\mathrm{syn}}$ under $e \colon D \simeq_K D'$. -/
def mapEquivSyntomicH1Equiv {D' : Type*} [AddCommGroup D'] [Module K D']
    (M : FilteredFrobeniusModule K D) (e : D ≃ₗ[K] D') (r : ℤ) :
    M.SyntomicH1 r ≃ₗ[K] (M.mapEquiv e).SyntomicH1 r :=
  Submodule.Quotient.equiv (LinearMap.range (M.syntomicDiff r))
    (LinearMap.range ((M.mapEquiv e).syntomicDiff r)) e (by
      rw [M.range_syntomicDiff_eq_map r, (M.mapEquiv e).range_syntomicDiff_eq_map r,
        M.ambientSyntomicOp_mapEquiv e r]
      ext y
      simp only [Submodule.mem_map, LinearMap.comp_apply, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨e x, ⟨x, hx, rfl⟩,
          congrArg (fun u ↦ e (M.ambientSyntomicOp r u)) (e.symm_apply_apply x)⟩
      · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨M.ambientSyntomicOp r x, ⟨x, hx, rfl⟩,
          congrArg (fun u ↦ e (M.ambientSyntomicOp r u)) (e.symm_apply_apply x).symm⟩)

end FilteredFrobeniusModule

/-! #### Fontaine–Messing–Gros bilinear syntomic cup products -/

section CupPairing

variable {D₁ D₂ D₃ : Type*}
  [AddCommGroup D₁] [Module K D₁]
  [AddCommGroup D₂] [Module K D₂]
  [AddCommGroup D₃] [Module K D₃]

private lemma cup_coboundary_left (M₁ : FilteredFrobeniusModule K D₁)
    (M₂ : FilteredFrobeniusModule K D₂) (M₃ : FilteredFrobeniusModule K D₃)
    (B : D₁ →ₗ[K] D₂ →ₗ[K] D₃) (hp₁₃ : M₁.pUnit = M₃.pUnit) (hp₂₃ : M₂.pUnit = M₃.pUnit)
    (hphi : ∀ (x : D₁) (y : D₂), M₃.phi (B x y) = B (M₁.phi x) (M₂.phi y))
    (r s : ℤ) (x : M₁.SyntomicH0 r) (d₂ : D₂) :
    B x.1.1 (M₂.ambientSyntomicOp s d₂) = M₃.ambientSyntomicOp (r + s) (B x.1.1 d₂) := by
  have hx : M₁.pPowInv r • M₁.phi x.1.1 = x.1.1 := (M₁.mem_syntomicH0_iff r x.1).mp x.2
  have hp1 : M₃.pPowInv r = M₁.pPowInv r := by simp [FilteredFrobeniusModule.pPowInv, hp₁₃]
  have hp2 : M₃.pPowInv s = M₂.pPowInv s := by simp [FilteredFrobeniusModule.pPowInv, hp₂₃]
  change B x.1.1 (d₂ - M₂.pPowInv s • M₂.phi d₂) =
    B x.1.1 d₂ - M₃.pPowInv (r + s) • M₃.phi (B x.1.1 d₂)
  rw [map_sub, map_smul, M₃.pPowInv_add r s, hp1, hp2, hphi, mul_comm (M₁.pPowInv r), mul_smul]
  congr 1
  calc M₂.pPowInv s • (B x.1.1) (M₂.phi d₂)
      = M₂.pPowInv s • (B (M₁.pPowInv r • M₁.phi x.1.1)) (M₂.phi d₂) := by rw [hx]
    _ = M₂.pPowInv s • (M₁.pPowInv r • (B (M₁.phi x.1.1)) (M₂.phi d₂)) := by
        rw [LinearMap.map_smul, LinearMap.smul_apply]

/-- Bilinear syntomic cup product
$H^0_{\mathrm{syn}}(M_1, r) \otimes_K H^0_{\mathrm{syn}}(M_2, s) \to_K
H^0_{\mathrm{syn}}(M_3, r + s)$. -/
def syntomicCupH0H0 (M₁ : FilteredFrobeniusModule K D₁) (M₂ : FilteredFrobeniusModule K D₂)
    (M₃ : FilteredFrobeniusModule K D₃) (B : D₁ →ₗ[K] D₂ →ₗ[K] D₃)
    (hp₁₃ : M₁.pUnit = M₃.pUnit) (hp₂₃ : M₂.pUnit = M₃.pUnit)
    (hfil : ∀ (i j : ℤ) (x : D₁) (y : D₂),
      x ∈ M₁.fil i → y ∈ M₂.fil j → B x y ∈ M₃.fil (i + j))
    (hphi : ∀ (x : D₁) (y : D₂), M₃.phi (B x y) = B (M₁.phi x) (M₂.phi y)) (r s : ℤ) :
    M₁.SyntomicH0 r →ₗ[K] M₂.SyntomicH0 s →ₗ[K] M₃.SyntomicH0 (r + s) where
  toFun x :=
    { toFun := fun y ↦ ⟨⟨B x.1.1 y.1.1, hfil r s x.1.1 y.1.1 x.1.2 y.1.2⟩, by
        rw [LinearMap.mem_ker, FilteredFrobeniusModule.syntomicDiff_apply_eq_ambient,
          ← cup_coboundary_left M₁ M₂ M₃ B hp₁₃ hp₂₃ hphi r s x y.1.1]
        have hy : M₂.ambientSyntomicOp s y.1.1 = 0 := y.2
        rw [hy, map_zero]⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (Subtype.ext (map_add (B x.1.1) y₁.1.1 y₂.1.1))
      map_smul' := fun c y ↦ Subtype.ext (Subtype.ext (map_smul (B x.1.1) c y.1.1)) }
  map_add' x₁ x₂ := LinearMap.ext (fun y ↦ Subtype.ext (Subtype.ext (by simp [map_add])))
  map_smul' c x := LinearMap.ext (fun y ↦ Subtype.ext (Subtype.ext (by simp [map_smul])))

/-- Left bilinear syntomic cup action
$H^0_{\mathrm{syn}}(M_1, r) \otimes_K H^1_{\mathrm{syn}}(M_2, s) \to_K
H^1_{\mathrm{syn}}(M_3, r + s)$ of Fontaine–Messing and Gros. -/
def syntomicCupH0H1 (M₁ : FilteredFrobeniusModule K D₁) (M₂ : FilteredFrobeniusModule K D₂)
    (M₃ : FilteredFrobeniusModule K D₃) (B : D₁ →ₗ[K] D₂ →ₗ[K] D₃)
    (hp₁₃ : M₁.pUnit = M₃.pUnit) (hp₂₃ : M₂.pUnit = M₃.pUnit)
    (hfil : ∀ (i j : ℤ) (x : D₁) (y : D₂),
      x ∈ M₁.fil i → y ∈ M₂.fil j → B x y ∈ M₃.fil (i + j))
    (hphi : ∀ (x : D₁) (y : D₂), M₃.phi (B x y) = B (M₁.phi x) (M₂.phi y)) (r s : ℤ) :
    M₁.SyntomicH0 r →ₗ[K] M₂.SyntomicH1 s →ₗ[K] M₃.SyntomicH1 (r + s) where
  toFun x :=
    Submodule.liftQ (LinearMap.range (M₂.syntomicDiff s))
      ((M₃.syntomicH1Mk (r + s)).comp (B x.1.1)) (by
        rintro _ ⟨y, rfl⟩
        rw [LinearMap.mem_ker, LinearMap.comp_apply, M₃.syntomicH1Mk_eq_zero_iff (r + s)]
        refine ⟨⟨B x.1.1 y.1, hfil r s x.1.1 y.1 x.1.2 y.2⟩, ?_⟩
        rw [M₃.syntomicDiff_apply_eq_ambient, M₂.syntomicDiff_apply_eq_ambient]
        exact (cup_coboundary_left M₁ M₂ M₃ B hp₁₃ hp₂₃ hphi r s x y.1).symm)
  map_add' x₁ x₂ :=
    LinearMap.ext (fun q ↦ Quotient.inductionOn' q (fun d₂ ↦ by
      change M₃.syntomicH1Mk (r + s) (B (x₁.1.1 + x₂.1.1) d₂) =
        M₃.syntomicH1Mk (r + s) (B x₁.1.1 d₂) + M₃.syntomicH1Mk (r + s) (B x₂.1.1 d₂)
      rw [map_add, LinearMap.add_apply, map_add]))
  map_smul' c x :=
    LinearMap.ext (fun q ↦ Quotient.inductionOn' q (fun d₂ ↦ by
      change M₃.syntomicH1Mk (r + s) (B (c • x.1.1) d₂) =
        c • M₃.syntomicH1Mk (r + s) (B x.1.1 d₂)
      rw [map_smul, LinearMap.smul_apply, map_smul]))

/-- Compatibility of `syntomicCupH0H1` with the Bloch–Kato tangent map $\partial_s$:
$x \cup \partial_s([d_2]) = \partial_{r + s}([B(x, d_2)]_{\mathrm{Fil}^{r + s} D_3})$. -/
theorem syntomicCupH0H1_tangentToSyntomicH1
    (M₁ : FilteredFrobeniusModule K D₁) (M₂ : FilteredFrobeniusModule K D₂)
    (M₃ : FilteredFrobeniusModule K D₃) (B : D₁ →ₗ[K] D₂ →ₗ[K] D₃)
    (hp₁₃ : M₁.pUnit = M₃.pUnit) (hp₂₃ : M₂.pUnit = M₃.pUnit)
    (hfil : ∀ (i j : ℤ) (x : D₁) (y : D₂),
      x ∈ M₁.fil i → y ∈ M₂.fil j → B x y ∈ M₃.fil (i + j))
    (hphi : ∀ (x : D₁) (y : D₂), M₃.phi (B x y) = B (M₁.phi x) (M₂.phi y))
    (r s : ℤ) (x : M₁.SyntomicH0 r) (d₂ : D₂) :
    syntomicCupH0H1 M₁ M₂ M₃ B hp₁₃ hp₂₃ hfil hphi r s x
        (M₂.tangentToSyntomicH1 s (Submodule.Quotient.mk d₂)) =
      M₃.tangentToSyntomicH1 (r + s) (Submodule.Quotient.mk (B x.1.1 d₂)) := by
  rw [M₂.tangentToSyntomicH1_mk, M₃.tangentToSyntomicH1_mk]
  change M₃.syntomicH1Mk (r + s) (B x.1.1 (M₂.ambientSyntomicOp s d₂)) =
    M₃.syntomicH1Mk (r + s) (M₃.ambientSyntomicOp (r + s) (B x.1.1 d₂))
  rw [cup_coboundary_left M₁ M₂ M₃ B hp₁₃ hp₂₃ hphi r s x d₂]

end CupPairing

end TwistsAndCup

/-! ### 5. Concrete non-isomorphic producers: rank-1 Tate–Dieudonné & rank-2 modular $X_0(11)$ -/

/-- Producer 1 (rank $1$): rational Tate–Dieudonné module $\mathbb{Q}(0)$ at $p = 5$ on
$D = \mathbb{Q}$, with filtration jumping from $\top$ ($r \le 0$) to $\bot$ ($r \ge 1$) and
$\varphi = \mathrm{id}$. -/
def tateDieudonneQ : FilteredFrobeniusModule ℚ ℚ where
  fil r := if r ≤ 0 then ⊤ else ⊥
  fil_antitone := by
    intro r s hrs
    by_cases hs : s ≤ 0
    · have hr : r ≤ 0 := le_trans hrs hs
      simp [hr, hs]
    · simp [hs]
  phi := LinearMap.id
  pUnit := Units.mk0 (5 : ℚ) (by norm_num)

theorem fil_tateDieudonneQ_one : tateDieudonneQ.fil 1 = ⊥ := by simp [tateDieudonneQ]

theorem fil_tateDieudonneQ_zero : tateDieudonneQ.fil 0 = ⊤ := by simp [tateDieudonneQ]

theorem ambientSyntomicOp_tateDieudonneQ_one :
    tateDieudonneQ.ambientSyntomicOp 1 = (4 / 5 : ℚ) • LinearMap.id := by
  refine LinearMap.ext (fun q ↦ ?_)
  simp only [FilteredFrobeniusModule.ambientSyntomicOp_apply, tateDieudonneQ, zpow_neg, zpow_one,
    Units.val_inv_eq_inv_val, Units.val_mk0, LinearMap.id_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- At $r = 1$, `tateDieudonneQ` is Frobenius non-resonant since $1 - 5^{-1} = 4 / 5 \neq 0$. -/
theorem isFrobeniusNonresonant_tateDieudonneQ_one :
    tateDieudonneQ.IsFrobeniusNonresonant 1 := by
  rw [FilteredFrobeniusModule.isFrobeniusNonresonant_iff, ambientSyntomicOp_tateDieudonneQ_one]
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(5 / 4 : ℚ) * y, ?_⟩⟩
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at hxy
    linarith
  · simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    ring

theorem syntomicH0_tateDieudonneQ_one : tateDieudonneQ.SyntomicH0 1 = ⊥ :=
  tateDieudonneQ.syntomicH0_eq_bot 1 isFrobeniusNonresonant_tateDieudonneQ_one

/-- At weight $r = 1$, $H^1_{\mathrm{syn}}(\mathbb{Q}(0), 1) \simeq_{\mathbb{Q}} \mathbb{Q}$. -/
noncomputable def syntomicH1TateDieudonneQOneEquiv :
    tateDieudonneQ.SyntomicH1 1 ≃ₗ[ℚ] ℚ :=
  (tateDieudonneQ.fontaineMessingExp 1 isFrobeniusNonresonant_tateDieudonneQ_one).trans
    ((Submodule.quotEquivOfEq (tateDieudonneQ.fil 1) ⊥ fil_tateDieudonneQ_one).trans
      (Submodule.quotEquivOfEqBot ⊥ rfl))

theorem finrank_syntomicH1_tateDieudonneQ_one :
    Module.finrank ℚ (tateDieudonneQ.SyntomicH1 1) = 1 := by
  rw [syntomicH1TateDieudonneQOneEquiv.finrank_eq]
  exact Module.finrank_self ℚ

/-- At weight $r = 0$, the syntomic differential $1 - 5^0 \varphi$ on `tateDieudonneQ` vanishes. -/
theorem syntomicDiff_tateDieudonneQ_zero : tateDieudonneQ.syntomicDiff 0 = 0 := by
  refine LinearMap.ext (fun x ↦ ?_)
  rw [FilteredFrobeniusModule.syntomicDiff_apply, LinearMap.zero_apply]
  simp [tateDieudonneQ]

theorem syntomicH0_tateDieudonneQ_zero : tateDieudonneQ.SyntomicH0 0 = ⊤ := by
  rw [FilteredFrobeniusModule.SyntomicH0, syntomicDiff_tateDieudonneQ_zero, LinearMap.ker_zero]

theorem finrank_syntomicH0_tateDieudonneQ_zero :
    Module.finrank ℚ (tateDieudonneQ.SyntomicH0 0) = 1 := by
  have htop := (Submodule.topEquiv.symm.trans
    (LinearEquiv.ofEq ⊤ (tateDieudonneQ.SyntomicH0 0)
      syntomicH0_tateDieudonneQ_zero.symm)).symm.finrank_eq
  have hfil := ((LinearEquiv.ofEq (tateDieudonneQ.fil 0) ⊤ fil_tateDieudonneQ_zero).trans
    Submodule.topEquiv).finrank_eq
  rw [htop, hfil]
  exact Module.finrank_self ℚ

theorem finrank_syntomicH1_tateDieudonneQ_zero :
    Module.finrank ℚ (tateDieudonneQ.SyntomicH1 0) = 1 := by
  have hep := tateDieudonneQ.finrank_syntomic_euler_poincare 0
  have hfil : Module.finrank ℚ (tateDieudonneQ.fil 0) = 1 := by
    rw [((LinearEquiv.ofEq (tateDieudonneQ.fil 0) ⊤ fil_tateDieudonneQ_zero).trans
      Submodule.topEquiv).finrank_eq]
    exact Module.finrank_self ℚ
  have hD : Module.finrank ℚ ℚ = 1 := Module.finrank_self ℚ
  have hH0 := finrank_syntomicH0_tateDieudonneQ_zero
  omega

/-! #### Rank-2 non-diagonal weight-2 modular crystalline Dieudonné modules -/

/-- Non-diagonal companion Frobenius matrix
$\begin{pmatrix} 0 & -p \\ 1 & a_p \end{pmatrix} \in M_2(\mathbb{Q})$ of a weight-$2$ modular form
at a good prime $p$ with Hecke eigenvalue $a_p$. -/
def modularFrobeniusMatrix (p ap : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  Matrix.of ![![0, -p], ![1, ap]]

theorem det_modularFrobeniusMatrix (p ap : ℚ) :
    (modularFrobeniusMatrix p ap).det = p := by
  rw [Matrix.det_fin_two]
  simp [modularFrobeniusMatrix]

theorem trace_modularFrobeniusMatrix (p ap : ℚ) :
    (modularFrobeniusMatrix p ap).trace = ap := by
  rw [Matrix.trace_fin_two]
  simp [modularFrobeniusMatrix]

/-- Characteristic polynomial $T^2 - a_p T + p$ of the weight-$2$ modular Frobenius matrix. -/
theorem charpoly_modularFrobeniusMatrix (p ap : ℚ) :
    (modularFrobeniusMatrix p ap).charpoly = X ^ 2 - C ap * X + C p := by
  rw [Matrix.charpoly_fin_two, trace_modularFrobeniusMatrix, det_modularFrobeniusMatrix]

/-- The $1$-dimensional Hodge line $\mathrm{Fil}^1 D = \mathbb{Q} \cdot (1, 0) \subseteq
(\mathrm{Fin}\,2 \to \mathbb{Q})$. -/
def modularHodgeLine : Submodule ℚ (Fin 2 → ℚ) :=
  Submodule.span ℚ ({![(1 : ℚ), 0]} : Set (Fin 2 → ℚ))

theorem mem_modularHodgeLine_iff (v : Fin 2 → ℚ) :
    v ∈ modularHodgeLine ↔ v 1 = 0 := by
  rw [modularHodgeLine, Submodule.mem_span_singleton]
  refine ⟨?_, fun hv1 ↦ ⟨v 0, ?_⟩⟩
  · rintro ⟨c, rfl⟩
    simp
  · ext i
    fin_cases i
    · simp
    · simpa using hv1.symm

theorem finrank_modularHodgeLine : Module.finrank ℚ modularHodgeLine = 1 := by
  apply finrank_span_singleton
  intro h
  have h0 : (![(1 : ℚ), 0] : Fin 2 → ℚ) 0 = 0 := congrFun h 0
  norm_num at h0

/-- Parametric rank-$2$ weight-$2$ modular crystalline Dieudonné module on
$\mathrm{Fin}\,2 \to \mathbb{Q}$, with filtration $\top$ ($r \le 0$), `modularHodgeLine` ($r = 1$),
and $\bot$ ($r \ge 2$), and companion Frobenius matrix `modularFrobeniusMatrix p ap`. -/
def modularWeightTwoDieudonne (p : ℚˣ) (ap : ℚ) :
    FilteredFrobeniusModule ℚ (Fin 2 → ℚ) where
  fil r := if r ≤ 0 then ⊤ else if r = 1 then modularHodgeLine else ⊥
  fil_antitone := by
    intro r s hrs
    by_cases hs0 : s ≤ 0
    · have hr0 : r ≤ 0 := le_trans hrs hs0
      simp [hr0, hs0]
    · by_cases hs1 : s = 1
      · subst hs1
        by_cases hr0 : r ≤ 0
        · simp [hr0]
        · have hr1 : r = 1 := by omega
          simp [hr1]
      · simp [hs0, hs1]
  phi := Matrix.toLin' (modularFrobeniusMatrix (p : ℚ) ap)
  pUnit := p

/-- Matrix $I_2 - p^{-1} A_{p, a_p}$ representing $1 - p^{-1}\varphi$ at critical weight $r = 1$. -/
def modularAmbientMatrix (p : ℚˣ) (ap : ℚ) : Matrix (Fin 2) (Fin 2) ℚ :=
  1 - ((p⁻¹ : ℚˣ) : ℚ) • modularFrobeniusMatrix (p : ℚ) ap

theorem ambientSyntomicOp_modularWeightTwo_one (p : ℚˣ) (ap : ℚ) :
    (modularWeightTwoDieudonne p ap).ambientSyntomicOp 1 =
      Matrix.toLin' (modularAmbientMatrix p ap) := by
  ext v i
  simp [FilteredFrobeniusModule.ambientSyntomicOp, modularWeightTwoDieudonne,
    modularAmbientMatrix, map_sub, map_smul]

/-- Euler-factor determinant identity $\det(I_2 - p^{-1} A_{p, a_p}) = (p + 1 - a_p) / p$. -/
theorem det_modularAmbientMatrix (p : ℚˣ) (ap : ℚ) :
    (modularAmbientMatrix p ap).det = ((p : ℚ) + 1 - ap) / (p : ℚ) := by
  have hp : (p : ℚ) ≠ 0 := p.ne_zero
  rw [Matrix.det_fin_two]
  simp only [modularAmbientMatrix, modularFrobeniusMatrix, Matrix.sub_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
    Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Units.val_inv_eq_inv_val, smul_eq_mul]
  field_simp [hp]
  ring

/-- At weight $r = 1$, `modularWeightTwoDieudonne p ap` is Frobenius non-resonant if and only if
$a_p \neq p + 1$. -/
theorem isFrobeniusNonresonant_modularWeightTwo_one_iff (p : ℚˣ) (ap : ℚ) :
    (modularWeightTwoDieudonne p ap).IsFrobeniusNonresonant 1 ↔ ap ≠ (p : ℚ) + 1 := by
  rw [FilteredFrobeniusModule.isFrobeniusNonresonant_iff, ambientSyntomicOp_modularWeightTwo_one,
    ← Module.End.isUnit_iff, LinearMap.isUnit_iff_isUnit_det, LinearMap.det_toLin',
    det_modularAmbientMatrix, isUnit_iff_ne_zero, div_ne_zero_iff]
  have hp : (p : ℚ) ≠ 0 := p.ne_zero
  refine ⟨fun ⟨hnum, _⟩ heq ↦ hnum (by linarith), fun hne ↦ ⟨fun h0 ↦ hne (by linarith), hp⟩⟩

/-- Producer 2 (rank $2$, irreducible non-diagonal): crystalline Dieudonné module of $X_0(11)$ at
the good prime $p = 3$, with Frobenius trace $a_3 = -1$. -/
def x0ElevenAtThree : FilteredFrobeniusModule ℚ (Fin 2 → ℚ) :=
  modularWeightTwoDieudonne (Units.mk0 (3 : ℚ) (by norm_num)) (-1)

/-- At $p = 3$ and $a_3 = -1$, $\det(I_2 - 3^{-1} \varphi) = 1 + 1/3 + 1/3 = 5/3 \neq 0$. -/
theorem det_modularAmbientMatrix_x0Eleven :
    (modularAmbientMatrix (Units.mk0 (3 : ℚ) (by norm_num)) (-1)).det = 5 / 3 := by
  rw [det_modularAmbientMatrix]
  norm_num

/-- Irreducibility over $\mathbb{Q}$ of the characteristic polynomial $T^2 + T + 3$ of Frobenius on
`x0ElevenAtThree`. -/
theorem irreducible_charpoly_x0Eleven :
    Irreducible (modularFrobeniusMatrix 3 (-1)).charpoly := by
  have hcp : (modularFrobeniusMatrix 3 (-1)).charpoly = X ^ 2 + X + C (3 : ℚ) := by
    rw [charpoly_modularFrobeniusMatrix]
    simp only [map_neg, map_one, neg_mul, sub_neg_eq_add, one_mul]
  rw [hcp]
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have hdeg : (X ^ 2 + X + C (3 : ℚ)).natDegree = 2 := by compute_degree!
    rw [hdeg]
    decide
  · intro q hroot
    rw [Polynomial.IsRoot.def, eval_add, eval_add, eval_pow, eval_X, eval_C] at hroot
    nlinarith [sq_nonneg (q + 1 / 2)]

/-- Absence of rational Frobenius eigenvectors on `x0ElevenAtThree`: no nonzero vector in
$\mathbb{Q}^2$ is scaled by $\varphi$, so `x0ElevenAtThree` is indecomposable over $\mathbb{Q}$. -/
theorem no_rational_eigenvector_x0Eleven (v : Fin 2 → ℚ) (hv : v ≠ 0) (c : ℚ) :
    x0ElevenAtThree.phi v ≠ c • v := by
  intro heig
  have h0 : (x0ElevenAtThree.phi v) 0 = (c • v) 0 := congrFun heig 0
  have h1 : (x0ElevenAtThree.phi v) 1 = (c • v) 1 := congrFun heig 1
  simp only [x0ElevenAtThree, modularWeightTwoDieudonne, Units.val_mk0, Matrix.toLin'_apply,
    modularFrobeniusMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add,
    one_mul, Pi.smul_apply, smul_eq_mul] at h0 h1
  have hv0 : v 0 = (c + 1) * v 1 := by linarith
  have hv1_ne : v 1 ≠ 0 := by
    intro hv1
    apply hv
    ext i
    fin_cases i
    · change v 0 = 0
      rw [hv0, hv1, mul_zero]
    · exact hv1
  have hquad : (c ^ 2 + c + 3) * v 1 = 0 := by
    calc (c ^ 2 + c + 3) * v 1
        = c * ((c + 1) * v 1) - (-3 * v 1) := by ring
      _ = c * v 0 - c * v 0 := by rw [← hv0, h0]
      _ = 0 := sub_self _
  have hpos : c ^ 2 + c + 3 > 0 := by nlinarith [sq_nonneg (c + 1 / 2)]
  have hzero : c ^ 2 + c + 3 = 0 := (mul_eq_zero.mp hquad).resolve_right hv1_ne
  linarith

theorem isFrobeniusNonresonant_x0ElevenAtThree_one :
    x0ElevenAtThree.IsFrobeniusNonresonant 1 := by
  unfold x0ElevenAtThree
  rw [isFrobeniusNonresonant_modularWeightTwo_one_iff]
  norm_num

theorem syntomicH0_x0ElevenAtThree_one : x0ElevenAtThree.SyntomicH0 1 = ⊥ :=
  x0ElevenAtThree.syntomicH0_eq_bot 1 isFrobeniusNonresonant_x0ElevenAtThree_one

/-- At the critical modular weight $r = 1$, $\dim_{\mathbb{Q}} H^1_{\mathrm{syn}}(X_0(11)_3, 1) = 1$
via `syntomicTangentEquiv`. -/
theorem finrank_syntomicH1_x0ElevenAtThree_one :
    Module.finrank ℚ (x0ElevenAtThree.SyntomicH1 1) = 1 := by
  rw [x0ElevenAtThree.finrank_syntomicH1_eq_sub_of_nonresonant 1
    isFrobeniusNonresonant_x0ElevenAtThree_one]
  have hD : Module.finrank ℚ (Fin 2 → ℚ) = 2 := Module.finrank_fin_fun ℚ
  have hfil : x0ElevenAtThree.fil 1 = modularHodgeLine := by
    simp [x0ElevenAtThree, modularWeightTwoDieudonne]
  rw [hD, hfil, finrank_modularHodgeLine]

/-- Coordinate $\mathbb{Q}$-linear equivalence $(\mathrm{Fin}\,2 \to \mathbb{Q}) \simeq_{\mathbb{Q}}
\mathbb{Q} \times \mathbb{Q}$ sending $v \mapsto (v(0), v(1))$. -/
def finTwoProdEquiv : (Fin 2 → ℚ) ≃ₗ[ℚ] ℚ × ℚ where
  toFun v := (v 0, v 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ![p.1, p.2]
  left_inv v := by
    ext i
    fin_cases i
    · rfl
    · rfl
  right_inv p := by
    cases p
    rfl

/-- Explicit $\mathbb{Q} \times \mathbb{Q}$ realization of the $X_0(11)$ crystalline Dieudonné
module at $p = 3$. -/
def x0ElevenProdQ : FilteredFrobeniusModule ℚ (ℚ × ℚ) :=
  x0ElevenAtThree.mapEquiv finTwoProdEquiv

theorem isFrobeniusNonresonant_x0ElevenProdQ_one :
    x0ElevenProdQ.IsFrobeniusNonresonant 1 :=
  (x0ElevenAtThree.isFrobeniusNonresonant_mapEquiv_iff finTwoProdEquiv 1).mpr
    isFrobeniusNonresonant_x0ElevenAtThree_one

theorem syntomicH0_x0ElevenProdQ_one : x0ElevenProdQ.SyntomicH0 1 = ⊥ :=
  x0ElevenProdQ.syntomicH0_eq_bot 1 isFrobeniusNonresonant_x0ElevenProdQ_one

theorem finrank_syntomicH1_x0ElevenProdQ_one :
    Module.finrank ℚ (x0ElevenProdQ.SyntomicH1 1) = 1 := by
  unfold x0ElevenProdQ
  rw [← (x0ElevenAtThree.mapEquivSyntomicH1Equiv finTwoProdEquiv 1).finrank_eq]
  exact finrank_syntomicH1_x0ElevenAtThree_one

/-! ### 6. Sharpness & counterexample suite: Frobenius resonance and filtration non-stability -/

theorem not_isFrobeniusNonresonant_tateDieudonneQ_zero :
    ¬ tateDieudonneQ.IsFrobeniusNonresonant 0 := by
  intro h
  have hbot : tateDieudonneQ.SyntomicH0 0 = ⊥ := tateDieudonneQ.syntomicH0_eq_bot 0 h
  have h0 := finrank_syntomicH0_tateDieudonneQ_zero
  rw [hbot, finrank_bot] at h0
  omega

/-- **Sharpness 1a (Exceptional $\varphi = p^r$ resonance jump on $\mathbb{Q}(0)$ at $r = 0$)**:
$1 - p^0 \varphi = 0$ is not injective ($H^0_{\mathrm{syn}} \neq \bot$), so
$\dim_{\mathbb{Q}} H^1_{\mathrm{syn}}(\mathbb{Q}(0), 0) = 1$ strictly exceeds
$\dim_{\mathbb{Q}} (\mathbb{Q} / \mathrm{Fil}^0 \mathbb{Q}) = 0$. -/
theorem sharpness_tateDieudonneQ_zero_dimension_jump :
    tateDieudonneQ.SyntomicH0 0 ≠ ⊥ ∧
      Module.finrank ℚ (ℚ ⧸ tateDieudonneQ.fil 0) = 0 ∧
      Module.finrank ℚ (tateDieudonneQ.SyntomicH1 0) = 1 ∧
      Module.finrank ℚ (ℚ ⧸ tateDieudonneQ.fil 0) <
        Module.finrank ℚ (tateDieudonneQ.SyntomicH1 0) := by
  have hne : tateDieudonneQ.SyntomicH0 0 ≠ ⊥ := by
    intro hbot
    have h0 := finrank_syntomicH0_tateDieudonneQ_zero
    rw [hbot, finrank_bot] at h0
    omega
  have htan : Module.finrank ℚ (ℚ ⧸ tateDieudonneQ.fil 0) = 0 := by
    have hdef := tateDieudonneQ.finrank_syntomicH1_eq_tangent_add_syntomicH0 0
    rw [finrank_syntomicH1_tateDieudonneQ_zero, finrank_syntomicH0_tateDieudonneQ_zero] at hdef
    omega
  refine ⟨hne, htan, finrank_syntomicH1_tateDieudonneQ_zero, ?_⟩
  rw [htan, finrank_syntomicH1_tateDieudonneQ_zero]
  omega

/-- Weight-$2$ resonant Dieudonné specialization at $p = 3$ with $a_3 = p + 1 = 4$, exhibiting a
crystalline eigenvalue $\varphi = 3$ transverse to $\mathrm{Fil}^1 D$. -/
def resonantModularAtThree : FilteredFrobeniusModule ℚ (Fin 2 → ℚ) :=
  modularWeightTwoDieudonne (Units.mk0 (3 : ℚ) (by norm_num)) 4

theorem not_isFrobeniusNonresonant_resonantModular_one :
    ¬ resonantModularAtThree.IsFrobeniusNonresonant 1 := by
  unfold resonantModularAtThree
  rw [isFrobeniusNonresonant_modularWeightTwo_one_iff]
  norm_num

private lemma negOneOne_mem_resonantCrystallineH0 :
    (![(-1 : ℚ), 1] : Fin 2 → ℚ) ∈ resonantModularAtThree.CrystallineH0 1 := by
  rw [LinearMap.mem_ker]
  ext i
  fin_cases i
  · simp [resonantModularAtThree, FilteredFrobeniusModule.ambientSyntomicOp,
      modularWeightTwoDieudonne, modularFrobeniusMatrix]
  · simp [resonantModularAtThree, FilteredFrobeniusModule.ambientSyntomicOp,
      modularWeightTwoDieudonne, modularFrobeniusMatrix]
    norm_num

/-- Non-vanishing $D^{\varphi = 3} \neq \bot$ on `resonantModularAtThree`. -/
theorem crystallineH0_resonantModular_one_ne_bot :
    resonantModularAtThree.CrystallineH0 1 ≠ ⊥ := by
  intro hbot
  have hmem := negOneOne_mem_resonantCrystallineH0
  rw [hbot, Submodule.mem_bot] at hmem
  have h1 : (![(-1 : ℚ), 1] : Fin 2 → ℚ) 1 = 0 := congrFun hmem 1
  norm_num at h1

/-- Despite $D^{\varphi = 3} \neq \bot$, the filtered eigenspace $H^0_{\mathrm{syn}}(D, 1)$
vanishes on `resonantModularAtThree`. -/
theorem syntomicH0_resonantModular_one_eq_bot :
    resonantModularAtThree.SyntomicH0 1 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  have hxfil : x.1 ∈ modularHodgeLine := by
    simpa [resonantModularAtThree, modularWeightTwoDieudonne] using x.2
  have hx1 : x.1 1 = 0 := (mem_modularHodgeLine_iff x.1).mp hxfil
  have hphi : resonantModularAtThree.phi x.1 = (3 : ℚ) • x.1 := by
    simpa [resonantModularAtThree, modularWeightTwoDieudonne] using
      (resonantModularAtThree.mem_syntomicH0_iff_phi_eq 1 x).mp hx
  have hcoord1 : (resonantModularAtThree.phi x.1) 1 = ((3 : ℚ) • x.1) 1 := congrFun hphi 1
  simp only [resonantModularAtThree, modularWeightTwoDieudonne, Matrix.toLin'_apply,
    modularFrobeniusMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, hx1, mul_zero,
    add_zero, Pi.smul_apply, smul_eq_mul] at hcoord1
  ext i
  fin_cases i
  · exact hcoord1
  · exact hx1

/-- **Sharpness 1b (Transverse crystalline resonance kills injectivity of $\partial_1$)**:
on `resonantModularAtThree`, $H^0_{\mathrm{syn}}(D, 1) = \bot$ yet $\partial_1 = 0$, proving
`syntomicTangentEquiv` needs $D^{\varphi = p^r} = \bot$ rather than $H^0_{\mathrm{syn}} = \bot$. -/
theorem tangentToSyntomicH1_resonantModular_one_eq_zero :
    resonantModularAtThree.tangentToSyntomicH1 1 = 0 := by
  refine LinearMap.ext (fun q ↦ Quotient.inductionOn' q (fun d ↦ ?_))
  change resonantModularAtThree.tangentToSyntomicH1 1 (Submodule.Quotient.mk d) = 0
  have hdecomp : d = (d 0 + d 1) • ![(1 : ℚ), 0] + d 1 • ![(-1 : ℚ), 1] := by
    ext i
    fin_cases i
    · simp
    · simp
  have hfil : (d 0 + d 1) • ![(1 : ℚ), 0] ∈ resonantModularAtThree.fil 1 := by
    have hmem : (d 0 + d 1) • ![(1 : ℚ), 0] ∈ modularHodgeLine := by
      rw [mem_modularHodgeLine_iff]
      simp
    simpa [resonantModularAtThree, modularWeightTwoDieudonne] using hmem
  have hker : d 1 • ![(-1 : ℚ), 1] ∈ resonantModularAtThree.CrystallineH0 1 :=
    Submodule.smul_mem _ (d 1) negOneOne_mem_resonantCrystallineH0
  have hmk : (Submodule.Quotient.mk d : (Fin 2 → ℚ) ⧸ resonantModularAtThree.fil 1) =
      Submodule.Quotient.mk (d 1 • ![(-1 : ℚ), 1]) := by
    rw [Submodule.Quotient.eq]
    have hsub : d - d 1 • ![(-1 : ℚ), 1] = (d 0 + d 1) • ![(1 : ℚ), 0] := by
      calc d - d 1 • ![(-1 : ℚ), 1]
          = ((d 0 + d 1) • ![(1 : ℚ), 0] + d 1 • ![(-1 : ℚ), 1]) - d 1 • ![(-1 : ℚ), 1] := by
            nth_rw 1 [hdecomp]
        _ = (d 0 + d 1) • ![(1 : ℚ), 0] := add_sub_cancel_right _ _
    rwa [hsub]
  rw [hmk, FilteredFrobeniusModule.tangentToSyntomicH1_mk]
  have hop : resonantModularAtThree.ambientSyntomicOp 1 (d 1 • ![(-1 : ℚ), 1]) = 0 := hker
  rw [hop, map_zero]

/-- Explicit non-invariance of the Hodge generator: $\varphi(1, 0) = (0, 1) \notin \mathrm{Fil}^1 D$
on `x0ElevenAtThree`. -/
theorem phi_e0_x0ElevenAtThree :
    x0ElevenAtThree.phi ![(1 : ℚ), 0] = ![(0 : ℚ), 1] ∧
      ![(1 : ℚ), 0] ∈ x0ElevenAtThree.fil 1 ∧
      ![(0 : ℚ), 1] ∉ x0ElevenAtThree.fil 1 := by
  have hphi : x0ElevenAtThree.phi ![(1 : ℚ), 0] = ![(0 : ℚ), 1] := by
    ext i
    fin_cases i
    · simp [x0ElevenAtThree, modularWeightTwoDieudonne, modularFrobeniusMatrix]
    · simp [x0ElevenAtThree, modularWeightTwoDieudonne, modularFrobeniusMatrix]
  have he0 : ![(1 : ℚ), 0] ∈ x0ElevenAtThree.fil 1 := by
    have hmem : ![(1 : ℚ), 0] ∈ modularHodgeLine := by
      rw [mem_modularHodgeLine_iff]
      simp
    simpa [x0ElevenAtThree, modularWeightTwoDieudonne] using hmem
  have he1 : ![(0 : ℚ), 1] ∉ x0ElevenAtThree.fil 1 := by
    intro hmem
    have hmem' : ![(0 : ℚ), 1] ∈ modularHodgeLine := by
      simpa [x0ElevenAtThree, modularWeightTwoDieudonne] using hmem
    have h1 := (mem_modularHodgeLine_iff ![(0 : ℚ), 1]).mp hmem'
    norm_num at h1
  exact ⟨hphi, he0, he1⟩

/-- **Sharpness 2a (Hodge filtration is not $\varphi$-stable)**:
$\varphi(\mathrm{Fil}^1 D) \not\subseteq \mathrm{Fil}^1 D$ on `x0ElevenAtThree`, demonstrating why
Fontaine–Messing's syntomic differential maps $\mathrm{Fil}^r D$ into the ambient module $D$. -/
theorem sharpness_fil_not_phi_stable_x0Eleven :
    ¬ Submodule.map x0ElevenAtThree.phi (x0ElevenAtThree.fil 1) ≤ x0ElevenAtThree.fil 1 :=
  fun hle ↦ phi_e0_x0ElevenAtThree.2.2
    (hle ⟨![(1 : ℚ), 0], phi_e0_x0ElevenAtThree.2.1, phi_e0_x0ElevenAtThree.1⟩)

/-- **Sharpness 2b (Syntomic differential leaves $\mathrm{Fil}^1 D$)**:
$(1 - 3^{-1}\varphi)(\mathrm{Fil}^1 D) \not\subseteq \mathrm{Fil}^1 D$ on `x0ElevenAtThree`. -/
theorem sharpness_fil_not_syntomicDiff_stable_x0Eleven :
    ¬ LinearMap.range (x0ElevenAtThree.syntomicDiff 1) ≤ x0ElevenAtThree.fil 1 := by
  intro hle
  rcases phi_e0_x0ElevenAtThree with ⟨hphi, he0, _⟩
  have hmem : x0ElevenAtThree.syntomicDiff 1 ⟨![(1 : ℚ), 0], he0⟩ ∈ modularHodgeLine := by
    simpa [x0ElevenAtThree, modularWeightTwoDieudonne] using hle (LinearMap.mem_range_self _ _)
  have h1 : (x0ElevenAtThree.syntomicDiff 1 ⟨![(1 : ℚ), 0], he0⟩) 1 = 0 :=
    (mem_modularHodgeLine_iff _).mp hmem
  rw [FilteredFrobeniusModule.syntomicDiff_apply, hphi] at h1
  have hval : ((![(1 : ℚ), 0] -
      ((x0ElevenAtThree.pUnit ^ (-1 : ℤ) : ℚˣ) : ℚ) • ![(0 : ℚ), 1]) : Fin 2 → ℚ) 1 = -1 / 3 := by
    simp [x0ElevenAtThree, modularWeightTwoDieudonne]
    norm_num
  rw [hval] at h1
  norm_num at h1

/-- **Sharpness 2c (Explicit $\mathbb{Q} \times \mathbb{Q}$ non-stability)**:
on `x0ElevenProdQ`, $(1, 0) \in \mathrm{Fil}^1(\mathbb{Q} \times \mathbb{Q})$ whereas
$\varphi(1, 0) = (0, 1) \notin \mathrm{Fil}^1(\mathbb{Q} \times \mathbb{Q})$. -/
theorem sharpness_fil_not_phi_stable_x0ElevenProdQ :
    ((1 : ℚ), (0 : ℚ)) ∈ x0ElevenProdQ.fil 1 ∧
      x0ElevenProdQ.phi ((1 : ℚ), (0 : ℚ)) = ((0 : ℚ), (1 : ℚ)) ∧
      ((0 : ℚ), (1 : ℚ)) ∉ x0ElevenProdQ.fil 1 := by
  rcases phi_e0_x0ElevenAtThree with ⟨hphi, he0, he1⟩
  refine ⟨⟨![(1 : ℚ), 0], he0, rfl⟩, ?_, ?_⟩
  · change finTwoProdEquiv (x0ElevenAtThree.phi (finTwoProdEquiv.symm (1, 0))) = (0, 1)
    have hsymm : finTwoProdEquiv.symm (1, 0) = ![(1 : ℚ), 0] := rfl
    rw [hsymm, hphi]
    rfl
  · rintro ⟨v, hv, hveq⟩
    have h01 : finTwoProdEquiv ![(0 : ℚ), 1] = ((0 : ℚ), (1 : ℚ)) := rfl
    rw [← h01] at hveq
    exact he1 (finTwoProdEquiv.injective hveq ▸ hv)

end NumberTheory.Iwasawa.KatoSyntomic.KatoSyntomicCone

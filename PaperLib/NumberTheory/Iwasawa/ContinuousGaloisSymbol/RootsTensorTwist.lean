/-
Discrete Galois tensor-square coefficient module, equivariant pairing, inverse-system transition
maps, primitive-root untwisting, and squared cyclotomic action witnesses (Tate 1976, Soule 1979).
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import TauCeti.FieldTheory.GaloisCohomology.Coefficients
public import TauCeti.FieldTheory.GaloisCohomology.Kummer
public import TauCeti.RingTheory.RootsOfUnity.ZMod
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.Cyclotomic.Surjectivity

/-!
# The Discrete Galois Tensor-Square Coefficient Module $\mu_m^{\otimes 2}$

Let $F$ be a field with separable closure $F^{\mathrm{sep}}$ and absolute Galois group
$G_F = \mathrm{Gal}(F^{\mathrm{sep}}/F)$, represented by `TauCeti.AbsoluteGaloisGroup F`. Tate's
continuous Galois symbol on $K_2(F)$ takes values in continuous degree-two Galois cohomology with
coefficients in $\mu_m^{\otimes 2} = \mu_m(F^{\mathrm{sep}}) \otimes_{\mathbb{Z}/m\mathbb{Z}}
\mu_m(F^{\mathrm{sep}})$. This module constructs `MuTensorTwo F m` as a discrete continuous
$G_F$-module, its equivariant pairing, its level-transition maps along $d \mid m$ and $\ell$-power
towers, Tate's primitive-root untwisting isomorphisms, and the squared cyclotomic action law with
archimedean, rational, and characteristic-$p$ sharpness witnesses.

## Main declarations

* `MuTensorTwo`, `muTensorTwo_stabilizer_isOpen`, `instContinuousSMulMuTensorTwo`: discrete
  continuous $G_F$-module structure on $\mu_m^{\otimes 2}$.
* `muTensorTwoPairing`, `muTensorTwoPairing_smul`, `nsmul_muTensorTwo_eq_zero`, `muTensorTwoSwap`,
  `muTensorTwoPairing_comm`, `natCard_muTensorTwo`: equivariant pairing, $m$-torsion, symmetry, and
  cardinality $m$ under `IsUnit (m : F)`.
* `muTensorTwoTransition`, `muTensorTwoTransition_pairing`, `muTensorTwoTransition_smul`,
  `muTensorTwoTransition_id`, `muTensorTwoTransition_comp`, `muTensorTwoTransition_surjective`:
  level transitions for $d \mid m$, functoriality, and surjectivity.
* `muTensorTwoZetaEquiv`, `muTensorTwoZetaLinearEquiv`, `muTensorTwoZetaZModLinearEquiv`,
  `muTensorTwoZetaEquiv_smul_of_zeta_fixed`, `smul_muTensorTwo_eq_self_of_zeta_fixed`,
  `muTensorTwoZetaEquiv_transition`: primitive-root untwisting and Galois equivariance.
* `smul_muTensorTwo_of_smul_kummerCoeff_eq_zmod_smul`, `smul_muTensorTwo_two`,
  `smul_muTensorTwo_three`, `smul_muTensorTwo_four`,
  `exists_kummerCoeff_real_three_smul_ne_self`, `exists_kummerCoeff_real_four_smul_ne_self`,
  `muTensorTwo_zmod_five_two_sq_ne_one`, `exists_smul_muTensorTwo_rat_five_ne_self`,
  `subsingleton_muTensorTwo_zmod`, `natCard_muTensorTwo_rat`: squared cyclotomic action formula and
  sharpness witnesses.

## Source correspondence

* Literature: J. Tate, Invent. Math. 36 (1976), 257--274, Section 2, and C. Soule, Invent. Math.
  55 (1979), 251--295, Section I.1.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol

/-! ### 1. Carrier `MuTensorTwo F m`, Pairing, and Continuous $G_F$-Module Structure -/

section CarrierAndPairing

/-- The discrete Galois tensor-square coefficient module
$\mu_m^{\otimes 2} = \mu_m(F^{\mathrm{sep}}) \otimes_{\mathbb{Z}/m\mathbb{Z}}
\mu_m(F^{\mathrm{sep}})$ over `TauCeti.AbsoluteGaloisGroup F`. Defined as `def` rather than
`abbrev` so scoped instances never pollute upstream `TensorProduct` synthesis. -/
@[expose]
def MuTensorTwo (F : Type*) [Field F] (m : ℕ) : Type _ :=
  TensorProduct (ZMod m) (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m)

/-- Additive commutative group structure on `MuTensorTwo F m`. -/
scoped instance instAddCommGroupMuTensorTwo (F : Type*) [Field F] (m : ℕ) :
    AddCommGroup (MuTensorTwo F m) :=
  inferInstanceAs
    (AddCommGroup (TensorProduct (ZMod m) (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m)))

/-- `ZMod m`-module structure on `MuTensorTwo F m`. -/
scoped instance instModuleZModMuTensorTwo (F : Type*) [Field F] (m : ℕ) :
    Module (ZMod m) (MuTensorTwo F m) :=
  inferInstanceAs
    (Module (ZMod m) (TensorProduct (ZMod m) (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m)))

/-- Discrete topological space structure (`⊥`) on `MuTensorTwo F m`. -/
scoped instance instTopologicalSpaceMuTensorTwo (F : Type*) [Field F] (m : ℕ) :
    TopologicalSpace (MuTensorTwo F m) := ⊥

/-- `MuTensorTwo F m` carries the discrete topology. -/
scoped instance instDiscreteTopologyMuTensorTwo (F : Type*) [Field F] (m : ℕ) :
    DiscreteTopology (MuTensorTwo F m) := ⟨rfl⟩

/-- Canonical `ZMod m`-bilinear map $\mu_m \times \mu_m \to \mu_m^{\otimes 2}$. -/
@[expose]
def muTensorTwoBilin (F : Type*) [Field F] (m : ℕ) :
    TauCeti.KummerCoeff F m →ₗ[ZMod m] TauCeti.KummerCoeff F m →ₗ[ZMod m] MuTensorTwo F m :=
  TensorProduct.mk (ZMod m) (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m)

/-- **The canonical biadditive pairing** $\mu_m \times \mu_m \to \mu_m^{\otimes 2}$ sending
$(x, y) \mapsto x \otimes_{\mathbb{Z}/m\mathbb{Z}} y$, plugging directly into
`TauCeti.ContCohomology.explicitCup11` and `TauCeti.explicitCup11_kummerMap_eq_zero_of_add_eq_one`.
-/
@[expose]
def muTensorTwoPairing (F : Type*) [Field F] (m : ℕ) :
    TauCeti.KummerCoeff F m →+ TauCeti.KummerCoeff F m →+ MuTensorTwo F m :=
  AddMonoidHom.mk' (fun x ↦ (muTensorTwoBilin F m x).toAddMonoidHom) fun x₁ x₂ ↦ by
    ext y
    rw [map_add]
    rfl

@[simp]
theorem muTensorTwoBilin_apply (F : Type*) [Field F] (m : ℕ) (x y : TauCeti.KummerCoeff F m) :
    muTensorTwoBilin F m x y = muTensorTwoPairing F m x y := rfl

/-- Induction principle for `MuTensorTwo F m` via `muTensorTwoPairing` and addition. -/
theorem MuTensorTwo.inductionOn {F : Type*} [Field F] {m : ℕ}
    {motive : MuTensorTwo F m → Prop} (z : MuTensorTwo F m)
    (pairing : ∀ x y : TauCeti.KummerCoeff F m, motive (muTensorTwoPairing F m x y))
    (add : ∀ z₁ z₂ : MuTensorTwo F m, motive z₁ → motive z₂ → motive (z₁ + z₂)) :
    motive z :=
  TensorProduct.inductionOn (motive := motive) z pairing add

@[elab_as_elim]
private theorem muTensor_elim {F : Type*} [Field F] {m : ℕ}
    {motive : MuTensorTwo F m → Prop} (z : MuTensorTwo F m)
    (pairing : ∀ x y : TauCeti.KummerCoeff F m, motive (muTensorTwoPairing F m x y))
    (add : ∀ z₁ z₂ : MuTensorTwo F m, motive z₁ → motive z₂ → motive (z₁ + z₂)) :
    motive z :=
  MuTensorTwo.inductionOn z pairing add

/-- `ZMod m`-linear action of `g : TauCeti.AbsoluteGaloisGroup F` on `TauCeti.KummerCoeff F m`. -/
@[expose]
def muTensorKummerLinearAction (F : Type*) [Field F] (m : ℕ) (g : TauCeti.AbsoluteGaloisGroup F) :
    TauCeti.KummerCoeff F m →ₗ[ZMod m] TauCeti.KummerCoeff F m where
  toFun x := g • x
  map_add' x y := smul_add g x y
  map_smul' c x := ZMod.map_smul (AddMonoidHom.mk' (fun y ↦ g • y) (smul_add g)) c x

@[simp]
theorem muTensor_kummerLinearAction_apply {F : Type*} [Field F] {m : ℕ}
    (g : TauCeti.AbsoluteGaloisGroup F) (x : TauCeti.KummerCoeff F m) :
    muTensorKummerLinearAction F m g x = g • x := rfl

private theorem muTensor_smul_zmod_smul_kummer {F : Type*} [Field F] {m : ℕ}
    (g : TauCeti.AbsoluteGaloisGroup F) (c : ZMod m) (x : TauCeti.KummerCoeff F m) :
    g • (c • x) = c • (g • x) :=
  map_smul (muTensorKummerLinearAction F m g) c x

/-- Diagonal `ZMod m`-linear endomorphism of `MuTensorTwo F m` induced by `g ∈ G_F`. -/
@[expose]
def muTensorTwoGaloisLinearMap (F : Type*) [Field F] (m : ℕ) (g : TauCeti.AbsoluteGaloisGroup F) :
    MuTensorTwo F m →ₗ[ZMod m] MuTensorTwo F m :=
  TensorProduct.map (muTensorKummerLinearAction F m g) (muTensorKummerLinearAction F m g)

/-- Helper identity `muTensorTwoGaloisLinearMap F m 1 z = z`. -/
theorem muTensor_galoisLinearMap_one {F : Type*} [Field F] {m : ℕ} (z : MuTensorTwo F m) :
    muTensorTwoGaloisLinearMap F m 1 z = z := by
  refine muTensor_elim z (fun x y ↦ ?_) fun z₁ z₂ hz₁ hz₂ ↦ by rw [map_add, hz₁, hz₂]
  change TensorProduct.map (muTensorKummerLinearAction F m 1)
    (muTensorKummerLinearAction F m 1) (x ⊗ₜ[ZMod m] y) = x ⊗ₜ[ZMod m] y
  simp only [TensorProduct.map_tmul, muTensor_kummerLinearAction_apply, one_smul]

/-- Helper multiplicativity of `muTensorTwoGaloisLinearMap`. -/
theorem muTensor_galoisLinearMap_mul {F : Type*} [Field F] {m : ℕ}
    (g h : TauCeti.AbsoluteGaloisGroup F) (z : MuTensorTwo F m) :
    muTensorTwoGaloisLinearMap F m (g * h) z =
      muTensorTwoGaloisLinearMap F m g (muTensorTwoGaloisLinearMap F m h z) := by
  refine muTensor_elim z (fun x y ↦ ?_) fun z₁ z₂ hz₁ hz₂ ↦ by
    rw [map_add, map_add, map_add, hz₁, hz₂]
  change TensorProduct.map (muTensorKummerLinearAction F m (g * h))
    (muTensorKummerLinearAction F m (g * h)) (x ⊗ₜ[ZMod m] y) =
    TensorProduct.map (muTensorKummerLinearAction F m g) (muTensorKummerLinearAction F m g)
      (TensorProduct.map (muTensorKummerLinearAction F m h) (muTensorKummerLinearAction F m h)
        (x ⊗ₜ[ZMod m] y))
  simp only [TensorProduct.map_tmul, muTensor_kummerLinearAction_apply, mul_smul]

/-- Diagonal distributive action of `TauCeti.AbsoluteGaloisGroup F` on `MuTensorTwo F m`. -/
scoped instance instDistribMulActionMuTensorTwo (F : Type*) [Field F] (m : ℕ) :
    DistribMulAction (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F m) where
  smul g z := muTensorTwoGaloisLinearMap F m g z
  one_smul z := muTensor_galoisLinearMap_one z
  mul_smul g h z := muTensor_galoisLinearMap_mul g h z
  smul_zero g := map_zero (muTensorTwoGaloisLinearMap F m g)
  smul_add g z₁ z₂ := map_add (muTensorTwoGaloisLinearMap F m g) z₁ z₂

@[simp]
theorem muTensorTwoGaloisLinearMap_apply (F : Type*) [Field F] (m : ℕ)
    (g : TauCeti.AbsoluteGaloisGroup F) (z : MuTensorTwo F m) :
    muTensorTwoGaloisLinearMap F m g z = g • z := rfl

/-- Galois automorphisms commute with `ZMod m`-scalar multiplication on `MuTensorTwo F m`. -/
scoped instance instSMulCommClassGaloisZModMuTensorTwo (F : Type*) [Field F] (m : ℕ) :
    SMulCommClass (TauCeti.AbsoluteGaloisGroup F) (ZMod m) (MuTensorTwo F m) where
  smul_comm g c z := map_smul (muTensorTwoGaloisLinearMap F m g) c z

/-- `ZMod m`-scalars commute with Galois automorphisms on `MuTensorTwo F m`. -/
scoped instance instSMulCommClassZModGaloisMuTensorTwo (F : Type*) [Field F] (m : ℕ) :
    SMulCommClass (ZMod m) (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F m) :=
  SMulCommClass.symm (TauCeti.AbsoluteGaloisGroup F) (ZMod m) (MuTensorTwo F m)

@[simp]
theorem smul_zmod_smul_muTensorTwo {F : Type*} [Field F] {m : ℕ}
    (g : TauCeti.AbsoluteGaloisGroup F) (c : ZMod m) (z : MuTensorTwo F m) :
    g • (c • z) = c • (g • z) := smul_comm g c z

/-- **`G_F`-equivariance of `muTensorTwoPairing`**: the canonical pairing intertwines the diagonal
Galois action on $\mu_m \times \mu_m$ with the Galois action on `MuTensorTwo F m`. -/
@[simp]
theorem muTensorTwoPairing_smul {F : Type*} [Field F] {m : ℕ}
    (g : TauCeti.AbsoluteGaloisGroup F) (x y : TauCeti.KummerCoeff F m) :
    muTensorTwoPairing F m (g • x) (g • y) = g • muTensorTwoPairing F m x y := rfl

private theorem muTensor_isOpen_subgroup_of_subset {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : Set G} (K : Subgroup G) (hU : IsOpen U) (h1 : (1 : G) ∈ U)
    (hsub : U ⊆ (K : Set G)) : IsOpen (K : Set G) :=
  Subgroup.isOpen_of_mem_nhds K (Filter.mem_of_superset (hU.mem_nhds h1) hsub)

/-- **Every element of `MuTensorTwo F m` has an open stabilizer in `AbsoluteGaloisGroup F`.** Pure
tensors are stabilized by the intersection of the open stabilizers of their two Kummer factors, and
sums are stabilized by the intersection of the open stabilizers of their summands. -/
theorem muTensorTwo_stabilizer_isOpen (F : Type*) [Field F] (m : ℕ) (z : MuTensorTwo F m) :
    IsOpen (MulAction.stabilizer (TauCeti.AbsoluteGaloisGroup F) z :
      Set (TauCeti.AbsoluteGaloisGroup F)) := by
  have hkummer : ∀ x : TauCeti.KummerCoeff F m,
      IsOpen (MulAction.stabilizer (TauCeti.AbsoluteGaloisGroup F) x :
        Set (TauCeti.AbsoluteGaloisGroup F)) :=
    continuousSMul_iff_stabilizer_isOpen.mp inferInstance
  refine muTensor_elim z ?_ ?_
  · intro x y
    refine muTensor_isOpen_subgroup_of_subset _ ((hkummer x).inter (hkummer y))
      ⟨(MulAction.stabilizer _ x).one_mem, (MulAction.stabilizer _ y).one_mem⟩ ?_
    rintro g ⟨hgx, hgy⟩
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, ← muTensorTwoPairing_smul,
      MulAction.mem_stabilizer_iff.mp hgx, MulAction.mem_stabilizer_iff.mp hgy]
  · intro z₁ z₂ hz₁ hz₂
    refine muTensor_isOpen_subgroup_of_subset _ (hz₁.inter hz₂)
      ⟨(MulAction.stabilizer _ z₁).one_mem, (MulAction.stabilizer _ z₂).one_mem⟩ ?_
    rintro g ⟨hg₁, hg₂⟩
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, smul_add,
      MulAction.mem_stabilizer_iff.mp hg₁, MulAction.mem_stabilizer_iff.mp hg₂]

/-- **`MuTensorTwo F m` is a continuous discrete `G_F`-module** over every field `F` and for every
`m : ℕ`. -/
scoped instance instContinuousSMulMuTensorTwo (F : Type*) [Field F] (m : ℕ) :
    ContinuousSMul (TauCeti.AbsoluteGaloisGroup F) (MuTensorTwo F m) :=
  continuousSMul_iff_stabilizer_isOpen.mpr (muTensorTwo_stabilizer_isOpen F m)

end CarrierAndPairing

/-! ### 2. Bilinear Lift, Torsion, Symmetry, Finiteness, and Exact Cardinality -/

section Structure

/-- Universal `ZMod m`-linear lift out of `MuTensorTwo F m` from a `ZMod m`-bilinear map on
`TauCeti.KummerCoeff F m`. -/
@[expose]
def muTensorTwoLift {F : Type*} [Field F] {m : ℕ} {P : Type*} [AddCommGroup P] [Module (ZMod m) P]
    (B : TauCeti.KummerCoeff F m →ₗ[ZMod m] TauCeti.KummerCoeff F m →ₗ[ZMod m] P) :
    MuTensorTwo F m →ₗ[ZMod m] P := TensorProduct.lift B

@[simp]
theorem muTensorTwoLift_pairing {F : Type*} [Field F] {m : ℕ} {P : Type*} [AddCommGroup P]
    [Module (ZMod m) P]
    (B : TauCeti.KummerCoeff F m →ₗ[ZMod m] TauCeti.KummerCoeff F m →ₗ[ZMod m] P)
    (x y : TauCeti.KummerCoeff F m) :
    muTensorTwoLift B (muTensorTwoPairing F m x y) = B x y := rfl

/-- Two additive homomorphisms out of `MuTensorTwo F m` agree once they agree on pure tensors. -/
theorem muTensorTwo_addMonoidHom_ext {F : Type*} [Field F] {m : ℕ} {P : Type*} [AddCommGroup P]
    {f₁ f₂ : MuTensorTwo F m →+ P}
    (h : ∀ x y : TauCeti.KummerCoeff F m,
      f₁ (muTensorTwoPairing F m x y) = f₂ (muTensorTwoPairing F m x y)) :
    f₁ = f₂ := by
  ext z
  refine muTensor_elim z h fun z₁ z₂ hz₁ hz₂ ↦ ?_
  rw [map_add, map_add, hz₁, hz₂]

@[simp]
theorem muTensorTwoPairing_zmod_smul_left {F : Type*} [Field F] {m : ℕ}
    (c : ZMod m) (x y : TauCeti.KummerCoeff F m) :
    muTensorTwoPairing F m (c • x) y = c • muTensorTwoPairing F m x y := by
  change muTensorTwoBilin F m (c • x) y = c • muTensorTwoBilin F m x y
  rw [map_smul, LinearMap.smul_apply]

@[simp]
theorem muTensorTwoPairing_zmod_smul_right {F : Type*} [Field F] {m : ℕ}
    (c : ZMod m) (x y : TauCeti.KummerCoeff F m) :
    muTensorTwoPairing F m x (c • y) = c • muTensorTwoPairing F m x y :=
  map_smul (muTensorTwoBilin F m x) c y

private theorem muTensor_pairing_zsmul_left {F : Type*} [Field F] {m : ℕ}
    (k : ℤ) (x y : TauCeti.KummerCoeff F m) :
    muTensorTwoPairing F m (k • x) y = k • muTensorTwoPairing F m x y := by
  rw [map_zsmul, AddMonoidHom.zsmul_apply]

private theorem muTensor_pairing_zsmul_right {F : Type*} [Field F] {m : ℕ}
    (k : ℤ) (x y : TauCeti.KummerCoeff F m) :
    muTensorTwoPairing F m x (k • y) = k • muTensorTwoPairing F m x y :=
  map_zsmul (muTensorTwoPairing F m x) k y

/-- **`m`-torsion annihilation**: every element of `MuTensorTwo F m` is killed by `m`. -/
@[simp]
theorem nsmul_muTensorTwo_eq_zero {F : Type*} [Field F] (m : ℕ) (z : MuTensorTwo F m) :
    m • z = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod m) m z, ZMod.natCast_self, zero_smul]

/-- The `ZMod m`-linear factor-swap isomorphism on `MuTensorTwo F m`. -/
@[expose]
def muTensorTwoSwapLinearEquiv (F : Type*) [Field F] (m : ℕ) :
    MuTensorTwo F m ≃ₗ[ZMod m] MuTensorTwo F m :=
  TensorProduct.comm (ZMod m) (TauCeti.KummerCoeff F m) (TauCeti.KummerCoeff F m)

/-- **The canonical factor-swap additive isomorphism** $x \otimes y \mapsto y \otimes x$. -/
@[expose]
def muTensorTwoSwap (F : Type*) [Field F] (m : ℕ) : MuTensorTwo F m ≃+ MuTensorTwo F m :=
  (muTensorTwoSwapLinearEquiv F m).toAddEquiv

@[simp]
theorem muTensorTwoSwap_pairing {F : Type*} [Field F] {m : ℕ} (x y : TauCeti.KummerCoeff F m) :
    muTensorTwoSwap F m (muTensorTwoPairing F m x y) = muTensorTwoPairing F m y x := rfl

@[simp]
theorem muTensorTwoSwap_symm (F : Type*) [Field F] (m : ℕ) :
    (muTensorTwoSwap F m).symm = muTensorTwoSwap F m := by
  ext z
  refine muTensor_elim z (fun x y ↦ rfl) fun z₁ z₂ hz₁ hz₂ ↦ ?_
  rw [map_add, map_add, hz₁, hz₂]

@[simp]
theorem muTensorTwoSwap_smul {F : Type*} [Field F] {m : ℕ}
    (g : TauCeti.AbsoluteGaloisGroup F) (z : MuTensorTwo F m) :
    muTensorTwoSwap F m (g • z) = g • muTensorTwoSwap F m z := by
  refine muTensor_elim z (fun x y ↦ ?_) fun z₁ z₂ hz₁ hz₂ ↦ by
    rw [smul_add, map_add, map_add, smul_add, hz₁, hz₂]
  rw [← muTensorTwoPairing_smul, muTensorTwoSwap_pairing, muTensorTwoSwap_pairing,
    muTensorTwoPairing_smul]

/-- **Symmetry of `muTensorTwoPairing` for nonzero level**: $\mu_m(F^{\mathrm{sep}})$ is cyclic. -/
theorem muTensorTwoPairing_comm_of_neZero {F : Type*} [Field F] (m : ℕ) [NeZero m]
    (x y : TauCeti.KummerCoeff F m) :
    muTensorTwoPairing F m x y = muTensorTwoPairing F m y x := by
  obtain ⟨g₀, hg₀⟩ :=
    (inferInstance : IsAddCyclic (TauCeti.KummerCoeff F m)).exists_zsmul_surjective
  obtain ⟨a, rfl⟩ := hg₀ x
  obtain ⟨b, rfl⟩ := hg₀ y
  rw [muTensor_pairing_zsmul_left, muTensor_pairing_zsmul_right, muTensor_pairing_zsmul_left,
    muTensor_pairing_zsmul_right, smul_smul, smul_smul, mul_comm]

/-- **Symmetry of `muTensorTwoPairing` when `m` is invertible in `F`.** -/
theorem muTensorTwoPairing_comm {F : Type*} [Field F] {m : ℕ} (hm : IsUnit (m : F))
    (x y : TauCeti.KummerCoeff F m) :
    muTensorTwoPairing F m x y = muTensorTwoPairing F m y x := by
  have hne : NeZero (m : F) := ⟨hm.ne_zero⟩
  have hneNat : NeZero m := NeZero.of_neZero_natCast F
  exact muTensorTwoPairing_comm_of_neZero m x y

/-- When `m ≠ 0`, `muTensorTwoSwap` acts as the identity on `MuTensorTwo F m`. -/
theorem muTensorTwoSwap_apply_eq_self_of_neZero {F : Type*} [Field F] (m : ℕ) [NeZero m]
    (z : MuTensorTwo F m) : muTensorTwoSwap F m z = z := by
  refine muTensor_elim z (fun x y ↦ ?_) fun z₁ z₂ hz₁ hz₂ ↦ by rw [map_add, hz₁, hz₂]
  rw [muTensorTwoSwap_pairing, muTensorTwoPairing_comm_of_neZero]

/-- When `m` is invertible in `F`, `muTensorTwoSwap F m z = z` for all `z : MuTensorTwo F m`. -/
theorem muTensorTwoSwap_apply_eq_self {F : Type*} [Field F] {m : ℕ} (hm : IsUnit (m : F))
    (z : MuTensorTwo F m) : muTensorTwoSwap F m z = z := by
  have hne : NeZero (m : F) := ⟨hm.ne_zero⟩
  have hneNat : NeZero m := NeZero.of_neZero_natCast F
  exact muTensorTwoSwap_apply_eq_self_of_neZero m z

/-- When `m` is invertible in `F`, `muTensorTwoSwap F m` equals `AddEquiv.refl`. -/
theorem muTensorTwoSwap_eq_refl {F : Type*} [Field F] {m : ℕ} (hm : IsUnit (m : F)) :
    muTensorTwoSwap F m = AddEquiv.refl (MuTensorTwo F m) :=
  AddEquiv.ext (muTensorTwoSwap_apply_eq_self hm)

/-- `MuTensorTwo F m` is additively cyclic whenever `m ≠ 0`. -/
theorem isAddCyclic_muTensorTwo (F : Type*) [Field F] (m : ℕ) [NeZero m] :
    IsAddCyclic (MuTensorTwo F m) := by
  obtain ⟨g₀, hg₀⟩ :=
    (inferInstance : IsAddCyclic (TauCeti.KummerCoeff F m)).exists_zsmul_surjective
  refine ⟨⟨muTensorTwoPairing F m g₀ g₀, fun z ↦ ?_⟩⟩
  refine muTensor_elim z (fun x y ↦ ?_) fun z₁ z₂ ↦ ?_
  · obtain ⟨a, rfl⟩ := hg₀ x
    obtain ⟨b, rfl⟩ := hg₀ y
    exact ⟨a * b, by rw [muTensor_pairing_zsmul_left, muTensor_pairing_zsmul_right, smul_smul]⟩
  · rintro ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, add_smul c₁ c₂ _⟩

/-- **`MuTensorTwo F m` is finite whenever `m ≠ 0`.** -/
scoped instance instFiniteMuTensorTwo (F : Type*) [Field F] (m : ℕ) [NeZero m] :
    Finite (MuTensorTwo F m) := by
  obtain ⟨z₀, hz₀⟩ := (isAddCyclic_muTensorTwo F m).exists_zsmul_surjective
  refine Finite.of_surjective (fun c : ZMod m ↦ c • z₀) fun z ↦ ?_
  obtain ⟨k, rfl⟩ := hz₀ z
  exact ⟨(k : ZMod m), Int.cast_smul_eq_zsmul (ZMod m) k z₀⟩

/-- Explicit finiteness theorem for `MuTensorTwo F m` when `[NeZero m]`. -/
theorem finite_muTensorTwo (F : Type*) [Field F] (m : ℕ) [NeZero m] :
    Finite (MuTensorTwo F m) := inferInstance

/-- Abstract `ZMod m`-linear equivalence `MuTensorTwo F m ≃ₗ[ZMod m] ZMod m` when `m` is invertible
in `F` (noncanonical, induced by `TauCeti.kummerCoeffAddEquivZMod`). -/
@[expose]
def muTensorTwoLinearEquivZModOfIsUnit {F : Type*} [Field F] {m : ℕ} (hm : IsUnit (m : F)) :
    MuTensorTwo F m ≃ₗ[ZMod m] ZMod m :=
  let e : TauCeti.KummerCoeff F m ≃ₗ[ZMod m] ZMod m :=
    (TauCeti.kummerCoeffAddEquivZMod hm).toLinearEquiv (ZMod.map_smul _)
  (TensorProduct.congr e e).trans (TensorProduct.lid (ZMod m) (ZMod m))

/-- **`MuTensorTwo F m` has exact cardinality `m`** whenever `m` is invertible in `F`. -/
theorem natCard_muTensorTwo {F : Type*} [Field F] {m : ℕ} (hm : IsUnit (m : F)) :
    Nat.card (MuTensorTwo F m) = m :=
  (Nat.card_congr (muTensorTwoLinearEquivZModOfIsUnit hm).toEquiv).trans (Nat.card_zmod m)

end Structure

/-! ### 3. Inverse-System Transition Maps and Primitive-Root Untwisting -/

section TransitionsAndUntwisting

/-- `TauCeti.kummerCoeffPow F h` as a `ZMod.castHom h (ZMod d)`-semilinear map for `h : d ∣ m`. -/
@[expose]
def muTensorKummerPowSemilinear (F : Type*) [Field F] {d m : ℕ} (h : d ∣ m) :
    TauCeti.KummerCoeff F m →ₛₗ[ZMod.castHom h (ZMod d)] TauCeti.KummerCoeff F d where
  toFun := TauCeti.kummerCoeffPow F h
  map_add' := map_add (TauCeti.kummerCoeffPow F h)
  map_smul' c x := by
    rcases ZMod.intCast_surjective c with ⟨k, rfl⟩
    rw [map_intCast, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    exact map_zsmul (TauCeti.kummerCoeffPow F h).toAddMonoidHom k x

/-- **The inverse-system level-transition homomorphism** $\mu_m^{\otimes 2} \to \mu_d^{\otimes 2}$
for $d \mid m$, induced on both tensor factors by `TauCeti.kummerCoeffPow F h`. -/
@[expose]
def muTensorTwoTransition (F : Type*) [Field F] {d m : ℕ} (h : d ∣ m) :
    MuTensorTwo F m →+ MuTensorTwo F d :=
  (TensorProduct.map (muTensorKummerPowSemilinear F h)
    (muTensorKummerPowSemilinear F h)).toAddMonoidHom

@[simp]
theorem muTensorTwoTransition_pairing (F : Type*) [Field F] {d m : ℕ} (h : d ∣ m)
    (x y : TauCeti.KummerCoeff F m) :
    muTensorTwoTransition F h (muTensorTwoPairing F m x y) =
      muTensorTwoPairing F d (TauCeti.kummerCoeffPow F h x) (TauCeti.kummerCoeffPow F h y) := rfl

/-- **`muTensorTwoTransition` is $G_F$-equivariant** for every `d ∣ m`. -/
@[simp]
theorem muTensorTwoTransition_smul (F : Type*) [Field F] {d m : ℕ} (h : d ∣ m)
    (g : TauCeti.AbsoluteGaloisGroup F) (z : MuTensorTwo F m) :
    muTensorTwoTransition F h (g • z) = g • muTensorTwoTransition F h z := by
  refine muTensor_elim z (fun x y ↦ ?_) fun z₁ z₂ hz₁ hz₂ ↦ by
    rw [smul_add, map_add, map_add, smul_add, hz₁, hz₂]
  rw [← muTensorTwoPairing_smul, muTensorTwoTransition_pairing, muTensorTwoTransition_pairing,
    map_smul (TauCeti.kummerCoeffPow F h) g x, map_smul (TauCeti.kummerCoeffPow F h) g y,
    muTensorTwoPairing_smul]

/-- `muTensorTwoTransition` bundled as a `G_F`-equivariant additive homomorphism. -/
@[expose]
def muTensorTwoTransitionHom (F : Type*) [Field F] {d m : ℕ} (h : d ∣ m) :
    MuTensorTwo F m →+[TauCeti.AbsoluteGaloisGroup F] MuTensorTwo F d :=
  { muTensorTwoTransition F h with map_smul' := muTensorTwoTransition_smul F h }

@[simp]
theorem muTensorTwoTransitionHom_apply (F : Type*) [Field F] {d m : ℕ} (h : d ∣ m)
    (z : MuTensorTwo F m) : muTensorTwoTransitionHom F h z = muTensorTwoTransition F h z := rfl

/-- `muTensorTwoTransition` is continuous with respect to the discrete topologies. -/
theorem muTensorTwoTransition_continuous (F : Type*) [Field F] {d m : ℕ} (h : d ∣ m) :
    Continuous (muTensorTwoTransition F h) := continuous_of_discreteTopology

private theorem muTensor_kummerCoeffPow_refl {F : Type*} [Field F] (m : ℕ) [NeZero m]
    (x : TauCeti.KummerCoeff F m) : TauCeti.kummerCoeffPow F (dvd_rfl : m ∣ m) x = x := by
  refine Additive.toMul.injective (Subtype.ext ?_)
  rw [TauCeti.coe_toMul_kummerCoeffPow, Nat.div_self (NeZero.pos m), pow_one]

private theorem muTensor_div_mul_div_of_dvd {d₁ d₂ d₃ : ℕ} (h₁₂ : d₁ ∣ d₂) (h₂₃ : d₂ ∣ d₃) :
    (d₃ / d₂) * (d₂ / d₁) = d₃ / d₁ := by
  rcases eq_or_ne d₁ 0 with rfl | hd₁
  · rcases zero_dvd_iff.mp h₁₂ with rfl
    rcases zero_dvd_iff.mp h₂₃ with rfl
    rfl
  · rcases eq_or_ne d₂ 0 with rfl | hd₂
    · rcases zero_dvd_iff.mp h₂₃ with rfl
      simp
    · rcases h₁₂ with ⟨a, rfl⟩
      rcases h₂₃ with ⟨b, rfl⟩
      rw [Nat.mul_div_cancel_left b (Nat.pos_of_ne_zero hd₂),
        Nat.mul_div_cancel_left a (Nat.pos_of_ne_zero hd₁), mul_assoc,
        Nat.mul_div_cancel_left (a * b) (Nat.pos_of_ne_zero hd₁), mul_comm]

private theorem muTensor_kummerCoeffPow_comp {F : Type*} [Field F] {d₁ d₂ d₃ : ℕ}
    (h₁₂ : d₁ ∣ d₂) (h₂₃ : d₂ ∣ d₃) (x : TauCeti.KummerCoeff F d₃) :
    TauCeti.kummerCoeffPow F h₁₂ (TauCeti.kummerCoeffPow F h₂₃ x) =
      TauCeti.kummerCoeffPow F (dvd_trans h₁₂ h₂₃) x := by
  refine Additive.toMul.injective (Subtype.ext ?_)
  rw [TauCeti.coe_toMul_kummerCoeffPow, TauCeti.coe_toMul_kummerCoeffPow,
    TauCeti.coe_toMul_kummerCoeffPow, ← pow_mul, muTensor_div_mul_div_of_dvd h₁₂ h₂₃]

/-- **Identity functoriality of `muTensorTwoTransition`** for `m ≠ 0`. -/
theorem muTensorTwoTransition_id (F : Type*) [Field F] (m : ℕ) [NeZero m] :
    muTensorTwoTransition F (dvd_rfl : m ∣ m) = AddMonoidHom.id (MuTensorTwo F m) := by
  refine muTensorTwo_addMonoidHom_ext fun x y ↦ ?_
  rw [muTensorTwoTransition_pairing, muTensor_kummerCoeffPow_refl, muTensor_kummerCoeffPow_refl,
    AddMonoidHom.id_apply]

@[simp]
theorem muTensorTwoTransition_id_apply (F : Type*) [Field F] (m : ℕ) [NeZero m]
    (z : MuTensorTwo F m) : muTensorTwoTransition F (dvd_rfl : m ∣ m) z = z := by
  rw [muTensorTwoTransition_id, AddMonoidHom.id_apply]

/-- **Composition functoriality of `muTensorTwoTransition`** for `d₁ ∣ d₂` and `d₂ ∣ d₃`. -/
theorem muTensorTwoTransition_comp (F : Type*) [Field F] {d₁ d₂ d₃ : ℕ}
    (h₁₂ : d₁ ∣ d₂) (h₂₃ : d₂ ∣ d₃) :
    (muTensorTwoTransition F h₁₂).comp (muTensorTwoTransition F h₂₃) =
      muTensorTwoTransition F (dvd_trans h₁₂ h₂₃) := by
  refine muTensorTwo_addMonoidHom_ext fun x y ↦ ?_
  rw [AddMonoidHom.comp_apply, muTensorTwoTransition_pairing, muTensorTwoTransition_pairing,
    muTensorTwoTransition_pairing, muTensor_kummerCoeffPow_comp, muTensor_kummerCoeffPow_comp]

@[simp]
theorem muTensorTwoTransition_comp_apply (F : Type*) [Field F] {d₁ d₂ d₃ : ℕ}
    (h₁₂ : d₁ ∣ d₂) (h₂₃ : d₂ ∣ d₃) (z : MuTensorTwo F d₃) :
    muTensorTwoTransition F h₁₂ (muTensorTwoTransition F h₂₃ z) =
      muTensorTwoTransition F (dvd_trans h₁₂ h₂₃) z := by
  rw [← AddMonoidHom.comp_apply, muTensorTwoTransition_comp]

private theorem muTensor_kummerCoeffPow_surjective {F : Type*} [Field F] {d m : ℕ}
    (h : d ∣ m) (hm : IsUnit (m : F)) : Function.Surjective (TauCeti.kummerCoeffPow F h) := by
  have hk : IsUnit ((m / d : ℕ) : F) :=
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.div_dvd_of_dvd h)) hm
  intro y
  obtain ⟨v, hv⟩ := TauCeti.unitsCoeffPow_surjective F (m / d) hk
    (Additive.ofMul (y.toMul : (SeparableClosure F)ˣ))
  have hvpow : v.toMul ^ (m / d) = (y.toMul : (SeparableClosure F)ˣ) := by
    simpa only [TauCeti.toMul_unitsCoeffPow, toMul_ofMul] using congrArg Additive.toMul hv
  have hmem : v.toMul ∈ rootsOfUnity m (SeparableClosure F) := by
    rw [mem_rootsOfUnity, ← Nat.div_mul_cancel h, pow_mul, hvpow]
    exact (mem_rootsOfUnity d _).mp y.toMul.2
  refine ⟨Additive.ofMul ⟨v.toMul, hmem⟩, Additive.toMul.injective (Subtype.ext ?_)⟩
  rw [TauCeti.coe_toMul_kummerCoeffPow]
  exact hvpow

/-- **`muTensorTwoTransition` is surjective** whenever `d ∣ m` and `m` is invertible in `F`. -/
theorem muTensorTwoTransition_surjective {F : Type*} [Field F] {d m : ℕ}
    (h : d ∣ m) (hm : IsUnit (m : F)) : Function.Surjective (muTensorTwoTransition F h) := by
  have hsurj := muTensor_kummerCoeffPow_surjective h hm
  intro z
  refine muTensor_elim z (fun y₁ y₂ ↦ ?_) ?_
  · obtain ⟨x₁, rfl⟩ := hsurj y₁
    obtain ⟨x₂, rfl⟩ := hsurj y₂
    exact ⟨muTensorTwoPairing F m x₁ x₂, muTensorTwoTransition_pairing F h x₁ x₂⟩
  · rintro z₁ z₂ ⟨w₁, rfl⟩ ⟨w₂, rfl⟩
    exact ⟨w₁ + w₂, map_add _ w₁ w₂⟩

/-- Prime-power transition $\mu_{\ell^j}^{\otimes 2} \to \mu_{\ell^i}^{\otimes 2}$ ($i \le j$). -/
@[expose]
def muTensorTwoPrimePowTransition (F : Type*) [Field F] (ℓ : ℕ) {i j : ℕ} (hij : i ≤ j) :
    MuTensorTwo F (ℓ ^ j) →+ MuTensorTwo F (ℓ ^ i) :=
  muTensorTwoTransition F (Nat.pow_dvd_pow ℓ hij)

@[simp]
theorem muTensorTwoPrimePowTransition_refl (F : Type*) [Field F] (ℓ : ℕ) [NeZero ℓ] (i : ℕ)
    (z : MuTensorTwo F (ℓ ^ i)) : muTensorTwoPrimePowTransition F ℓ (le_refl i) z = z :=
  muTensorTwoTransition_id_apply F (ℓ ^ i) z

@[simp]
theorem muTensorTwoPrimePowTransition_comp (F : Type*) [Field F] (ℓ : ℕ) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) (z : MuTensorTwo F (ℓ ^ k)) :
    muTensorTwoPrimePowTransition F ℓ hij (muTensorTwoPrimePowTransition F ℓ hjk z) =
      muTensorTwoPrimePowTransition F ℓ (le_trans hij hjk) z :=
  muTensorTwoTransition_comp_apply F (Nat.pow_dvd_pow ℓ hij) (Nat.pow_dvd_pow ℓ hjk) z

/-- Every transition map in the $\ell$-power tower is surjective when `ℓ` is invertible in `F`. -/
theorem muTensorTwoPrimePowTransition_surjective {F : Type*} [Field F] {ℓ i j : ℕ}
    (hij : i ≤ j) (hℓ : IsUnit (ℓ : F)) :
    Function.Surjective (muTensorTwoPrimePowTransition F ℓ hij) := by
  have hpow : IsUnit ((ℓ ^ j : ℕ) : F) := by
    rw [Nat.cast_pow]
    exact hℓ.pow j
  exact muTensorTwoTransition_surjective (Nat.pow_dvd_pow ℓ hij) hpow

/-- The element of `TauCeti.KummerCoeff F m` corresponding to `hζ : IsPrimitiveRoot ζ m`. -/
@[expose]
def muTensorTwoZetaCoeff (F : Type*) [Field F] (m : ℕ) [NeZero m]
    {ζ : SeparableClosure F} (hζ : IsPrimitiveRoot ζ m) : TauCeti.KummerCoeff F m :=
  (hζ.isUnit_unit (NeZero.ne m)).zmodEquivRootsOfUnity 1

@[simp]
theorem coe_toMul_muTensorTwoZetaCoeff (F : Type*) [Field F] (m : ℕ) [NeZero m]
    {ζ : SeparableClosure F} (hζ : IsPrimitiveRoot ζ m) :
    (((muTensorTwoZetaCoeff F m hζ).toMul : (SeparableClosure F)ˣ) : SeparableClosure F) = ζ := by
  have h1 := (hζ.isUnit_unit (NeZero.ne m)).coe_zmodEquivRootsOfUnity_apply_natCast 1
  rw [Nat.cast_one, pow_one] at h1
  change (((((hζ.isUnit_unit (NeZero.ne m)).zmodEquivRootsOfUnity 1).toMul :
    (SeparableClosure F)ˣ) : SeparableClosure F)) = ζ
  rw [h1, IsUnit.unit_spec]

/-- `ZMod m`-linear equivalence `ZMod m ≃ₗ[ZMod m] TauCeti.KummerCoeff F m` sending `1` to `ζ`. -/
@[expose]
def muTensorZetaKummerLinearEquiv (F : Type*) [Field F] (m : ℕ) [NeZero m]
    {ζ : SeparableClosure F} (hζ : IsPrimitiveRoot ζ m) :
    ZMod m ≃ₗ[ZMod m] TauCeti.KummerCoeff F m :=
  ((hζ.isUnit_unit (NeZero.ne m)).zmodEquivRootsOfUnity).toLinearEquiv (ZMod.map_smul _)

private theorem muTensor_zetaKummerLinearEquiv_symm_zeta (F : Type*) [Field F] (m : ℕ) [NeZero m]
    {ζ : SeparableClosure F} (hζ : IsPrimitiveRoot ζ m) :
    (muTensorZetaKummerLinearEquiv F m hζ).symm (muTensorTwoZetaCoeff F m hζ) = 1 :=
  (muTensorZetaKummerLinearEquiv F m hζ).symm_apply_apply 1

/-- **Primitive-root untwisting `ZMod m`-linear isomorphism** $[\zeta] \otimes y \mapsto y$. -/
@[expose]
def muTensorTwoZetaLinearEquiv (F : Type*) [Field F] (m : ℕ) [NeZero m]
    {ζ : SeparableClosure F} (hζ : IsPrimitiveRoot ζ m) :
    MuTensorTwo F m ≃ₗ[ZMod m] TauCeti.KummerCoeff F m :=
  (TensorProduct.congr (muTensorZetaKummerLinearEquiv F m hζ).symm
    (LinearEquiv.refl (ZMod m) (TauCeti.KummerCoeff F m))).trans
      (TensorProduct.lid (ZMod m) (TauCeti.KummerCoeff F m))

/-- **Tate's primitive-root untwisting isomorphism** `MuTensorTwo F m ≃+ KummerCoeff F m`. -/
@[expose]
def muTensorTwoZetaEquiv (F : Type*) [Field F] (m : ℕ) [NeZero m]
    {ζ : SeparableClosure F} (hζ : IsPrimitiveRoot ζ m) :
    MuTensorTwo F m ≃+ TauCeti.KummerCoeff F m :=
  (muTensorTwoZetaLinearEquiv F m hζ).toAddEquiv

/-- **Double untwisting `ZMod m`-linear isomorphism** `MuTensorTwo F m ≃ₗ[ZMod m] ZMod m`. -/
@[expose]
def muTensorTwoZetaZModLinearEquiv (F : Type*) [Field F] (m : ℕ) [NeZero m]
    {ζ : SeparableClosure F} (hζ : IsPrimitiveRoot ζ m) : MuTensorTwo F m ≃ₗ[ZMod m] ZMod m :=
  (muTensorTwoZetaLinearEquiv F m hζ).trans (muTensorZetaKummerLinearEquiv F m hζ).symm

@[simp]
theorem muTensorTwoZetaLinearEquiv_apply (F : Type*) [Field F] (m : ℕ) [NeZero m]
    {ζ : SeparableClosure F} (hζ : IsPrimitiveRoot ζ m) (z : MuTensorTwo F m) :
    muTensorTwoZetaLinearEquiv F m hζ z = muTensorTwoZetaEquiv F m hζ z := rfl

@[simp]
theorem muTensorTwoZetaEquiv_zeta_pairing_left (F : Type*) [Field F] (m : ℕ) [NeZero m]
    {ζ : SeparableClosure F} (hζ : IsPrimitiveRoot ζ m) (y : TauCeti.KummerCoeff F m) :
    muTensorTwoZetaEquiv F m hζ (muTensorTwoPairing F m (muTensorTwoZetaCoeff F m hζ) y) = y := by
  change (TensorProduct.lid (ZMod m) (TauCeti.KummerCoeff F m))
      ((TensorProduct.congr (muTensorZetaKummerLinearEquiv F m hζ).symm
        (LinearEquiv.refl (ZMod m) (TauCeti.KummerCoeff F m)))
        ((muTensorTwoZetaCoeff F m hζ) ⊗ₜ[ZMod m] y)) = y
  rw [TensorProduct.congr_tmul, muTensor_zetaKummerLinearEquiv_symm_zeta, LinearEquiv.refl_apply,
    TensorProduct.lid_tmul, one_smul]

@[simp]
theorem muTensorTwoZetaEquiv_zeta_pairing_right (F : Type*) [Field F] (m : ℕ) [NeZero m]
    {ζ : SeparableClosure F} (hζ : IsPrimitiveRoot ζ m) (x : TauCeti.KummerCoeff F m) :
    muTensorTwoZetaEquiv F m hζ (muTensorTwoPairing F m x (muTensorTwoZetaCoeff F m hζ)) = x := by
  rw [muTensorTwoPairing_comm_of_neZero, muTensorTwoZetaEquiv_zeta_pairing_left]

@[simp]
theorem muTensorTwoZetaEquiv_symm_apply (F : Type*) [Field F] (m : ℕ) [NeZero m]
    {ζ : SeparableClosure F} (hζ : IsPrimitiveRoot ζ m) (y : TauCeti.KummerCoeff F m) :
    (muTensorTwoZetaEquiv F m hζ).symm y =
      muTensorTwoPairing F m (muTensorTwoZetaCoeff F m hζ) y :=
  (muTensorTwoZetaEquiv F m hζ).injective
    (by rw [AddEquiv.apply_symm_apply, muTensorTwoZetaEquiv_zeta_pairing_left])

@[simp]
theorem muTensorTwoZetaZModLinearEquiv_zeta_zeta (F : Type*) [Field F] (m : ℕ) [NeZero m]
    {ζ : SeparableClosure F} (hζ : IsPrimitiveRoot ζ m) :
    muTensorTwoZetaZModLinearEquiv F m hζ
      (muTensorTwoPairing F m (muTensorTwoZetaCoeff F m hζ) (muTensorTwoZetaCoeff F m hζ)) = 1 := by
  unfold muTensorTwoZetaZModLinearEquiv
  rw [LinearEquiv.trans_apply, muTensorTwoZetaLinearEquiv_apply,
    muTensorTwoZetaEquiv_zeta_pairing_left, muTensor_zetaKummerLinearEquiv_symm_zeta]

/-- If `g ∈ G_F` fixes `muTensorTwoZetaCoeff F m hζ`, then `g` fixes `TauCeti.KummerCoeff F m`. -/
theorem smul_kummerCoeff_eq_self_of_zeta_fixed {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {ζ : SeparableClosure F} (hζ : IsPrimitiveRoot ζ m) {g : TauCeti.AbsoluteGaloisGroup F}
    (hfix : g • muTensorTwoZetaCoeff F m hζ = muTensorTwoZetaCoeff F m hζ)
    (x : TauCeti.KummerCoeff F m) : g • x = x := by
  let e := muTensorZetaKummerLinearEquiv F m hζ
  have hx : x = (e.symm x) • muTensorTwoZetaCoeff F m hζ := by
    change x = (e.symm x) • e 1
    rw [← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
  rw [hx, muTensor_smul_zmod_smul_kummer, hfix]

/-- **Triviality of the $G_F$-action on `MuTensorTwo F m` when $\zeta$ is $G_F$-fixed.** -/
theorem smul_muTensorTwo_eq_self_of_zeta_fixed {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {ζ : SeparableClosure F} (hζ : IsPrimitiveRoot ζ m)
    (hfix : ∀ g : TauCeti.AbsoluteGaloisGroup F,
      g • muTensorTwoZetaCoeff F m hζ = muTensorTwoZetaCoeff F m hζ)
    (g : TauCeti.AbsoluteGaloisGroup F) (z : MuTensorTwo F m) : g • z = z := by
  refine muTensor_elim z (fun x y ↦ ?_) fun z₁ z₂ hz₁ hz₂ ↦ by rw [smul_add, hz₁, hz₂]
  rw [← muTensorTwoPairing_smul, smul_kummerCoeff_eq_self_of_zeta_fixed hζ (hfix g) x,
    smul_kummerCoeff_eq_self_of_zeta_fixed hζ (hfix g) y]

/-- **$G_F$-equivariance of `muTensorTwoZetaEquiv` when $\zeta$ is fixed by $G_F$.** -/
theorem muTensorTwoZetaEquiv_smul_of_zeta_fixed {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {ζ : SeparableClosure F} (hζ : IsPrimitiveRoot ζ m)
    (hfix : ∀ g : TauCeti.AbsoluteGaloisGroup F,
      g • muTensorTwoZetaCoeff F m hζ = muTensorTwoZetaCoeff F m hζ)
    (g : TauCeti.AbsoluteGaloisGroup F) (z : MuTensorTwo F m) :
    muTensorTwoZetaEquiv F m hζ (g • z) = g • muTensorTwoZetaEquiv F m hζ z := by
  rw [smul_muTensorTwo_eq_self_of_zeta_fixed hζ hfix g z,
    smul_kummerCoeff_eq_self_of_zeta_fixed hζ (hfix g)]

/-- **Triviality of the $G_F$-action on `MuTensorTwo F m` when $\zeta_0 \in F$ is primitive.** -/
theorem smul_muTensorTwo_eq_self_of_isPrimitiveRoot {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {ζ₀ : F} (hζ₀ : IsPrimitiveRoot ζ₀ m)
    (g : TauCeti.AbsoluteGaloisGroup F) (z : MuTensorTwo F m) : g • z = z :=
  smul_muTensorTwo_eq_self_of_zeta_fixed
    (hζ₀.map_of_injective (algebraMap F (SeparableClosure F)).injective)
    (fun h ↦ TauCeti.smul_kummerCoeff_eq_self hζ₀ h _) g z

/-- **$G_F$-equivariance of `muTensorTwoZetaEquiv` when $\zeta_0 \in F$ is primitive.** -/
theorem muTensorTwoZetaEquiv_smul_of_isPrimitiveRoot {F : Type*} [Field F] {m : ℕ} [NeZero m]
    {ζ₀ : F} (hζ₀ : IsPrimitiveRoot ζ₀ m) (g : TauCeti.AbsoluteGaloisGroup F)
    (z : MuTensorTwo F m) :
    muTensorTwoZetaEquiv F m
        (hζ₀.map_of_injective (algebraMap F (SeparableClosure F)).injective) (g • z) =
      g • muTensorTwoZetaEquiv F m
        (hζ₀.map_of_injective (algebraMap F (SeparableClosure F)).injective) z :=
  muTensorTwoZetaEquiv_smul_of_zeta_fixed
    (hζ₀.map_of_injective (algebraMap F (SeparableClosure F)).injective)
    (fun h ↦ TauCeti.smul_kummerCoeff_eq_self hζ₀ h _) g z

/-- `TauCeti.kummerCoeffPow` maps `muTensorTwoZetaCoeff` at `m` to that at `d`. -/
theorem kummerCoeffPow_muTensorTwoZetaCoeff {F : Type*} [Field F] {d m : ℕ} [NeZero d] [NeZero m]
    (h : d ∣ m) {ζ : SeparableClosure F} (hζ : IsPrimitiveRoot ζ m)
    (hζd : IsPrimitiveRoot (ζ ^ (m / d)) d) :
    TauCeti.kummerCoeffPow F h (muTensorTwoZetaCoeff F m hζ) = muTensorTwoZetaCoeff F d hζd := by
  refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
  rw [TauCeti.coe_toMul_kummerCoeffPow, Units.val_pow_eq_pow_val, coe_toMul_muTensorTwoZetaCoeff,
    coe_toMul_muTensorTwoZetaCoeff]

/-- **Compatibility of Tate untwisting with inverse-system transitions** for `d ∣ m`. -/
theorem muTensorTwoZetaEquiv_transition {F : Type*} [Field F] {d m : ℕ} [NeZero d] [NeZero m]
    (h : d ∣ m) {ζ : SeparableClosure F} (hζ : IsPrimitiveRoot ζ m)
    (hζd : IsPrimitiveRoot (ζ ^ (m / d)) d) (z : MuTensorTwo F m) :
    muTensorTwoZetaEquiv F d hζd (muTensorTwoTransition F h z) =
      TauCeti.kummerCoeffPow F h (muTensorTwoZetaEquiv F m hζ z) := by
  obtain ⟨y, rfl⟩ := (muTensorTwoZetaEquiv F m hζ).symm.surjective z
  rw [AddEquiv.apply_symm_apply, muTensorTwoZetaEquiv_symm_apply, muTensorTwoTransition_pairing,
    kummerCoeffPow_muTensorTwoZetaCoeff h hζ hζd, muTensorTwoZetaEquiv_zeta_pairing_left]

end TransitionsAndUntwisting

/-! ### 4. Squared Cyclotomic Action Formula, Concrete Witnesses, and Sharpness -/

section CyclotomicAndSharpness

/-- **Squared cyclotomic action formula**: if $g \in G_F$ acts on `TauCeti.KummerCoeff F m` by
scalar $c \in \mathbb{Z}/m\mathbb{Z}$, then $g$ acts on `MuTensorTwo F m` by $c^2$. -/
theorem smul_muTensorTwo_of_smul_kummerCoeff_eq_zmod_smul {F : Type*} [Field F] {m : ℕ}
    (g : TauCeti.AbsoluteGaloisGroup F) (c : ZMod m)
    (hc : ∀ x : TauCeti.KummerCoeff F m, g • x = c • x) (z : MuTensorTwo F m) :
    g • z = (c ^ 2) • z := by
  refine muTensor_elim z ?_ fun z₁ z₂ hz₁ hz₂ ↦ by rw [smul_add, smul_add, hz₁, hz₂]
  intro x y
  rw [← muTensorTwoPairing_smul, hc x, hc y, muTensorTwoPairing_zmod_smul_left,
    muTensorTwoPairing_zmod_smul_right, smul_smul, sq]

/-- **Inversion kills the Galois twist on $\mu_m^{\otimes 2}$**: whenever $g \in G_F$ acts by $-1$
on `TauCeti.KummerCoeff F m`, $g$ acts trivially by $(-1)^2 = +1$ on `MuTensorTwo F m`. -/
theorem smul_muTensorTwo_eq_self_of_smul_kummerCoeff_eq_neg {F : Type*} [Field F] {m : ℕ}
    (g : TauCeti.AbsoluteGaloisGroup F)
    (hneg : ∀ x : TauCeti.KummerCoeff F m, g • x = -x) (z : MuTensorTwo F m) :
    g • z = z := by
  have hc : ∀ x : TauCeti.KummerCoeff F m, g • x = ((-1 : ℤ) : ZMod m) • x := by
    intro x
    rw [Int.cast_smul_eq_zsmul, neg_one_zsmul, hneg x]
  rw [smul_muTensorTwo_of_smul_kummerCoeff_eq_zmod_smul g ((-1 : ℤ) : ZMod m) hc z,
    ← Int.cast_pow]
  norm_num

/-- When `m` is invertible in `F`, every `g ∈ G_F` acts on `TauCeti.KummerCoeff F m` by a unit
`u : (ZMod m)ˣ`, and hence acts on `MuTensorTwo F m` by `(u : ZMod m) ^ 2`. -/
theorem exists_unit_zmod_smul_of_isUnit {F : Type*} [Field F] {m : ℕ} (hm : IsUnit (m : F))
    (g : TauCeti.AbsoluteGaloisGroup F) :
    ∃ u : (ZMod m)ˣ, (∀ x : TauCeti.KummerCoeff F m, g • x = (u : ZMod m) • x) ∧
      (∀ z : MuTensorTwo F m, g • z = ((u : ZMod m) ^ 2) • z) := by
  let e : TauCeti.KummerCoeff F m ≃ₗ[ZMod m] ZMod m :=
    (TauCeti.kummerCoeffAddEquivZMod hm).toLinearEquiv (ZMod.map_smul _)
  have hact : ∀ (h : TauCeti.AbsoluteGaloisGroup F) (x : TauCeti.KummerCoeff F m),
      h • x = (e (h • e.symm 1)) • x := by
    intro h x
    have hx : x = (e x) • e.symm 1 := by
      rw [← e.symm.map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]
    have h1 : h • e.symm 1 = (e (h • e.symm 1)) • e.symm 1 := by
      rw [← e.symm.map_smul, smul_eq_mul, mul_one, e.symm_apply_apply]
    calc h • x = h • ((e x) • e.symm 1) := congrArg (h • ·) hx
      _ = (e x) • (h • e.symm 1) := muTensor_smul_zmod_smul_kummer h (e x) (e.symm 1)
      _ = (e x) • ((e (h • e.symm 1)) • e.symm 1) := congrArg ((e x) • ·) h1
      _ = (e (h • e.symm 1)) • ((e x) • e.symm 1) :=
          smul_comm (e x) (e (h • e.symm 1)) (e.symm 1)
      _ = (e (h • e.symm 1)) • x := congrArg ((e (h • e.symm 1)) • ·) hx.symm
  let c : ZMod m := e (g • e.symm 1)
  let d : ZMod m := e (g⁻¹ • e.symm 1)
  have hcd : c * d = 1 := by
    have h1 : g • (g⁻¹ • e.symm 1) = e.symm 1 := smul_inv_smul g (e.symm 1)
    have h2 : g • (g⁻¹ • e.symm 1) = (c * d) • e.symm 1 := by
      rw [hact g⁻¹ (e.symm 1), muTensor_smul_zmod_smul_kummer, hact g (e.symm 1), smul_smul,
        mul_comm]
    have h3 : e ((c * d) • e.symm 1) = e (e.symm 1) := congrArg e (h2.symm.trans h1)
    rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one] at h3
    exact h3
  let u : (ZMod m)ˣ := Units.mkOfMulEqOne c d hcd
  exact ⟨u, hact g, fun z ↦ smul_muTensorTwo_of_smul_kummerCoeff_eq_zmod_smul g (u : ZMod m)
    (hact g) z⟩

private theorem muTensor_subsingleton_of_kummer {F : Type*} [Field F] {m : ℕ}
    (hsub : Subsingleton (TauCeti.KummerCoeff F m)) : Subsingleton (MuTensorTwo F m) := by
  refine ⟨fun z₁ z₂ ↦ ?_⟩
  have hzero : ∀ z : MuTensorTwo F m, z = 0 := fun z ↦
    muTensor_elim z
      (fun x y ↦ by rw [hsub.elim x 0, map_zero, AddMonoidHom.zero_apply])
      (fun w₁ w₂ hw₁ hw₂ ↦ by rw [hw₁, hw₂, add_zero])
  rw [hzero z₁, hzero z₂]

private theorem muTensor_zmod_three_unit_sq (u : (ZMod 3)ˣ) : ((u : ZMod 3) ^ 2) = 1 := by
  revert u
  decide

private theorem muTensor_zmod_four_unit_sq (u : (ZMod 4)ˣ) : ((u : ZMod 4) ^ 2) = 1 := by
  revert u
  decide

private theorem muTensor_subsingleton_of_pow_sub_one_eq_zero {F : Type*} [Field F] {m : ℕ}
    (hpow : ∀ v : SeparableClosure F, v ^ m = 1 → (v - 1) ^ m = 0) :
    Subsingleton (TauCeti.KummerCoeff F m) := ⟨fun x y ↦ by
  have hone : ∀ w : TauCeti.KummerCoeff F m, w = 0 := fun w ↦ by
    set v : SeparableClosure F := ((w.toMul : (SeparableClosure F)ˣ) : SeparableClosure F)
    have hu : v ^ m = 1 := by
      simpa [v] using congrArg Units.val ((mem_rootsOfUnity m _).mp w.toMul.2)
    exact Additive.toMul.injective
      (Subtype.ext (Units.ext (sub_eq_zero.mp (eq_zero_of_pow_eq_zero (hpow v hu)))))
  rw [hone x, hone y]⟩

/-- Over every field `F`, `G_F` acts trivially on `TauCeti.KummerCoeff F 2`. -/
theorem smul_kummerCoeff_two {F : Type*} [Field F]
    (g : TauCeti.AbsoluteGaloisGroup F) (x : TauCeti.KummerCoeff F 2) : g • x = x := by
  have hpow : ((x.toMul : (SeparableClosure F)ˣ) : SeparableClosure F) ^ 2 = 1 := by
    simpa using congrArg Units.val ((mem_rootsOfUnity 2 _).mp x.toMul.2)
  refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
  simp only [Additive.toMul_smul, TauCeti.rootsOfUnity.coe_smul, AlgEquiv.smul_units_def,
    Units.coe_map, MonoidHom.coe_ofClass]
  rcases sq_eq_one_iff.mp hpow with h1 | hneg1
  · rw [h1, map_one]
  · rw [hneg1, map_neg, map_one]

/-- **Unconditional triviality at `m = 2`** over every field `F`. -/
@[simp]
theorem smul_muTensorTwo_two {F : Type*} [Field F]
    (g : TauCeti.AbsoluteGaloisGroup F) (z : MuTensorTwo F 2) : g • z = z := by
  have hc : ∀ x : TauCeti.KummerCoeff F 2, g • x = (1 : ZMod 2) • x := fun x ↦ by
    rw [one_smul, smul_kummerCoeff_two]
  rw [smul_muTensorTwo_of_smul_kummerCoeff_eq_zmod_smul g (1 : ZMod 2) hc z, one_pow, one_smul]

/-- **Unconditional triviality at `m = 3`** over every field `F`. -/
@[simp]
theorem smul_muTensorTwo_three {F : Type*} [Field F]
    (g : TauCeti.AbsoluteGaloisGroup F) (z : MuTensorTwo F 3) : g • z = z := by
  by_cases h3 : (3 : F) = 0
  · have h3sep : (3 : SeparableClosure F) = 0 := by
      rw [← map_ofNat (algebraMap F (SeparableClosure F)) 3, h3, map_zero]
    have hsub := muTensor_subsingleton_of_pow_sub_one_eq_zero (F := F) (m := 3) fun v hu ↦ by
      calc (v - 1) ^ 3 = v ^ 3 - 1 - 3 * v * (v - 1) := by ring
        _ = 1 - 1 - 0 * v * (v - 1) := by rw [hu, h3sep]
        _ = 0 := by ring
    exact (muTensor_subsingleton_of_kummer hsub).elim (g • z) z
  · obtain ⟨u, -, hu2⟩ := exists_unit_zmod_smul_of_isUnit (isUnit_iff_ne_zero.mpr h3) g
    rw [hu2 z, muTensor_zmod_three_unit_sq u, one_smul]

/-- **Unconditional triviality at `m = 4`** over every field `F`. -/
@[simp]
theorem smul_muTensorTwo_four {F : Type*} [Field F]
    (g : TauCeti.AbsoluteGaloisGroup F) (z : MuTensorTwo F 4) : g • z = z := by
  by_cases h2 : (2 : F) = 0
  · have h2sep : (2 : SeparableClosure F) = 0 := by
      rw [← map_ofNat (algebraMap F (SeparableClosure F)) 2, h2, map_zero]
    have hsub := muTensor_subsingleton_of_pow_sub_one_eq_zero (F := F) (m := 4) fun v hu ↦ by
      calc (v - 1) ^ 4 = v ^ 4 - 1 - 2 * (2 * v ^ 3 - 3 * v ^ 2 + 2 * v - 1) := by ring
        _ = 1 - 1 - 0 * (2 * v ^ 3 - 3 * v ^ 2 + 2 * v - 1) := by rw [hu, h2sep]
        _ = 0 := by ring
    exact (muTensor_subsingleton_of_kummer hsub).elim (g • z) z
  · have h4 : (4 : F) ≠ 0 := by
      have h4eq : (4 : F) = (2 : F) * (2 : F) := by norm_num
      rw [h4eq]
      exact mul_ne_zero h2 h2
    obtain ⟨u, -, hu2⟩ := exists_unit_zmod_smul_of_isUnit (isUnit_iff_ne_zero.mpr h4) g
    rw [hu2 z, muTensor_zmod_four_unit_sq u, one_smul]

/-- Explicit `ℝ`-algebra equivalence `SeparableClosure ℝ ≃ₐ[ℝ] ℂ`. -/
@[expose]
def muTensorSepClosureRealEquivComplex : SeparableClosure ℝ ≃ₐ[ℝ] ℂ := by
  let π : SeparableClosure ℝ →ₐ[ℝ] ℂ := IsAlgClosed.lift
  refine AlgEquiv.ofBijective π ⟨π.injective, fun z ↦ ?_⟩
  have h2 : IsUnit (2 : ℝ) := isUnit_iff_ne_zero.mpr (by norm_num)
  obtain ⟨α, hα⟩ := TauCeti.exists_pow_eq_units_map h2 (-1 : ℝˣ)
  have hαval : ((α : SeparableClosure ℝ) ^ 2) = -1 := by simpa using congrArg Units.val hα
  have hπα : (π (α : SeparableClosure ℝ)) ^ 2 = -1 := by
    rw [← map_pow, hαval, map_neg, map_one]
  have hI :
      (π (α : SeparableClosure ℝ) - Complex.I) * (π (α : SeparableClosure ℝ) + Complex.I) = 0 := by
    calc (π (α : SeparableClosure ℝ) - Complex.I) * (π (α : SeparableClosure ℝ) + Complex.I)
        = (π (α : SeparableClosure ℝ)) ^ 2 - Complex.I ^ 2 := by ring
      _ = -1 - (-1) := by rw [hπα, Complex.I_sq]
      _ = 0 := by ring
  rcases mul_eq_zero.mp hI with hpos | hneg
  · have heqI : π (α : SeparableClosure ℝ) = Complex.I := sub_eq_zero.mp hpos
    refine ⟨algebraMap ℝ _ z.re + algebraMap ℝ _ z.im * (α : SeparableClosure ℝ), ?_⟩
    rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, heqI]
    exact Complex.re_add_im z
  · have heqNegI : π (α : SeparableClosure ℝ) = -Complex.I := eq_neg_of_add_eq_zero_left hneg
    refine ⟨algebraMap ℝ _ z.re - algebraMap ℝ _ z.im * (α : SeparableClosure ℝ), ?_⟩
    rw [map_sub, map_mul, AlgHom.commutes, AlgHom.commutes, heqNegI, mul_neg, sub_neg_eq_add]
    exact Complex.re_add_im z

/-- **Complex conjugation in `TauCeti.AbsoluteGaloisGroup ℝ`**, via `SeparableClosure ℝ ≃ₐ[ℝ] ℂ`. -/
@[expose]
def muTensorRealComplexConj : TauCeti.AbsoluteGaloisGroup ℝ :=
  muTensorSepClosureRealEquivComplex.trans
    (Complex.conjAe.trans muTensorSepClosureRealEquivComplex.symm)

/-- Complex conjugation in `G_ℝ` acts by `-1` on `TauCeti.KummerCoeff ℝ m` for `m ≠ 0`. -/
theorem muTensorRealComplexConj_smul_kummerCoeff (m : ℕ) [NeZero m]
    (x : TauCeti.KummerCoeff ℝ m) : muTensorRealComplexConj • x = -x := by
  let e := muTensorSepClosureRealEquivComplex
  let u : (SeparableClosure ℝ)ˣ := x.toMul
  have hum : (u : SeparableClosure ℝ) ^ m = 1 := by
    simpa using congrArg Units.val ((mem_rootsOfUnity m _).mp x.toMul.2)
  have hepow : (e (u : SeparableClosure ℝ)) ^ m = 1 := by rw [← map_pow, hum, map_one]
  have hnorm : ‖e (u : SeparableClosure ℝ)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hepow (NeZero.ne m)
  have hmul : e (u : SeparableClosure ℝ) * Complex.conjAe (e (u : SeparableClosure ℝ)) = 1 := by
    change e (u : SeparableClosure ℝ) * (starRingEnd ℂ) (e (u : SeparableClosure ℝ)) = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow, Complex.ofReal_one]
  have he_ne_zero : e (u : SeparableClosure ℝ) ≠ 0 :=
    fun h0 ↦ u.ne_zero (e.injective (h0.trans (map_zero e).symm))
  have hconj : e.symm (Complex.conjAe (e (u : SeparableClosure ℝ))) =
      ((u⁻¹ : (SeparableClosure ℝ)ˣ) : SeparableClosure ℝ) := by
    apply e.injective
    rw [e.apply_symm_apply]
    apply mul_left_cancel₀ he_ne_zero
    calc e (u : SeparableClosure ℝ) * Complex.conjAe (e (u : SeparableClosure ℝ)) = 1 := hmul
      _ = e ((u : SeparableClosure ℝ) * ((u⁻¹ : (SeparableClosure ℝ)ˣ) : SeparableClosure ℝ)) := by
          rw [Units.mul_inv, map_one]
      _ = e (u : SeparableClosure ℝ) *
            e ((u⁻¹ : (SeparableClosure ℝ)ˣ) : SeparableClosure ℝ) := map_mul e _ _
  refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
  simp only [Additive.toMul_smul, toMul_neg, Subgroup.coe_inv, TauCeti.rootsOfUnity.coe_smul,
    AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass]
  exact hconj

/-- Complex conjugation in `G_ℝ` acts trivially on `MuTensorTwo ℝ m` for every `m ≠ 0`. -/
theorem muTensorRealComplexConj_smul_muTensorTwo (m : ℕ) [NeZero m] (z : MuTensorTwo ℝ m) :
    muTensorRealComplexConj • z = z :=
  smul_muTensorTwo_eq_self_of_smul_kummerCoeff_eq_neg muTensorRealComplexConj
    (muTensorRealComplexConj_smul_kummerCoeff m) z

private theorem muTensor_real_conj_witness {m : ℕ} [NeZero m] (hm : IsUnit (m : ℝ))
    (hneg1 : (-1 : ZMod m) ≠ 1) :
    (∃ x : TauCeti.KummerCoeff ℝ m, muTensorRealComplexConj • x ≠ x) ∧
      (∀ z : MuTensorTwo ℝ m, muTensorRealComplexConj • z = z) ∧
      Nat.card (MuTensorTwo ℝ m) = m := by
  refine ⟨⟨(TauCeti.kummerCoeffAddEquivZMod hm).symm 1, fun hEq ↦ ?_⟩,
    muTensorRealComplexConj_smul_muTensorTwo m, natCard_muTensorTwo hm⟩
  rw [muTensorRealComplexConj_smul_kummerCoeff m] at hEq
  have hZ := congrArg (TauCeti.kummerCoeffAddEquivZMod hm) hEq
  rw [map_neg, AddEquiv.apply_symm_apply] at hZ
  exact hneg1 hZ

/-- **Real witness (`m = 3`)**: nontrivial on `KummerCoeff ℝ 3`, trivial on `MuTensorTwo ℝ 3`. -/
theorem exists_kummerCoeff_real_three_smul_ne_self :
    (∃ x : TauCeti.KummerCoeff ℝ 3, muTensorRealComplexConj • x ≠ x) ∧
      (∀ z : MuTensorTwo ℝ 3, muTensorRealComplexConj • z = z) ∧
      Nat.card (MuTensorTwo ℝ 3) = 3 :=
  muTensor_real_conj_witness (isUnit_iff_ne_zero.mpr (by norm_num)) (by decide)

/-- **Real witness (`m = 4`)**: nontrivial on `KummerCoeff ℝ 4`, trivial on `MuTensorTwo ℝ 4`. -/
theorem exists_kummerCoeff_real_four_smul_ne_self :
    (∃ x : TauCeti.KummerCoeff ℝ 4, muTensorRealComplexConj • x ≠ x) ∧
      (∀ z : MuTensorTwo ℝ 4, muTensorRealComplexConj • z = z) ∧
      Nat.card (MuTensorTwo ℝ 4) = 4 :=
  muTensor_real_conj_witness (isUnit_iff_ne_zero.mpr (by norm_num)) (by decide)

/-- **Sharpness at `m = 5`**: in `ZMod 5`, `(2 : ZMod 5) ^ 2 = 4 ≠ 1`. -/
theorem muTensorTwo_zmod_five_two_sq_ne_one : ((2 : ZMod 5) ^ 2) ≠ 1 := by decide

/-- **Galois sharpness witness over `ℚ` at `m = 5`**: $G_{\mathbb{Q}}$ acts non-trivially on
`MuTensorTwo ℚ 5` via an automorphism of cyclotomic residue $2$ ($2^2 = 4 \neq 1$). -/
theorem exists_smul_muTensorTwo_rat_five_ne_self :
    ∃ (g : TauCeti.AbsoluteGaloisGroup ℚ) (z : MuTensorTwo ℚ 5), g • z ≠ z := by
  have hcard : Nat.card (rootsOfUnity 5 (SeparableClosure ℚ)) = 5 :=
    HasEnoughRootsOfUnity.natCard_rootsOfUnity (SeparableClosure ℚ) 5
  have hirr : Irreducible (Polynomial.cyclotomic 5 ℚ) :=
    Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 5)
  let u2 : (ZMod 5)ˣ := Units.mkOfMulEqOne 2 3 (by decide)
  obtain ⟨g, hg⟩ := TauCeti.modularCyclotomicCharacter_surjective_of_irreducible hcard hirr u2
  have hg' : modularCyclotomicCharacter (SeparableClosure ℚ) hcard g.toRingEquiv = u2 := hg
  have hg_smul : ∀ x : TauCeti.KummerCoeff ℚ 5, g • x = (2 : ZMod 5) • x := fun x ↦ by
    have hspec := modularCyclotomicCharacter.spec (SeparableClosure ℚ) hcard g.toRingEquiv x.toMul.2
    have huval : ((modularCyclotomicCharacter (SeparableClosure ℚ) hcard g.toRingEquiv :
        ZMod 5)).val = 2 := by
      rw [hg']
      rfl
    rw [huval] at hspec
    have h2zmod : (2 : ZMod 5) • x = (2 : ℕ) • x := Nat.cast_smul_eq_nsmul (ZMod 5) 2 x
    rw [h2zmod]
    refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
    simp only [Additive.toMul_smul, toMul_nsmul, Subgroup.coe_pow, TauCeti.rootsOfUnity.coe_smul,
      AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_ofClass, Units.val_pow_eq_pow_val]
    exact hspec
  let e := muTensorTwoLinearEquivZModOfIsUnit (isUnit_iff_ne_zero.mpr (by norm_num : (5 : ℚ) ≠ 0))
  refine ⟨g, e.symm 1, fun hEq ↦ ?_⟩
  rw [smul_muTensorTwo_of_smul_kummerCoeff_eq_zmod_smul g (2 : ZMod 5) hg_smul] at hEq
  have hZ := congrArg e hEq
  rw [map_smul, e.apply_symm_apply, smul_eq_mul, mul_one] at hZ
  exact muTensorTwo_zmod_five_two_sq_ne_one hZ

/-- **Characteristic-$p$ collapse**: `MuTensorTwo F p` is a subsingleton when `CharP F p`. -/
theorem subsingleton_muTensorTwo_of_charP {F : Type*} [Field F] (p : ℕ) [Fact p.Prime]
    [CharP F p] : Subsingleton (MuTensorTwo F p) :=
  muTensor_subsingleton_of_kummer TauCeti.subsingleton_kummerCoeff_of_charP

/-- **Characteristic-$p$ collapse over `ZMod p`**: `MuTensorTwo (ZMod p) p` is a subsingleton. -/
theorem subsingleton_muTensorTwo_zmod (p : ℕ) [Fact p.Prime] :
    Subsingleton (MuTensorTwo (ZMod p) p) := subsingleton_muTensorTwo_of_charP p

/-- Over `ZMod p`, `MuTensorTwo (ZMod p) p` has cardinality `1`. -/
theorem natCard_muTensorTwo_zmod (p : ℕ) [Fact p.Prime] :
    Nat.card (MuTensorTwo (ZMod p) p) = 1 := by
  have : Subsingleton (MuTensorTwo (ZMod p) p) := subsingleton_muTensorTwo_zmod p
  exact Nat.card_unique

/-- Every prime $p$ is invertible in $\mathbb{Q}$, so `MuTensorTwo ℚ p` has cardinality $p$. -/
theorem natCard_muTensorTwo_rat (p : ℕ) [Fact p.Prime] : Nat.card (MuTensorTwo ℚ p) = p :=
  natCard_muTensorTwo (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))

/-- Sharpness contrast: `Nat.card (MuTensorTwo (ZMod p) p) = 1 ≠ p = Nat.card (MuTensorTwo ℚ p)`. -/
theorem natCard_muTensorTwo_zmod_ne_rat (p : ℕ) [Fact p.Prime] :
    Nat.card (MuTensorTwo (ZMod p) p) ≠ Nat.card (MuTensorTwo ℚ p) := by
  rw [natCard_muTensorTwo_zmod, natCard_muTensorTwo_rat]
  exact (Fact.out : p.Prime).one_lt.ne

end CyclotomicAndSharpness

end PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol

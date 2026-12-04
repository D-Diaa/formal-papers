/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Motives.MilnorKTheory
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import TauCeti.FieldTheory.GaloisCohomology.Steinberg
public import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Kummer.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.Local.CyclicClass
public import TauCeti.RingTheory.QuotSMulTop

import TauCeti.NumberTheory.ClassFieldTheory.Brauer.Real
import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.Restriction

/-!
# Twisted Roots-of-Unity Tensor Squares and Tate's Galois Symbol

For a field $F$ and an integer $n \ge 0$, we construct the discrete diagonal Galois coefficient
module $\mu_n^{\otimes 2}(F) = \mu_n(F^{\mathrm{sep}}) \otimes_{\mathbb{Z}/n\mathbb{Z}}
\mu_n(F^{\mathrm{sep}})$ (`TwistedMuSquare F n`) together with its $G_F$-equivariant biadditive
tensor pairing `twistedMuPairing F n`. When $F$ contains a primitive $n$-th root of unity $\zeta$,
the Galois action on $\mu_n(F^{\mathrm{sep}})$ is trivial and $\zeta$ determines an equivariant
additive isomorphism `twistedMuTrivialEquiv ζ hζ : TwistedMuSquare F n ≃+ KummerCoeff F n`
intertwining `twistedMuPairing F n` with the Kummer cup pairing `kummerCupPairing ζ hζ`, and for
$n = 2$ and $\mathrm{char}(F) \neq 2$, the canonical root $-1 \in F$ furnishes the root-choice-free
equivalence `twistedMuTwoEquiv F` and the cohomological identification
`h2TwistedMuTwoEquivBrTorsion F` onto the $2$-torsion subgroup $\mathrm{Br}(F)[2]$.

When $n$ is invertible in $F$, cupping Kummer classes along `twistedMuPairing F n` yields
`kummerCupTwo F n hn : Fˣ → Fˣ → H²(G_F, μₙ^{\otimes 2})`. Using Tate's Steinberg theorem
(`TauCeti.explicitCup11_kummerMap_eq_zero_of_add_eq_one`), we prove that `kummerCupTwo` is a
Steinberg symbol and descend it via the universal property of $K_2^{\mathrm{M}}(F)$ to
`tateGaloisSymbolHom F n hn : MilnorKGroup F 2 →+ H²(G_F, μₙ^{\otimes 2})` and modulo $n$ to
**Tate's Galois symbol** (Tate 1976, §2, Theorem 1)
`tateGaloisSymbol F n hn : QuotSMulTop (n : ℤ) (MilnorKGroup F 2) →+ H²(G_F, μₙ^{\otimes 2})`.
We establish splitting over radical extensions, norm annihilation, Brauer-group comparison over
fields containing $\zeta_n$, vanishing over separably closed fields (in particular $\mathbb{C}$ and
$\overline{\mathbb{Q}}$), bijectivity of $h_{\mathbb{R}, 2} : K_2^{\mathrm{M}}(\mathbb{R}) / 2
\xrightarrow{\sim} H^2(G_{\mathbb{R}}, \mu_2^{\otimes 2}) \to \mathrm{Br}(\mathbb{R})[2]$
evaluated at $\{-1, -1\}$, and sharpness of the Steinberg hypothesis $a + b = 1$.

## Main declarations

- `PaperLib.TateGaloisSymbol.SymbolMap.TwistedMuSquare`,
  `PaperLib.TateGaloisSymbol.SymbolMap.twistedMuTensorEquiv`,
  `PaperLib.TateGaloisSymbol.SymbolMap.twistedMuPairing`,
  `PaperLib.TateGaloisSymbol.SymbolMap.twistedMuPairing_smul`,
  `PaperLib.TateGaloisSymbol.SymbolMap.nsmul_eq_zero`,
  `PaperLib.TateGaloisSymbol.SymbolMap.twistedMuPairing_comm`.
- `PaperLib.TateGaloisSymbol.SymbolMap.twistedMuTrivialEquiv`,
  `PaperLib.TateGaloisSymbol.SymbolMap.twistedMuTrivialHom`,
  `PaperLib.TateGaloisSymbol.SymbolMap.twistedMuTrivialEquiv_pairing`,
  `PaperLib.TateGaloisSymbol.SymbolMap.h2TwistedMuTrivialEquivBrTorsion`,
  `PaperLib.TateGaloisSymbol.SymbolMap.twistedMuTwoEquiv`,
  `PaperLib.TateGaloisSymbol.SymbolMap.h2TwistedMuTwoEquivBrTorsion`.
- `PaperLib.TateGaloisSymbol.SymbolMap.kummerCupTwo`,
  `PaperLib.TateGaloisSymbol.SymbolMap.isSteinbergSymbol_kummerCupTwo`,
  `PaperLib.TateGaloisSymbol.SymbolMap.tateGaloisSymbolHom`,
  `PaperLib.TateGaloisSymbol.SymbolMap.nsmul_h2_twistedMuSquare_eq_zero`,
  `PaperLib.TateGaloisSymbol.SymbolMap.tateGaloisSymbol`,
  `PaperLib.TateGaloisSymbol.SymbolMap.tateGaloisSymbolHom_symbol`,
  `PaperLib.TateGaloisSymbol.SymbolMap.tateGaloisSymbol_mk_symbol`,
  `PaperLib.TateGaloisSymbol.SymbolMap.tateGaloisSymbolHom_normUnits_eq_zero`,
  `PaperLib.TateGaloisSymbol.SymbolMap.h2MuToBr_tateGaloisSymbolHom_symbol`,
  `PaperLib.TateGaloisSymbol.SymbolMap.tateGaloisSymbolHom_symbol_eq_zero_iff_mem_normGroup`.
- `PaperLib.TateGaloisSymbol.SymbolMap.tateGaloisSymbol_eq_zero_of_isSepClosed`,
  `PaperLib.TateGaloisSymbol.SymbolMap.tateGaloisSymbol_complex_eq_zero`,
  `PaperLib.TateGaloisSymbol.SymbolMap.tateGaloisSymbolHom_real_neg_one_ne_zero`,
  `PaperLib.TateGaloisSymbol.SymbolMap.tateGaloisSymbol_real_two_surjective`,
  `PaperLib.TateGaloisSymbol.SymbolMap.tateGaloisSymbol_real_two_bijective`,
  `PaperLib.TateGaloisSymbol.SymbolMap.kummerCupTwo_real_neg_one_sharpness`.

## References

- J. Tate, *Relations between $K_2$ and Galois cohomology*, Invent. Math. 36 (1976), 257--274.
- J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979), Chapter XIV, §2.
- A. S. Merkurjev and A. A. Suslin, *$K$-cohomology of Severi--Brauer varieties and the norm
  residue homomorphism*, Math. USSR-Izv. 21 (1983), 307--340.
-/

public section

noncomputable section

namespace PaperLib.TateGaloisSymbol.SymbolMap

open TauCeti ContCohomology TauCeti.ClassFieldTheory
open scoped TensorProduct Pointwise

universe u v

/-! ### 1. Twisted Roots-of-Unity Tensor Square $\mu_n^{\otimes 2}(F)$ -/

section TwistedMuSquare

/-- The twisted roots-of-unity tensor square $\mu_n^{\otimes 2}(F) = \mu_n(F^{\mathrm{sep}})
\otimes_{\mathbb{Z}/n\mathbb{Z}} \mu_n(F^{\mathrm{sep}})$ of a field $F$, carrying the discrete
topology and the diagonal continuous action of $G_F = \mathrm{Gal}(F^{\mathrm{sep}}/F)$. -/
@[ext]
structure TwistedMuSquare (F : Type u) [Field F] (n : ℕ) : Type u where
  /-- Underlying tensor in `KummerCoeff F n ⊗[ZMod n] KummerCoeff F n`. -/
  toTensor : TensorProduct (ZMod n) (KummerCoeff F n) (KummerCoeff F n)

variable (F : Type u) [Field F] (n : ℕ)

/-- Additive commutative group structure on $\mu_n^{\otimes 2}(F)$. -/
instance instAddCommGroupTwistedMuSquare : AddCommGroup (TwistedMuSquare F n) where
  zero := ⟨0⟩
  add x y := ⟨x.toTensor + y.toTensor⟩
  neg x := ⟨-x.toTensor⟩
  sub x y := ⟨x.toTensor - y.toTensor⟩
  nsmul k x := ⟨k • x.toTensor⟩
  zsmul k x := ⟨k • x.toTensor⟩
  add_assoc x y z := TwistedMuSquare.ext (add_assoc x.toTensor y.toTensor z.toTensor)
  zero_add x := TwistedMuSquare.ext (zero_add x.toTensor)
  add_zero x := TwistedMuSquare.ext (add_zero x.toTensor)
  nsmul_zero x := TwistedMuSquare.ext (zero_smul ℕ x.toTensor)
  nsmul_succ k x := TwistedMuSquare.ext (succ_nsmul x.toTensor k)
  sub_eq_add_neg x y := TwistedMuSquare.ext (sub_eq_add_neg x.toTensor y.toTensor)
  zsmul_zero' x := TwistedMuSquare.ext (zero_smul ℤ x.toTensor)
  zsmul_succ' k x := TwistedMuSquare.ext (SubNegMonoid.zsmul_succ' k x.toTensor)
  zsmul_neg' k x := TwistedMuSquare.ext (SubNegMonoid.zsmul_neg' k x.toTensor)
  neg_add_cancel x := TwistedMuSquare.ext (neg_add_cancel x.toTensor)
  add_comm x y := TwistedMuSquare.ext (add_comm x.toTensor y.toTensor)

/-- Default element $0 \in \mu_n^{\otimes 2}(F)$. -/
instance instInhabitedTwistedMuSquare : Inhabited (TwistedMuSquare F n) :=
  ⟨0⟩

/-- Canonical $\mathbb{Z}/n\mathbb{Z}$-module structure on $\mu_n^{\otimes 2}(F)$. -/
instance instModuleZModTwistedMuSquare : Module (ZMod n) (TwistedMuSquare F n) where
  smul c x := ⟨c • x.toTensor⟩
  one_smul x := TwistedMuSquare.ext (one_smul (ZMod n) x.toTensor)
  mul_smul c d x := TwistedMuSquare.ext (mul_smul c d x.toTensor)
  smul_zero c := TwistedMuSquare.ext (smul_zero c)
  smul_add c x y := TwistedMuSquare.ext (smul_add c x.toTensor y.toTensor)
  add_smul c d x := TwistedMuSquare.ext (add_smul c d x.toTensor)
  zero_smul x := TwistedMuSquare.ext (zero_smul (ZMod n) x.toTensor)

/-- Discrete topological space structure on $\mu_n^{\otimes 2}(F)$. -/
instance instTopologicalSpaceTwistedMuSquare : TopologicalSpace (TwistedMuSquare F n) :=
  ⊥

/-- The topology on $\mu_n^{\otimes 2}(F)$ is discrete. -/
instance instDiscreteTopologyTwistedMuSquare : DiscreteTopology (TwistedMuSquare F n) :=
  ⟨rfl⟩

@[simp] theorem toTensor_zero : (0 : TwistedMuSquare F n).toTensor = 0 := rfl

@[simp] theorem toTensor_add (x y : TwistedMuSquare F n) :
    (x + y).toTensor = x.toTensor + y.toTensor := rfl

@[simp] theorem toTensor_neg (x : TwistedMuSquare F n) : (-x).toTensor = -x.toTensor := rfl

@[simp] theorem toTensor_sub (x y : TwistedMuSquare F n) :
    (x - y).toTensor = x.toTensor - y.toTensor := rfl

@[simp] theorem toTensor_nsmul (k : ℕ) (x : TwistedMuSquare F n) :
    (k • x).toTensor = k • x.toTensor := rfl

@[simp] theorem toTensor_zsmul (k : ℤ) (x : TwistedMuSquare F n) :
    (k • x).toTensor = k • x.toTensor := rfl

@[simp] theorem toTensor_zmod_smul (c : ZMod n) (x : TwistedMuSquare F n) :
    (c • x).toTensor = c • x.toTensor := rfl

/-- Canonical $\mathbb{Z}/n\mathbb{Z}$-linear equivalence between `TwistedMuSquare F n` and the
underlying tensor product `KummerCoeff F n ⊗[ZMod n] KummerCoeff F n`. -/
@[expose]
def twistedMuTensorEquiv :
    TwistedMuSquare F n ≃ₗ[ZMod n] TensorProduct (ZMod n) (KummerCoeff F n) (KummerCoeff F n) where
  toFun := TwistedMuSquare.toTensor
  invFun t := ⟨t⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem twistedMuTensorEquiv_apply (z : TwistedMuSquare F n) :
    twistedMuTensorEquiv F n z = z.toTensor := rfl

@[simp] theorem twistedMuTensorEquiv_symm_apply
    (t : TensorProduct (ZMod n) (KummerCoeff F n) (KummerCoeff F n)) :
    (twistedMuTensorEquiv F n).symm t = ⟨t⟩ := rfl

/-- The action of $g \in G_F$ on $\mu_n(F^{\mathrm{sep}})$ as a $\mathbb{Z}/n\mathbb{Z}$-linear
endomorphism. -/
@[expose]
def kummerActionLinearMap (g : AbsoluteGaloisGroup F) :
    KummerCoeff F n →ₗ[ZMod n] KummerCoeff F n where
  toFun x := g • x
  map_add' := smul_add g
  map_smul' c x := smul_comm g c x

@[simp] theorem kummerActionLinearMap_apply (g : AbsoluteGaloisGroup F) (x : KummerCoeff F n) :
    kummerActionLinearMap F n g x = g • x := rfl

private theorem kummerActionLinearMap_one :
    kummerActionLinearMap F n (1 : AbsoluteGaloisGroup F) = LinearMap.id :=
  LinearMap.ext fun x ↦ one_smul (AbsoluteGaloisGroup F) x

private theorem kummerActionLinearMap_mul (g h : AbsoluteGaloisGroup F) :
    kummerActionLinearMap F n (g * h) =
      (kummerActionLinearMap F n g).comp (kummerActionLinearMap F n h) :=
  LinearMap.ext fun x ↦ mul_smul g h x

/-- Diagonal distributive Galois action on $\mu_n^{\otimes 2}(F)$, given on pure tensors by
$g \cdot (x \otimes y) = (g \cdot x) \otimes (g \cdot y)$. -/
instance instDistribMulActionTwistedMuSquare :
    DistribMulAction (AbsoluteGaloisGroup F) (TwistedMuSquare F n) where
  smul g z := ⟨TensorProduct.map (kummerActionLinearMap F n g) (kummerActionLinearMap F n g)
    z.toTensor⟩
  one_smul z := by
    ext
    change TensorProduct.map (kummerActionLinearMap F n 1) (kummerActionLinearMap F n 1)
      z.toTensor = z.toTensor
    rw [kummerActionLinearMap_one, TensorProduct.map_id, LinearMap.id_apply]
  mul_smul g h z := by
    ext
    change TensorProduct.map (kummerActionLinearMap F n (g * h))
      (kummerActionLinearMap F n (g * h)) z.toTensor =
      TensorProduct.map (kummerActionLinearMap F n g) (kummerActionLinearMap F n g)
        (TensorProduct.map (kummerActionLinearMap F n h) (kummerActionLinearMap F n h) z.toTensor)
    rw [kummerActionLinearMap_mul, TensorProduct.map_comp, LinearMap.comp_apply]
  smul_zero _ := TwistedMuSquare.ext (by exact map_zero _)
  smul_add _ x y := TwistedMuSquare.ext (by exact map_add _ x.toTensor y.toTensor)

@[simp] theorem toTensor_galois_smul_tmul (g : AbsoluteGaloisGroup F) (x y : KummerCoeff F n) :
    (g • (⟨x ⊗ₜ[ZMod n] y⟩ : TwistedMuSquare F n)).toTensor = (g • x) ⊗ₜ[ZMod n] (g • y) := rfl

/-- Compatibility of `twistedMuTensorEquiv` with the diagonal Galois action on pure tensors. -/
theorem twistedMuTensorEquiv_smul_tmul (g : AbsoluteGaloisGroup F) (x y : KummerCoeff F n) :
    twistedMuTensorEquiv F n (g • (⟨x ⊗ₜ[ZMod n] y⟩ : TwistedMuSquare F n)) =
      (g • x) ⊗ₜ[ZMod n] (g • y) := rfl

/-- The diagonal action of $G_F$ on $\mu_n^{\otimes 2}(F)$ is continuous: every tensor is a finite
sum of pure tensors, whose point stabilizers contain open intersections of Kummer stabilizers. -/
instance instContinuousSMulTwistedMuSquare :
    ContinuousSMul (AbsoluteGaloisGroup F) (TwistedMuSquare F n) := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  rintro ⟨t⟩
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    have hx : IsOpen (MulAction.stabilizer (AbsoluteGaloisGroup F) x :
        Set (AbsoluteGaloisGroup F)) :=
      (continuousSMul_iff_stabilizer_isOpen.mp inferInstance) x
    have hy : IsOpen (MulAction.stabilizer (AbsoluteGaloisGroup F) y :
        Set (AbsoluteGaloisGroup F)) :=
      (continuousSMul_iff_stabilizer_isOpen.mp inferInstance) y
    have hle : MulAction.stabilizer (AbsoluteGaloisGroup F) x ⊓
        MulAction.stabilizer (AbsoluteGaloisGroup F) y ≤
        MulAction.stabilizer (AbsoluteGaloisGroup F) (⟨x ⊗ₜ[ZMod n] y⟩ : TwistedMuSquare F n) := by
      rintro g ⟨hgx, hgy⟩
      have hgx' : g • x = x := hgx
      have hgy' : g • y = y := hgy
      change g • (⟨x ⊗ₜ[ZMod n] y⟩ : TwistedMuSquare F n) = ⟨x ⊗ₜ[ZMod n] y⟩
      ext
      rw [toTensor_galois_smul_tmul, hgx', hgy']
    exact Subgroup.isOpen_mono hle (hx.inter hy)
  | add t₁ t₂ ih₁ ih₂ =>
    have hle : MulAction.stabilizer (AbsoluteGaloisGroup F) (⟨t₁⟩ : TwistedMuSquare F n) ⊓
        MulAction.stabilizer (AbsoluteGaloisGroup F) (⟨t₂⟩ : TwistedMuSquare F n) ≤
        MulAction.stabilizer (AbsoluteGaloisGroup F) (⟨t₁ + t₂⟩ : TwistedMuSquare F n) := by
      rintro g ⟨hg₁, hg₂⟩
      have hg₁' : g • (⟨t₁⟩ : TwistedMuSquare F n) = ⟨t₁⟩ := hg₁
      have hg₂' : g • (⟨t₂⟩ : TwistedMuSquare F n) = ⟨t₂⟩ := hg₂
      change g • ((⟨t₁⟩ : TwistedMuSquare F n) + ⟨t₂⟩) = (⟨t₁⟩ : TwistedMuSquare F n) + ⟨t₂⟩
      rw [smul_add, hg₁', hg₂']
    exact Subgroup.isOpen_mono hle (ih₁.inter ih₂)

/-- Canonical $G_F$-equivariant biadditive pairing
$\mu_n(F^{\mathrm{sep}}) \times \mu_n(F^{\mathrm{sep}}) \to \mu_n^{\otimes 2}(F)$ sending
$(x, y)$ to $x \otimes y$. -/
@[expose]
def twistedMuPairing : KummerCoeff F n →+ KummerCoeff F n →+ TwistedMuSquare F n :=
  AddMonoidHom.mk'
    (fun x ↦ AddMonoidHom.mk' (fun y ↦ ⟨x ⊗ₜ[ZMod n] y⟩) fun y₁ y₂ ↦
      TwistedMuSquare.ext (by
        change x ⊗ₜ[ZMod n] (y₁ + y₂) = x ⊗ₜ[ZMod n] y₁ + x ⊗ₜ[ZMod n] y₂
        exact TensorProduct.tmul_add x y₁ y₂))
    fun x₁ x₂ ↦ AddMonoidHom.ext fun y ↦ TwistedMuSquare.ext (by
      change (x₁ + x₂) ⊗ₜ[ZMod n] y = x₁ ⊗ₜ[ZMod n] y + x₂ ⊗ₜ[ZMod n] y
      exact TensorProduct.add_tmul x₁ x₂ y)

@[simp] theorem twistedMuPairing_apply_toTensor (x y : KummerCoeff F n) :
    (twistedMuPairing F n x y).toTensor = x ⊗ₜ[ZMod n] y := rfl

/-- Diagonal $G_F$-equivariance of `twistedMuPairing`:
$(g \cdot x) \otimes (g \cdot y) = g \cdot (x \otimes y)$. -/
@[simp] theorem twistedMuPairing_smul (g : AbsoluteGaloisGroup F) (x y : KummerCoeff F n) :
    twistedMuPairing F n (g • x) (g • y) = g • twistedMuPairing F n x y := rfl

/-- Joint continuity of `twistedMuPairing` with respect to the discrete topologies. -/
theorem continuous_twistedMuPairing :
    Continuous fun p : KummerCoeff F n × KummerCoeff F n ↦ twistedMuPairing F n p.1 p.2 :=
  continuous_of_discreteTopology

/-- Every element of $\mu_n^{\otimes 2}(F)$ is annihilated by $n$. -/
@[scoped simp] theorem nsmul_eq_zero (z : TwistedMuSquare F n) : n • z = 0 := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod n) n z, ZMod.natCast_self, zero_smul]

/-- Integer scalar multiplication by $(n : \mathbb{Z})$ annihilates $\mu_n^{\otimes 2}(F)$. -/
theorem zsmul_natCast_eq_zero (z : TwistedMuSquare F n) : (n : ℤ) • z = 0 := by
  rw [natCast_zsmul, nsmul_eq_zero]

/-- At level $n = 1$, $\mu_1^{\otimes 2}(F)$ is trivial. -/
instance subsingleton_twistedMuSquare_one : Subsingleton (TwistedMuSquare F 1) :=
  subsingleton_of_forall_eq 0 fun z ↦ by rw [← one_smul ℕ z, nsmul_eq_zero]

end TwistedMuSquare

section TwistedMuSquareNeZero

/-- For $n \neq 0$, the tensor pairing $\mu_n \times \mu_n \to \mu_n^{\otimes 2}$ is symmetric
because $\mu_n(F^{\mathrm{sep}})$ is a cyclic $(\mathbb{Z}/n\mathbb{Z})$-module. -/
theorem twistedMuPairing_comm (F : Type u) [Field F] {n : ℕ} [NeZero n] (x y : KummerCoeff F n) :
    twistedMuPairing F n x y = twistedMuPairing F n y x := by
  have hcyc : IsCyclic (rootsOfUnity n (SeparableClosure F)) := inferInstance
  obtain ⟨γ, hγ⟩ := hcyc.exists_zpow_surjective
  obtain ⟨i, hi⟩ := hγ x.toMul
  obtain ⟨j, hj⟩ := hγ y.toMul
  set e : KummerCoeff F n := Additive.ofMul γ
  have hx : x = (i : ZMod n) • e := by
    rw [Int.cast_smul_eq_zsmul]
    exact Additive.toMul.injective (by simpa [e, toMul_zsmul] using hi.symm)
  have hy : y = (j : ZMod n) • e := by
    rw [Int.cast_smul_eq_zsmul]
    exact Additive.toMul.injective (by simpa [e, toMul_zsmul] using hj.symm)
  ext
  simp only [twistedMuPairing_apply_toTensor, hx, hy, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_smul, mul_comm]

/-- For $n \neq 0$, the opposite pairing of `twistedMuPairing F n` equals itself. -/
@[simp]
theorem twistedMuPairing_flip (F : Type u) [Field F] {n : ℕ} [NeZero n] :
    (twistedMuPairing F n).flip = twistedMuPairing F n :=
  AddMonoidHom.ext fun x ↦ AddMonoidHom.ext fun y ↦ (twistedMuPairing_comm F x y).symm

/-- When $F$ contains a primitive $n$-th root of unity $\zeta$, the absolute Galois group $G_F$
acts trivially on $\mu_n^{\otimes 2}(F)$. -/
theorem smul_twistedMuSquare_eq_self {F : Type u} [Field F] {n : ℕ} [NeZero n] {ζ : F}
    (hζ : IsPrimitiveRoot ζ n) (g : AbsoluteGaloisGroup F) (z : TwistedMuSquare F n) :
    g • z = z := by
  rcases z with ⟨t⟩
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    ext
    rw [toTensor_galois_smul_tmul, smul_kummerCoeff_eq_self hζ, smul_kummerCoeff_eq_self hζ]
  | add t₁ t₂ ih₁ ih₂ =>
    change g • ((⟨t₁⟩ : TwistedMuSquare F n) + ⟨t₂⟩) = (⟨t₁⟩ : TwistedMuSquare F n) + ⟨t₂⟩
    rw [smul_add, ih₁, ih₂]

end TwistedMuSquareNeZero

/-! ### 2. Cyclotomic Trivialization $\mu_n^{\otimes 2} \simeq \mu_n$ and $n = 2$ Specialization -/

/-- For $n$ invertible in $F$, `h2MuToBr n F` restricts to an additive isomorphism onto the
$n$-torsion subgroup $\mathrm{Br}(F)[n]$. -/
@[expose]
def h2MuToBrTorsionEquiv (F : Type u) [Field F] (n : ℕ) (hn : IsUnit (n : F)) :
    continuousCohomology 2 (muNRep n F) ≃+ AddSubgroup.torsionBy (Br F) (n : ℤ) :=
  AddEquiv.ofBijective
    ((h2MuToBr n F).codRestrict (AddSubgroup.torsionBy (Br F) (n : ℤ)) fun y ↦ by
      rw [AddSubgroup.torsionBy.nsmul_iff]
      exact (h2MuToBr_range n F hn _).mp ⟨y, rfl⟩)
    ⟨fun x y h ↦ h2MuToBr_injective n F hn (congrArg Subtype.val h),
      fun ⟨b, hb⟩ ↦ by
        rw [AddSubgroup.torsionBy.nsmul_iff] at hb
        obtain ⟨y, hy⟩ := (h2MuToBr_range n F hn b).mpr hb
        exact ⟨y, Subtype.ext hy⟩⟩

@[simp]
theorem coe_h2MuToBrTorsionEquiv (F : Type u) [Field F] (n : ℕ) (hn : IsUnit (n : F))
    (y : continuousCohomology 2 (muNRep n F)) :
    (h2MuToBrTorsionEquiv F n hn y : Br F) = h2MuToBr n F y := rfl

section CyclotomicTrivialization

variable {F : Type u} [Field F] {n : ℕ}

/-- Coordinate $\mathbb{Z}/n\mathbb{Z}$-linear equivalence $\mu_n(F^{\mathrm{sep}}) \simeq
\mathbb{Z}/n\mathbb{Z}$ induced by a primitive $n$-th root of unity $\zeta \in F$. -/
@[expose]
def kummerCoordLinearEquiv [NeZero n] (ζ : F) (hζ : IsPrimitiveRoot ζ n) :
    KummerCoeff F n ≃ₗ[ZMod n] ZMod n :=
  ((kummerCoeffEquivMuNRep n F).trans (muNRepEquivZMod ζ hζ)).toLinearEquiv fun c x ↦
    ZMod.map_smul ((kummerCoeffEquivMuNRep n F).trans (muNRepEquivZMod ζ hζ)).toAddMonoidHom c x

@[simp]
theorem kummerCoordLinearEquiv_apply [NeZero n] (ζ : F) (hζ : IsPrimitiveRoot ζ n)
    (x : KummerCoeff F n) :
    kummerCoordLinearEquiv ζ hζ x = muNRepEquivZMod ζ hζ (kummerCoeffEquivMuNRep n F x) := rfl

/-- Given a primitive $n$-th root of unity $\zeta \in F$, the canonical $G_F$-equivariant additive
equivalence $\mu_n^{\otimes 2}(F) \simeq_+ \mu_n(F^{\mathrm{sep}})$ sending $x \otimes y$ to
$\log_\zeta(x) \cdot y$. -/
@[expose]
def twistedMuTrivialEquiv [NeZero n] (ζ : F) (hζ : IsPrimitiveRoot ζ n) :
    TwistedMuSquare F n ≃+ KummerCoeff F n :=
  (twistedMuTensorEquiv F n ≪≫ₗ
    LinearEquiv.rTensor (KummerCoeff F n) (kummerCoordLinearEquiv ζ hζ) ≪≫ₗ
    TensorProduct.lid (ZMod n) (KummerCoeff F n)).toAddEquiv

/-- Given a primitive $n$-th root of unity $\zeta \in F$, `twistedMuTrivialEquiv` is
$G_F$-equivariant because $G_F$ acts trivially on both $\mu_n^{\otimes 2}(F)$ and $\mu_n$. -/
theorem twistedMuTrivialEquiv_smul [NeZero n] (ζ : F) (hζ : IsPrimitiveRoot ζ n)
    (g : AbsoluteGaloisGroup F) (z : TwistedMuSquare F n) :
    twistedMuTrivialEquiv ζ hζ (g • z) = g • twistedMuTrivialEquiv ζ hζ z := by
  rw [smul_twistedMuSquare_eq_self hζ, smul_kummerCoeff_eq_self hζ]

/-- Bundled $G_F$-equivariant additive homomorphism underlying `twistedMuTrivialEquiv ζ hζ`. -/
@[expose]
def twistedMuTrivialHom [NeZero n] (ζ : F) (hζ : IsPrimitiveRoot ζ n) :
    TwistedMuSquare F n →+[AbsoluteGaloisGroup F] KummerCoeff F n :=
  { (twistedMuTrivialEquiv ζ hζ).toAddMonoidHom with
    map_smul' := twistedMuTrivialEquiv_smul ζ hζ }

@[simp]
theorem twistedMuTrivialHom_apply [NeZero n] (ζ : F) (hζ : IsPrimitiveRoot ζ n)
    (z : TwistedMuSquare F n) :
    twistedMuTrivialHom ζ hζ z = twistedMuTrivialEquiv ζ hζ z := rfl

/-- `twistedMuTrivialEquiv ζ hζ` intertwines `twistedMuPairing F n` with the Kummer cup pairing
`kummerCoeffPairing (kummerCupPairing ζ hζ)` determined by $\zeta \in F$. -/
@[simp]
theorem twistedMuTrivialEquiv_pairing [NeZero n] (ζ : F) (hζ : IsPrimitiveRoot ζ n)
    (x y : KummerCoeff F n) :
    twistedMuTrivialEquiv ζ hζ (twistedMuPairing F n x y) =
      kummerCoeffPairing (kummerCupPairing ζ hζ) x y := by
  apply (kummerCoeffEquivMuNRep n F).injective
  have hsmul := ZMod.map_smul (kummerCoeffEquivMuNRep n F).toAddMonoidHom
    (muNRepEquivZMod ζ hζ (kummerCoeffEquivMuNRep n F x)) y
  simp only [AddEquiv.coe_toAddMonoidHom] at hsmul
  rw [kummerCoeffEquivMuNRep_kummerCoeffPairing, kummerCupPairing_bil, ← hsmul]
  change (kummerCoeffEquivMuNRep n F)
    ((TensorProduct.lid (ZMod n) (KummerCoeff F n))
      ((LinearEquiv.rTensor (KummerCoeff F n) (kummerCoordLinearEquiv ζ hζ)) (x ⊗ₜ[ZMod n] y))) = _
  simp

/-- `twistedMuTrivialHom ζ hζ` intertwines `twistedMuPairing F n` with `kummerCoeffPairing`. -/
theorem twistedMuTrivialHom_pairing [NeZero n] (ζ : F) (hζ : IsPrimitiveRoot ζ n)
    (x y : KummerCoeff F n) :
    twistedMuTrivialHom ζ hζ (twistedMuPairing F n x y) =
      kummerCoeffPairing (kummerCupPairing ζ hζ) x y :=
  twistedMuTrivialEquiv_pairing ζ hζ x y

/-- Explicit formula for `twistedMuTrivialEquiv ζ hζ` on pure tensors in terms of the discrete
logarithm `kummerLog hζ`: $x \otimes y \mapsto \log_\zeta(x) \cdot y$. -/
theorem twistedMuTrivialEquiv_pairing_eq_kummerLog_smul [NeZero n] (ζ : F)
    (hζ : IsPrimitiveRoot ζ n) (x y : KummerCoeff F n) :
    twistedMuTrivialEquiv ζ hζ (twistedMuPairing F n x y) = kummerLog hζ x • y := by
  rw [twistedMuTrivialEquiv_pairing,
    kummerCoeffPairing_kummerCupPairing_of_eq_pow ζ hζ (i := (kummerLog hζ x : ℤ))
      (by
        rw [zpow_natCast]
        exact coe_toMul_eq_pow_kummerLog hζ x),
    natCast_zsmul]

/-- When $\zeta \in F$ is a primitive $n$-th root of unity, $H^2(G_F, \mu_n^{\otimes 2})$ is
canonically isomorphic to the $n$-torsion subgroup $\mathrm{Br}(F)[n]$ of the Brauer group. -/
@[expose]
def h2TwistedMuTrivialEquivBrTorsion [NeZero n] (ζ : F) (hζ : IsPrimitiveRoot ζ n) :
    H2 (AbsoluteGaloisGroup F) (TwistedMuSquare F n) ≃+ AddSubgroup.torsionBy (Br F) (n : ℤ) :=
  (explicitCoeff2Equiv (AbsoluteGaloisGroup F) (TwistedMuSquare F n) (twistedMuTrivialEquiv ζ hζ)
    continuous_of_discreteTopology continuous_of_discreteTopology
    (twistedMuTrivialEquiv_smul ζ hζ)).trans
    ((muNRepH2Equiv n F).trans (h2MuToBrTorsionEquiv F n hζ.neZero'.out.isUnit))

/-- Underlying element in $\mathrm{Br}(F)$ of `h2TwistedMuTrivialEquivBrTorsion ζ hζ c`. -/
@[simp]
theorem coe_h2TwistedMuTrivialEquivBrTorsion [NeZero n] (ζ : F) (hζ : IsPrimitiveRoot ζ n)
    (c : H2 (AbsoluteGaloisGroup F) (TwistedMuSquare F n)) :
    (h2TwistedMuTrivialEquivBrTorsion ζ hζ c : Br F) =
      h2MuToBr n F (muNRepH2Equiv n F
        (explicitCoeff2 (AbsoluteGaloisGroup F) (TwistedMuSquare F n) (twistedMuTrivialHom ζ hζ)
          continuous_of_discreteTopology c)) := by
  rw [h2TwistedMuTrivialEquivBrTorsion, AddEquiv.trans_apply, AddEquiv.trans_apply,
    coe_h2MuToBrTorsionEquiv, explicitCoeff2Equiv_apply]
  rfl

end CyclotomicTrivialization

section QuadraticTrivialization

/-- Over any field $F$ with $\mathrm{char}(F) \neq 2$, $-1 \in F$ is the unique primitive square
root of unity. -/
theorem isPrimitiveRoot_neg_one_of_ringChar_ne_two (F : Type u) [Field F]
    (hchar : ringChar F ≠ 2) : IsPrimitiveRoot (-1 : F) 2 :=
  IsPrimitiveRoot.neg_one (p := ringChar F) (h := ringChar.of_eq rfl) hchar

/-- Over any field $F$ with $\mathrm{char}(F) \neq 2$, $(2 : F)$ is a unit. -/
theorem isUnit_two_of_ringChar_ne_two (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    IsUnit ((2 : ℕ) : F) :=
  (isPrimitiveRoot_neg_one_of_ringChar_ne_two F hchar).neZero'.out.isUnit

/-- Canonical root-choice-free additive equivalence $\mu_2^{\otimes 2}(F) \simeq_+ \mu_2(F)$ over
any field $F$ with $\mathrm{char}(F) \neq 2$, obtained at the unique primitive $2$-nd root $-1$. -/
@[expose]
def twistedMuTwoEquiv (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    TwistedMuSquare F 2 ≃+ KummerCoeff F 2 :=
  twistedMuTrivialEquiv (-1 : F) (isPrimitiveRoot_neg_one_of_ringChar_ne_two F hchar)

/-- Unfolding of `twistedMuTwoEquiv` as `twistedMuTrivialEquiv` at $-1 \in F$. -/
theorem twistedMuTwoEquiv_def (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    twistedMuTwoEquiv F hchar =
      twistedMuTrivialEquiv (-1 : F) (isPrimitiveRoot_neg_one_of_ringChar_ne_two F hchar) := rfl

/-- Galois equivariance of the root-free quadratic trivialization `twistedMuTwoEquiv`. -/
theorem twistedMuTwoEquiv_smul (F : Type u) [Field F] (hchar : ringChar F ≠ 2)
    (g : AbsoluteGaloisGroup F) (z : TwistedMuSquare F 2) :
    twistedMuTwoEquiv F hchar (g • z) = g • twistedMuTwoEquiv F hchar z :=
  twistedMuTrivialEquiv_smul (-1 : F) (isPrimitiveRoot_neg_one_of_ringChar_ne_two F hchar) g z

/-- `twistedMuTwoEquiv` intertwines `twistedMuPairing F 2` with the mod-$2$ Kummer cup pairing. -/
theorem twistedMuTwoEquiv_pairing (F : Type u) [Field F] (hchar : ringChar F ≠ 2)
    (x y : KummerCoeff F 2) :
    twistedMuTwoEquiv F hchar (twistedMuPairing F 2 x y) =
      kummerCoeffPairing
        (kummerCupPairing (-1 : F) (isPrimitiveRoot_neg_one_of_ringChar_ne_two F hchar)) x y :=
  twistedMuTrivialEquiv_pairing (-1 : F) (isPrimitiveRoot_neg_one_of_ringChar_ne_two F hchar) x y

/-- Canonical root-choice-free additive equivalence
$H^2(G_F, \mu_2^{\otimes 2}) \simeq_+ \mathrm{Br}(F)[2]$ for any field $F$ with
$\mathrm{char}(F) \neq 2$. -/
@[expose]
def h2TwistedMuTwoEquivBrTorsion (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    H2 (AbsoluteGaloisGroup F) (TwistedMuSquare F 2) ≃+ AddSubgroup.torsionBy (Br F) (2 : ℤ) :=
  h2TwistedMuTrivialEquivBrTorsion (-1 : F) (isPrimitiveRoot_neg_one_of_ringChar_ne_two F hchar)

/-- Underlying Brauer-group element of `h2TwistedMuTwoEquivBrTorsion F hchar c`. -/
@[simp]
theorem coe_h2TwistedMuTwoEquivBrTorsion (F : Type u) [Field F] (hchar : ringChar F ≠ 2)
    (c : H2 (AbsoluteGaloisGroup F) (TwistedMuSquare F 2)) :
    (h2TwistedMuTwoEquivBrTorsion F hchar c : Br F) =
      h2MuToBr 2 F (muNRepH2Equiv 2 F
        (explicitCoeff2 (AbsoluteGaloisGroup F) (TwistedMuSquare F 2)
          (twistedMuTrivialHom (-1 : F) (isPrimitiveRoot_neg_one_of_ringChar_ne_two F hchar))
          continuous_of_discreteTopology c)) :=
  coe_h2TwistedMuTrivialEquivBrTorsion (-1 : F)
    (isPrimitiveRoot_neg_one_of_ringChar_ne_two F hchar) c

end QuadraticTrivialization

/-! ### 3. Tate's Galois Symbol into $H^2(G_F, \mu_n^{\otimes 2})$ -/

section TateGaloisSymbol

/-- Degree-$2$ Kummer cup product $(a, b) \mapsto \delta(a) \smile \delta(b) \in
H^2(G_F, \mu_n^{\otimes 2})$ along `twistedMuPairing F n` for $n$ invertible in $F$. -/
@[expose]
def kummerCupTwo (F : Type u) [Field F] (n : ℕ) (hn : IsUnit (n : F)) (a b : Fˣ) :
    H2 (AbsoluteGaloisGroup F) (TwistedMuSquare F n) :=
  explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F n) (KummerCoeff F n) (TwistedMuSquare F n)
    (twistedMuPairing F n) continuous_of_discreteTopology (twistedMuPairing_smul F n)
    (kummerMap F n hn a).toAdd (kummerMap F n hn b).toAdd

/-- Explicit unfolding of `kummerCupTwo`. -/
theorem kummerCupTwo_def (F : Type u) [Field F] (n : ℕ) (hn : IsUnit (n : F)) (a b : Fˣ) :
    kummerCupTwo F n hn a b =
      explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F n) (KummerCoeff F n)
        (TwistedMuSquare F n) (twistedMuPairing F n) continuous_of_discreteTopology
        (twistedMuPairing_smul F n) (kummerMap F n hn a).toAdd (kummerMap F n hn b).toAdd :=
  rfl

@[simp]
theorem kummerCupTwo_one_left (F : Type u) [Field F] (n : ℕ) (hn : IsUnit (n : F)) (b : Fˣ) :
    kummerCupTwo F n hn 1 b = 0 := by
  simp [kummerCupTwo_def]

@[simp]
theorem kummerCupTwo_one_right (F : Type u) [Field F] (n : ℕ) (hn : IsUnit (n : F)) (a : Fˣ) :
    kummerCupTwo F n hn a 1 = 0 := by
  simp [kummerCupTwo_def]

/-- Left multiplicativity of `kummerCupTwo`: $(a_1 a_2) \smile b = a_1 \smile b + a_2 \smile b$. -/
theorem kummerCupTwo_mul_left (F : Type u) [Field F] (n : ℕ) (hn : IsUnit (n : F))
    (a₁ a₂ b : Fˣ) :
    kummerCupTwo F n hn (a₁ * a₂) b = kummerCupTwo F n hn a₁ b + kummerCupTwo F n hn a₂ b := by
  simp only [kummerCupTwo_def, map_mul, toAdd_mul, map_add, AddMonoidHom.add_apply]

/-- Right multiplicativity of `kummerCupTwo`: $a \smile (b_1 b_2) = a \smile b_1 + a \smile b_2$. -/
theorem kummerCupTwo_mul_right (F : Type u) [Field F] (n : ℕ) (hn : IsUnit (n : F))
    (a b₁ b₂ : Fˣ) :
    kummerCupTwo F n hn a (b₁ * b₂) = kummerCupTwo F n hn a b₁ + kummerCupTwo F n hn a b₂ := by
  simp only [kummerCupTwo_def, map_mul, toAdd_mul, map_add]

/-- **Tate's Steinberg relation** for `kummerCupTwo`: if $a + b = 1$ in $F$, then
$\delta(a) \smile \delta(b) = 0$ in $H^2(G_F, \mu_n^{\otimes 2})$. -/
theorem kummerCupTwo_eq_zero_of_add_eq_one {F : Type u} [Field F] {n : ℕ} (hn : IsUnit (n : F))
    {a b : Fˣ} (hab : (a : F) + b = 1) :
    kummerCupTwo F n hn a b = 0 :=
  explicitCup11_kummerMap_eq_zero_of_add_eq_one (twistedMuPairing F n) (twistedMuPairing_smul F n)
    hn hab

/-- Unconditional Steinberg symbol property of `kummerCupTwo` (Tate 1976, §2, Theorem 1). -/
theorem isSteinbergSymbol_kummerCupTwo (F : Type u) [Field F] (n : ℕ) (hn : IsUnit (n : F)) :
    IsSteinbergSymbol (fun a b : Fˣ ↦ Multiplicative.ofAdd (kummerCupTwo F n hn a b)) := by
  rw [isSteinbergSymbol_iff]
  refine ⟨fun a₁ a₂ b ↦ ?_, fun a b₁ b₂ ↦ ?_, fun a h ↦ ?_⟩
  · rw [kummerCupTwo_mul_left, ofAdd_add]
  · rw [kummerCupTwo_mul_right, ofAdd_add]
  · rw [ofAdd_eq_one]
    exact kummerCupTwo_eq_zero_of_add_eq_one hn (by simp)

/-- Skew-symmetry of `kummerCupTwo`:
$\delta(b) \smile \delta(a) = -(\delta(a) \smile \delta(b))$. -/
theorem kummerCupTwo_swap (F : Type u) [Field F] (n : ℕ) (hn : IsUnit (n : F)) (a b : Fˣ) :
    kummerCupTwo F n hn b a = -kummerCupTwo F n hn a b :=
  Multiplicative.ofAdd.injective ((isSteinbergSymbol_kummerCupTwo F n hn).map_symm a b)

/-- **Tate's unreduced Galois symbol** $K_2^{\mathrm{M}}(F) \to H^2(G_F, \mu_n^{\otimes 2})$
obtained from `isSteinbergSymbol_kummerCupTwo` via the universal Steinberg property
`TauCeti.milnorKTwoHomEquiv`. -/
@[expose]
def tateGaloisSymbolHom (F : Type u) [Field F] (n : ℕ) (hn : IsUnit (n : F)) :
    MilnorKGroup F 2 →+ H2 (AbsoluteGaloisGroup F) (TwistedMuSquare F n) :=
  ({ toFun := fun x ↦ Multiplicative.toAdd (Additive.toMul x)
     map_zero' := rfl
     map_add' := fun _ _ ↦ rfl } :
      Additive (Multiplicative (H2 (AbsoluteGaloisGroup F) (TwistedMuSquare F n))) →+
        H2 (AbsoluteGaloisGroup F) (TwistedMuSquare F n)).comp
    ((milnorKTwoHomEquiv F
      (Multiplicative (H2 (AbsoluteGaloisGroup F) (TwistedMuSquare F n)))).symm
      ⟨fun a b ↦ Multiplicative.ofAdd (kummerCupTwo F n hn a b),
        isSteinbergSymbol_kummerCupTwo F n hn⟩)

/-- Evaluation of `tateGaloisSymbolHom` on pure degree-$2$ Milnor symbols $\{a, b\}$. -/
@[simp]
theorem tateGaloisSymbolHom_symbol (F : Type u) [Field F] (n : ℕ) (hn : IsUnit (n : F))
    (a b : Fˣ) :
    tateGaloisSymbolHom F n hn (milnorSymbolTwo F a b) = kummerCupTwo F n hn a b := by
  dsimp only [tateGaloisSymbolHom, AddMonoidHom.comp_apply]
  rw [milnorKTwoHomEquiv_symm_apply_milnorSymbolTwo]
  rfl

/-- Uniqueness of `tateGaloisSymbolHom`: any additive homomorphism out of $K_2^{\mathrm{M}}(F)$
agreeing with `kummerCupTwo` on pure symbols equals `tateGaloisSymbolHom`. -/
theorem tateGaloisSymbolHom_unique {F : Type u} [Field F] {n : ℕ} (hn : IsUnit (n : F))
    (φ : MilnorKGroup F 2 →+ H2 (AbsoluteGaloisGroup F) (TwistedMuSquare F n))
    (hφ : ∀ a b : Fˣ, φ (milnorSymbolTwo F a b) = kummerCupTwo F n hn a b) :
    φ = tateGaloisSymbolHom F n hn := by
  let liftMul : H2 (AbsoluteGaloisGroup F) (TwistedMuSquare F n) →+
      Additive (Multiplicative (H2 (AbsoluteGaloisGroup F) (TwistedMuSquare F n))) :=
    { toFun := fun x ↦ Additive.ofMul (Multiplicative.ofAdd x)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have heq : liftMul.comp φ = liftMul.comp (tateGaloisSymbolHom F n hn) := by
    apply (milnorKTwoHomEquiv F
      (Multiplicative (H2 (AbsoluteGaloisGroup F) (TwistedMuSquare F n)))).injective
    ext a b
    simp [liftMul, hφ a b]
  ext x
  exact congrArg (fun z ↦ Multiplicative.toAdd (Additive.toMul z)) (DFunLike.congr_fun heq x)

/-- Every cohomology class in $H^2(G_F, \mu_n^{\otimes 2})$ is annihilated by $n$. -/
@[scoped simp]
theorem nsmul_h2_twistedMuSquare_eq_zero (F : Type u) [Field F] (n : ℕ)
    (c : H2 (AbsoluteGaloisGroup F) (TwistedMuSquare F n)) : n • c = 0 :=
  ContCohomology.nsmul_H2_eq_zero (nsmul_eq_zero F n) c

/-- The submodule $n \cdot K_2^{\mathrm{M}}(F)$ lies in the kernel of `tateGaloisSymbolHom`. -/
theorem smul_top_le_ker_tateGaloisSymbolHom (F : Type u) [Field F] (n : ℕ)
    (hn : IsUnit (n : F)) :
    (n : ℤ) • (⊤ : Submodule ℤ (MilnorKGroup F 2)) ≤
      LinearMap.ker (tateGaloisSymbolHom F n hn).toIntLinearMap := by
  rintro _ ⟨x, -, rfl⟩
  change tateGaloisSymbolHom F n hn ((n : ℤ) • x) = 0
  rw [map_zsmul, natCast_zsmul]
  exact nsmul_h2_twistedMuSquare_eq_zero F n _

/-- **Tate's mod-$n$ Galois symbol** (norm residue homomorphism in degree $2$, Tate 1976, §2,
Theorem 1):
$h_{F, n} : K_2^{\mathrm{M}}(F) / n K_2^{\mathrm{M}}(F) \to H^2(G_F, \mu_n^{\otimes 2})$. -/
@[expose]
def tateGaloisSymbol (F : Type u) [Field F] (n : ℕ) (hn : IsUnit (n : F)) :
    QuotSMulTop (n : ℤ) (MilnorKGroup F 2) →+
      H2 (AbsoluteGaloisGroup F) (TwistedMuSquare F n) :=
  (Submodule.liftQ ((n : ℤ) • (⊤ : Submodule ℤ (MilnorKGroup F 2)))
    (tateGaloisSymbolHom F n hn).toIntLinearMap
    (smul_top_le_ker_tateGaloisSymbolHom F n hn)).toAddMonoidHom

/-- Evaluation of `tateGaloisSymbol` on the mod-$n$ quotient class of an arbitrary element of
$K_2^{\mathrm{M}}(F)$. -/
theorem tateGaloisSymbol_mk (F : Type u) [Field F] (n : ℕ) (hn : IsUnit (n : F))
    (x : MilnorKGroup F 2) :
    tateGaloisSymbol F n hn (Submodule.Quotient.mk x) = tateGaloisSymbolHom F n hn x :=
  rfl

/-- Evaluation of Tate's mod-$n$ Galois symbol on the residue class of a pure Milnor symbol
$\{a, b\} \in K_2^{\mathrm{M}}(F)$. -/
@[simp]
theorem tateGaloisSymbol_mk_symbol (F : Type u) [Field F] (n : ℕ) (hn : IsUnit (n : F))
    (a b : Fˣ) :
    tateGaloisSymbol F n hn (Submodule.Quotient.mk (milnorSymbolTwo F a b)) =
      kummerCupTwo F n hn a b :=
  tateGaloisSymbolHom_symbol F n hn a b

/-- Uniqueness of `tateGaloisSymbol` on $K_2^{\mathrm{M}}(F) / n K_2^{\mathrm{M}}(F)$ from its
values on pure symbols $\{a, b\}$. -/
theorem tateGaloisSymbol_unique {F : Type u} [Field F] {n : ℕ} (hn : IsUnit (n : F))
    (ψ : QuotSMulTop (n : ℤ) (MilnorKGroup F 2) →+
      H2 (AbsoluteGaloisGroup F) (TwistedMuSquare F n))
    (hψ : ∀ a b : Fˣ, ψ (Submodule.Quotient.mk (milnorSymbolTwo F a b)) =
      kummerCupTwo F n hn a b) :
    ψ = tateGaloisSymbol F n hn := by
  have hcomp : ψ.comp ((n : ℤ) • (⊤ : Submodule ℤ (MilnorKGroup F 2))).mkQ.toAddMonoidHom =
      tateGaloisSymbolHom F n hn :=
    tateGaloisSymbolHom_unique hn _ hψ
  ext q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact DFunLike.congr_fun hcomp x

/-- **Radical splitting**: if $a = \beta^n$ in an extension $L/F$ embedded in $F^{\mathrm{sep}}$
via $\sigma$, then $h_{F, n}(\{a, b\})$ restricts to zero on the fixing subgroup of $\sigma(L)$. -/
theorem explicitRes2_tateGaloisSymbolHom_symbol_eq_zero {F : Type u} [Field F] {n : ℕ}
    (hn : IsUnit (n : F)) {L : Type v} [Field L] [Algebra F L]
    (σ : L →ₐ[F] SeparableClosure F) {a : Fˣ} {β : Lˣ}
    (hβ : β ^ n = Units.map (algebraMap F L).toMonoidHom a) (b : Fˣ) :
    explicitRes2 (AbsoluteGaloisGroup F) (TwistedMuSquare F n) σ.fieldRange.fixingSubgroup
      (tateGaloisSymbolHom F n hn (milnorSymbolTwo F a b)) = 0 := by
  rw [tateGaloisSymbolHom_symbol, kummerCupTwo_def, explicitRes2_explicitCup11,
    explicitRes1_kummerMap_eq_zero hn σ hβ, AddMonoidHom.map_zero, AddMonoidHom.zero_apply]

/-- **Norm annihilation**: if $a = \beta^n$ in a finite extension $L/F$ admitting an $F$-embedding
into $F^{\mathrm{sep}}$, then $h_{F, n}(\{a, N_{L/F}(c)\}) = 0$ for every $c \in L^\times$. -/
theorem tateGaloisSymbolHom_normUnits_eq_zero {F : Type u} [Field F] {n : ℕ}
    (hn : IsUnit (n : F)) {L : Type v} [Field L] [Algebra F L] [FiniteDimensional F L]
    (σ : L →ₐ[F] SeparableClosure F) {a : Fˣ} {β : Lˣ}
    (hβ : β ^ n = Units.map (algebraMap F L).toMonoidHom a) (c : Lˣ) :
    tateGaloisSymbolHom F n hn (milnorSymbolTwo F a (Algebra.normUnits F c)) = 0 := by
  rw [tateGaloisSymbolHom_symbol]
  exact explicitCup11_kummerMap_normUnits_eq_zero (twistedMuPairing F n)
    (twistedMuPairing_smul F n) hn σ hβ c

/-- Mod-$n$ norm annihilation: `tateGaloisSymbol` vanishes on $[\{a, N_{L/F}(c)\}]$ whenever $a$
becomes an $n$-th power in a finite separable-embeddable extension $L/F$. -/
theorem tateGaloisSymbol_normUnits_eq_zero {F : Type u} [Field F] {n : ℕ}
    (hn : IsUnit (n : F)) {L : Type v} [Field L] [Algebra F L] [FiniteDimensional F L]
    (σ : L →ₐ[F] SeparableClosure F) {a : Fˣ} {β : Lˣ}
    (hβ : β ^ n = Units.map (algebraMap F L).toMonoidHom a) (c : Lˣ) :
    tateGaloisSymbol F n hn
      (Submodule.Quotient.mk (milnorSymbolTwo F a (Algebra.normUnits F c))) = 0 := by
  rw [tateGaloisSymbol_mk]
  exact tateGaloisSymbolHom_normUnits_eq_zero hn σ hβ c

/-- **Brauer comparison** when $\zeta \in F$: transporting $h_{F, n}(\{a, b\})$ along
`twistedMuTrivialHom ζ hζ`, `muNRepH2Equiv n F`, and `h2MuToBr n F` yields the Kummer-cup Brauer
class `kummerBrauerClass ζ hζ a b` in $\mathrm{Br}(F)$. -/
theorem h2MuToBr_tateGaloisSymbolHom_symbol {F : Type u} [Field F] {n : ℕ} [NeZero n]
    (ζ : F) (hζ : IsPrimitiveRoot ζ n) (hn : IsUnit (n : F)) (a b : Fˣ) :
    h2MuToBr n F (muNRepH2Equiv n F
      (explicitCoeff2 (AbsoluteGaloisGroup F) (TwistedMuSquare F n) (twistedMuTrivialHom ζ hζ)
        continuous_of_discreteTopology
        (tateGaloisSymbolHom F n hn (milnorSymbolTwo F a b)))) =
      kummerBrauerClass ζ hζ a b := by
  have hn' : hn = hζ.neZero'.out.isUnit := Subsingleton.elim _ _
  subst hn'
  rw [tateGaloisSymbolHom_symbol, kummerCupTwo_def]
  have hcoeff := explicitCoeff2_explicitCup11 (AbsoluteGaloisGroup F) (KummerCoeff F n)
    (KummerCoeff F n) (TwistedMuSquare F n) (KummerCoeff F n) (KummerCoeff F n) (KummerCoeff F n)
    (twistedMuPairing F n) continuous_of_discreteTopology (twistedMuPairing_smul F n)
    (kummerCoeffPairing (kummerCupPairing ζ hζ)) continuous_of_discreteTopology
    (kummerCoeffPairing_smul (kummerCupPairing ζ hζ))
    (DistribMulActionHom.id _) (DistribMulActionHom.id _) (twistedMuTrivialHom ζ hζ)
    continuous_id continuous_id continuous_of_discreteTopology
    (fun m x ↦ twistedMuTrivialHom_pairing ζ hζ m x)
    (kummerMap F n hζ.neZero'.out.isUnit a).toAdd
    (kummerMap F n hζ.neZero'.out.isUnit b).toAdd
  rw [explicitCoeff1_id, AddMonoidHom.id_apply, AddMonoidHom.id_apply] at hcoeff
  rw [hcoeff, ← cup_muNRepH1Equiv, ← kummerClass_eq_muNRepH1Equiv_kummerMap,
    ← kummerClass_eq_muNRepH1Equiv_kummerMap, ← kummerBrauerClass_def]

/-- Torsion-subgroup form of Brauer comparison: `h2TwistedMuTrivialEquivBrTorsion ζ hζ` carries
$h_{F, n}(\{a, b\})$ to `kummerBrauerClass ζ hζ a b` inside $\mathrm{Br}(F)[n]$. -/
theorem h2TwistedMuTrivialEquivBrTorsion_tateGaloisSymbolHom_symbol {F : Type u} [Field F]
    {n : ℕ} [NeZero n] (ζ : F) (hζ : IsPrimitiveRoot ζ n) (hn : IsUnit (n : F)) (a b : Fˣ) :
    (h2TwistedMuTrivialEquivBrTorsion ζ hζ
      (tateGaloisSymbolHom F n hn (milnorSymbolTwo F a b)) : Br F) =
      kummerBrauerClass ζ hζ a b := by
  rw [coe_h2TwistedMuTrivialEquivBrTorsion]
  exact h2MuToBr_tateGaloisSymbolHom_symbol ζ hζ hn a b

/-- Quadratic Brauer comparison over any field $F$ with $\mathrm{char}(F) \neq 2$:
`h2TwistedMuTwoEquivBrTorsion F hchar` carries $h_{F, 2}(\{a, b\})$ to the quaternion Kummer
Brauer class `kummerBrauerClass (-1) _ a b`. -/
theorem h2TwistedMuTwoEquivBrTorsion_tateGaloisSymbolHom_symbol (F : Type u) [Field F]
    (hchar : ringChar F ≠ 2) (hn : IsUnit ((2 : ℕ) : F)) (a b : Fˣ) :
    (h2TwistedMuTwoEquivBrTorsion F hchar
      (tateGaloisSymbolHom F 2 hn (milnorSymbolTwo F a b)) : Br F) =
      kummerBrauerClass (-1 : F) (isPrimitiveRoot_neg_one_of_ringChar_ne_two F hchar) a b := by
  rw [coe_h2TwistedMuTwoEquivBrTorsion]
  exact h2MuToBr_tateGaloisSymbolHom_symbol (-1 : F)
    (isPrimitiveRoot_neg_one_of_ringChar_ne_two F hchar) hn a b

/-- **Tate symbol--norm criterion**: when $F$ contains a primitive $n$-th root of unity $\zeta$
and $L = F(s)$ with $s^n = b$, the Galois symbol $h_{F, n}(\{a, b\})$ vanishes if and only if $a$
is a norm from $L^\times$. -/
theorem tateGaloisSymbolHom_symbol_eq_zero_iff_mem_normGroup {F : Type} [Field F] {n : ℕ}
    [NeZero n] {ζ : F} (hζ : IsPrimitiveRoot ζ n) (hn : IsUnit (n : F))
    {L : Type} [Field L] [Algebra F L] [FiniteDimensional F L] (a b : Fˣ) {s : L}
    (hs : s ^ n = algebraMap F L b) (hgen : IntermediateField.adjoin F {s} = ⊤) :
    tateGaloisSymbolHom F n hn (milnorSymbolTwo F a b) = 0 ↔ a ∈ normGroup F L := by
  have hn' : hn = hζ.neZero'.out.isUnit := Subsingleton.elim _ _
  subst hn'
  rw [← (h2TwistedMuTrivialEquivBrTorsion ζ hζ).map_eq_zero_iff, ← Subtype.coe_inj,
    ZeroMemClass.coe_zero, h2TwistedMuTrivialEquivBrTorsion_tateGaloisSymbolHom_symbol,
    kummerBrauerClass_def, map_eq_zero_iff _ (h2MuToBr_injective n F hζ.neZero'.out.isUnit),
    cup_kummerClass_eq_zero_iff_mem_normGroup hζ hζ.neZero'.out.isUnit a b hs hgen]

end TateGaloisSymbol

/-! ### 4. Separably Closed Vanishing, Real Quadratic Bijection, and Steinberg Sharpness -/

section ConcreteWitnesses

/-- Over any separably closed field $F$, $H^2(G_F, \mu_n^{\otimes 2})$ is trivial because
$G_F = \mathrm{Gal}(F^{\mathrm{sep}}/F)$ is a subsingleton. -/
theorem subsingleton_h2_twistedMuSquare_of_isSepClosed (F : Type u)
    [Field F] [IsSepClosed F] (n : ℕ) :
    Subsingleton (H2 (AbsoluteGaloisGroup F) (TwistedMuSquare F n)) :=
  inferInstance

attribute [local instance] subsingleton_h2_twistedMuSquare_of_isSepClosed

/-- Over any separably closed field $F$, `tateGaloisSymbolHom F n hn` is identically zero. -/
theorem tateGaloisSymbolHom_eq_zero_of_isSepClosed (F : Type u) [Field F] [IsSepClosed F]
    (n : ℕ) (hn : IsUnit (n : F)) : tateGaloisSymbolHom F n hn = 0 := by
  ext x
  exact Subsingleton.elim _ _

/-- Over any separably closed field $F$, Tate's mod-$n$ Galois symbol `tateGaloisSymbol F n hn`
is identically zero. -/
theorem tateGaloisSymbol_eq_zero_of_isSepClosed (F : Type u) [Field F] [IsSepClosed F]
    (n : ℕ) (hn : IsUnit (n : F)) : tateGaloisSymbol F n hn = 0 := by
  ext x
  exact Subsingleton.elim _ _

/-- Concrete witness over $\mathbb{C}$: for every $n \ge 1$, Tate's Galois symbol
$h_{\mathbb{C}, n} : K_2^{\mathrm{M}}(\mathbb{C}) / n \to H^2(G_{\mathbb{C}}, \mu_n^{\otimes 2})$
is identically zero. -/
theorem tateGaloisSymbol_complex_eq_zero (n : ℕ) [NeZero n] :
    tateGaloisSymbol ℂ n (Nat.cast_ne_zero.mpr (NeZero.ne n)).isUnit = 0 :=
  tateGaloisSymbol_eq_zero_of_isSepClosed ℂ n _

/-- Concrete witness over $\overline{\mathbb{Q}}$: for every $n \ge 1$, Tate's Galois symbol over
`AlgebraicClosure ℚ` is identically zero. -/
theorem tateGaloisSymbol_algebraicClosure_rat_eq_zero (n : ℕ) [NeZero n] :
    tateGaloisSymbol (AlgebraicClosure ℚ) n (Nat.cast_ne_zero.mpr (NeZero.ne n)).isUnit = 0 :=
  tateGaloisSymbol_eq_zero_of_isSepClosed (AlgebraicClosure ℚ) n _

/-- Over any field $F$ ring-isomorphic to $\mathbb{R}$ via $e$, the quadratic Galois symbol
$h_{F, 2}(\{a, b\})$ vanishes if and only if $e(a) > 0$ or $e(b) > 0$. -/
theorem tateGaloisSymbolHom_symbol_eq_zero_iff_of_ringEquiv_real {F : Type} [Field F]
    (e : F ≃+* ℝ) (hn : IsUnit ((2 : ℕ) : F)) (a b : Fˣ) :
    tateGaloisSymbolHom F 2 hn (milnorSymbolTwo F a b) = 0 ↔ 0 < e a ∨ 0 < e b := by
  have hchar : ringChar F ≠ 2 := by
    intro h
    have hz : ((2 : ℕ) : F) = 0 := (ringChar.spec F 2).mpr (h ▸ dvd_rfl)
    exact hn.ne_zero hz
  set hζ := isPrimitiveRoot_neg_one_of_ringChar_ne_two F hchar
  have hn' : hn = hζ.neZero'.out.isUnit := Subsingleton.elim _ _
  subst hn'
  rw [← (h2TwistedMuTwoEquivBrTorsion F hchar).map_eq_zero_iff, ← Subtype.coe_inj,
    ZeroMemClass.coe_zero, h2TwistedMuTwoEquivBrTorsion_tateGaloisSymbolHom_symbol,
    kummerBrauerClass_def, map_eq_zero_iff _ (h2MuToBr_injective 2 F hζ.neZero'.out.isUnit),
    cup_kummerClass_eq_zero_iff_of_ringEquiv_real a b e hζ hζ.neZero'.out.isUnit]

/-- Over $\mathbb{R}$, the degree-$2$ Kummer cup product of $-1$ with $-1$ in
$H^2(G_{\mathbb{R}}, \mu_2^{\otimes 2})$ is nonzero. -/
theorem kummerCupTwo_real_neg_one_ne_zero
    (hn : IsUnit ((2 : ℕ) : ℝ) := (by norm_num : ((2 : ℕ) : ℝ) ≠ 0).isUnit) :
    kummerCupTwo ℝ 2 hn (-1) (-1) ≠ 0 := by
  rw [← tateGaloisSymbolHom_symbol]
  intro h0
  have hpos :=
    (tateGaloisSymbolHom_symbol_eq_zero_iff_of_ringEquiv_real (RingEquiv.refl ℝ) hn (-1) (-1)).mp h0
  norm_num at hpos

/-- Over $\mathbb{R}$, Tate's Galois symbol on $\{-1, -1\} \in K_2^{\mathrm{M}}(\mathbb{R})$ is
nonzero in $H^2(G_{\mathbb{R}}, \mu_2^{\otimes 2})$. -/
theorem tateGaloisSymbolHom_real_neg_one_ne_zero
    (hn : IsUnit ((2 : ℕ) : ℝ) := (by norm_num : ((2 : ℕ) : ℝ) ≠ 0).isUnit) :
    tateGaloisSymbolHom ℝ 2 hn (milnorSymbolTwo ℝ (-1) (-1)) ≠ 0 := by
  rw [tateGaloisSymbolHom_symbol]
  exact kummerCupTwo_real_neg_one_ne_zero hn

/-- Non-triviality of $H^2(G_{\mathbb{R}}, \mu_2^{\otimes 2})$, witnessed by
$h_{\mathbb{R}, 2}(\{-1, -1\}) \neq 0$. -/
theorem nontrivial_h2_twistedMuSquare_real_two :
    Nontrivial (H2 (AbsoluteGaloisGroup ℝ) (TwistedMuSquare ℝ 2)) :=
  ⟨⟨tateGaloisSymbolHom ℝ 2 (by norm_num : ((2 : ℕ) : ℝ) ≠ 0).isUnit
      (milnorSymbolTwo ℝ (-1) (-1)),
    0, tateGaloisSymbolHom_real_neg_one_ne_zero⟩⟩

attribute [local instance] nontrivial_h2_twistedMuSquare_real_two

/-- Non-triviality of the coefficient module $\mu_2^{\otimes 2}(\mathbb{R})$ itself. -/
instance nontrivial_twistedMuSquare_real_two : Nontrivial (TwistedMuSquare ℝ 2) := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  exact false_of_nontrivial_of_subsingleton (H2 (AbsoluteGaloisGroup ℝ) (TwistedMuSquare ℝ 2))

/-- Concrete unconditional evaluation witness for `twistedMuTrivialEquiv` over $\mathbb{R}$:
there exists a tensor $z \in \mu_2^{\otimes 2}(\mathbb{R})$ with nonzero image in
$\mu_2(\mathbb{R}^{\mathrm{sep}})$. -/
theorem exists_twistedMuTrivialEquiv_real_ne_zero :
    ∃ z : TwistedMuSquare ℝ 2,
      twistedMuTrivialEquiv (-1 : ℝ)
        (isPrimitiveRoot_neg_one_of_ringChar_ne_two ℝ (by simp)) z ≠ 0 := by
  obtain ⟨z, hz⟩ := exists_ne (0 : TwistedMuSquare ℝ 2)
  refine ⟨z, ?_⟩
  exact (twistedMuTrivialEquiv (-1 : ℝ)
    (isPrimitiveRoot_neg_one_of_ringChar_ne_two ℝ (by simp))).map_ne_zero_iff.mpr hz

/-- Tate's mod-$2$ Galois symbol $h_{\mathbb{R}, 2}$ over $\mathbb{R}$ is a nonzero homomorphism. -/
theorem tateGaloisSymbol_real_two_ne_zero
    (hn : IsUnit ((2 : ℕ) : ℝ) := (by norm_num : ((2 : ℕ) : ℝ) ≠ 0).isUnit) :
    tateGaloisSymbol ℝ 2 hn ≠ 0 := by
  intro h0
  apply tateGaloisSymbolHom_real_neg_one_ne_zero hn
  rw [← tateGaloisSymbol_mk, h0, AddMonoidHom.zero_apply]

private def h2TwistedMuSquareRealEquivZModTwo :
    H2 (AbsoluteGaloisGroup ℝ) (TwistedMuSquare ℝ 2) ≃+ ZMod 2 := by
  have hchar : ringChar ℝ ≠ 2 := by simp
  let brTwoToZMod : AddSubgroup.torsionBy (Br ℝ) ((2 : ℕ) : ℤ) →+ ZMod 2 :=
    realInvEquiv.toAddMonoidHom.comp (AddSubgroup.torsionBy (Br ℝ) ((2 : ℕ) : ℤ)).subtype
  have hbij : Function.Bijective brTwoToZMod := by
    refine ⟨realInvEquiv.injective.comp Subtype.val_injective, fun z ↦ ?_⟩
    have hb : realInvEquiv.symm z ∈ AddSubgroup.torsionBy (Br ℝ) ((2 : ℕ) : ℤ) := by
      rw [AddSubgroup.torsionBy.nsmul_iff]
      apply realInvEquiv.injective
      rw [map_nsmul, map_zero, AddEquiv.apply_symm_apply,
        ← Nat.cast_smul_eq_nsmul (ZMod 2) 2, ZMod.natCast_self, zero_smul]
    exact ⟨⟨realInvEquiv.symm z, hb⟩, realInvEquiv.apply_symm_apply z⟩
  exact (h2TwistedMuTwoEquivBrTorsion ℝ hchar).trans (AddEquiv.ofBijective brTwoToZMod hbij)

/-- **Surjectivity of Tate's mod-$2$ Galois symbol over $\mathbb{R}$** onto
$H^2(G_{\mathbb{R}}, \mu_2^{\otimes 2})$. -/
theorem tateGaloisSymbol_real_two_surjective
    (hn : IsUnit ((2 : ℕ) : ℝ) := (by norm_num : ((2 : ℕ) : ℝ) ≠ 0).isUnit) :
    Function.Surjective (tateGaloisSymbol ℝ 2 hn) := by
  let c₀ := tateGaloisSymbol ℝ 2 hn (Submodule.Quotient.mk (milnorSymbolTwo ℝ (-1) (-1)))
  have hc₀ : c₀ ≠ 0 := by
    change tateGaloisSymbol ℝ 2 hn (Submodule.Quotient.mk (milnorSymbolTwo ℝ (-1) (-1))) ≠ 0
    rw [tateGaloisSymbol_mk]
    exact tateGaloisSymbolHom_real_neg_one_ne_zero hn
  have hec₀ : h2TwistedMuSquareRealEquivZModTwo c₀ = 1 := by
    have hne : h2TwistedMuSquareRealEquivZModTwo c₀ ≠ 0 :=
      h2TwistedMuSquareRealEquivZModTwo.map_ne_zero_iff.mpr hc₀
    have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    exact (h01 _).resolve_left hne
  intro y
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h01 (h2TwistedMuSquareRealEquivZModTwo y) with hy0 | hy1
  · refine ⟨(0 : QuotSMulTop (2 : ℤ) (MilnorKGroup ℝ 2)), ?_⟩
    rw [map_zero]
    exact h2TwistedMuSquareRealEquivZModTwo.injective
      (hy0.trans (map_zero h2TwistedMuSquareRealEquivZModTwo).symm).symm
  · refine ⟨Submodule.Quotient.mk (milnorSymbolTwo ℝ (-1) (-1)), ?_⟩
    exact h2TwistedMuSquareRealEquivZModTwo.injective (hec₀.trans hy1.symm)

/-- Composing Tate's mod-$2$ Galois symbol over $\mathbb{R}$ with `h2TwistedMuTwoEquivBrTorsion`
is surjective onto the $2$-torsion Brauer group $\mathrm{Br}(\mathbb{R})[2]$. -/
theorem tateGaloisSymbol_real_brTorsion_surjective
    (hchar : ringChar ℝ ≠ 2 := by simp)
    (hn : IsUnit ((2 : ℕ) : ℝ) := (by norm_num : ((2 : ℕ) : ℝ) ≠ 0).isUnit) :
    Function.Surjective
      ((h2TwistedMuTwoEquivBrTorsion ℝ hchar).toAddMonoidHom.comp (tateGaloisSymbol ℝ 2 hn)) :=
  (h2TwistedMuTwoEquivBrTorsion ℝ hchar).surjective.comp (tateGaloisSymbol_real_two_surjective hn)

private theorem mk_milnorSymbolTwo_real_of_pos_left {a : ℝˣ} (ha : 0 < (a : ℝ)) (b : ℝˣ) :
    (Submodule.Quotient.mk (milnorSymbolTwo ℝ a b) : QuotSMulTop (2 : ℤ) (MilnorKGroup ℝ 2)) =
      0 := by
  let u : ℝˣ := Units.mk0 √(a : ℝ) (Real.sqrt_pos.mpr ha).ne'
  have hau : a = u ^ 2 := Units.ext (by simp [u, Real.sq_sqrt ha.le])
  have hsym : milnorSymbolTwo ℝ a b = (2 : ℤ) • milnorSymbolTwo ℝ u b := by
    rw [hau, sq, milnorSymbolTwo_mul_left, two_zsmul]
  rw [hsym, Submodule.Quotient.mk_eq_zero]
  exact ⟨milnorSymbolTwo ℝ u b, Submodule.mem_top, rfl⟩

private theorem mk_milnorSymbolTwo_real_of_pos_right (a : ℝˣ) {b : ℝˣ} (hb : 0 < (b : ℝ)) :
    (Submodule.Quotient.mk (milnorSymbolTwo ℝ a b) : QuotSMulTop (2 : ℤ) (MilnorKGroup ℝ 2)) =
      0 := by
  let u : ℝˣ := Units.mk0 √(b : ℝ) (Real.sqrt_pos.mpr hb).ne'
  have hbu : b = u ^ 2 := Units.ext (by simp [u, Real.sq_sqrt hb.le])
  have hsym : milnorSymbolTwo ℝ a b = (2 : ℤ) • milnorSymbolTwo ℝ a u := by
    rw [hbu, sq, milnorSymbolTwo_mul_right, two_zsmul]
  rw [hsym, Submodule.Quotient.mk_eq_zero]
  exact ⟨milnorSymbolTwo ℝ a u, Submodule.mem_top, rfl⟩

private theorem mk_milnorSymbolTwo_real_of_neg {a b : ℝˣ} (ha : (a : ℝ) < 0) (hb : (b : ℝ) < 0) :
    (Submodule.Quotient.mk (milnorSymbolTwo ℝ a b) : QuotSMulTop (2 : ℤ) (MilnorKGroup ℝ 2)) =
      Submodule.Quotient.mk (milnorSymbolTwo ℝ (-1) (-1)) := by
  have ha' : 0 < ((-a : ℝˣ) : ℝ) := by simpa only [Units.val_neg, Right.neg_pos_iff] using ha
  have hb' : 0 < ((-b : ℝˣ) : ℝ) := by simpa only [Units.val_neg, Right.neg_pos_iff] using hb
  have ha_eq : a = (-1 : ℝˣ) * (-a) := Units.ext (by simp)
  have hb_eq : b = (-1 : ℝˣ) * (-b) := Units.ext (by simp)
  rw [ha_eq, milnorSymbolTwo_mul_left, Submodule.Quotient.mk_add,
    mk_milnorSymbolTwo_real_of_pos_left ha', add_zero, hb_eq, milnorSymbolTwo_mul_right,
    Submodule.Quotient.mk_add, mk_milnorSymbolTwo_real_of_pos_right (-1) hb', add_zero]

/-- **Real Merkurjev--Suslin / Tate Galois symbol bijection**: over $\mathbb{R}$ at $n = 2$,
$h_{\mathbb{R}, 2} : K_2^{\mathrm{M}}(\mathbb{R}) / 2 K_2^{\mathrm{M}}(\mathbb{R}) \to
H^2(G_{\mathbb{R}}, \mu_2^{\otimes 2})$ is bijective. -/
theorem tateGaloisSymbol_real_two_bijective
    (hn : IsUnit ((2 : ℕ) : ℝ) := (by norm_num : ((2 : ℕ) : ℝ) ≠ 0).isUnit) :
    Function.Bijective (tateGaloisSymbol ℝ 2 hn) := by
  refine ⟨?_, tateGaloisSymbol_real_two_surjective hn⟩
  set Q := QuotSMulTop (2 : ℤ) (MilnorKGroup ℝ 2)
  set g₀ : Q := Submodule.Quotient.mk (milnorSymbolTwo ℝ (-1) (-1))
  let invMap : ZMod 2 →+ Q :=
    { toFun := fun z ↦ z.val • g₀
      map_zero' := by
        change (0 : ℕ) • g₀ = 0
        exact zero_smul ℕ g₀
      map_add' := fun x y ↦ by
        fin_cases x
        · fin_cases y
          · change (0 : ℕ) • g₀ = (0 : ℕ) • g₀ + (0 : ℕ) • g₀
            simp
          · change (1 : ℕ) • g₀ = (0 : ℕ) • g₀ + (1 : ℕ) • g₀
            simp
        · fin_cases y
          · change (1 : ℕ) • g₀ = (1 : ℕ) • g₀ + (0 : ℕ) • g₀
            simp
          · change (0 : ℕ) • g₀ = (1 : ℕ) • g₀ + (1 : ℕ) • g₀
            have h2g : (2 : ℕ) • g₀ = 0 := by
              change (2 : ℕ) • (Submodule.Quotient.mk (milnorSymbolTwo ℝ (-1) (-1)) : Q) = 0
              rw [← natCast_zsmul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
              exact ⟨milnorSymbolTwo ℝ (-1) (-1), Submodule.mem_top, rfl⟩
            rw [zero_smul, one_smul, ← two_nsmul]
            exact h2g.symm }
  let ret : H2 (AbsoluteGaloisGroup ℝ) (TwistedMuSquare ℝ 2) →+ Q :=
    invMap.comp h2TwistedMuSquareRealEquivZModTwo.toAddMonoidHom
  have hsym : ∀ a b : ℝˣ,
      ret (tateGaloisSymbolHom ℝ 2 hn (milnorSymbolTwo ℝ a b)) =
        Submodule.Quotient.mk (milnorSymbolTwo ℝ a b) := by
    intro a b
    by_cases hpos : 0 < (a : ℝ) ∨ 0 < (b : ℝ)
    · have hzero : tateGaloisSymbolHom ℝ 2 hn (milnorSymbolTwo ℝ a b) = 0 :=
        (tateGaloisSymbolHom_symbol_eq_zero_iff_of_ringEquiv_real (RingEquiv.refl ℝ) hn a b).mpr
          hpos
      rw [hzero, map_zero]
      rcases hpos with ha | hb
      · exact (mk_milnorSymbolTwo_real_of_pos_left ha b).symm
      · exact (mk_milnorSymbolTwo_real_of_pos_right a hb).symm
    · push Not at hpos
      have ha : (a : ℝ) < 0 := lt_of_le_of_ne hpos.1 a.ne_zero
      have hb : (b : ℝ) < 0 := lt_of_le_of_ne hpos.2 b.ne_zero
      have hne : tateGaloisSymbolHom ℝ 2 hn (milnorSymbolTwo ℝ a b) ≠ 0 := by
        intro hz
        have hp :=
          (tateGaloisSymbolHom_symbol_eq_zero_iff_of_ringEquiv_real
            (RingEquiv.refl ℝ) hn a b).mp hz
        simp only [RingEquiv.refl_apply] at hp
        rcases hp with hap | hbp
        · linarith
        · linarith
      have he1 : h2TwistedMuSquareRealEquivZModTwo
          (tateGaloisSymbolHom ℝ 2 hn (milnorSymbolTwo ℝ a b)) = 1 := by
        have hne' : h2TwistedMuSquareRealEquivZModTwo
            (tateGaloisSymbolHom ℝ 2 hn (milnorSymbolTwo ℝ a b)) ≠ 0 :=
          h2TwistedMuSquareRealEquivZModTwo.map_ne_zero_iff.mpr hne
        have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        exact (h01 _).resolve_left hne'
      change invMap (h2TwistedMuSquareRealEquivZModTwo
        (tateGaloisSymbolHom ℝ 2 hn (milnorSymbolTwo ℝ a b))) = _
      rw [he1, mk_milnorSymbolTwo_real_of_neg ha hb]
      exact one_smul ℕ g₀
  let toMulAdd : Q →+ Additive (Multiplicative Q) :=
    { toFun := fun x ↦ Additive.ofMul (Multiplicative.ofAdd x)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hhom : ret.comp (tateGaloisSymbolHom ℝ 2 hn) =
      ((2 : ℤ) • (⊤ : Submodule ℤ (MilnorKGroup ℝ 2))).mkQ.toAddMonoidHom := by
    have heq : toMulAdd.comp (ret.comp (tateGaloisSymbolHom ℝ 2 hn)) =
        toMulAdd.comp ((2 : ℤ) • (⊤ : Submodule ℤ (MilnorKGroup ℝ 2))).mkQ.toAddMonoidHom := by
      apply (milnorKTwoHomEquiv ℝ (Multiplicative Q)).injective
      ext a b
      simpa [toMulAdd] using hsym a b
    ext x
    exact congrArg (fun z ↦ Multiplicative.toAdd (Additive.toMul z)) (DFunLike.congr_fun heq x)
  have hleft : ∀ q : Q, ret (tateGaloisSymbol ℝ 2 hn q) = q := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact DFunLike.congr_fun hhom x
  exact Function.LeftInverse.injective hleft

/-- **Sharpness of the Steinberg hypothesis $a + b = 1$**: in $\mathbb{R}^\times$ at $n = 2$, the
diagonal pair $a = -1$, $b = -1$ satisfies $a = b$, $(a : \mathbb{R}) + b \neq 1$, and
`kummerCupTwo ℝ 2 hn (-1) (-1) ≠ 0`, demonstrating that the hypothesis $a + b = 1$ in
`kummerCupTwo_eq_zero_of_add_eq_one` and `TauCeti.explicitCup11_kummerMap_eq_zero_of_add_eq_one`
cannot be dropped or replaced by $a = b$. -/
theorem kummerCupTwo_real_neg_one_sharpness
    (hn : IsUnit ((2 : ℕ) : ℝ) := (by norm_num : ((2 : ℕ) : ℝ) ≠ 0).isUnit) :
    ∃ a b : ℝˣ, a = b ∧ (a : ℝ) + b ≠ 1 ∧ kummerCupTwo ℝ 2 hn a b ≠ 0 :=
  ⟨-1, -1, rfl, by norm_num, kummerCupTwo_real_neg_one_ne_zero hn⟩

end ConcreteWitnesses

end PaperLib.TateGaloisSymbol.SymbolMap

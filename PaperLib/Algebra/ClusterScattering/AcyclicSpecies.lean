module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import PaperLib.Algebra.ClusterScattering.QuasiCartanCompanion

/-!
# Acyclic Species Representations, Cohomology, and Euler Form

This module constructs the finite-dimensional $\mathbb{F}_2$-species associated to a
$d$-skew-symmetrizable integer matrix $B_0$ on `Fin n` (following the opposite orientation
$i \to j \iff (B_0)_{j,i} > 0$), together with balanced bimodule actions (`BilinAct`),
finite-dimensional species representations (`SpeciesRep`), the two-term cochain complex
`Cochain0 → Cochain1`, `RepHom` and `RepExt1` spaces, and the Euler-form identity
$\dim_{\mathbb{F}_2} \mathrm{Hom}(V, W) - \dim_{\mathbb{F}_2} \mathrm{Ext}^1(V, W)
= E^{\mathrm{op}}(\underline{\dim}\, V, \underline{\dim}\, W)$.

## Main declarations

- `TauCeti.VertexField`, `TauCeti.EdgeField`, `TauCeti.speciesMult`, `TauCeti.edgeEmbSrc`,
  `TauCeti.edgeEmbTgt`: vertex and edge finite fields over $\mathbb{F}_2$, bimodule
  multiplicities, and $\mathbb{F}_2$-algebra embeddings.
- `TauCeti.BilinAct`, `TauCeti.BilinAct.finrank_bilinAct`: balanced bimodule action maps with
  $\mathbb{F}_2$-vector space structure and exact $\mathbb{F}_2$-dimension formula.
- `TauCeti.SpeciesRep`, `TauCeti.SpeciesRep.dimVec`, `TauCeti.SpeciesRep.totalDim`,
  `TauCeti.SpeciesRep.eulerOp`: finite-dimensional species representations, dimension vectors,
  total $\mathbb{F}_2$-dimension, and the opposite Euler bilinear form.
- `TauCeti.SpeciesRep.Cochain0`, `TauCeti.SpeciesRep.Cochain1`, `TauCeti.SpeciesRep.coboundary`,
  `TauCeti.SpeciesRep.RepHom`, `TauCeti.SpeciesRep.RepExt1`,
  `TauCeti.SpeciesRep.finrank_hom_sub_finrank_ext1`: two-term cochain complex, morphism and
  first extension spaces, and the Euler-form identity.
- `TauCeti.SpeciesRep.exists_nontrivial_bilinAct`,
  `TauCeti.SpeciesRep.exists_nontrivial_speciesRep_contrast_zero`: nontrivial witnesses on `Fin 2`
  (Cartan type $A_2$) for `BilinAct` and `SpeciesRep`.
-/

@[expose] public section

open Matrix

namespace TauCeti

section SpeciesFields

variable {n : ℕ}

/-- The finite field $\mathbb{F}_{2^{d_i}}$ attached to vertex `i : Fin n`. -/
abbrev VertexField (d : Fin n → ℤ) (i : Fin n) : Type :=
  GaloisField 2 (d i).toNat

/-- The composite finite field $\mathbb{F}_{2^{\mathrm{lcm}(d_i, d_j)}}$ attached to a pair
of vertices `i, j : Fin n`. -/
abbrev EdgeField (d : Fin n → ℤ) (i j : Fin n) : Type :=
  GaloisField 2 (Nat.lcm (d i).toNat (d j).toNat)

/-- Multiplicity of `EdgeField d i j` in the bimodule $M_{i,j}$ for the opposite orientation
$i \to j \iff (B_0)_{j,i} > 0$. -/
def speciesMult (B₀ : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (i j : Fin n) : ℕ :=
  (B₀ j i).toNat / ((d i).toNat / Nat.gcd (d i).toNat (d j).toNat)

/-- Positivity of `(d i).toNat` when `d` is a skew-symmetrizer for `B₀`. -/
theorem speciesDeg_pos {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (i : Fin n) : 0 < (d i).toNat := by
  have hi := hB₀.pos i; omega

/-- Positivity of `Nat.lcm (d i).toNat (d j).toNat` when `d` is a skew-symmetrizer for `B₀`. -/
theorem speciesLcm_pos {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (i j : Fin n) :
    0 < Nat.lcm (d i).toNat (d j).toNat :=
  Nat.lcm_pos (speciesDeg_pos hB₀ i) (speciesDeg_pos hB₀ j)

/-- The $\mathbb{F}_2$-dimension of `VertexField d i` equals `(d i).toNat`. -/
theorem finrank_vertexField {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (i : Fin n) :
    Module.finrank (ZMod 2) (VertexField d i) = (d i).toNat :=
  GaloisField.finrank 2 (speciesDeg_pos hB₀ i).ne'

/-- The $\mathbb{F}_2$-dimension of `EdgeField d i j` equals
`Nat.lcm (d i).toNat (d j).toNat`. -/
theorem finrank_edgeField {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (i j : Fin n) :
    Module.finrank (ZMod 2) (EdgeField d i j) = Nat.lcm (d i).toNat (d j).toNat :=
  GaloisField.finrank 2 (speciesLcm_pos hB₀ i j).ne'

/-- Product identity relating `speciesMult B₀ d i j`, the relative degree
`(d i).toNat / Nat.gcd (d i).toNat (d j).toNat`, and `(B₀ j i).toNat`. -/
theorem speciesMult_mul_div_gcd {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (i j : Fin n) :
    speciesMult B₀ d i j * ((d i).toNat / Nat.gcd (d i).toNat (d j).toNat) = (B₀ j i).toNat := by
  unfold speciesMult
  by_cases hpos : 0 < B₀ j i
  · have hskew : d j * B₀ j i = d i * (-B₀ i j) := by
      have h := hB₀.mul_apply j i; linarith
    have hdi : 0 < d i := hB₀.pos i
    have hdj : 0 < d j := hB₀.pos j
    have hneg : 0 < -B₀ i j := by nlinarith
    have hnat : (d j).toNat * (B₀ j i).toNat = (d i).toNat * (-B₀ i j).toNat := by
      zify
      rw [Int.toNat_of_nonneg hdj.le, Int.toNat_of_nonneg hpos.le,
        Int.toNat_of_nonneg hdi.le, Int.toNat_of_nonneg hneg.le]
      exact hskew
    set g := Nat.gcd (d i).toNat (d j).toNat
    have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (speciesDeg_pos hB₀ i)
    have hgi : g ∣ (d i).toNat := Nat.gcd_dvd_left _ _
    have hgj : g ∣ (d j).toNat := Nat.gcd_dvd_right _ _
    have hcop : Nat.Coprime ((d i).toNat / g) ((d j).toNat / g) :=
      Nat.coprime_div_gcd_div_gcd hg
    have hmul : ((d j).toNat / g) * (B₀ j i).toNat = ((d i).toNat / g) * (-B₀ i j).toNat := by
      have h1 : g * (((d j).toNat / g) * (B₀ j i).toNat) =
          g * (((d i).toNat / g) * (-B₀ i j).toNat) := by
        rw [← mul_assoc, Nat.mul_div_cancel' hgj, ← mul_assoc, Nat.mul_div_cancel' hgi, hnat]
      exact Nat.eq_of_mul_eq_mul_left hg h1
    have hdvd : ((d i).toNat / g) ∣ (B₀ j i).toNat := by
      have h2 : ((d i).toNat / g) ∣ ((d j).toNat / g) * (B₀ j i).toNat :=
        ⟨(-B₀ i j).toNat, hmul⟩
      exact hcop.dvd_of_dvd_mul_left h2
    exact Nat.div_mul_cancel hdvd
  · have h0 : (B₀ j i).toNat = 0 := Int.toNat_of_nonpos (not_lt.mp hpos)
    simp [h0]

/-- `speciesMult B₀ d i j` vanishes whenever `B₀ j i ≤ 0`. -/
theorem speciesMult_eq_zero_of_nonpos {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    {i j : Fin n} (h : B₀ j i ≤ 0) : speciesMult B₀ d i j = 0 := by
  simp [speciesMult, Int.toNat_of_nonpos h]

/-- `speciesMult B₀ d i j` is positive if and only if `0 < B₀ j i`. -/
theorem speciesMult_pos_iff {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (i j : Fin n) :
    0 < speciesMult B₀ d i j ↔ 0 < B₀ j i := by
  constructor
  · intro h
    by_contra hle
    have := speciesMult_eq_zero_of_nonpos (d := d) (not_lt.mp hle)
    omega
  · intro hpos
    have hmul := speciesMult_mul_div_gcd hB₀ i j
    have htoNat : 0 < (B₀ j i).toNat := by omega
    by_contra h0
    have hz : speciesMult B₀ d i j = 0 := by omega
    rw [hz, zero_mul] at hmul
    omega

/-- Chosen $\mathbb{F}_2$-algebra embedding `VertexField d i →ₐ[ZMod 2] EdgeField d i j`. -/
noncomputable def edgeEmbSrc {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (i j : Fin n) :
    VertexField d i →ₐ[ZMod 2] EdgeField d i j :=
  (FiniteField.nonempty_algHom_of_finrank_dvd (K := VertexField d i) (L := EdgeField d i j)
    (F := ZMod 2) (by
      rw [finrank_vertexField hB₀ i, finrank_edgeField hB₀ i j]
      exact Nat.dvd_lcm_left _ _)).some

/-- Chosen $\mathbb{F}_2$-algebra embedding `VertexField d j →ₐ[ZMod 2] EdgeField d i j`. -/
noncomputable def edgeEmbTgt {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (i j : Fin n) :
    VertexField d j →ₐ[ZMod 2] EdgeField d i j :=
  (FiniteField.nonempty_algHom_of_finrank_dvd (K := VertexField d j) (L := EdgeField d i j)
    (F := ZMod 2) (by
      rw [finrank_vertexField hB₀ j, finrank_edgeField hB₀ i j]
      exact Nat.dvd_lcm_right _ _)).some

end SpeciesFields

section BilinAct

variable {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}

/-- A balanced bimodule action map `EdgeField d i j → V → W`, linear over `VertexField d j` on
the left and `VertexField d i`-balanced in the middle. -/
structure BilinAct (hB₀ : B₀.IsSkewSymmetrizer d) (i j : Fin n)
    (V W : Type) [AddCommGroup V] [Module (VertexField d i) V]
    [AddCommGroup W] [Module (VertexField d j) W] where
  /-- Underlying function `EdgeField d i j → V → W`. -/
  toFun : EdgeField d i j → V → W
  /-- Additivity in the `EdgeField` argument. -/
  map_add_left' : ∀ x y v, toFun (x + y) v = toFun x v + toFun y v
  /-- Additivity in the vector argument. -/
  map_add_right' : ∀ x v w, toFun x (v + w) = toFun x v + toFun x w
  /-- Left `VertexField d j`-linearity via `edgeEmbTgt`. -/
  map_smul_tgt' : ∀ (a : VertexField d j) x v,
    toFun (edgeEmbTgt hB₀ i j a * x) v = a • toFun x v
  /-- Middle `VertexField d i`-balance via `edgeEmbSrc`. -/
  map_smul_src' : ∀ (b : VertexField d i) x v,
    toFun (x * edgeEmbSrc hB₀ i j b) v = toFun x (b • v)

namespace BilinAct

variable {hB₀ : B₀.IsSkewSymmetrizer d} {i j : Fin n}
variable {V W : Type} [AddCommGroup V] [Module (VertexField d i) V]
variable [AddCommGroup W] [Module (VertexField d j) W]

/-- Coercion of a `BilinAct` to its underlying map `EdgeField d i j → V → W`. -/
instance instCoeFun : CoeFun (BilinAct hB₀ i j V W) (fun _ ↦ EdgeField d i j → V → W) :=
  ⟨BilinAct.toFun⟩

/-- Extensionality for `BilinAct`: two balanced bimodule maps agree if their values agree
everywhere. -/
@[ext]
theorem ext {f g : BilinAct hB₀ i j V W} (h : ∀ x v, f x v = g x v) : f = g := by
  cases f; cases g; congr; funext x v; exact h x v

/-- A `BilinAct` map is additive in its `EdgeField` argument. -/
@[simp] theorem map_add_left (f : BilinAct hB₀ i j V W) (x y : EdgeField d i j) (v : V) :
    f (x + y) v = f x v + f y v := f.map_add_left' x y v

/-- A `BilinAct` map is additive in its vector argument. -/
@[simp] theorem map_add_right (f : BilinAct hB₀ i j V W) (x : EdgeField d i j) (v w : V) :
    f x (v + w) = f x v + f x w := f.map_add_right' x v w

/-- Left `VertexField d j`-linearity of a `BilinAct` map via `edgeEmbTgt`. -/
@[simp] theorem map_smul_tgt (f : BilinAct hB₀ i j V W) (a : VertexField d j)
    (x : EdgeField d i j) (v : V) :
    f (edgeEmbTgt hB₀ i j a * x) v = a • f x v := f.map_smul_tgt' a x v

/-- Middle `VertexField d i`-balance of a `BilinAct` map via `edgeEmbSrc`. -/
@[simp] theorem map_smul_src (f : BilinAct hB₀ i j V W) (b : VertexField d i)
    (x : EdgeField d i j) (v : V) :
    f (x * edgeEmbSrc hB₀ i j b) v = f x (b • v) := f.map_smul_src' b x v

/-- Evaluating a `BilinAct` map at `0 : EdgeField d i j` gives `0`. -/
@[simp] theorem map_zero_left (f : BilinAct hB₀ i j V W) (v : V) : f 0 v = 0 := by
  have h := f.map_add_left 0 0 v
  rw [zero_add] at h
  exact (add_left_cancel (a := f 0 v) (by rw [← h, add_zero])).symm

/-- Evaluating a `BilinAct` map at `0 : V` gives `0`. -/
@[simp] theorem map_zero_right (f : BilinAct hB₀ i j V W) (x : EdgeField d i j) : f x 0 = 0 := by
  have h := f.map_add_right x 0 0
  rw [zero_add] at h
  exact (add_left_cancel (a := f x 0) (by rw [← h, add_zero])).symm

/-- A `BilinAct` map preserves negation in its `EdgeField` argument. -/
@[simp] theorem map_neg_left (f : BilinAct hB₀ i j V W) (x : EdgeField d i j) (v : V) :
    f (-x) v = -f x v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← f.map_add_left, neg_add_cancel, f.map_zero_left]

/-- A `BilinAct` map preserves negation in its vector argument. -/
@[simp] theorem map_neg_right (f : BilinAct hB₀ i j V W) (x : EdgeField d i j) (v : V) :
    f x (-v) = -f x v := by
  apply eq_neg_of_add_eq_zero_left
  rw [← f.map_add_right, neg_add_cancel, f.map_zero_right]

/-- A `BilinAct` map preserves subtraction in its vector argument. -/
@[simp] theorem map_sub_right (f : BilinAct hB₀ i j V W) (x : EdgeField d i j) (v w : V) :
    f x (v - w) = f x v - f x w := by
  rw [sub_eq_add_neg, f.map_add_right, f.map_neg_right, sub_eq_add_neg]

/-- A `BilinAct` map commutes with finite sums in its vector argument. -/
theorem map_sum_right {ι : Type*} (f : BilinAct hB₀ i j V W) (x : EdgeField d i j)
    (s : Finset ι) (g : ι → V) :
    f x (∑ t ∈ s, g t) = ∑ t ∈ s, f x (g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, f.map_add_right, ih, Finset.sum_insert ha]

/-- Zero balanced bimodule action map on `BilinAct hB₀ i j V W`. -/
instance instZero : Zero (BilinAct hB₀ i j V W) where
  zero := ⟨fun _ _ ↦ 0, by simp, by simp, by simp, by simp⟩

/-- Pointwise addition of balanced bimodule action maps. -/
instance instAdd : Add (BilinAct hB₀ i j V W) where
  add f g :=
    ⟨fun x v ↦ f x v + g x v,
     fun x y v ↦ by simp only [map_add_left]; abel,
     fun x v w ↦ by simp only [map_add_right]; abel,
     fun a x v ↦ by simp only [map_smul_tgt, smul_add],
     fun b x v ↦ by simp only [map_smul_src]⟩

/-- Pointwise negation of a balanced bimodule action map. -/
instance instNeg : Neg (BilinAct hB₀ i j V W) where
  neg f :=
    ⟨fun x v ↦ -f x v,
     fun x y v ↦ by simp only [map_add_left, neg_add],
     fun x v w ↦ by simp only [map_add_right, neg_add],
     fun a x v ↦ by simp only [map_smul_tgt, smul_neg],
     fun b x v ↦ by simp only [map_smul_src]⟩

/-- Pointwise subtraction of balanced bimodule action maps. -/
instance instSub : Sub (BilinAct hB₀ i j V W) where
  sub f g := f + (-g)

/-- Evaluation of `0 : BilinAct hB₀ i j V W`. -/
@[simp] theorem zero_apply (x : EdgeField d i j) (v : V) :
    (0 : BilinAct hB₀ i j V W) x v = 0 := rfl

/-- Evaluation of the sum `f + g` in `BilinAct hB₀ i j V W`. -/
@[simp] theorem add_apply (f g : BilinAct hB₀ i j V W) (x : EdgeField d i j) (v : V) :
    (f + g) x v = f x v + g x v := rfl

/-- Evaluation of the negation `-f` in `BilinAct hB₀ i j V W`. -/
@[simp] theorem neg_apply (f : BilinAct hB₀ i j V W) (x : EdgeField d i j) (v : V) :
    (-f) x v = -f x v := rfl

/-- Evaluation of the difference `f - g` in `BilinAct hB₀ i j V W`. -/
@[simp] theorem sub_apply (f g : BilinAct hB₀ i j V W) (x : EdgeField d i j) (v : V) :
    (f - g) x v = f x v - g x v := by
  change f x v + (-g x v) = f x v - g x v
  rw [sub_eq_add_neg]

/-- Additive commutative group structure on `BilinAct hB₀ i j V W`. -/
instance instAddCommGroup : AddCommGroup (BilinAct hB₀ i j V W) where
  add_assoc f g h := by ext x v; exact add_assoc _ _ _
  zero_add f := by ext x v; exact zero_add _
  add_zero f := by ext x v; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by ext x v; exact neg_add_cancel _
  add_comm f g := by ext x v; exact add_comm _ _
  sub_eq_add_neg _ _ := rfl

/-- Post-composition with a `VertexField d j`-linear map `g : W →ₗ W'`. -/
def compLeft {W' : Type} [AddCommGroup W'] [Module (VertexField d j) W']
    (g : W →ₗ[VertexField d j] W') (f : BilinAct hB₀ i j V W) :
    BilinAct hB₀ i j V W' where
  toFun x v := g (f x v)
  map_add_left' x y v := by rw [f.map_add_left, map_add]
  map_add_right' x v w := by rw [f.map_add_right, map_add]
  map_smul_tgt' a x v := by rw [f.map_smul_tgt, map_smul]
  map_smul_src' b x v := by rw [f.map_smul_src]

/-- Pre-composition with a `VertexField d i`-linear map `g : V' →ₗ V`. -/
def compRight {V' : Type} [AddCommGroup V'] [Module (VertexField d i) V']
    (f : BilinAct hB₀ i j V W) (g : V' →ₗ[VertexField d i] V) :
    BilinAct hB₀ i j V' W where
  toFun x v := f x (g v)
  map_add_left' x y v := by rw [f.map_add_left]
  map_add_right' x v w := by rw [map_add, f.map_add_right]
  map_smul_tgt' a x v := by rw [f.map_smul_tgt]
  map_smul_src' b x v := by rw [map_smul, f.map_smul_src]

/-- Evaluation of post-composition `BilinAct.compLeft`. -/
@[simp] theorem compLeft_apply {W' : Type} [AddCommGroup W'] [Module (VertexField d j) W']
    (g : W →ₗ[VertexField d j] W') (f : BilinAct hB₀ i j V W) (x : EdgeField d i j) (v : V) :
    f.compLeft g x v = g (f x v) := rfl

/-- Evaluation of pre-composition `BilinAct.compRight`. -/
@[simp] theorem compRight_apply {V' : Type} [AddCommGroup V'] [Module (VertexField d i) V']
    (f : BilinAct hB₀ i j V W) (g : V' →ₗ[VertexField d i] V) (x : EdgeField d i j) (v : V') :
    f.compRight g x v = f x (g v) := rfl

section ZMod2Module

variable [Module (ZMod 2) W] [IsScalarTower (ZMod 2) (VertexField d j) W]

/-- Pointwise `ZMod 2`-scalar multiplication on `BilinAct hB₀ i j V W`. -/
instance instSMul : SMul (ZMod 2) (BilinAct hB₀ i j V W) where
  smul c f :=
    ⟨fun x v ↦ c • f x v,
     fun x y v ↦ by simp only [map_add_left, smul_add],
     fun x v w ↦ by simp only [map_add_right, smul_add],
     fun a x v ↦ by
       simp only [map_smul_tgt]
       rw [← algebraMap_smul (VertexField d j) c (a • f x v),
         ← algebraMap_smul (VertexField d j) c (f x v),
         smul_smul, smul_smul, mul_comm],
     fun b x v ↦ by simp only [map_smul_src]⟩

/-- Evaluation of `ZMod 2`-scalar multiplication on `BilinAct hB₀ i j V W`. -/
@[simp] theorem smul_apply (c : ZMod 2) (f : BilinAct hB₀ i j V W) (x : EdgeField d i j) (v : V) :
    (c • f) x v = c • f x v := rfl

/-- `ZMod 2`-module structure on `BilinAct hB₀ i j V W`. -/
instance instModule : Module (ZMod 2) (BilinAct hB₀ i j V W) where
  one_smul f := by ext x v; exact one_smul _ _
  mul_smul c₁ c₂ f := by ext x v; exact mul_smul _ _ _
  smul_zero c := by ext x v; exact smul_zero _
  smul_add c f g := by ext x v; exact smul_add _ _ _
  add_smul c₁ c₂ f := by ext x v; exact add_smul _ _ _
  zero_smul f := by ext x v; exact zero_smul _ _

/-- Dimension formula for `BilinAct hB₀ i j V W` over `ZMod 2`. -/
theorem finrank_bilinAct [Module.Finite (VertexField d i) V]
    [Module.Finite (VertexField d j) W] :
    Module.finrank (ZMod 2) (BilinAct hB₀ i j V W) =
      Module.finrank (VertexField d i) V *
        ((d i).toNat / Nat.gcd (d i).toNat (d j).toNat) *
        ((d j).toNat * Module.finrank (VertexField d j) W) := by
  let _ : Algebra (VertexField d j) (EdgeField d i j) := (edgeEmbTgt hB₀ i j).toAlgebra
  have htower : IsScalarTower (ZMod 2) (VertexField d j) (EdgeField d i j) :=
    IsScalarTower.of_algebraMap_eq' (edgeEmbTgt hB₀ i j).comp_algebraMap.symm
  have hfinEdge : Module.Finite (VertexField d j) (EdgeField d i j) :=
    Module.Finite.of_restrictScalars_finite (ZMod 2) _ _
  have hfinW2 : Module.Finite (ZMod 2) W := Module.Finite.trans (VertexField d j) W
  set bV := Module.finBasis (VertexField d i) V
  let e : BilinAct hB₀ i j V W ≃ₗ[ZMod 2]
      (Fin (Module.finrank (VertexField d i) V) → (EdgeField d i j →ₗ[VertexField d j] W)) :=
    { toFun := fun f s ↦
        { toFun := fun x ↦ f x (bV s)
          map_add' := fun x y ↦ f.map_add_left x y (bV s)
          map_smul' := fun a x ↦ by
            change f (edgeEmbTgt hB₀ i j a * x) (bV s) = a • f x (bV s)
            exact f.map_smul_tgt a x (bV s) }
      map_add' := fun f g ↦ by ext s x; rfl
      map_smul' := fun c f ↦ by ext s x; rfl
      invFun := fun g ↦
        { toFun := fun x v ↦ ∑ s, g s (x * edgeEmbSrc hB₀ i j (bV.repr v s))
          map_add_left' := fun x y v ↦ by
            simp only [add_mul, map_add, Finset.sum_add_distrib]
          map_add_right' := fun x v w ↦ by
            simp only [map_add, Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul_tgt' := fun a x v ↦ by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [mul_assoc]
            exact (g s).map_smul a (x * edgeEmbSrc hB₀ i j (bV.repr v s))
          map_smul_src' := fun b x v ↦ by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc,
              mul_comm (edgeEmbSrc hB₀ i j b)] }
      left_inv := fun f ↦ by
        ext x v
        change ∑ s, f (x * edgeEmbSrc hB₀ i j (bV.repr v s)) (bV s) = f x v
        simp_rw [f.map_smul_src]
        rw [← f.map_sum_right, bV.sum_repr]
      right_inv := fun g ↦ by
        ext s x
        change ∑ t, g t (x * edgeEmbSrc hB₀ i j (bV.repr (bV s) t)) = g s x
        rw [Finset.sum_eq_single s]
        · simp
        · intro t _ hts
          simp [Module.Basis.repr_self, hts.symm]
        · intro hs; exact absurd (Finset.mem_univ s) hs }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]
  have hlin : Module.finrank (ZMod 2) (EdgeField d i j →ₗ[VertexField d j] W) =
      Module.finrank (ZMod 2) (VertexField d j) *
        Module.finrank (VertexField d j) (EdgeField d i j →ₗ[VertexField d j] W) := by
    rw [Module.finrank_mul_finrank (ZMod 2) (VertexField d j)
      (EdgeField d i j →ₗ[VertexField d j] W)]
  have hhom : Module.finrank (VertexField d j) (EdgeField d i j →ₗ[VertexField d j] W) =
      Module.finrank (VertexField d j) (EdgeField d i j) *
        Module.finrank (VertexField d j) W :=
    Module.finrank_linearMap (VertexField d j) (VertexField d j) (EdgeField d i j) W
  have hedge : Module.finrank (VertexField d j) (EdgeField d i j) =
      (d i).toNat / Nat.gcd (d i).toNat (d j).toNat := by
    have hmul := Module.finrank_mul_finrank (ZMod 2) (VertexField d j) (EdgeField d i j)
    rw [finrank_vertexField hB₀ j, finrank_edgeField hB₀ i j] at hmul
    have hlcm : (d j).toNat * ((d i).toNat / Nat.gcd (d i).toNat (d j).toNat) =
        Nat.lcm (d i).toNat (d j).toNat := by
      have hgcd := Nat.gcd_mul_lcm (d i).toNat (d j).toNat
      have hg : 0 < Nat.gcd (d i).toNat (d j).toNat :=
        Nat.gcd_pos_of_pos_left _ (speciesDeg_pos hB₀ i)
      have hgi : Nat.gcd (d i).toNat (d j).toNat ∣ (d i).toNat := Nat.gcd_dvd_left _ _
      have h1 : Nat.gcd (d i).toNat (d j).toNat *
          ((d j).toNat * ((d i).toNat / Nat.gcd (d i).toNat (d j).toNat)) =
          Nat.gcd (d i).toNat (d j).toNat * Nat.lcm (d i).toNat (d j).toNat := by
        calc
          Nat.gcd (d i).toNat (d j).toNat *
              ((d j).toNat * ((d i).toNat / Nat.gcd (d i).toNat (d j).toNat))
            = (d j).toNat * (Nat.gcd (d i).toNat (d j).toNat *
                ((d i).toNat / Nat.gcd (d i).toNat (d j).toNat)) := by ring
          _ = (d j).toNat * (d i).toNat := by rw [Nat.mul_div_cancel' hgi]
          _ = (d i).toNat * (d j).toNat := mul_comm _ _
          _ = Nat.gcd (d i).toNat (d j).toNat * Nat.lcm (d i).toNat (d j).toNat := hgcd.symm
      exact Nat.eq_of_mul_eq_mul_left hg h1
    exact Nat.eq_of_mul_eq_mul_left (speciesDeg_pos hB₀ j) (hmul.trans hlcm.symm)
  rw [hlin, hhom, hedge, finrank_vertexField hB₀ j]
  ring

end ZMod2Module

end BilinAct

end BilinAct

section Representations

variable {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}

/-- A finite-dimensional representation of the acyclic $\mathbb{F}_2$-species of `(B₀, d)`
with opposite orientation $i \to j \iff (B_0)_{j,i} > 0$. -/
structure SpeciesRep (hB₀ : B₀.IsSkewSymmetrizer d) where
  /-- Vector space over `VertexField d i` at vertex `i`. -/
  space : Fin n → Type
  /-- Additive group structure at each vertex. -/
  [addCommGroup : ∀ i, AddCommGroup (space i)]
  /-- `VertexField d i`-module structure at each vertex. -/
  [module : ∀ i, Module (VertexField d i) (space i)]
  /-- `ZMod 2`-module structure at each vertex. -/
  [modZ2 : ∀ i, Module (ZMod 2) (space i)]
  /-- Scalar compatibility between `ZMod 2` and `VertexField d i`. -/
  [tower : ∀ i, IsScalarTower (ZMod 2) (VertexField d i) (space i)]
  /-- Finite-dimensionality over `VertexField d i` at each vertex. -/
  [finite : ∀ i, Module.Finite (VertexField d i) (space i)]
  /-- Bimodule action maps along arrows $i \to j$. -/
  act : ∀ i j, Fin (speciesMult B₀ d i j) → BilinAct hB₀ i j (space i) (space j)

attribute [instance] SpeciesRep.addCommGroup SpeciesRep.module SpeciesRep.modZ2
  SpeciesRep.tower SpeciesRep.finite

namespace SpeciesRep

variable {hB₀ : B₀.IsSkewSymmetrizer d}

/-- Dimension vector of a species representation, with `i`-th entry $\dim_{F_i} V_i$. -/
noncomputable def dimVec (V : SpeciesRep hB₀) : Fin n → ℤ :=
  fun i ↦ (Module.finrank (VertexField d i) (V.space i) : ℤ)

/-- Coordinate evaluation of the dimension vector `V.dimVec` at vertex `i`. -/
theorem dimVec_apply (V : SpeciesRep hB₀) (i : Fin n) :
    V.dimVec i = (Module.finrank (VertexField d i) (V.space i) : ℤ) := rfl

/-- Total $\mathbb{F}_2$-dimension of a species representation. -/
noncomputable def totalDim (V : SpeciesRep hB₀) : ℕ :=
  ∑ i : Fin n, Module.finrank (ZMod 2) (V.space i)

/-- Definitional unfolding of `SpeciesRep.totalDim`. -/
theorem totalDim_def (V : SpeciesRep hB₀) :
    V.totalDim = ∑ i : Fin n, Module.finrank (ZMod 2) (V.space i) := rfl

/-- The $\mathbb{F}_2$-dimension of `V.space i` equals `(d i).toNat` times its
`VertexField d i`-dimension. -/
theorem finrank_zmod_space (V : SpeciesRep hB₀) (i : Fin n) :
    Module.finrank (ZMod 2) (V.space i) =
      (d i).toNat * Module.finrank (VertexField d i) (V.space i) := by
  rw [← Module.finrank_mul_finrank (ZMod 2) (VertexField d i) (V.space i),
    finrank_vertexField hB₀ i]

/-- A species representation has total $\mathbb{F}_2$-dimension zero if and only if every vertex
space is subsingleton. -/
theorem totalDim_eq_zero_iff (V : SpeciesRep hB₀) :
    V.totalDim = 0 ↔ ∀ i, Subsingleton (V.space i) := by
  rw [totalDim, Finset.sum_eq_zero_iff]
  constructor
  · intro h i
    have h0 := h i (Finset.mem_univ i)
    rw [finrank_zmod_space] at h0
    have hfi : Module.finrank (VertexField d i) (V.space i) = 0 := by
      rcases mul_eq_zero.mp h0 with hdi | hvi
      · exact absurd hdi (speciesDeg_pos hB₀ i).ne'
      · exact hvi
    exact Module.finrank_zero_iff.mp hfi
  · intro h i _
    have := h i
    rw [finrank_zmod_space, Module.finrank_zero_of_subsingleton, mul_zero]

/-- The opposite Euler bilinear form $E^{\mathrm{op}}(u, v) = E(v, u)$ matching
$\dim_{\mathbb{F}_2} \mathrm{Hom}(V, W) - \dim_{\mathbb{F}_2} \mathrm{Ext}^1(V, W)$. -/
def eulerOp (B₀ : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (u v : Fin n → ℤ) : ℤ :=
  (∑ i : Fin n, d i * u i * v i) -
    ∑ i : Fin n, ∑ j : Fin n, d j * (B₀ j i)⁺ * u i * v j

/-- Definitional unfolding of `SpeciesRep.eulerOp`. -/
theorem eulerOp_def (B₀ : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (u v : Fin n → ℤ) :
    eulerOp B₀ d u v =
      (∑ i : Fin n, d i * u i * v i) -
        ∑ i : Fin n, ∑ j : Fin n, d j * (B₀ j i)⁺ * u i * v j := rfl

/-- Degree-0 cochain space $C^0(V, W) = \prod_i \mathrm{Hom}_{F_i}(V_i, W_i)$. -/
abbrev Cochain0 (V W : SpeciesRep hB₀) : Type :=
  ∀ i : Fin n, V.space i →ₗ[VertexField d i] W.space i

/-- Degree-1 cochain space $C^1(V, W) = \prod_{i, j, r} \mathrm{BilinAct}(V_i, W_j)$. -/
abbrev Cochain1 (V W : SpeciesRep hB₀) : Type :=
  ∀ i j : Fin n, Fin (speciesMult B₀ d i j) → BilinAct hB₀ i j (V.space i) (W.space j)

/-- Explicit coboundary map $\delta_{V, W} : C^0(V, W) \to C^1(V, W)$. -/
def coboundary (V W : SpeciesRep hB₀) : Cochain0 V W →ₗ[ZMod 2] Cochain1 V W where
  toFun f i j r := (V.act i j r).compLeft (f j) - (W.act i j r).compRight (f i)
  map_add' f g := by
    ext i j r x v
    simp only [Pi.add_apply, BilinAct.sub_apply, BilinAct.compLeft_apply, BilinAct.compRight_apply,
      LinearMap.add_apply, BilinAct.map_add_right, BilinAct.add_apply]
    abel
  map_smul' c f := by
    ext i j r x v
    simp only [Pi.smul_apply, BilinAct.sub_apply, BilinAct.compLeft_apply, BilinAct.compRight_apply,
      LinearMap.smul_apply, RingHom.id_apply, BilinAct.smul_apply, smul_sub]
    have hc : W.act i j r x (c • f i v) = c • W.act i j r x (f i v) := by
      rw [← algebraMap_smul (VertexField d i) c, ← BilinAct.map_smul_src,
        AlgHom.commutes (edgeEmbSrc hB₀ i j), ← AlgHom.commutes (edgeEmbTgt hB₀ i j),
        mul_comm, BilinAct.map_smul_tgt, algebraMap_smul]
    rw [hc]

/-- Coordinate formula for `SpeciesRep.coboundary`. -/
theorem coboundary_apply (V W : SpeciesRep hB₀) (f : Cochain0 V W) (i j : Fin n)
    (r : Fin (speciesMult B₀ d i j)) :
    coboundary V W f i j r = (V.act i j r).compLeft (f j) - (W.act i j r).compRight (f i) := rfl

/-- Morphisms of species representations: $\mathrm{Hom}(V, W) = \ker(\delta_{V, W})$. -/
abbrev RepHom (V W : SpeciesRep hB₀) : Type :=
  LinearMap.ker (coboundary V W)

/-- First extension space: $\mathrm{Ext}^1(V, W) = \mathrm{coker}(\delta_{V, W})$. -/
abbrev RepExt1 (V W : SpeciesRep hB₀) : Type :=
  Cochain1 V W ⧸ LinearMap.range (coboundary V W)

/-- Every vertex space `V.space i` of a species representation is finite-dimensional over
`ZMod 2`. -/
theorem finite_zmod_space (V : SpeciesRep hB₀) (i : Fin n) :
    Module.Finite (ZMod 2) (V.space i) :=
  Module.Finite.trans (VertexField d i) (V.space i)

/-- Every balanced bimodule action space `BilinAct hB₀ i j (V.space i) (W.space j)` is
finite-dimensional over `ZMod 2`. -/
theorem finite_zmod_bilinAct (V W : SpeciesRep hB₀) (i j : Fin n) :
    Module.Finite (ZMod 2) (BilinAct hB₀ i j (V.space i) (W.space j)) := by
  by_cases hV : Module.finrank (VertexField d i) (V.space i) = 0
  · have : Subsingleton (V.space i) := Module.finrank_zero_iff.mp hV
    have : Subsingleton (BilinAct hB₀ i j (V.space i) (W.space j)) :=
      ⟨fun f g ↦ by ext x v; rw [Subsingleton.elim v 0]; simp⟩
    infer_instance
  · by_cases hW : Module.finrank (VertexField d j) (W.space j) = 0
    · have : Subsingleton (W.space j) := Module.finrank_zero_iff.mp hW
      have : Subsingleton (BilinAct hB₀ i j (V.space i) (W.space j)) :=
        ⟨fun f g ↦ by ext x v; exact Subsingleton.elim _ _⟩
      infer_instance
    · refine Module.finite_of_finrank_pos ?_
      rw [BilinAct.finrank_bilinAct]
      have hg : 0 < (d i).toNat / Nat.gcd (d i).toNat (d j).toNat :=
        Nat.div_pos (Nat.le_of_dvd (speciesDeg_pos hB₀ i) (Nat.gcd_dvd_left _ _))
          (Nat.gcd_pos_of_pos_left _ (speciesDeg_pos hB₀ i))
      have hpos : 0 < (d j).toNat := speciesDeg_pos hB₀ j
      positivity

/-- Scoped `Module.Finite (ZMod 2)` instance on the degree-0 cochain space `Cochain0 V W`. -/
public scoped instance instFiniteZModCochain0 (V W : SpeciesRep hB₀) :
    Module.Finite (ZMod 2) (Cochain0 V W) := by
  have : ∀ i, Module.Finite (ZMod 2) (V.space i →ₗ[VertexField d i] W.space i) := fun i ↦
    Module.Finite.trans (VertexField d i) _
  infer_instance

/-- Scoped `Module.Finite (ZMod 2)` instance on the degree-1 cochain space `Cochain1 V W`. -/
public scoped instance instFiniteZModCochain1 (V W : SpeciesRep hB₀) :
    Module.Finite (ZMod 2) (Cochain1 V W) := by
  have : ∀ i j, Module.Finite (ZMod 2) (BilinAct hB₀ i j (V.space i) (W.space j)) :=
    finite_zmod_bilinAct V W
  infer_instance

/-- Scoped `Module.Finite (ZMod 2)` instance on the morphism space `RepHom V W`. -/
public scoped instance instFiniteZModRepHom (V W : SpeciesRep hB₀) :
    Module.Finite (ZMod 2) (RepHom V W) :=
  inferInstance

/-- Scoped `Module.Finite (ZMod 2)` instance on the extension space `RepExt1 V W`. -/
public scoped instance instFiniteZModRepExt1 (V W : SpeciesRep hB₀) :
    Module.Finite (ZMod 2) (RepExt1 V W) :=
  inferInstance

/-- Exact $\mathbb{F}_2$-dimension formula for the degree-0 cochain space `Cochain0 V W`. -/
theorem finrank_cochain0 (V W : SpeciesRep hB₀) :
    Module.finrank (ZMod 2) (Cochain0 V W) =
      ∑ i : Fin n, (d i).toNat * Module.finrank (VertexField d i) (V.space i) *
        Module.finrank (VertexField d i) (W.space i) := by
  have hfin : ∀ i, Module.Finite (ZMod 2) (V.space i →ₗ[VertexField d i] W.space i) := fun i ↦
    Module.Finite.trans (VertexField d i) _
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Module.finrank_mul_finrank (ZMod 2) (VertexField d i)
      (V.space i →ₗ[VertexField d i] W.space i),
    finrank_vertexField hB₀ i, Module.finrank_linearMap, mul_assoc]

/-- Exact $\mathbb{F}_2$-dimension formula for the degree-1 cochain space `Cochain1 V W`. -/
theorem finrank_cochain1 (V W : SpeciesRep hB₀) :
    Module.finrank (ZMod 2) (Cochain1 V W) =
      ∑ i : Fin n, ∑ j : Fin n,
        (d j).toNat * (B₀ j i).toNat * Module.finrank (VertexField d i) (V.space i) *
          Module.finrank (VertexField d j) (W.space j) := by
  have hfinB : ∀ i j, Module.Finite (ZMod 2) (BilinAct hB₀ i j (V.space i) (W.space j)) :=
    finite_zmod_bilinAct V W
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Module.finrank_pi_fintype]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, BilinAct.finrank_bilinAct]
  have hmult := speciesMult_mul_div_gcd hB₀ i j
  calc
    speciesMult B₀ d i j *
        (Module.finrank (VertexField d i) (V.space i) *
          ((d i).toNat / Nat.gcd (d i).toNat (d j).toNat) *
          ((d j).toNat * Module.finrank (VertexField d j) (W.space j)))
      = (d j).toNat *
          (speciesMult B₀ d i j * ((d i).toNat / Nat.gcd (d i).toNat (d j).toNat)) *
          Module.finrank (VertexField d i) (V.space i) *
          Module.finrank (VertexField d j) (W.space j) := by ring
    _ = (d j).toNat * (B₀ j i).toNat * Module.finrank (VertexField d i) (V.space i) *
          Module.finrank (VertexField d j) (W.space j) := by rw [hmult]

/-- The fundamental Euler-form identity:
$\dim_{\mathbb{F}_2} \mathrm{Hom}(V, W) - \dim_{\mathbb{F}_2} \mathrm{Ext}^1(V, W)
  = E^{\mathrm{op}}(\underline{\dim}\, V, \underline{\dim}\, W)$. -/
theorem finrank_hom_sub_finrank_ext1 (V W : SpeciesRep hB₀) :
    (Module.finrank (ZMod 2) (RepHom V W) : ℤ) -
        (Module.finrank (ZMod 2) (RepExt1 V W) : ℤ) =
      eulerOp B₀ d V.dimVec W.dimVec := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (coboundary V W)
  have hq := Submodule.finrank_quotient_add_finrank (LinearMap.range (coboundary V W))
  have hdiff : (Module.finrank (ZMod 2) (RepHom V W) : ℤ) -
      (Module.finrank (ZMod 2) (RepExt1 V W) : ℤ) =
      (Module.finrank (ZMod 2) (Cochain0 V W) : ℤ) -
        (Module.finrank (ZMod 2) (Cochain1 V W) : ℤ) := by
    zify at hrn hq
    linarith
  rw [hdiff, finrank_cochain0, finrank_cochain1, eulerOp]
  push_cast
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Int.toNat_of_nonneg (hB₀.pos i).le, dimVec, dimVec]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Int.toNat_of_nonneg (hB₀.pos j).le, dimVec, dimVec, posPart_def]
    congr 2
    by_cases h : 0 ≤ B₀ j i
    · rw [Int.toNat_of_nonneg h, max_eq_left h]
    · rw [Int.toNat_of_nonpos (le_of_not_ge h), max_eq_right (le_of_not_ge h)]
      rfl

section Witnesses

/-- Nontrivial witness for `BilinAct` on the rank-$2$ type-$A_2$ species (`Fin 2`, `d = (1, 1)`):
there exists a nonzero balanced bimodule action map along the arrow `0 → 1`. -/
theorem exists_nontrivial_bilinAct :
    ∃ (B₀ : Matrix (Fin 2) (Fin 2) ℤ) (hB₀ : B₀.IsSkewSymmetrizer (fun _ ↦ 1)),
      0 < speciesMult B₀ (fun _ ↦ 1) 0 1 ∧
      ∃ φ : BilinAct hB₀ 0 1 (VertexField (fun _ : Fin 2 ↦ (1 : ℤ)) 0)
          (VertexField (fun _ : Fin 2 ↦ (1 : ℤ)) 1),
        φ ≠ 0 := by
  let d : Fin 2 → ℤ := fun _ ↦ 1
  let B₀ : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then -1 else 0
  have hB₀ : B₀.IsSkewSymmetrizer d :=
    ⟨fun _ ↦ by norm_num [d], fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [B₀, d]⟩
  have hmult : 0 < speciesMult B₀ d 0 1 := by
    rw [speciesMult_pos_iff hB₀ 0 1]
    simp [B₀]
  have hfin : Module.finrank (ZMod 2)
      (BilinAct hB₀ 0 1 (VertexField d 0) (VertexField d 1)) = 1 := by
    rw [BilinAct.finrank_bilinAct]
    simp [d, Module.finrank_self]
  have hfinPos : 0 < Module.finrank (ZMod 2)
      (BilinAct hB₀ 0 1 (VertexField d 0) (VertexField d 1)) := by
    omega
  have : Module.Finite (ZMod 2) (BilinAct hB₀ 0 1 (VertexField d 0) (VertexField d 1)) :=
    Module.finite_of_finrank_pos hfinPos
  have hnt : Nontrivial (BilinAct hB₀ 0 1 (VertexField d 0) (VertexField d 1)) :=
    (Module.finrank_pos_iff (R := ZMod 2)).mp hfinPos
  obtain ⟨φ, hφ⟩ := exists_ne (0 : BilinAct hB₀ 0 1 (VertexField d 0) (VertexField d 1))
  exact ⟨B₀, hB₀, hmult, φ, hφ⟩

/-- Nontrivial witness for `SpeciesRep` on the rank-$2$ type-$A_2$ species (`Fin 2`, `d = (1, 1)`):
exhibits a nonzero representation `V` (with nonzero dimension vector and total dimension `2`)
alongside a zero-dimensional representation `Z` (with `Z.dimVec = 0` and `Z.totalDim = 0`). -/
theorem exists_nontrivial_speciesRep_contrast_zero :
    ∃ (B₀ : Matrix (Fin 2) (Fin 2) ℤ) (hB₀ : B₀.IsSkewSymmetrizer (fun _ ↦ 1))
      (V Z : SpeciesRep hB₀),
      V.dimVec = (fun _ ↦ 1) ∧ V.dimVec ≠ 0 ∧ V.totalDim = 2 ∧
      Z.dimVec = 0 ∧ Z.totalDim = 0 := by
  let d : Fin 2 → ℤ := fun _ ↦ 1
  let B₀ : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else if i = 0 ∧ j = 1 then -1 else 0
  have hB₀ : B₀.IsSkewSymmetrizer d :=
    ⟨fun _ ↦ by norm_num [d], fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [B₀, d]⟩
  let V : SpeciesRep hB₀ :=
    { space := fun i ↦ VertexField d i
      act := fun _ _ _ ↦ 0 }
  let Z : SpeciesRep hB₀ :=
    { space := fun i ↦ Fin 0 → VertexField d i
      act := fun _ _ _ ↦ 0 }
  have hVdim : V.dimVec = (fun _ ↦ 1) := by
    funext i
    simp [V, dimVec_apply, Module.finrank_self]
  have hVne : V.dimVec ≠ 0 := by
    intro h0
    have h := congr_fun h0 0
    rw [hVdim] at h
    norm_num at h
  have hVtot : V.totalDim = 2 := by
    rw [totalDim_def]
    simp [V, finrank_vertexField hB₀, d]
  have hZdim : Z.dimVec = 0 := by
    funext i
    change (Module.finrank (VertexField d i) (Fin 0 → VertexField d i) : ℤ) = 0
    simp
  have hZtot : Z.totalDim = 0 := by
    rw [totalDim_eq_zero_iff]
    intro i
    change Subsingleton (Fin 0 → VertexField d i)
    infer_instance
  exact ⟨B₀, hB₀, V, Z, hVdim, hVne, hVtot, hZdim, hZtot⟩

end Witnesses

end SpeciesRep

end Representations

end TauCeti

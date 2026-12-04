module

public import PaperLib.Algebra.ClusterScattering.SpeciesKrullSchmidt

/-!
# Projective and Simple Representations of an Acyclic Species

This module constructs the indecomposable projective representations `projRep hB₀ hacyc v`
and establishes basic properties of the simple representations `simpleRep hB₀ v` for an
acyclic $d$-skew-symmetrizable integer matrix $B_0$.

## Main declarations

- `TauCeti.SpeciesRep.EdgeSrc`, `TauCeti.SpeciesRep.edgeSrcDim`,
  `TauCeti.SpeciesRep.edgeSrcBasis`, `TauCeti.SpeciesRep.ExtSpace`,
  `TauCeti.SpeciesRep.ExtSpace.stepAct`, `TauCeti.SpeciesRep.ExtSpace.lift`: explicit bimodule
  extension step avoiding tensor-product diamond issues, with universal lifting property.
- `TauCeti.SpeciesRep.SpeciesPath`, `TauCeti.SpeciesRep.SpeciesPath.finite_of_acyclic`,
  `TauCeti.SpeciesRep.PathSpace`: directed paths in the opposite-oriented species, finiteness
  under `IsAcyclicDiagram B₀`, and iterated path extension spaces.
- `TauCeti.SpeciesRep.projRep`, `TauCeti.SpeciesRep.projGen`, `TauCeti.SpeciesRep.projLift`,
  `TauCeti.SpeciesRep.homProjEquiv`, `TauCeti.SpeciesRep.ext1_projRep_subsingleton`,
  `TauCeti.SpeciesRep.eulerOp_projRep`, `TauCeti.SpeciesRep.finrank_end_projRep`: projective
  representations $P_v$, Yoneda equivalence $\mathrm{Hom}(P_v, W) \simeq W_v$, projectivity,
  Euler pairing, and endomorphism dimension $d_v$.
- `TauCeti.SpeciesRep.radProj`, `TauCeti.SpeciesRep.radProjQuotIsoSimple`,
  `TauCeti.SpeciesRep.radProj_is_directSummand_of_succ`: radical subrepresentation
  $\mathrm{rad}(P_v)$ with $P_v / \mathrm{rad}(P_v) \cong S_v$ and direct-summand
  decomposition over projectives $P_u$ with $(B_0)_{u, v} > 0$.
- `TauCeti.SpeciesRep.finrank_end_simpleRep`, `TauCeti.SpeciesRep.isIndec_simpleRep`,
  `TauCeti.SpeciesRep.ext1_simpleRep_self_subsingleton`: endomorphism dimension,
  indecomposability, and self-rigidity of simple representations `simpleRep hB₀ v`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace TauCeti

namespace SpeciesRep

variable {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
variable {hB₀ : B₀.IsSkewSymmetrizer d}

/-! ### Explicit Bimodule Extension Step `ExtSpace` -/

section BimodStep

/-- Wrapper around `EdgeField d u w` carrying only the `VertexField d u`-module structure via
`edgeEmbSrc`, preventing scalar-action diamonds when `u = w`. -/
structure EdgeSrc (hB₀ : B₀.IsSkewSymmetrizer d) (u w : Fin n) where
  /-- Underlying element of `EdgeField d u w`. -/
  val : EdgeField d u w

namespace EdgeSrc

/-- Extensionality for `EdgeSrc`: two elements coincide iff their underlying field values agree. -/
@[ext]
theorem ext {u w : Fin n} {x y : EdgeSrc hB₀ u w} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

/-- Additive commutative group structure on `EdgeSrc hB₀ u w`, inherited from `EdgeField d u w`. -/
instance instAddCommGroup (hB₀ : B₀.IsSkewSymmetrizer d) (u w : Fin n) :
    AddCommGroup (EdgeSrc hB₀ u w) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.val)
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _)

/-- `VertexField d u`-module structure on `EdgeSrc hB₀ u w` via `edgeEmbSrc`. -/
instance instModule (hB₀ : B₀.IsSkewSymmetrizer d) (u w : Fin n) :
    Module (VertexField d u) (EdgeSrc hB₀ u w) where
  smul c x := ⟨edgeEmbSrc hB₀ u w c * x.val⟩
  one_smul x := ext (by change edgeEmbSrc hB₀ u w 1 * x.val = x.val; simp)
  mul_smul a b x := ext (by
    change edgeEmbSrc hB₀ u w (a * b) * x.val =
      edgeEmbSrc hB₀ u w a * (edgeEmbSrc hB₀ u w b * x.val)
    simp [mul_assoc])
  smul_zero a := ext (by change edgeEmbSrc hB₀ u w a * 0 = 0; simp)
  smul_add a x y := ext (mul_add (edgeEmbSrc hB₀ u w a) x.val y.val)
  add_smul a b x := ext (by
    change edgeEmbSrc hB₀ u w (a + b) * x.val =
      edgeEmbSrc hB₀ u w a * x.val + edgeEmbSrc hB₀ u w b * x.val
    simp [add_mul])
  zero_smul x := ext (by change edgeEmbSrc hB₀ u w 0 * x.val = 0; simp)

/-- Finiteness of `EdgeSrc hB₀ u w`, transferred from `EdgeField d u w`. -/
instance instFinite (hB₀ : B₀.IsSkewSymmetrizer d) (u w : Fin n) :
    Finite (EdgeSrc hB₀ u w) :=
  Finite.of_equiv (EdgeField d u w) ⟨EdgeSrc.mk, EdgeSrc.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Finite-dimensionality of `EdgeSrc hB₀ u w` over `VertexField d u`. -/
instance instModuleFinite (hB₀ : B₀.IsSkewSymmetrizer d) (u w : Fin n) :
    Module.Finite (VertexField d u) (EdgeSrc hB₀ u w) :=
  Module.Finite.of_finite

/-- Left multiplication by `edgeEmbTgt a` as a `VertexField d u`-linear map on `EdgeSrc`. -/
def mulTgtLin (hB₀ : B₀.IsSkewSymmetrizer d) (u w : Fin n) (a : VertexField d w) :
    EdgeSrc hB₀ u w →ₗ[VertexField d u] EdgeSrc hB₀ u w where
  toFun x := ⟨edgeEmbTgt hB₀ u w a * x.val⟩
  map_add' x y := ext (mul_add _ _ _)
  map_smul' c x := ext (by
    change edgeEmbTgt hB₀ u w a * (edgeEmbSrc hB₀ u w c * x.val) =
      edgeEmbSrc hB₀ u w c * (edgeEmbTgt hB₀ u w a * x.val)
    ring)

private theorem sum_val {u w : Fin n} {ι : Type*} (S : Finset ι) (g : ι → EdgeSrc hB₀ u w) :
    (∑ s ∈ S, g s).val = ∑ s ∈ S, (g s).val := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert r S hr ih =>
    rw [Finset.sum_insert hr, Finset.sum_insert hr]; exact congr_arg ((g r).val + ·) ih

end EdgeSrc

/-- Dimension of `EdgeField d u w` over `VertexField d u`. -/
abbrev edgeSrcDim (hB₀ : B₀.IsSkewSymmetrizer d) (u w : Fin n) : ℕ :=
  Module.finrank (VertexField d u) (EdgeSrc hB₀ u w)

/-- Chosen `VertexField d u`-basis of `EdgeSrc hB₀ u w`. -/
def edgeSrcBasis (hB₀ : B₀.IsSkewSymmetrizer d) (u w : Fin n) :
    Module.Basis (Fin (edgeSrcDim hB₀ u w)) (VertexField d u) (EdgeSrc hB₀ u w) :=
  Module.finBasis (VertexField d u) (EdgeSrc hB₀ u w)

/-- Explicit realization of `EdgeField d u w ⊗_{VertexField d u} U` as a `VertexField d w`-vector
space using coordinates in `edgeSrcBasis hB₀ u w`. -/
structure ExtSpace (hB₀ : B₀.IsSkewSymmetrizer d) (u w : Fin n) (U : Type) where
  /-- Coordinate tuple along `edgeSrcBasis hB₀ u w`. -/
  toFun : Fin (edgeSrcDim hB₀ u w) → U

namespace ExtSpace

variable {u w : Fin n} {U : Type}

/-- Extensionality for `ExtSpace`: two elements agree iff all basis coordinates agree. -/
@[ext]
theorem ext {f g : ExtSpace hB₀ u w U} (h : ∀ s, f.toFun s = g.toFun s) : f = g := by
  cases f; cases g; congr; funext s; exact h s

/-- Coordinatewise additive commutative group structure on `ExtSpace hB₀ u w U`. -/
instance instAddCommGroup [AddCommGroup U] : AddCommGroup (ExtSpace hB₀ u w U) where
  add f g := ⟨fun s ↦ f.toFun s + g.toFun s⟩
  zero := ⟨fun _ ↦ 0⟩
  neg f := ⟨fun s ↦ -f.toFun s⟩
  sub f g := ⟨fun s ↦ f.toFun s - g.toFun s⟩
  nsmul n f := ⟨fun s ↦ n • f.toFun s⟩
  zsmul z f := ⟨fun s ↦ z • f.toFun s⟩
  nsmul_zero _ := ext fun _ ↦ zero_nsmul _
  nsmul_succ _ _ := ext fun _ ↦ succ_nsmul _ _
  zsmul_zero' _ := ext fun _ ↦ zero_zsmul _
  zsmul_succ' n f := ext fun s ↦ SubNegMonoid.zsmul_succ' n (f.toFun s)
  zsmul_neg' n f := ext fun s ↦ SubNegMonoid.zsmul_neg' n (f.toFun s)
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _

/-- Coordinatewise evaluation of `0 : ExtSpace hB₀ u w U`. -/
@[simp] theorem zero_toFun [AddCommGroup U] (s : Fin (edgeSrcDim hB₀ u w)) :
    (0 : ExtSpace hB₀ u w U).toFun s = 0 := rfl

/-- Coordinatewise evaluation of addition in `ExtSpace hB₀ u w U`. -/
@[simp] theorem add_toFun [AddCommGroup U] (f g : ExtSpace hB₀ u w U)
    (s : Fin (edgeSrcDim hB₀ u w)) :
    (f + g).toFun s = f.toFun s + g.toFun s := rfl

/-- Coordinatewise evaluation of a finite sum in `ExtSpace hB₀ u w U`. -/
theorem sum_toFun [AddCommGroup U] {ι : Type*} (S : Finset ι)
    (f : ι → ExtSpace hB₀ u w U) (s : Fin (edgeSrcDim hB₀ u w)) :
    (∑ t ∈ S, f t).toFun s = ∑ t ∈ S, (f t).toFun s := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => simp [Finset.sum_insert ha, ih]

private theorem finsupp_sum_apply {α β ι : Type*} [AddCommMonoid β] (S : Finset ι)
    (f : ι → α →₀ β) (a : α) : (∑ i ∈ S, f i) a = ∑ i ∈ S, f i a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert r S hr _ => simp [Finset.sum_insert hr]

/-- Structure constant matrix entry for left multiplication by `edgeEmbTgt a` in `edgeSrcBasis`. -/
def tgtCoeff (hB₀ : B₀.IsSkewSymmetrizer d) (u w : Fin n) (a : VertexField d w)
    (t s : Fin (edgeSrcDim hB₀ u w)) : VertexField d u :=
  (edgeSrcBasis hB₀ u w).repr (EdgeSrc.mulTgtLin hB₀ u w a (edgeSrcBasis hB₀ u w t)) s

/-- The structure constant matrix of `1 : VertexField d w` is the identity matrix. -/
theorem tgtCoeff_one (t s : Fin (edgeSrcDim hB₀ u w)) :
    tgtCoeff hB₀ u w 1 t s = if t = s then 1 else 0 := by
  have h1 : EdgeSrc.mulTgtLin hB₀ u w 1 (edgeSrcBasis hB₀ u w t) =
      edgeSrcBasis hB₀ u w t := by
    ext; change edgeEmbTgt hB₀ u w 1 * (edgeSrcBasis hB₀ u w t).val = _; simp
  simp only [tgtCoeff, h1, Module.Basis.repr_self, Finsupp.single_apply]

/-- Multiplicativity of the structure constant matrix `tgtCoeff` under `VertexField d w`
multiplication. -/
theorem tgtCoeff_mul (a₁ a₂ : VertexField d w) (t s : Fin (edgeSrcDim hB₀ u w)) :
    tgtCoeff hB₀ u w (a₁ * a₂) t s =
      ∑ r : Fin (edgeSrcDim hB₀ u w),
        tgtCoeff hB₀ u w a₁ r s * tgtCoeff hB₀ u w a₂ t r := by
  let b := edgeSrcBasis hB₀ u w
  have hmul : EdgeSrc.mulTgtLin hB₀ u w (a₁ * a₂) (b t) =
      EdgeSrc.mulTgtLin hB₀ u w a₁ (EdgeSrc.mulTgtLin hB₀ u w a₂ (b t)) := by
    ext
    change edgeEmbTgt hB₀ u w (a₁ * a₂) * (b t).val =
      edgeEmbTgt hB₀ u w a₁ * (edgeEmbTgt hB₀ u w a₂ * (b t).val)
    simp [mul_assoc]
  have hrep : EdgeSrc.mulTgtLin hB₀ u w a₂ (b t) =
      ∑ r : Fin (edgeSrcDim hB₀ u w), (tgtCoeff hB₀ u w a₂ t r) • b r := (b.sum_repr _).symm
  have hmap := congr_arg (EdgeSrc.mulTgtLin hB₀ u w a₁) hrep
  rw [map_sum] at hmap
  have hfinal := congr_arg (fun z ↦ b.repr z s) (hmul.trans hmap)
  rw [map_sum, finsupp_sum_apply] at hfinal
  refine hfinal.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]; rfl

/-- `VertexField d w`-module structure on `ExtSpace hB₀ u w U` via `tgtCoeff`. -/
instance instModule [AddCommGroup U] [Module (VertexField d u) U] :
    Module (VertexField d w) (ExtSpace hB₀ u w U) where
  smul a f := ⟨fun s ↦ ∑ t, tgtCoeff hB₀ u w a t s • f.toFun t⟩
  one_smul f := ext fun s ↦ by
    change ∑ t, tgtCoeff hB₀ u w 1 t s • f.toFun t = f.toFun s
    rw [Finset.sum_eq_single s]
    · simp [tgtCoeff_one]
    · intro t _ hts; simp [tgtCoeff_one, hts]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  mul_smul a₁ a₂ f := ext fun s ↦ by
    change ∑ t, tgtCoeff hB₀ u w (a₁ * a₂) t s • f.toFun t =
      ∑ r, tgtCoeff hB₀ u w a₁ r s • (∑ t, tgtCoeff hB₀ u w a₂ t r • f.toFun t)
    simp_rw [tgtCoeff_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  smul_zero a := ext fun s ↦ by change ∑ t, tgtCoeff hB₀ u w a t s • (0 : U) = 0; simp
  smul_add a f g := ext fun s ↦ by
    change ∑ t, tgtCoeff hB₀ u w a t s • (f.toFun t + g.toFun t) =
      (∑ t, tgtCoeff hB₀ u w a t s • f.toFun t) + (∑ t, tgtCoeff hB₀ u w a t s • g.toFun t)
    simp [smul_add, Finset.sum_add_distrib]
  add_smul a₁ a₂ f := ext fun s ↦ by
    change ∑ t, tgtCoeff hB₀ u w (a₁ + a₂) t s • f.toFun t =
      (∑ t, tgtCoeff hB₀ u w a₁ t s • f.toFun t) + (∑ t, tgtCoeff hB₀ u w a₂ t s • f.toFun t)
    have hadd : ∀ t, tgtCoeff hB₀ u w (a₁ + a₂) t s =
        tgtCoeff hB₀ u w a₁ t s + tgtCoeff hB₀ u w a₂ t s := fun t ↦ by
      have h1 : EdgeSrc.mulTgtLin hB₀ u w (a₁ + a₂) (edgeSrcBasis hB₀ u w t) =
          EdgeSrc.mulTgtLin hB₀ u w a₁ (edgeSrcBasis hB₀ u w t) +
            EdgeSrc.mulTgtLin hB₀ u w a₂ (edgeSrcBasis hB₀ u w t) := by
        ext
        change edgeEmbTgt hB₀ u w (a₁ + a₂) * (edgeSrcBasis hB₀ u w t).val =
          edgeEmbTgt hB₀ u w a₁ * (edgeSrcBasis hB₀ u w t).val +
            edgeEmbTgt hB₀ u w a₂ * (edgeSrcBasis hB₀ u w t).val
        simp [add_mul]
      simp only [tgtCoeff, h1, map_add, Finsupp.add_apply]
    simp_rw [hadd, add_smul, Finset.sum_add_distrib]
  zero_smul f := ext fun s ↦ by
    change ∑ t, tgtCoeff hB₀ u w 0 t s • f.toFun t = 0
    have h0 : ∀ t, tgtCoeff hB₀ u w 0 t s = 0 := fun t ↦ by
      have h1 : EdgeSrc.mulTgtLin hB₀ u w 0 (edgeSrcBasis hB₀ u w t) = 0 := by
        ext; change edgeEmbTgt hB₀ u w 0 * (edgeSrcBasis hB₀ u w t).val = 0; simp
      simp [tgtCoeff, h1]
    simp [h0]

/-- `ZMod 2`-module structure on `ExtSpace hB₀ u w U` obtained by restriction of scalars from
`VertexField d w`. -/
instance instModuleZMod2 [AddCommGroup U] [Module (VertexField d u) U] :
    Module (ZMod 2) (ExtSpace hB₀ u w U) :=
  Module.compHom (ExtSpace hB₀ u w U) (algebraMap (ZMod 2) (VertexField d w))

/-- Scalar tower compatibility `ZMod 2 → VertexField d w → ExtSpace hB₀ u w U`. -/
instance instIsScalarTowerZMod2 [AddCommGroup U] [Module (VertexField d u) U] :
    IsScalarTower (ZMod 2) (VertexField d w) (ExtSpace hB₀ u w U) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Finiteness of `ExtSpace hB₀ u w U` when `U` is finite. -/
instance instFinite [Finite U] : Finite (ExtSpace hB₀ u w U) :=
  Finite.of_equiv (Fin (edgeSrcDim hB₀ u w) → U)
    ⟨ExtSpace.mk, ExtSpace.toFun, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Finite-dimensionality of `ExtSpace hB₀ u w U` over `VertexField d w` when `U` is
finite-dimensional over `VertexField d u`. -/
instance instModuleFinite [AddCommGroup U] [Module (VertexField d u) U]
    [Module.Finite (VertexField d u) U] :
    Module.Finite (VertexField d w) (ExtSpace hB₀ u w U) := by
  have : Finite U := Module.finite_of_finite (VertexField d u)
  exact Module.Finite.of_finite

/-- Canonical balanced action `EdgeField d u w → U → ExtSpace hB₀ u w U`. -/
def stepAct [AddCommGroup U] [Module (VertexField d u) U] :
    BilinAct hB₀ u w U (ExtSpace hB₀ u w U) where
  toFun x v := ⟨fun s ↦ ((edgeSrcBasis hB₀ u w).repr ⟨x⟩ s) • v⟩
  map_add_left' x y v := ext fun s ↦ by
    have h1 : (⟨x + y⟩ : EdgeSrc hB₀ u w) = ⟨x⟩ + ⟨y⟩ := rfl
    change ((edgeSrcBasis hB₀ u w).repr ⟨x + y⟩ s) • v =
      ((edgeSrcBasis hB₀ u w).repr ⟨x⟩ s) • v + ((edgeSrcBasis hB₀ u w).repr ⟨y⟩ s) • v
    rw [h1, map_add, Finsupp.add_apply, add_smul]
  map_add_right' x v₁ v₂ := ext fun s ↦ smul_add _ _ _
  map_smul_tgt' a x v := ext fun s ↦ by
    let b := edgeSrcBasis hB₀ u w
    have hx : (⟨x⟩ : EdgeSrc hB₀ u w) = ∑ t, (b.repr ⟨x⟩ t) • b t := (b.sum_repr ⟨x⟩).symm
    have hmul : (⟨edgeEmbTgt hB₀ u w a * x⟩ : EdgeSrc hB₀ u w) =
        EdgeSrc.mulTgtLin hB₀ u w a ⟨x⟩ := rfl
    have hlin := congr_arg (EdgeSrc.mulTgtLin hB₀ u w a) hx
    rw [map_sum] at hlin
    have hrep := congr_arg (fun z ↦ b.repr z s) (hmul.trans hlin)
    rw [map_sum, finsupp_sum_apply] at hrep
    change (b.repr ⟨edgeEmbTgt hB₀ u w a * x⟩ s) • v =
      ∑ t, tgtCoeff hB₀ u w a t s • ((b.repr ⟨x⟩ t) • v)
    rw [hrep, Finset.sum_smul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm, mul_smul]; rfl
  map_smul_src' c x v := ext fun s ↦ by
    have h1 : (⟨x * edgeEmbSrc hB₀ u w c⟩ : EdgeSrc hB₀ u w) = c • ⟨x⟩ := by
      ext; change x * edgeEmbSrc hB₀ u w c = edgeEmbSrc hB₀ u w c * x; exact mul_comm _ _
    change ((edgeSrcBasis hB₀ u w).repr ⟨x * edgeEmbSrc hB₀ u w c⟩ s) • v =
      ((edgeSrcBasis hB₀ u w).repr ⟨x⟩ s) • (c • v)
    rw [h1, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm, mul_smul]

/-- Basis decomposition of an element `f : ExtSpace hB₀ u w U` into a sum of elementary tensors
`stepAct (edgeSrcBasis t).val (f.toFun t)`. -/
theorem decomp [AddCommGroup U] [Module (VertexField d u) U] (f : ExtSpace hB₀ u w U) :
    f = ∑ t : Fin (edgeSrcDim hB₀ u w),
      stepAct (hB₀ := hB₀) (u := u) (w := w) (edgeSrcBasis hB₀ u w t).val (f.toFun t) := by
  ext s
  rw [sum_toFun, Finset.sum_eq_single s]
  · change f.toFun s = ((edgeSrcBasis hB₀ u w).repr (edgeSrcBasis hB₀ u w s) s) • f.toFun s; simp
  · intro t _ hts
    change ((edgeSrcBasis hB₀ u w).repr (edgeSrcBasis hB₀ u w t) s) • f.toFun t = 0
    simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm hts)]
  · intro hs; exact absurd (Finset.mem_univ s) hs

private theorem bilinAct_sum_left [AddCommGroup U] [Module (VertexField d u) U]
    {W : Type} [AddCommGroup W] [Module (VertexField d w) W]
    (φ : BilinAct hB₀ u w U W) {ι : Type*} (S : Finset ι)
    (g : ι → EdgeField d u w) (v : U) :
    ∑ s ∈ S, φ (g s) v = φ (∑ s ∈ S, g s) v := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert r S hr ih => simp [Finset.sum_insert hr, ih]

/-- Universal `VertexField d w`-linear lift of a balanced map `φ : BilinAct hB₀ u w U W`. -/
def lift [AddCommGroup U] [Module (VertexField d u) U]
    {W : Type} [AddCommGroup W] [Module (VertexField d w) W]
    (φ : BilinAct hB₀ u w U W) : ExtSpace hB₀ u w U →ₗ[VertexField d w] W where
  toFun f := ∑ t : Fin (edgeSrcDim hB₀ u w), φ (edgeSrcBasis hB₀ u w t).val (f.toFun t)
  map_add' f g := by simp only [add_toFun, BilinAct.map_add_right, Finset.sum_add_distrib]
  map_smul' a f := by
    let b := edgeSrcBasis hB₀ u w
    change ∑ s, φ (b s).val (∑ t, tgtCoeff hB₀ u w a t s • f.toFun t) =
      a • ∑ t, φ (b t).val (f.toFun t)
    simp_rw [BilinAct.map_sum_right, ← BilinAct.map_smul_src]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [bilinAct_sum_left]
    have hlin : ∑ s : Fin (edgeSrcDim hB₀ u w),
        (b s).val * edgeEmbSrc hB₀ u w (tgtCoeff hB₀ u w a t s) =
        edgeEmbTgt hB₀ u w a * (b t).val := by
      have hval := congr_arg EdgeSrc.val (b.sum_repr (EdgeSrc.mulTgtLin hB₀ u w a (b t)))
      rw [EdgeSrc.sum_val] at hval
      exact (Finset.sum_congr rfl fun s _ ↦ mul_comm _ _).trans hval
    rw [hlin, BilinAct.map_smul_tgt]

/-- Universal property of `ExtSpace.lift`: precomposing with `stepAct` recovers `φ`. -/
theorem lift_stepAct [AddCommGroup U] [Module (VertexField d u) U]
    {W : Type} [AddCommGroup W] [Module (VertexField d w) W]
    (φ : BilinAct hB₀ u w U W) (x : EdgeField d u w) (v : U) :
    lift φ (stepAct (hB₀ := hB₀) (u := u) (w := w) x v) = φ x v := by
  let b := edgeSrcBasis hB₀ u w
  change ∑ t, φ (b t).val ((b.repr ⟨x⟩ t) • v) = φ x v
  simp_rw [← BilinAct.map_smul_src]
  rw [bilinAct_sum_left]
  congr 1
  have hrep := congr_arg EdgeSrc.val (b.sum_repr ⟨x⟩)
  rw [EdgeSrc.sum_val] at hrep
  exact (Finset.sum_congr rfl fun t _ ↦ mul_comm _ _).trans hrep

/-- Uniqueness of the universal linear lift `ExtSpace.lift φ`. -/
theorem lift_unique [AddCommGroup U] [Module (VertexField d u) U]
    {W : Type} [AddCommGroup W] [Module (VertexField d w) W]
    (ψ : ExtSpace hB₀ u w U →ₗ[VertexField d w] W) (φ : BilinAct hB₀ u w U W)
    (h : ∀ x v, ψ (stepAct (hB₀ := hB₀) (u := u) (w := w) x v) = φ x v) :
    ψ = lift φ := by
  ext f
  conv_lhs => rw [decomp f]
  rw [map_sum]
  exact Finset.sum_congr rfl fun t _ ↦ h (edgeSrcBasis hB₀ u w t).val (f.toFun t)

end ExtSpace

end BimodStep

/-! ### Directed Paths and Indecomposable Projective Representations -/

section Projectives

/-- Directed paths in the opposite-oriented species starting at `v` and ending at `w`. -/
inductive SpeciesPath (B₀ : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (v : Fin n) :
    Fin n → Type where
  | nil : SpeciesPath B₀ d v v
  | cons {u w : Fin n} (r : Fin (speciesMult B₀ d u w)) (p : SpeciesPath B₀ d v u) :
      SpeciesPath B₀ d v w

namespace SpeciesPath

/-- Length (number of arrows) of a directed species path. -/
def length {v : Fin n} : ∀ {u : Fin n}, SpeciesPath B₀ d v u → ℕ
  | _, .nil => 0
  | _, .cons _ p => p.length + 1

/-- Vertex visited at step `k` along a species path. -/
def vertexAt {v : Fin n} :
    ∀ {u : Fin n} (p : SpeciesPath B₀ d v u), Fin (p.length + 1) → Fin n
  | _, .nil, _ => v
  | w, .cons _ p, k =>
    if hk : k.1 = p.length + 1 then w
    else vertexAt p ⟨k.1, by have := k.2; simp [length] at this; omega⟩

/-- The last vertex visited along a directed species path `p : SpeciesPath B₀ d v u` is `u`. -/
theorem vertexAt_last {v : Fin n} :
    ∀ {u : Fin n} (p : SpeciesPath B₀ d v u),
      vertexAt p ⟨p.length, Nat.lt_succ_self _⟩ = u
  | _, .nil => rfl
  | _, .cons _ p => by simp [vertexAt, length]

/-- Along any species path, earlier vertices are reachable from later vertices in the diagram
`HasDiagramArrow B₀`. -/
theorem transGen_vertexAt_of_lt (hB₀ : B₀.IsSkewSymmetrizer d) {v : Fin n} :
    ∀ {u : Fin n} (p : SpeciesPath B₀ d v u) (k₁ k₂ : Fin (p.length + 1)),
      k₁ < k₂ → Relation.TransGen (HasDiagramArrow B₀) (vertexAt p k₂) (vertexAt p k₁)
  | _, .nil, k₁, k₂, hlt => by
    exfalso; have h1 := k₁.2; have h2 := k₂.2; simp [length] at h1 h2; omega
  | w, .cons (u := u) r p, k₁, k₂, hlt => by
    have hmult : 0 < speciesMult B₀ d u w := Nat.pos_of_ne_zero (fun h0 ↦ Fin.elim0 (h0 ▸ r))
    have harrow : HasDiagramArrow B₀ w u := (speciesMult_pos_iff hB₀ u w).mp hmult
    have hk1_lt : k₁.1 < p.length + 1 := by have h2 := k₂.2; simp [length] at h2; omega
    have hk1_ne : k₁.1 ≠ p.length + 1 := ne_of_lt hk1_lt
    by_cases hk2 : k₂.1 = p.length + 1
    · simp only [vertexAt, hk2, hk1_ne, ↓reduceDIte]
      by_cases hk1_eq : k₁.1 = p.length
      · have hlast : vertexAt p ⟨k₁.1, hk1_lt⟩ = u := by
          have : (⟨k₁.1, hk1_lt⟩ : Fin (p.length + 1)) = ⟨p.length, Nat.lt_succ_self _⟩ :=
            Fin.ext hk1_eq
          rw [this, vertexAt_last]
        rw [hlast]; exact Relation.TransGen.single harrow
      · have hlt' : (⟨k₁.1, hk1_lt⟩ : Fin (p.length + 1)) < ⟨p.length, Nat.lt_succ_self _⟩ := by
          change k₁.1 < p.length; omega
        have hprev := transGen_vertexAt_of_lt hB₀ p
          ⟨k₁.1, hk1_lt⟩ ⟨p.length, Nat.lt_succ_self _⟩ hlt'
        rw [vertexAt_last] at hprev
        exact Relation.TransGen.head harrow hprev
    · have hk2_lt : k₂.1 < p.length + 1 := by have h2 := k₂.2; simp [length] at h2; omega
      simp only [vertexAt, hk2, hk1_ne, ↓reduceDIte]
      exact transGen_vertexAt_of_lt hB₀ p ⟨k₁.1, hk1_lt⟩ ⟨k₂.1, hk2_lt⟩ hlt

/-- A positive-length species path from `v` to `u` induces a directed diagram path from `u` to
`v`. -/
theorem transGen_of_pos_length (hB₀ : B₀.IsSkewSymmetrizer d) {v u : Fin n}
    (p : SpeciesPath B₀ d v u) (hp : 0 < p.length) :
    Relation.TransGen (HasDiagramArrow B₀) u v := by
  have h0 : ∀ {w : Fin n} (q : SpeciesPath B₀ d v w), vertexAt q ⟨0, Nat.zero_lt_succ _⟩ = v := by
    intro w q
    induction q with
    | nil => rfl
    | cons _ q ih => simpa [vertexAt] using ih
  have hlt : (⟨0, Nat.zero_lt_succ _⟩ : Fin (p.length + 1)) < ⟨p.length, Nat.lt_succ_self _⟩ := hp
  have h := transGen_vertexAt_of_lt hB₀ p ⟨0, Nat.zero_lt_succ _⟩ ⟨p.length, Nat.lt_succ_self _⟩ hlt
  rwa [h0 p, vertexAt_last p] at h

/-- In an acyclic species, the only directed path from a vertex `v` to itself is `nil`. -/
theorem eq_nil_of_acyclic (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    {v : Fin n} (p : SpeciesPath B₀ d v v) : p = .nil := by
  cases p with
  | nil => rfl
  | cons r q => exact absurd (transGen_of_pos_length hB₀ (.cons r q) (Nat.succ_pos _)) (hacyc v)

/-- In an acyclic species on `Fin n`, every directed path has length strictly less than `n`. -/
theorem length_lt_of_acyclic (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    {v u : Fin n} (p : SpeciesPath B₀ d v u) : p.length < n := by
  have hinj : Function.Injective (vertexAt p) := by
    intro k₁ k₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have htr := transGen_vertexAt_of_lt hB₀ p k₁ k₂ hlt; rw [heq] at htr; exact hacyc _ htr
    · have htr := transGen_vertexAt_of_lt hB₀ p k₂ k₁ hgt; rw [heq] at htr; exact hacyc _ htr
  have hle := Fintype.card_le_of_injective (vertexAt p) hinj
  simp only [Fintype.card_fin] at hle; omega

/-- There are only finitely many directed species paths of length at most `L` from `v` to `w`. -/
theorem finite_length_le (v : Fin n) :
    ∀ (L : ℕ) (w : Fin n), Finite {p : SpeciesPath B₀ d v w // p.length ≤ L}
  | 0, w => by
    have : Subsingleton {p : SpeciesPath B₀ d v w // p.length ≤ 0} :=
      ⟨fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ ↦ by
        cases p₁ with
        | nil => cases p₂ with | nil => rfl | cons _ _ => simp [length] at hp₂
        | cons _ _ => simp [length] at hp₁⟩
    exact Finite.of_subsingleton
  | L + 1, w => by
    have ih : ∀ a : Fin n, Finite {q : SpeciesPath B₀ d v a // q.length ≤ L} :=
      finite_length_le v L
    let T := Option ((a : Fin n) × Fin (speciesMult B₀ d a w) ×
      {q : SpeciesPath B₀ d v a // q.length ≤ L})
    have hfinT : Finite T := inferInstance
    refine @Finite.of_injective _ T hfinT
      (fun x ↦ by
        rcases x with ⟨p, hp⟩
        cases p with
        | nil => exact none
        | @cons a _ r q => exact some ⟨a, r, ⟨q, by simp [length] at hp; omega⟩⟩) ?_
    rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
    cases p₁ with
    | nil => cases p₂ with | nil => rfl | cons _ _ => simp at heq
    | @cons a₁ _ r₁ q₁ =>
      cases p₂ with
      | nil => simp at heq
      | @cons a₂ _ r₂ q₂ =>
        injection heq with h1; injection h1 with ha h2; subst ha
        rw [heq_eq_eq] at h2; rcases Prod.mk.inj h2 with ⟨rfl, hq⟩
        cases Subtype.ext_iff.mp hq; rfl

/-- In an acyclic species, the type of directed paths from `v` to `u` is finite. -/
theorem finite_of_acyclic (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (v u : Fin n) : Finite (SpeciesPath B₀ d v u) := by
  have hfin := finite_length_le (B₀ := B₀) (d := d) v n u
  refine @Finite.of_injective _ _ hfin
    (fun p ↦ ⟨p, (length_lt_of_acyclic hB₀ hacyc p).le⟩) (fun _ _ h ↦ congr_arg Subtype.val h)

end SpeciesPath

/-- Vector space attached to a directed path `p : SpeciesPath B₀ d v u`. -/
def PathSpace (hB₀ : B₀.IsSkewSymmetrizer d) {v : Fin n} :
    ∀ {u : Fin n}, SpeciesPath B₀ d v u → Type
  | _, .nil => VertexField d v
  | w, .cons (u := u) _ p => ExtSpace hB₀ u w (PathSpace hB₀ p)

/-- Additive commutative group structure on `PathSpace hB₀ p`, defined recursively along `p`. -/
instance instAddCommGroupPathSpace {v : Fin n} :
    ∀ {u : Fin n} (p : SpeciesPath B₀ d v u), AddCommGroup (PathSpace hB₀ p)
  | _, .nil => (inferInstance : AddCommGroup (VertexField d v))
  | _, .cons _ p => @ExtSpace.instAddCommGroup _ _ _ hB₀ _ _ _ (instAddCommGroupPathSpace p)

/-- `VertexField d u`-module structure on `PathSpace hB₀ p`, defined recursively along `p`. -/
instance instModulePathSpace {v : Fin n} :
    ∀ {u : Fin n} (p : SpeciesPath B₀ d v u), Module (VertexField d u) (PathSpace hB₀ p)
  | _, .nil => (inferInstance : Module (VertexField d v) (VertexField d v))
  | _, .cons _ p =>
    @ExtSpace.instModule _ _ _ hB₀ _ _ _ (instAddCommGroupPathSpace p) (instModulePathSpace p)

/-- `ZMod 2`-module structure on `PathSpace hB₀ p`, defined recursively along `p`. -/
instance instModuleZMod2PathSpace {v : Fin n} :
    ∀ {u : Fin n} (p : SpeciesPath B₀ d v u), Module (ZMod 2) (PathSpace hB₀ p)
  | _, .nil => (inferInstance : Module (ZMod 2) (VertexField d v))
  | _, .cons _ p =>
    @ExtSpace.instModuleZMod2 _ _ _ hB₀ _ _ _
      (instAddCommGroupPathSpace p) (instModulePathSpace p)

/-- Scalar tower compatibility `ZMod 2 → VertexField d u → PathSpace hB₀ p`. -/
instance instIsScalarTowerPathSpace {v : Fin n} :
    ∀ {u : Fin n} (p : SpeciesPath B₀ d v u),
      IsScalarTower (ZMod 2) (VertexField d u) (PathSpace hB₀ p)
  | _, .nil => (inferInstance : IsScalarTower (ZMod 2) (VertexField d v) (VertexField d v))
  | _, .cons _ p =>
    @ExtSpace.instIsScalarTowerZMod2 _ _ _ hB₀ _ _ _
      (instAddCommGroupPathSpace p) (instModulePathSpace p)

/-- Finiteness of `PathSpace hB₀ p`, established recursively along `p`. -/
instance instFinitePathSpace {v : Fin n} :
    ∀ {u : Fin n} (p : SpeciesPath B₀ d v u), Finite (PathSpace hB₀ p)
  | _, .nil => (inferInstance : Finite (VertexField d v))
  | _, .cons _ p => @ExtSpace.instFinite _ _ _ hB₀ _ _ _ (instFinitePathSpace p)

/-- Finite-dimensionality of `PathSpace hB₀ p` over `VertexField d u`. -/
instance instModuleFinitePathSpace {v : Fin n} :
    ∀ {u : Fin n} (p : SpeciesPath B₀ d v u),
      Module.Finite (VertexField d u) (PathSpace hB₀ p)
  | _, .nil => (inferInstance : Module.Finite (VertexField d v) (VertexField d v))
  | _, .cons _ p =>
    @ExtSpace.instModuleFinite _ _ _ hB₀ _ _ _ (instAddCommGroupPathSpace p)
      (instModulePathSpace p) (instModuleFinitePathSpace p)

/-- The indecomposable projective species representation `P_v` attached to vertex `v : Fin n`. -/
def projRep (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (v : Fin n) :
    SpeciesRep hB₀ where
  space u := ∀ p : SpeciesPath B₀ d v u, PathSpace hB₀ p
  finite u := by
    have : Finite (SpeciesPath B₀ d v u) := SpeciesPath.finite_of_acyclic hB₀ hacyc v u
    exact Module.Finite.of_finite
  act i j r :=
    { toFun := fun x f q ↦ match q with
        | .nil => 0
        | .cons (u := i') r' p =>
          if h : i' = i then
            by
              subst h
              exact if r' = r then
                ExtSpace.stepAct (hB₀ := hB₀) (u := i') (w := j) x (f p)
              else 0
          else 0
      map_add_left' := fun x y f ↦ by
        funext q; cases q with
        | nil => simp
        | @cons i' _ r' p =>
          dsimp only [Pi.add_apply]
          by_cases h1 : i' = i
          · subst h1; simp only [↓reduceDIte]
            by_cases h2 : r' = r
            · simp only [h2, ↓reduceIte]; exact BilinAct.map_add_left _ _ _ _
            · simp [h2]
          · simp [h1]
      map_add_right' := fun x f g ↦ by
        funext q; cases q with
        | nil => simp
        | @cons i' _ r' p =>
          dsimp only [Pi.add_apply]
          by_cases h1 : i' = i
          · subst h1; simp only [↓reduceDIte]
            by_cases h2 : r' = r
            · simp only [h2, ↓reduceIte]; exact BilinAct.map_add_right _ _ _ _
            · simp [h2]
          · simp [h1]
      map_smul_tgt' := fun a x f ↦ by
        funext q; cases q with
        | nil => simp
        | @cons i' _ r' p =>
          dsimp only [Pi.smul_apply]
          by_cases h1 : i' = i
          · subst h1; simp only [↓reduceDIte]
            by_cases h2 : r' = r
            · simp only [h2, ↓reduceIte]; exact BilinAct.map_smul_tgt _ _ _ _
            · simp [h2]
          · simp [h1]
      map_smul_src' := fun b x f ↦ by
        funext q; cases q with
        | nil => simp
        | @cons i' _ r' p =>
          dsimp only [Pi.smul_apply]
          by_cases h1 : i' = i
          · subst h1; simp only [↓reduceDIte]
            by_cases h2 : r' = r
            · simp only [h2, ↓reduceIte]; exact BilinAct.map_smul_src _ _ _ _
            · simp [h2]
          · simp [h1] }

/-- Canonical generator $e_v \in (P_v)_v$ supported on the trivial path `nil`. -/
def projGen (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (v : Fin n) :
    (projRep hB₀ hacyc v).space v :=
  fun p ↦ @Eq.rec _ (.nil : SpeciesPath B₀ d v v) (fun q _ ↦ PathSpace hB₀ q)
    (1 : VertexField d v) p (SpeciesPath.eq_nil_of_acyclic hB₀ hacyc p).symm

/-- Recursive path evaluation `PathSpace p →ₗ[VertexField d u] W.space u` from a seed vector
`w₀ ∈ W.space v`. -/
def evalPath (W : SpeciesRep hB₀) {v : Fin n} (w₀ : W.space v) :
    ∀ {u : Fin n} (p : SpeciesPath B₀ d v u),
      PathSpace hB₀ p →ₗ[VertexField d u] W.space u
  | _, .nil => LinearMap.toSpanSingleton (VertexField d v) (W.space v) w₀
  | w, .cons (u := u) r p => ExtSpace.lift ((W.act u w r).compRight (evalPath W w₀ p))

/-- Universal morphism `P_v → W` sending `projGen v ↦ w₀`. -/
def projLift (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (v : Fin n)
    (W : SpeciesRep hB₀) (w₀ : W.space v) : RepHom (projRep hB₀ hacyc v) W := by
  classical
  have hfin : ∀ u, Finite (SpeciesPath B₀ d v u) :=
    fun u ↦ SpeciesPath.finite_of_acyclic hB₀ hacyc v u
  let ft : ∀ u, Fintype (SpeciesPath B₀ d v u) := fun u ↦ Fintype.ofFinite _
  refine RepHom.mk' (fun u ↦
    { toFun := fun f ↦
        @Finset.sum _ _ _ (@Finset.univ _ (ft u)) (fun p ↦ evalPath W w₀ p (f p))
      map_add' := fun f g ↦ by
        change @Finset.sum _ _ _ (@Finset.univ _ (ft u))
            (fun p ↦ evalPath W w₀ p (f p + g p)) =
          @Finset.sum _ _ _ (@Finset.univ _ (ft u)) (fun p ↦ evalPath W w₀ p (f p)) +
            @Finset.sum _ _ _ (@Finset.univ _ (ft u)) (fun p ↦ evalPath W w₀ p (g p))
        simp only [map_add, Finset.sum_add_distrib]
      map_smul' := fun c f ↦ by
        change @Finset.sum _ _ _ (@Finset.univ _ (ft u))
            (fun p ↦ evalPath W w₀ p (c • f p)) =
          c • @Finset.sum _ _ _ (@Finset.univ _ (ft u)) (fun p ↦ evalPath W w₀ p (f p))
        simp only [map_smul, Finset.smul_sum] }) ?_
  intro i j r x f
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [BilinAct.map_sum_right]
  let ftI := ft i
  let ftJ := ft j
  let emb : SpeciesPath B₀ d v i → SpeciesPath B₀ d v j := fun p ↦ .cons r p
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ by cases h; rfl
  let img : Finset (SpeciesPath B₀ d v j) := (@Finset.univ _ ftI).image emb
  have hzero_out : ∀ q ∈ (@Finset.univ _ ftJ), q ∉ img →
      evalPath W w₀ q ((projRep hB₀ hacyc v).act i j r x f q) = 0 := by
    intro q _ hq
    cases q with
    | nil => exact map_zero _
    | @cons i' _ r' p =>
      change evalPath W w₀ (.cons r' p) (if h : i' = i then _ else 0) = 0
      by_cases h1 : i' = i
      · subst h1; simp only [↓reduceDIte]
        by_cases h2 : r' = r
        · subst h2; exact absurd (Finset.mem_image.mpr ⟨p, @Finset.mem_univ _ ftI p, rfl⟩) hq
        · simp [h2]
      · simp [h1]
  rw [← Finset.sum_subset (Finset.subset_univ img) hzero_out,
    Finset.sum_image (fun _ _ _ _ h ↦ hemb_inj h)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  change evalPath W w₀ (.cons r p) (if h : i = i then
    if r = r then ExtSpace.stepAct (hB₀ := hB₀) (u := i) (w := j) x (f p) else 0 else 0) =
    W.act i j r x (evalPath W w₀ p (f p))
  simp only [↓reduceDIte, ↓reduceIte, evalPath]
  exact ExtSpace.lift_stepAct _ x (f p)

/-- Evaluating `projLift hB₀ hacyc v W w₀` at the canonical generator `projGen` recovers `w₀`. -/
theorem projLift_apply_gen (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (v : Fin n) (W : SpeciesRep hB₀) (w₀ : W.space v) :
    (projLift hB₀ hacyc v W w₀).apply v (projGen hB₀ hacyc v) = w₀ := by
  have hfin := SpeciesPath.finite_of_acyclic hB₀ hacyc v v
  let ftV : Fintype (SpeciesPath B₀ d v v) := Fintype.ofFinite _
  change @Finset.sum _ _ _ (@Finset.univ _ ftV)
    (fun p ↦ W.evalPath w₀ p (projGen hB₀ hacyc v p)) = w₀
  rw [Finset.sum_eq_single .nil]
  · change (1 : VertexField d v) • w₀ = w₀; exact one_smul _ _
  · intro p _ hp; exact absurd (SpeciesPath.eq_nil_of_acyclic hB₀ hacyc p) hp
  · intro h; exact absurd (@Finset.mem_univ _ ftV .nil) h

/-- **Yoneda Equivalence for Projectives**: `Hom(P_v, W) ≃ₗ[ZMod 2] W_v`. -/
def homProjEquiv (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (v : Fin n) (W : SpeciesRep hB₀) :
    RepHom (projRep hB₀ hacyc v) W ≃ₗ[ZMod 2] W.space v where
  toFun φ := φ.apply v (projGen hB₀ hacyc v)
  map_add' φ₁ φ₂ := rfl
  map_smul' c φ := rfl
  invFun w₀ := projLift hB₀ hacyc v W w₀
  left_inv φ := by
    classical
    have hfin : ∀ u, Finite (SpeciesPath B₀ d v u) :=
      fun u ↦ SpeciesPath.finite_of_acyclic hB₀ hacyc v u
    have hpt : ∀ {u : Fin n} (p : SpeciesPath B₀ d v u) (z : PathSpace hB₀ p),
        φ.apply u (Pi.single (M := fun q ↦ PathSpace hB₀ q) p z) =
          evalPath W (φ.apply v (projGen hB₀ hacyc v)) p z := by
      intro u p
      induction p with
      | nil =>
        intro z
        let z' : VertexField d v := z
        have hsingle : (Pi.single (M := fun q ↦ PathSpace hB₀ q)
              (.nil : SpeciesPath B₀ d v v) z : (projRep hB₀ hacyc v).space v) =
            z' • projGen hB₀ hacyc v := by
          funext q; have hq := SpeciesPath.eq_nil_of_acyclic hB₀ hacyc q; subst hq
          change Pi.single (M := fun q ↦ PathSpace hB₀ q)
            (.nil : SpeciesPath B₀ d v v) z .nil = z' * (1 : VertexField d v)
          rw [Pi.single_eq_same, mul_one]
        rw [hsingle, map_smul]; rfl
      | @cons a w r p ih =>
        let ψ : PathSpace hB₀ (.cons r p) →ₗ[VertexField d w] W.space w :=
          (φ.apply w).comp
            (LinearMap.single (VertexField d w) (fun q ↦ PathSpace hB₀ q) (.cons r p))
        have hψ : ψ = evalPath W (φ.apply v (projGen hB₀ hacyc v)) (.cons r p) := by
          refine ExtSpace.lift_unique ψ _ fun x z' ↦ ?_
          let v0 : (projRep hB₀ hacyc v).space a :=
            Pi.single (M := fun q ↦ PathSpace hB₀ q) p z'
          let step : PathSpace hB₀ (.cons r p) :=
            ExtSpace.stepAct (hB₀ := hB₀) (u := a) (w := w) x z'
          have hact : (Pi.single (M := fun q ↦ PathSpace hB₀ q) (.cons r p) step :
                (projRep hB₀ hacyc v).space w) =
              (projRep hB₀ hacyc v).act a w r x v0 := by
            funext q
            cases q with
            | nil =>
              change Pi.single (M := fun q ↦ PathSpace hB₀ q) (.cons r p) step .nil = 0
              exact Pi.single_eq_of_ne (by intro h; cases h) _
            | @cons a' _ r' p' =>
              change Pi.single (M := fun q ↦ PathSpace hB₀ q) (.cons r p) step (.cons r' p') =
                if h : a' = a then _ else 0
              by_cases ha : a' = a
              · subst ha; simp only [↓reduceDIte]
                by_cases hr : r' = r
                · subst hr; simp only [↓reduceIte]
                  by_cases hp : p' = p
                  · subst hp
                    exact (Pi.single_eq_same (M := fun q ↦ PathSpace hB₀ q) _ _).trans
                      (congr_arg (ExtSpace.stepAct (hB₀ := hB₀) (u := a') (w := w) x)
                        (Pi.single_eq_same (M := fun q ↦ PathSpace hB₀ q) p' z').symm)
                  · have h1 : Pi.single (M := fun q ↦ PathSpace hB₀ q) (.cons r' p) step
                        (.cons r' p') = 0 :=
                      Pi.single_eq_of_ne (by intro h; cases h; exact hp rfl) _
                    have h2 : v0 p' = 0 := Pi.single_eq_of_ne hp _
                    change Pi.single (M := fun q ↦ PathSpace hB₀ q) (.cons r' p) step
                        (.cons r' p') =
                      ExtSpace.stepAct (hB₀ := hB₀) (u := a') (w := w) x (v0 p')
                    rw [h1, h2, BilinAct.map_zero_right]; rfl
                · simp only [hr, ↓reduceIte]
                  exact Pi.single_eq_of_ne (by intro h; cases h; exact hr rfl) _
              · simp only [ha, ↓reduceDIte]
                exact Pi.single_eq_of_ne (by intro h; cases h; exact ha rfl) _
          change φ.apply w (Pi.single (M := fun q ↦ PathSpace hB₀ q) (.cons r p) step) = _
          rw [hact, φ.comm]
          exact congr_arg (W.act a w r x) (ih z')
        intro z
        exact congr_arg
          (fun L : PathSpace hB₀ (.cons r p) →ₗ[VertexField d w] W.space w ↦ L z) hψ
    ext u f
    let ftU : Fintype (SpeciesPath B₀ d v u) := Fintype.ofFinite _
    let f' : (q : SpeciesPath B₀ d v u) → PathSpace hB₀ q := f
    let sgl : SpeciesPath B₀ d v u → ((q : SpeciesPath B₀ d v u) → PathSpace hB₀ q) :=
      fun p ↦ Pi.single (M := fun q ↦ PathSpace hB₀ q) p (f' p)
    have hf : f' = @Finset.sum _ _ _ (@Finset.univ _ ftU) sgl := by
      funext q
      rw [Finset.sum_apply, Finset.sum_eq_single q]
      · exact (Pi.single_eq_same (M := fun q ↦ PathSpace hB₀ q) q (f' q)).symm
      · intro p _ hpq; exact Pi.single_eq_of_ne (Ne.symm hpq) _
      · intro hq; exact absurd (@Finset.mem_univ _ ftU q) hq
    have hφf : φ.apply u f =
        @Finset.sum _ _ _ (@Finset.univ _ ftU) (fun p ↦ φ.apply u (sgl p)) :=
      (congr_arg (φ.apply u) hf).trans (map_sum (φ.apply u) sgl _)
    change @Finset.sum _ _ _ (@Finset.univ _ ftU)
      (fun p ↦ W.evalPath (φ.apply v (projGen hB₀ hacyc v)) p (f' p)) = φ.apply u f
    rw [hφf]
    exact Finset.sum_congr rfl fun p _ ↦ (hpt p (f' p)).symm
  right_inv w₀ := projLift_apply_gen hB₀ hacyc v W w₀

/-- Projectivity: $\mathrm{Ext}^1(P_v, W) = 0$ for all `W`. -/
theorem ext1_projRep_subsingleton (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (v : Fin n) (W : SpeciesRep hB₀) :
    Subsingleton (RepExt1 (projRep hB₀ hacyc v) W) := by
  refine ⟨fun η₁ η₂ ↦ ?_⟩
  suffices h0 : ∀ η : RepExt1 (projRep hB₀ hacyc v) W, η = 0 by rw [h0 η₁, h0 η₂]
  intro η
  induction η using Submodule.Quotient.induction_on with
  | _ ξ =>
    change RepExt1.mk ξ = 0
    rw [← ShortExact.extClass_extRep ξ, ← ShortExact.splits_right_iff_extClass_eq_zero]
    let w : (extRep ξ).space v := (0, projGen hB₀ hacyc v)
    let s : RepHom (projRep hB₀ hacyc v) (extRep ξ) := projLift hB₀ hacyc v (extRep ξ) w
    refine ⟨s, ?_⟩
    apply (homProjEquiv hB₀ hacyc v (projRep hB₀ hacyc v)).injective
    change (extRepSnd ξ).apply v (s.apply v (projGen hB₀ hacyc v)) = projGen hB₀ hacyc v
    rw [projLift_apply_gen]; rfl

/-- Opposite Euler pairing with an indecomposable projective:
$E^{\mathrm{op}}(\underline{\dim}\, P_v, \underline{\dim}\, W) = d_v (\underline{\dim}\, W)_v$. -/
theorem eulerOp_projRep (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (v : Fin n) (W : SpeciesRep hB₀) :
    eulerOp B₀ d (projRep hB₀ hacyc v).dimVec W.dimVec = d v * W.dimVec v := by
  have h := finrank_hom_sub_finrank_ext1 (projRep hB₀ hacyc v) W
  have hext : Subsingleton (RepExt1 (projRep hB₀ hacyc v) W) :=
    ext1_projRep_subsingleton hB₀ hacyc v W
  have hE0 : Module.finrank (ZMod 2) (RepExt1 (projRep hB₀ hacyc v) W) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [hE0, Nat.cast_zero, sub_zero,
    (homProjEquiv hB₀ hacyc v W).finrank_eq, finrank_zmod_space] at h
  have hdv : ((d v).toNat : ℤ) = d v := Int.toNat_of_nonneg (hB₀.1 v).le
  rw [← h]; simp only [dimVec_apply, Nat.cast_mul, hdv]

/-- `(projRep v).space v ≃ₗ[VertexField d v] VertexField d v`. -/
def projRepSpaceSelfEquiv (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (v : Fin n) : (projRep hB₀ hacyc v).space v ≃ₗ[VertexField d v] VertexField d v where
  toFun f := f .nil
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun c := fun p ↦ @Eq.rec _ (.nil : SpeciesPath B₀ d v v) (fun q _ ↦ PathSpace hB₀ q)
    c p (SpeciesPath.eq_nil_of_acyclic hB₀ hacyc p).symm
  left_inv f := by
    funext p; have hp := SpeciesPath.eq_nil_of_acyclic hB₀ hacyc p; subst hp; rfl
  right_inv _ := rfl

/-- Endomorphism $\mathbb{F}_2$-dimension of `projRep v`:
$\dim_{\mathbb{F}_2} \mathrm{End}(P_v) = d_v$. -/
theorem finrank_end_projRep (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (v : Fin n) :
    Module.finrank (ZMod 2)
      (RepHom (projRep hB₀ hacyc v) (projRep hB₀ hacyc v)) = (d v).toNat := by
  rw [(homProjEquiv hB₀ hacyc v _).finrank_eq, finrank_zmod_space,
    (projRepSpaceSelfEquiv hB₀ hacyc v).finrank_eq, Module.finrank_self, mul_one]

/-- Vanishing of `(projRep v).space u` when `u ≠ v` and no directed diagram path runs from `u`
to `v`. -/
theorem projRep_space_subsingleton_of_not_transGen (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) {v u : Fin n} (hne : u ≠ v)
    (hno : ¬ Relation.TransGen (HasDiagramArrow B₀) u v) :
    Subsingleton ((projRep hB₀ hacyc v).space u) := by
  refine ⟨fun f g ↦ ?_⟩
  funext p; exfalso
  cases p with
  | nil => exact hne rfl
  | cons r q => exact hno (SpeciesPath.transGen_of_pos_length hB₀ (.cons r q) (Nat.succ_pos _))

/-- Radical subrepresentation $\mathrm{rad}(P_v) \subset P_v$, consisting of functions
vanishing on the trivial path `nil`. -/
def radProj (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀) (v : Fin n) :
    Subrep (projRep hB₀ hacyc v) where
  sub u :=
    { carrier := {f | ∀ h : u = v, f (h.symm ▸ .nil) = 0}
      add_mem' := fun {a b} ha hb h ↦ by
        change a (h.symm ▸ .nil) + b (h.symm ▸ .nil) = 0; rw [ha h, hb h, add_zero]
      zero_mem' := fun _ ↦ rfl
      smul_mem' := fun c {a} ha h ↦ by
        change c • a (h.symm ▸ .nil) = 0; rw [ha h, smul_zero] }
  closed i j r x f _ h := by subst h; rfl

/-- Membership characterization for the radical subrepresentation `radProj hB₀ hacyc v`. -/
theorem mem_radProj_iff (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (v u : Fin n) (f : (projRep hB₀ hacyc v).space u) :
    f ∈ (radProj hB₀ hacyc v).sub u ↔ ∀ h : u = v, f (h.symm ▸ .nil) = 0 :=
  Iff.rfl

/-- `P_v / rad(P_v) ≅ S_v`. -/
def radProjQuotIsoSimple (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (v : Fin n) : RepIso (radProj hB₀ hacyc v).quotRep (simpleRep hB₀ v) := by
  let g : RepHom (projRep hB₀ hacyc v) (simpleRep hB₀ v) :=
    RepHom.mk' (fun u ↦
      { toFun := fun f p ↦ by cases p with | up h => subst h; exact f .nil
        map_add' := fun f₁ f₂ ↦ by funext p; cases p with | up h => subst h; rfl
        map_smul' := fun c f ↦ by funext p; cases p with | up h => subst h; rfl })
      fun i j r x f ↦ by funext p; cases p with | up h => subst h; rfl
  have hker : ∀ u, (radProj hB₀ hacyc v).sub u ≤ LinearMap.ker (g.apply u) := by
    intro u f hf; rw [LinearMap.mem_ker]; funext p
    cases p with | up h => subst h; exact (mem_radProj_iff hB₀ hacyc u u f).mp hf rfl
  let qg : RepHom (radProj hB₀ hacyc v).quotRep (simpleRep hB₀ v) :=
    (radProj hB₀ hacyc v).liftQ g hker
  refine RepIso.ofBijective qg ?_ ?_
  · intro u x₁ x₂ hx
    induction x₁ using Submodule.Quotient.induction_on with
    | _ f₁ =>
      induction x₂ using Submodule.Quotient.induction_on with
      | _ f₂ =>
        change (Submodule.Quotient.mk f₁ :
          (projRep hB₀ hacyc v).space u ⧸ (radProj hB₀ hacyc v).sub u) =
          Submodule.Quotient.mk f₂
        rw [Submodule.Quotient.eq, mem_radProj_iff]
        intro h; subst h
        have h0 := congr_fun hx ⟨rfl⟩
        change f₁ .nil = f₂ .nil at h0
        exact sub_eq_zero.mpr h0
  · intro u y
    by_cases h : u = v
    · subst h
      refine ⟨Submodule.Quotient.mk (fun p ↦
        @Eq.rec _ (.nil : SpeciesPath B₀ d u u) (fun q _ ↦ PathSpace hB₀ q)
          (y ⟨rfl⟩) p (SpeciesPath.eq_nil_of_acyclic hB₀ hacyc p).symm), ?_⟩
      funext p; cases p with | up hp => rfl
    · refine ⟨0, ?_⟩; funext p; exact absurd p.down h

private theorem radProj_sum_val {hacyc : IsAcyclicDiagram B₀} {v w : Fin n} {κ : Type*}
    (S : Finset κ) (g : κ → (radProj hB₀ hacyc v).toRep.space w) :
    (∑ t ∈ S, g t).1 = ∑ t ∈ S, (g t).1 := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert t S ht ihS =>
    rw [Finset.sum_insert ht, Finset.sum_insert ht]; exact congr_arg ((g t).1 + ·) ihS

/-- $\mathrm{rad}(P_v)$ is a direct summand of a finite direct sum of projectives $P_u$
with $(B_0)_{u,v} > 0$. -/
theorem radProj_is_directSummand_of_succ (hB₀ : B₀.IsSkewSymmetrizer d)
    (hacyc : IsAcyclicDiagram B₀) (v : Fin n) :
    ∃ (ι : Type) (_ : Fintype ι) (u : ι → Fin n) (K : SpeciesRep hB₀),
      (∀ t : ι, 0 < B₀ (u t) v) ∧
      Nonempty (RepIso (prodRep K (radProj hB₀ hacyc v).toRep)
        (piRep (fun t : ι ↦ projRep hB₀ hacyc (u t)))) := by
  classical
  let ι := (a : Fin n) × Fin (speciesMult B₀ d v a) ×
    Fin (Module.finrank (VertexField d a) (ExtSpace hB₀ v a (VertexField d v)))
  let ftι : Fintype ι := inferInstance
  let u : ι → Fin n := fun t ↦ t.1
  let F : ι → SpeciesRep hB₀ := fun t ↦ projRep hB₀ hacyc (u t)
  let base : ∀ (a : Fin n),
      Module.Basis (Fin (Module.finrank (VertexField d a) (ExtSpace hB₀ v a (VertexField d v))))
        (VertexField d a) (ExtSpace hB₀ v a (VertexField d v)) :=
    fun a ↦ Module.finBasis (VertexField d a) (ExtSpace hB₀ v a (VertexField d v))
  let vec : ∀ t : ι, (radProj hB₀ hacyc v).toRep.space (u t) := fun ⟨a, r, s⟩ ↦
    ⟨Pi.single (M := fun q ↦ PathSpace hB₀ q) (.cons r .nil) (base a s),
      (mem_radProj_iff hB₀ hacyc v a _).mpr fun ha ↦ by
        subst ha
        exact absurd (SpeciesPath.eq_nil_of_acyclic hB₀ hacyc (.cons r .nil))
          (by intro h; cases h)⟩
  let φ : ∀ t : ι, RepHom (F t) (radProj hB₀ hacyc v).toRep :=
    fun t ↦ projLift hB₀ hacyc (u t) (radProj hB₀ hacyc v).toRep (vec t)
  let Φ : RepHom (piRep F) (radProj hB₀ hacyc v).toRep := piCoprod φ
  have hΦ_epi : Φ.IsEpi := by
    have hpt : ∀ {w : Fin n} (p : SpeciesPath B₀ d v w), 0 < p.length →
        ∀ (z : PathSpace hB₀ p),
          ∃ x : (piRep F).space w,
            (Φ.apply w x).1 = Pi.single (M := fun q ↦ PathSpace hB₀ q) p z := by
      intro w p
      induction p with
      | nil => intro hp; simp [SpeciesPath.length] at hp
      | @cons a w r p ih =>
        intro _
        cases p with
        | nil =>
          intro z
          let x : (piRep F).space w := fun t ↦
            if ht : t.1 = w then
              by
                subst ht
                exact if t.2.1 = r then
                  ((base t.1).repr z t.2.2) • projGen hB₀ hacyc t.1
                else 0
            else 0
          let term : ι → (projRep hB₀ hacyc v).space w := fun t ↦
            if ht : t.1 = w then
              by
                subst ht
                exact if t.2.1 = r then
                  (Pi.single (M := fun q ↦ PathSpace hB₀ q) (.cons r .nil)
                    ((((base t.1).repr z t.2.2) • base t.1 t.2.2) :
                      PathSpace hB₀ (.cons r .nil)) :
                      (projRep hB₀ hacyc v).space t.1)
                else 0
            else 0
          refine ⟨x, ?_⟩
          rw [piCoprod_apply, radProj_sum_val]
          have hsub : ∀ t : ι, ((φ t).apply w (x t)).1 = term t := fun ⟨a', r', s'⟩ ↦ by
            dsimp only [x, term]
            by_cases h1 : a' = w
            · subst h1; simp only [↓reduceDIte]
              by_cases h2 : r' = r
              · subst h2; simp only [↓reduceIte]
                have hsmul : ((φ ⟨a', r', s'⟩).apply a'
                    (((base a').repr z s') • projGen hB₀ hacyc a')).1 =
                    ((base a').repr z s') •
                      ((φ ⟨a', r', s'⟩).apply a' (projGen hB₀ hacyc a')).1 := by
                  rw [map_smul]; rfl
                rw [hsmul, projLift_apply_gen]
                let bval : PathSpace hB₀ (.cons r' .nil) := base a' s'
                funext q
                change ((base a').repr z s') •
                    Pi.single (M := fun q ↦ PathSpace hB₀ q) (.cons r' .nil) bval q =
                  Pi.single (M := fun q ↦ PathSpace hB₀ q) (.cons r' .nil)
                    (((base a').repr z s') • bval) q
                by_cases hq : q = .cons r' .nil
                · subst hq
                  rw [Pi.single_eq_same (M := fun q ↦ PathSpace hB₀ q),
                    Pi.single_eq_same (M := fun q ↦ PathSpace hB₀ q)]
                · rw [Pi.single_eq_of_ne hq, Pi.single_eq_of_ne hq, smul_zero]
              · simp only [h2, ↓reduceIte, map_zero]; rfl
            · simp only [h1, ↓reduceDIte, map_zero]; rfl
          simp_rw [hsub]
          let S : Finset ι := Finset.univ.image (fun s ↦ (⟨w, r, s⟩ : ι))
          have hzero : ∀ t ∈ Finset.univ, t ∉ S → term t = 0 := by
            intro ⟨a', r', s'⟩ _ hnot
            dsimp only [term]
            by_cases h1 : a' = w
            · subst h1; simp only [↓reduceDIte]
              by_cases h2 : r' = r
              · subst h2; exact absurd (Finset.mem_image.mpr ⟨s', Finset.mem_univ s', rfl⟩) hnot
              · simp [h2]
            · simp [h1]
          rw [← Finset.sum_subset (Finset.subset_univ S) hzero,
            Finset.sum_image (fun s₁ _ s₂ _ h ↦ by cases h; rfl)]
          dsimp only [term]; simp only [↓reduceDIte, ↓reduceIte]
          funext q
          let sb : Fin (Module.finrank (VertexField d w)
              (ExtSpace hB₀ v w (VertexField d v))) → PathSpace hB₀ (.cons r .nil) :=
            fun s ↦ ((base w).repr z s) • base w s
          change (∑ s, Pi.single (M := fun q ↦ PathSpace hB₀ q) (.cons r .nil) (sb s)) q = _
          rw [Finset.sum_apply]
          by_cases hq : q = .cons r .nil
          · subst hq
            have h1 : ∀ s, Pi.single (M := fun q ↦ PathSpace hB₀ q)
                (.cons r .nil) (sb s) (.cons r .nil) = sb s :=
              fun s ↦ Pi.single_eq_same (M := fun q ↦ PathSpace hB₀ q) (.cons r .nil) (sb s)
            simp_rw [h1]
            exact ((base w).sum_repr z).trans
              (Pi.single_eq_same (M := fun q ↦ PathSpace hB₀ q) (.cons r .nil) z).symm
          · rw [Pi.single_eq_of_ne hq]
            exact Finset.sum_eq_zero fun s _ ↦ Pi.single_eq_of_ne hq _
        | cons r₀ p₀ =>
          intro z
          let zE : ExtSpace hB₀ a w (PathSpace hB₀ (.cons r₀ p₀)) := z
          let sv : Fin (edgeSrcDim hB₀ a w) → PathSpace hB₀ (.cons r (.cons r₀ p₀)) :=
            fun t ↦ ExtSpace.stepAct (hB₀ := hB₀) (u := a) (w := w)
              (edgeSrcBasis hB₀ a w t).val (zE.toFun t)
          have hdecomp : z = ∑ t : Fin (edgeSrcDim hB₀ a w), sv t := ExtSpace.decomp zE
          have hterm : ∀ t : Fin (edgeSrcDim hB₀ a w),
              ∃ x : (piRep F).space w, (Φ.apply w x).1 =
                Pi.single (M := fun q ↦ PathSpace hB₀ q) (.cons r (.cons r₀ p₀)) (sv t) := by
            intro t
            rcases ih (Nat.succ_pos _) (zE.toFun t) with ⟨xa, hxa⟩
            refine ⟨(piRep F).act a w r (edgeSrcBasis hB₀ a w t).val xa, ?_⟩
            have hcomm := congr_arg Subtype.val
              (Φ.comm a w r (edgeSrcBasis hB₀ a w t).val xa)
            refine hcomm.trans ?_
            change (projRep hB₀ hacyc v).act a w r
              (edgeSrcBasis hB₀ a w t).val (Φ.apply a xa).1 = _
            rw [hxa]; funext q
            cases q with
            | nil => exact (Pi.single_eq_of_ne (by intro h; cases h) _).symm
            | @cons a' _ r' p' =>
              change (if h : a' = a then _ else 0) = _
              by_cases ha : a' = a
              · subst ha; simp only [↓reduceDIte]
                by_cases hr : r' = r
                · subst hr; simp only [↓reduceIte]
                  by_cases hp : p' = .cons r₀ p₀
                  · subst hp
                    exact (congr_arg
                      (ExtSpace.stepAct (hB₀ := hB₀) (u := a') (w := w)
                        (edgeSrcBasis hB₀ a' w t).val)
                      (Pi.single_eq_same (M := fun q ↦ PathSpace hB₀ q)
                        (.cons r₀ p₀) (zE.toFun t))).trans
                      (Pi.single_eq_same (M := fun q ↦ PathSpace hB₀ q)
                        (.cons r' (.cons r₀ p₀)) (sv t)).symm
                  · have h1 : Pi.single (M := fun q ↦ PathSpace hB₀ q)
                        (.cons r₀ p₀) (zE.toFun t) p' = 0 := Pi.single_eq_of_ne hp _
                    have h2 : Pi.single (M := fun q ↦ PathSpace hB₀ q)
                        (.cons r' (.cons r₀ p₀)) (sv t) (.cons r' p') = 0 :=
                      Pi.single_eq_of_ne (by intro h; cases h; exact hp rfl) _
                    rw [h1, BilinAct.map_zero_right, h2]; rfl
                · simp only [hr, ↓reduceIte]
                  exact (Pi.single_eq_of_ne (by intro h; cases h; exact hr rfl) _).symm
              · simp only [ha, ↓reduceDIte]
                exact (Pi.single_eq_of_ne (by intro h; cases h; exact ha rfl) _).symm
          choose x hx using hterm
          refine ⟨∑ t, x t, ?_⟩
          rw [map_sum, radProj_sum_val]
          simp_rw [hx]
          rw [hdecomp]; funext q
          change (∑ t, Pi.single (M := fun q ↦ PathSpace hB₀ q)
            (.cons r (.cons r₀ p₀)) (sv t)) q = _
          rw [Finset.sum_apply]
          by_cases hq : q = .cons r (.cons r₀ p₀)
          · subst hq
            have h1 : ∀ t, Pi.single (M := fun q ↦ PathSpace hB₀ q)
                (.cons r (.cons r₀ p₀)) (sv t) (.cons r (.cons r₀ p₀)) = sv t :=
              fun t ↦ Pi.single_eq_same (M := fun q ↦ PathSpace hB₀ q) _ (sv t)
            simp_rw [h1]
            exact (Pi.single_eq_same (M := fun q ↦ PathSpace hB₀ q) _ _).symm
          · rw [Pi.single_eq_of_ne hq]
            exact Finset.sum_eq_zero fun t _ ↦ Pi.single_eq_of_ne hq _
    intro w y
    have hfinW : Finite (SpeciesPath B₀ d v w) := SpeciesPath.finite_of_acyclic hB₀ hacyc v w
    let ftW : Fintype (SpeciesPath B₀ d v w) := Fintype.ofFinite _
    have hptW : ∀ p : SpeciesPath B₀ d v w,
        ∃ x : (piRep F).space w,
          (Φ.apply w x).1 = Pi.single (M := fun q ↦ PathSpace hB₀ q) p (y.1 p) := by
      intro p
      cases p with
      | nil =>
        refine ⟨0, ?_⟩
        have hy0 : y.1 .nil = 0 := (mem_radProj_iff hB₀ hacyc v v y.1).mp y.2 rfl
        rw [map_zero, hy0]; funext q; rw [Pi.single_zero]; rfl
      | cons r p' => exact hpt (.cons r p') (Nat.succ_pos _) (y.1 (.cons r p'))
    choose x hx using hptW
    refine ⟨@Finset.sum _ _ _ (@Finset.univ _ ftW) x, Subtype.ext ?_⟩
    rw [map_sum, radProj_sum_val]
    simp_rw [hx]
    funext q
    change (@Finset.sum _ _ _ (@Finset.univ _ ftW)
      (fun p ↦ Pi.single (M := fun q ↦ PathSpace hB₀ q) p (y.1 p))) q = y.1 q
    rw [Finset.sum_apply, Finset.sum_eq_single q]
    · exact Pi.single_eq_same _ _
    · intro p _ hpq; exact Pi.single_eq_of_ne (Ne.symm hpq) _
    · intro hq; exact absurd (@Finset.mem_univ _ ftW q) hq
  have hse : ShortExact (Subrep.ker Φ).incl Φ := ShortExact.ofKer Φ hΦ_epi
  have hext : Subsingleton (RepExt1 (radProj hB₀ hacyc v).toRep (Subrep.ker Φ).toRep) :=
    ShortExact.ext1_subsingleton_of_mono (radProj hB₀ hacyc v).incl
      (radProj hB₀ hacyc v).incl_isMono _ (ext1_projRep_subsingleton hB₀ hacyc v _)
  have hsplit : ∃ s, Φ.comp s = RepHom.id (radProj hB₀ hacyc v).toRep :=
    hse.splits_right_iff_extClass_eq_zero.mpr (Subsingleton.elim _ _)
  rcases hsplit with ⟨s, hs⟩
  refine ⟨ι, ftι, u, (Subrep.ker Φ).toRep, fun ⟨a, r, _⟩ ↦ ?_,
    ⟨hse.isoProdOfSplitsRight s hs⟩⟩
  have hm : 0 < speciesMult B₀ d v a := Nat.pos_of_ne_zero (fun h0 ↦ Fin.elim0 (h0 ▸ r))
  exact (speciesMult_pos_iff hB₀ v a).mp hm

end Projectives

/-! ### Properties of Simple Representations `simpleRep` -/

section SimpleReps

/-- Endomorphism $\mathbb{F}_2$-dimension of `simpleRep hB₀ v`:
$\dim_{\mathbb{F}_2} \mathrm{End}(S_v) = (d_v)$. -/
theorem finrank_end_simpleRep (v : Fin n) :
    Module.finrank (ZMod 2) (RepHom (simpleRep hB₀ v) (simpleRep hB₀ v)) = (d v).toNat := by
  let e : RepHom (simpleRep hB₀ v) (simpleRep hB₀ v) ≃ₗ[ZMod 2] VertexField d v :=
    { toFun := fun f ↦ f.apply v (fun _ ↦ 1) ⟨rfl⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun c ↦ RepHom.mk' (fun i ↦
        { toFun := fun g p ↦ p.down.symm ▸ (c * (p.down ▸ g p))
          map_add' := fun g₁ g₂ ↦ by
            funext p; cases p with
            | up h =>
              subst h; change c * (g₁ ⟨rfl⟩ + g₂ ⟨rfl⟩) = c * g₁ ⟨rfl⟩ + c * g₂ ⟨rfl⟩
              exact mul_add _ _ _
          map_smul' := fun a g ↦ by
            funext p; cases p with
            | up h => subst h; change c * (a * g ⟨rfl⟩) = a * (c * g ⟨rfl⟩); ring })
        fun i j r x g ↦ by
          funext p; cases p with
          | up h => subst h; change c * (0 : VertexField d j) = 0; exact mul_zero _
      left_inv := fun f ↦ by
        ext i g; funext p; cases p with
        | up h =>
          subst h
          let e1 : (simpleRep hB₀ i).space i := fun _ ↦ 1
          have hg : g = g ⟨rfl⟩ • e1 := by
            funext ⟨_⟩; change g ⟨rfl⟩ = g ⟨rfl⟩ * 1; exact (mul_one _).symm
          conv_rhs => rw [hg, map_smul]
          change f.apply i e1 ⟨rfl⟩ * g ⟨rfl⟩ = g ⟨rfl⟩ * f.apply i e1 ⟨rfl⟩
          exact mul_comm _ _
      right_inv := fun c ↦ by change c * (1 : VertexField d v) = c; exact mul_one _ }
  rw [e.finrank_eq, finrank_vertexField hB₀ v]

/-- Every simple representation `simpleRep hB₀ v` is indecomposable. -/
theorem isIndec_simpleRep (v : Fin n) : IsIndec (simpleRep hB₀ v) := by
  have h1 : Module.finrank (VertexField d v) ((simpleRep hB₀ v).space v) = 1 := by
    have h := congr_fun (dimVec_simpleRep (hB₀ := hB₀) v) v
    simp only [dimVec_apply, Pi.single_eq_same] at h; omega
  have h0_other : ∀ i ≠ v, Module.finrank (VertexField d i) ((simpleRep hB₀ v).space i) = 0 :=
    fun i hi ↦ by
      have h := congr_fun (dimVec_simpleRep (hB₀ := hB₀) v) i
      simp only [dimVec_apply, Pi.single_eq_of_ne hi] at h; omega
  have hdim : (simpleRep hB₀ v).totalDim = (d v).toNat := by
    simp only [totalDim_def, finrank_zmod_space]
    rw [Finset.sum_eq_single v]
    · rw [h1, mul_one]
    · intro i _ hi; rw [h0_other i hi, mul_zero]
    · intro h; exact absurd (Finset.mem_univ v) h
  refine ⟨by rw [hdim]; exact (speciesDeg_pos hB₀ v).ne', fun A B ⟨e⟩ ↦ ?_⟩
  have hsum : Module.finrank (VertexField d v) (A.space v) +
      Module.finrank (VertexField d v) (B.space v) = 1 := by
    have he := (e.toLinearEquiv v).finrank_eq
    change _ = Module.finrank (VertexField d v) (A.space v × B.space v) at he
    rw [Module.finrank_prod] at he; omega
  have hzero_other : ∀ i ≠ v, Module.finrank (VertexField d i) (A.space i) = 0 ∧
      Module.finrank (VertexField d i) (B.space i) = 0 := fun i hi ↦ by
    have h0 := h0_other i hi
    have hs := (e.toLinearEquiv i).finrank_eq
    change _ = Module.finrank (VertexField d i) (A.space i × B.space i) at hs
    rw [Module.finrank_prod] at hs; omega
  by_cases hA : Module.finrank (VertexField d v) (A.space v) = 0
  · left; simp only [totalDim_def, finrank_zmod_space]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = v
    · subst hi; simp [hA]
    · simp [(hzero_other i hi).1]
  · right
    have hB : Module.finrank (VertexField d v) (B.space v) = 0 := by omega
    simp only [totalDim_def, finrank_zmod_space]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i = v
    · subst hi; simp [hB]
    · simp [(hzero_other i hi).2]

/-- Self-rigidity of simple representations: $\mathrm{Ext}^1(S_v, S_v) = 0$. -/
theorem ext1_simpleRep_self_subsingleton (v : Fin n) :
    Subsingleton (RepExt1 (simpleRep hB₀ v) (simpleRep hB₀ v)) := by
  have h0 : Module.finrank (ZMod 2) (RepExt1 (simpleRep hB₀ v) (simpleRep hB₀ v)) = 0 := by
    have heul := finrank_hom_sub_finrank_ext1 (simpleRep hB₀ v) (simpleRep hB₀ v)
    rw [finrank_end_simpleRep v, dimVec_simpleRep] at heul
    let ev : Fin n → ℤ := Pi.single v (1 : ℤ)
    have hdiag : eulerOp B₀ d ev ev = d v := by
      rw [eulerOp_def]
      have hs1 : ∑ i : Fin n, d i * ev i * ev i = d v := by
        rw [Finset.sum_eq_single v]
        · simp [ev]
        · intro i _ hi; simp [ev, Pi.single_eq_of_ne hi]
        · intro h; exact absurd (Finset.mem_univ v) h
      have hs2 : ∑ i : Fin n, ∑ j : Fin n, d j * (B₀ j i)⁺ * ev i * ev j = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hi : i = v
        · subst hi
          by_cases hj : j = i
          · subst hj
            have h0 : B₀ j j = 0 := by have h1 := hB₀.1 j; have h2 := hB₀.2 j j; nlinarith
            simp [h0]
          · simp [ev, Pi.single_eq_of_ne hj]
        · simp [ev, Pi.single_eq_of_ne hi]
      rw [hs1, hs2, sub_zero]
    have hdv : ((d v).toNat : ℤ) = d v := Int.toNat_of_nonneg (hB₀.1 v).le
    change ((d v).toNat : ℤ) - _ = eulerOp B₀ d ev ev at heul
    omega
  exact Module.finrank_zero_iff.mp h0

end SimpleReps

end SpeciesRep

end TauCeti

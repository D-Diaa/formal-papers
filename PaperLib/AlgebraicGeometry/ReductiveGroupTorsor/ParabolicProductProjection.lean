module

public import PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.ParabolicProduct
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Basic

import PaperLib.AlgebraicGeometry.ReductiveGroupTorsor.NormalBorel
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Basic
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.Connected
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel
import TauCeti.Algebra.AlgebraicGroup.GeometricallyReduced.FaithfullyFlat
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.FaithfullyFlat
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Properties
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Image.Smooth
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.Algebra.AlgebraicGroup.Solvable.Reduced
import TauCeti.RingTheory.Flat.TensorProduct

/-!
# Product Parabolic Projections and Factor Normality

Proves under standard Lean axioms that any nontrivial parabolic subgroup of a direct product of
smooth
geometrically connected affine algebraic groups projects to a parabolic subgroup on each factor
and cannot be simultaneously dominant onto both factors:

1. **Product projections and factor normality (`TauCeti.HopfIdeal`)**: establishes the coordinate
   projection identities `map_projectLeft_prodIdeal`, `map_projectRight_prodIdeal`, and
   `eq_bot_of_map_projectLeft_eq_bot_of_map_projectRight_eq_bot`, the Borel product decomposition
   `IsBorelOverAlgClosed.eq_prodIdeal`, `baseChangeHopfIdeal_comap` and its tensor-product
   compatibilities, parabolic projection stability (`IsParabolic.comap_includeLeft`,
   `IsParabolic.comap_includeRight`), and normality of dominant intersections
   (`isNormal_map_projectLeft_of_comap_includeLeft_eq_bot`,
   `isNormal_map_projectRight_of_comap_includeRight_eq_bot`).
2. **Parabolic projections of nontrivial product parabolics
   (`isParabolic_comap_includeLeft_and_right_of_ne_bot`)**: over an arbitrary field, for smooth
   geometrically connected `H₁, H₂`, any proper/nontrivial parabolic `Q ≠ ⊥` of `H₁ ⊗ H₂` has
   parabolic factor projections `Q.comap includeLeft`, `Q.comap includeRight`, at least one of
   which is nonzero (`≠ ⊥`), combining factor normality with
   `eq_bot_of_isNormal_of_le_isBorelOverAlgClosed` from `NormalBorel`.
3. **Active `[Nontrivial]` witness and disconnected counterexample**: instantiates
   `isParabolic_comap_includeLeft_and_right_of_ne_bot` on `GL₂ × GL₂` over `ℚ`, and exhibits the
   diagonal subgroup of `ConstantGroup (ZMod 2) × ConstantGroup (ZMod 2)` showing necessity of the
   connectedness hypotheses.

## Main declarations

- **Product projections and normality (`namespace TauCeti.HopfIdeal`)**:
  `TauCeti.HopfIdeal.map_projectLeft_prodIdeal`,
  `TauCeti.HopfIdeal.map_projectRight_prodIdeal`,
  `TauCeti.HopfIdeal.eq_bot_of_map_projectLeft_eq_bot_of_map_projectRight_eq_bot`,
  `TauCeti.HopfIdeal.IsBorelOverAlgClosed.eq_prodIdeal`,
  `TauCeti.HopfIdeal.IsBorelOverAlgClosed.comap_includeLeft`,
  `TauCeti.HopfIdeal.IsBorelOverAlgClosed.comap_includeRight`,
  `TauCeti.HopfIdeal.baseChangeHopfIdeal_comap`,
  `TauCeti.HopfIdeal.baseChangeHopfIdeal_comap_includeLeft`,
  `TauCeti.HopfIdeal.baseChangeHopfIdeal_comap_includeRight`,
  `TauCeti.HopfIdeal.IsParabolicOverAlgClosed.comap_includeLeft`,
  `TauCeti.HopfIdeal.IsParabolicOverAlgClosed.comap_includeRight`,
  `TauCeti.HopfIdeal.IsParabolic.comap_includeLeft`,
  `TauCeti.HopfIdeal.IsParabolic.comap_includeRight`,
  `TauCeti.HopfIdeal.isNormal_map_projectLeft_of_comap_includeLeft_eq_bot`,
  `TauCeti.HopfIdeal.isNormal_map_projectRight_of_comap_includeRight_eq_bot`.
- **Main theorem under standard Lean axioms**:
  `TauCeti.HopfIdeal.isParabolic_comap_includeLeft_and_right_of_ne_bot`.
- **Active `[Nontrivial]` witness and counterexample**:
  `TauCeti.HopfIdeal.exists_gl2_prod_isParabolic_comap_ne_bot`,
  `TauCeti.HopfIdeal.exists_disconnected_isParabolic_ne_bot_comap_eq_bot`.
-/

@[expose] public section

universe u v₁ v₂

namespace TauCeti.HopfIdeal

open CategoryTheory WithConv
open scoped TensorProduct

attribute [local instance 1100] Module.Free.of_divisionRing Module.Flat.of_free

/-! ### 1. Product Projections, Borel Factorization, and Factor Normality -/

section ProductProjections

variable {R : Type u} [CommRing R]
variable {H₁ : Type v₁} {H₂ : Type v₂} [CommRing H₁] [CommRing H₂]
variable [HopfAlgebra R H₁] [HopfAlgebra R H₂]

private theorem map_prodIdeal_eq_aux {K : Type*} [CommRing K] [HopfAlgebra R K]
    (I₁ : HopfIdeal R H₁) (I₂ : HopfIdeal R H₂) (I : HopfIdeal R K)
    (p : H₁ ⊗[R] H₂ →ₐc[R] K) (ι : K →ₐc[R] H₁ ⊗[R] H₂)
    (hcomp : p.comp ι = BialgHom.id R K)
    (hI : I.map ι ≤ prodIdeal I₁ I₂)
    (h1 : ∀ x ∈ I₁, p (x ⊗ₜ[R] (1 : H₂)) ∈ I)
    (h2 : ∀ y ∈ I₂, p ((1 : H₁) ⊗ₜ[R] y) ∈ I) :
    (prodIdeal I₁ I₂).map p = I := by
  refine le_antisymm ?_ ?_
  · rw [← toIdeal_le_toIdeal, map_toIdeal, prodIdeal_toIdeal, Ideal.leftTensorIdeal_def,
      Ideal.rightTensorIdeal_def, Ideal.map_sup, Ideal.map_map, Ideal.map_map, sup_le_iff,
      Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
    exact ⟨fun x hx ↦ h1 x (mem_toIdeal.mp hx), fun y hy ↦ h2 y (mem_toIdeal.mp hy)⟩
  · have hmap_id : I.map (p.comp ι) = I := by
      apply ext
      intro x
      rw [← mem_toIdeal, map_toIdeal, hcomp]
      change x ∈ Ideal.map (RingHom.id K) I.toIdeal ↔ x ∈ I
      rw [Ideal.map_id, mem_toIdeal]
    calc
      I = I.map (p.comp ι) := hmap_id.symm
      _ = (I.map ι).map p := (HopfIdeal.map_map I ι p).symm
      _ ≤ (prodIdeal I₁ I₂).map p := map_mono p hI

/-- Pushing `prodIdeal I₁ I₂` forward along `projectLeft` recovers `I₁`. -/
@[simp]
theorem map_projectLeft_prodIdeal (I₁ : HopfIdeal R H₁) (I₂ : HopfIdeal R H₂) :
    (prodIdeal I₁ I₂).map
        (Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := H₁) (H₂ := H₂)) = I₁ := by
  refine map_prodIdeal_eq_aux I₁ I₂ I₁ _
      Bialgebra.TensorProduct.includeLeft
      Bialgebra.TensorProduct.projectLeft_comp_includeLeft
      (by rw [prodIdeal_def]; exact le_sup_left)
      (fun x hx ↦ by simpa using hx)
      (fun y hy ↦ ?_)
  rw [Bialgebra.TensorProduct.projectLeft_tmul, I₂.counit_eq_zero hy, zero_smul]
  exact I₁.toIdeal.zero_mem

/-- Pushing `prodIdeal I₁ I₂` forward along `projectRight` recovers `I₂`. -/
@[simp]
theorem map_projectRight_prodIdeal (I₁ : HopfIdeal R H₁) (I₂ : HopfIdeal R H₂) :
    (prodIdeal I₁ I₂).map
        (Bialgebra.TensorProduct.projectRight (R := R) (H₁ := H₁) (H₂ := H₂)) = I₂ := by
  refine map_prodIdeal_eq_aux I₁ I₂ I₂ _
      Bialgebra.TensorProduct.includeRight
      Bialgebra.TensorProduct.projectRight_comp_includeRight
      (by rw [prodIdeal_def]; exact le_sup_right)
      (fun x hx ↦ ?_)
      (fun y hy ↦ by simpa using hy)
  rw [Bialgebra.TensorProduct.projectRight_tmul, I₁.counit_eq_zero hx, zero_smul]
  exact I₂.toIdeal.zero_mem

/-- If a Hopf ideal `Q` of `H₁ ⊗[R] H₂` has trivial intersections with both coordinate factors
`Q.map projectLeft = ⊥` and `Q.map projectRight = ⊥`, then `Q = ⊥`. -/
theorem eq_bot_of_map_projectLeft_eq_bot_of_map_projectRight_eq_bot
    {Q : HopfIdeal R (H₁ ⊗[R] H₂)}
    (hL : Q.map (Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := H₁) (H₂ := H₂)) = ⊥)
    (hR : Q.map (Bialgebra.TensorProduct.projectRight (R := R) (H₁ := H₁) (H₂ := H₂)) = ⊥) :
    Q = ⊥ := by
  let A := CommAlgCat.of R (H₁ ⊗[R] H₂)
  let Hcat := _root_.CommHopfAlgCat.of R (H₁ ⊗[R] H₂)
  let idPt : WithConv ((H₁ ⊗[R] H₂) →ₐ[R] A) := WithConv.toConv (AlgHom.id R (H₁ ⊗[R] H₂))
  let g := TauCeti.AffineGroup.Product.pointsMulEquiv (R := R) (H₁ := H₁) (H₂ := H₂) (A := A) idPt
  let p₁ : WithConv ((H₁ ⊗[R] H₂) →ₐ[R] A) :=
    TauCeti.AffineGroup.Product.pointsMulEquiv.symm (g.1, 1)
  let p₂ : WithConv ((H₁ ⊗[R] H₂) →ₐ[R] A) :=
    TauCeti.AffineGroup.Product.pointsMulEquiv.symm (1, g.2)
  have hp₁_mem : p₁ ∈ CommHopfAlgCat.quotientPointsSubgroup Hcat Q A := by
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro q hq
    have hp₁_eq : p₁ = toConv (g.1.ofConv.comp
        (Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := H₁) (H₂ := H₂)).toAlgHom) :=
      (TauCeti.AffineGroup.Product.mapDomain_projectLeft g.1).symm
    rw [hp₁_eq]
    change g.1.ofConv (Bialgebra.TensorProduct.projectLeft (R := R) q) = 0
    have hqL : Bialgebra.TensorProduct.projectLeft (R := R) q ∈
        Q.map (Bialgebra.TensorProduct.projectLeft (R := R) (H₁ := H₁) (H₂ := H₂)) :=
      mem_toIdeal.mp (by rw [map_toIdeal]; exact Ideal.mem_map_of_mem _ (mem_toIdeal.mpr hq))
    rw [hL, mem_bot] at hqL
    rw [hqL, map_zero]
  have hp₂_mem : p₂ ∈ CommHopfAlgCat.quotientPointsSubgroup Hcat Q A := by
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro q hq
    have hp₂_eq : p₂ = toConv (g.2.ofConv.comp
        (Bialgebra.TensorProduct.projectRight (R := R) (H₁ := H₁) (H₂ := H₂)).toAlgHom) :=
      (TauCeti.AffineGroup.Product.mapDomain_projectRight g.2).symm
    rw [hp₂_eq]
    change g.2.ofConv (Bialgebra.TensorProduct.projectRight (R := R) q) = 0
    have hqR : Bialgebra.TensorProduct.projectRight (R := R) q ∈
        Q.map (Bialgebra.TensorProduct.projectRight (R := R) (H₁ := H₁) (H₂ := H₂)) :=
      mem_toIdeal.mp (by rw [map_toIdeal]; exact Ideal.mem_map_of_mem _ (mem_toIdeal.mpr hq))
    rw [hR, mem_bot] at hqR
    rw [hqR, map_zero]
  have hmul : p₁ * p₂ = idPt := by
    dsimp only [p₁, p₂, g]
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul, Prod.mk.eta, MulEquiv.symm_apply_apply]
  have hid_mem : idPt ∈ CommHopfAlgCat.quotientPointsSubgroup Hcat Q A := by
    rw [← hmul]
    exact (CommHopfAlgCat.quotientPointsSubgroup Hcat Q A).mul_mem hp₁_mem hp₂_mem
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hid_mem
  apply ext
  intro q
  rw [mem_bot]
  exact ⟨fun hq ↦ hid_mem q hq, fun hq ↦ hq ▸ Q.toIdeal.zero_mem⟩

end ProductProjections

section BorelAndParabolicProjections

variable {k : Type u} [Field k]

private theorem ker_comp_mkQuotient
    {A B : _root_.CommHopfAlgCat.{u} k} (f : A ⟶ B) (J : HopfIdeal k B) :
    ker (f ≫ CommHopfAlgCat.mkQuotient B J).hom = J.comap f.hom := by
  simp only [_root_.CommHopfAlgCat.hom_comp, ker_comp, CommHopfAlgCat.hom_mkQuotient,
    ker_mkBialgHom J]

/-- Over an algebraically closed field, every Borel subgroup of `H₁ ⊗[k] H₂` is the product
of its scheme-theoretic projections onto `H₁` and `H₂`, and both projections are Borel
subgroups. -/
theorem IsBorelOverAlgClosed.eq_prodIdeal
    {H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k}
    {B : HopfIdeal k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)}
    (hB : IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂) B) :
    B = HopfIdeal.prodIdeal
        (B.comap (Bialgebra.TensorProduct.includeLeft (R := k) (H₁ := H₁) (H₂ := H₂)))
        (B.comap (Bialgebra.TensorProduct.includeRight (R := k) (H₁ := H₁) (H₂ := H₂))) ∧
      IsBorelOverAlgClosed k H₁
        (B.comap (Bialgebra.TensorProduct.includeLeft (R := k) (H₁ := H₁) (H₂ := H₂))) ∧
      IsBorelOverAlgClosed k H₂
        (B.comap (Bialgebra.TensorProduct.includeRight (R := k) (H₁ := H₁) (H₂ := H₂))) := by
  have hB' := (isBorelOverAlgClosed_iff k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂) B).mp hB
  let _ : IsAlgClosed k := hB'.1
  let B₁ := B.comap (Bialgebra.TensorProduct.includeLeft (R := k) (H₁ := H₁) (H₂ := H₂))
  let B₂ := B.comap (Bialgebra.TensorProduct.includeRight (R := k) (H₁ := H₁) (H₂ := H₂))
  obtain ⟨B₁', hB₁'le, hB₁'min⟩ :=
    exists_minimal_isBorelCandidate_le H₁ hB'.2.prop.comap_includeLeft
  obtain ⟨B₂', hB₂'le, hB₂'min⟩ :=
    exists_minimal_isBorelCandidate_le H₂ hB'.2.prop.comap_includeRight
  have hprod_cand : IsBorelCandidate k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)
      (HopfIdeal.prodIdeal B₁' B₂') :=
    hB₁'min.prop.prodIdeal hB₂'min.prop
  have hprod_le : HopfIdeal.prodIdeal B₁' B₂' ≤ B :=
    (prodIdeal_mono hB₁'le hB₂'le).trans ((prodIdeal_le_iff B₁ B₂ B).mpr ⟨le_rfl, le_rfl⟩)
  have hBeq : B = HopfIdeal.prodIdeal B₁' B₂' :=
    le_antisymm (hB'.2.le_of_le hprod_cand hprod_le) hprod_le
  have hB₁eq : B₁ = B₁' := by
    change B.comap Bialgebra.TensorProduct.includeLeft = B₁'
    rw [hBeq, comap_includeLeft_prodIdeal]
  have hB₂eq : B₂ = B₂' := by
    change B.comap Bialgebra.TensorProduct.includeRight = B₂'
    rw [hBeq, comap_includeRight_prodIdeal]
  refine ⟨?_, ?_, ?_⟩
  · rw [show B.comap (Bialgebra.TensorProduct.includeLeft (R := k) (H₁ := H₁) (H₂ := H₂)) = B₁
        from rfl,
      show B.comap (Bialgebra.TensorProduct.includeRight (R := k) (H₁ := H₁) (H₂ := H₂)) = B₂
        from rfl, hB₁eq, hB₂eq]
    exact hBeq
  · rw [show B.comap (Bialgebra.TensorProduct.includeLeft (R := k) (H₁ := H₁) (H₂ := H₂)) = B₁
        from rfl, hB₁eq]
    exact (isBorelOverAlgClosed_iff k H₁ B₁').mpr ⟨hB'.1, hB₁'min⟩
  · rw [show B.comap (Bialgebra.TensorProduct.includeRight (R := k) (H₁ := H₁) (H₂ := H₂)) = B₂
        from rfl, hB₂eq]
    exact (isBorelOverAlgClosed_iff k H₂ B₂').mpr ⟨hB'.1, hB₂'min⟩

/-- Over an algebraically closed field, the left scheme-theoretic projection of a Borel
subgroup of `H₁ ⊗[k] H₂` is a Borel subgroup of `H₁`. -/
theorem IsBorelOverAlgClosed.comap_includeLeft
    {H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k}
    {B : HopfIdeal k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)}
    (hB : IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂) B) :
    IsBorelOverAlgClosed k H₁
      (B.comap (Bialgebra.TensorProduct.includeLeft (R := k) (H₁ := H₁) (H₂ := H₂))) :=
  hB.eq_prodIdeal.2.1

/-- Over an algebraically closed field, the right scheme-theoretic projection of a Borel
subgroup of `H₁ ⊗[k] H₂` is a Borel subgroup of `H₂`. -/
theorem IsBorelOverAlgClosed.comap_includeRight
    {H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k}
    {B : HopfIdeal k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)}
    (hB : IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂) B) :
    IsBorelOverAlgClosed k H₂
      (B.comap (Bialgebra.TensorProduct.includeRight (R := k) (H₁ := H₁) (H₂ := H₂))) :=
  hB.eq_prodIdeal.2.2

/-- Scalar extension commutes with `HopfIdeal.comap` along any morphism of commutative Hopf
algebras over a field. -/
theorem baseChangeHopfIdeal_comap
    (K : Type u) [Field K] [Algebra k K]
    {H₁ H₂ : _root_.CommHopfAlgCat.{u} k} (f : H₁ ⟶ H₂) (J : HopfIdeal k H₂) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K) (J.comap f.hom) =
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) J).comap
        (CommHopfAlgCat.baseChangeMap (K := K) f).hom := by
  apply ext
  intro x
  let q : H₂ →ₐ[k] H₂ ⧸ J.toIdeal := Ideal.Quotient.mkₐ k J.toIdeal
  have hker_q : RingHom.ker q.toRingHom = J.toIdeal := by
    ext a
    simp [q]
  have hker_comp : RingHom.ker (q.comp f.hom.toAlgHom).toRingHom = (J.comap f.hom).toIdeal := by
    ext a
    simp [q, comap_toIdeal, Ideal.Quotient.eq_zero_iff_mem]
  have hl1 : RingHom.ker (Algebra.TensorProduct.map (AlgHom.id k K) (q.comp f.hom.toAlgHom)) =
      (RingHom.ker (q.comp f.hom.toAlgHom).toRingHom).map
        (Algebra.TensorProduct.includeRight : H₁ →ₐ[k] K ⊗[k] H₁) :=
    Algebra.TensorProduct.lTensor_ker_of_flat (q.comp f.hom.toAlgHom)
  have hl2 : RingHom.ker (Algebra.TensorProduct.map (AlgHom.id k K) q) =
      (RingHom.ker q.toRingHom).map (Algebra.TensorProduct.includeRight : H₂ →ₐ[k] K ⊗[k] H₂) :=
    Algebra.TensorProduct.lTensor_ker_of_flat q
  rw [hker_comp] at hl1
  rw [hker_q] at hl2
  have hfac : Algebra.TensorProduct.map (AlgHom.id k K) (q.comp f.hom.toAlgHom) =
      (Algebra.TensorProduct.map (AlgHom.id k K) q).comp
        (Algebra.TensorProduct.map (AlgHom.id k K) f.hom.toAlgHom) := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
  have hx_iff :
      x ∈ RingHom.ker (Algebra.TensorProduct.map (AlgHom.id k K) (q.comp f.hom.toAlgHom)) ↔
      (CommHopfAlgCat.baseChangeMap (K := K) f).hom x ∈
        RingHom.ker (Algebra.TensorProduct.map (AlgHom.id k K) q) := by
    rw [hfac, RingHom.mem_ker, RingHom.mem_ker, AlgHom.comp_apply]
    rfl
  rw [hl1, hl2] at hx_iff
  rw [mem_comap, ← mem_toIdeal, ← mem_toIdeal, CommHopfAlgCat.baseChangeHopfIdeal_toIdeal,
    CommHopfAlgCat.baseChangeHopfIdeal_toIdeal]
  exact hx_iff

private theorem baseChangeHopfIdeal_comap_factor
    (K : Type u) [Field K] [Algebra k K]
    {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k)
    (ι : H ⟶ FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)
    (ιK : FiniteTypeCommHopfAlgCat.baseChange (K := K) H ⟶
      FiniteTypeCommHopfAlgCat.tensorProduct
        (FiniteTypeCommHopfAlgCat.baseChange (K := K) H₁)
        (FiniteTypeCommHopfAlgCat.baseChange (K := K) H₂))
    (hcomp : FiniteTypeCommHopfAlgCat.baseChangeMap (K := K) ι ≫
        (FiniteTypeCommHopfAlgCat.baseChangeTensorProductIso K H₁ H₂).hom = ιK)
    (J : HopfIdeal k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K)
        (J.comap (FiniteTypeCommHopfAlgCat.toBialgHom ι)) =
      ((CommHopfAlgCat.baseChangeHopfIdeal (K := K) J).comapOfSurjective
          (FiniteTypeCommHopfAlgCat.toBialgHom
            (FiniteTypeCommHopfAlgCat.baseChangeTensorProductIso K H₁ H₂).inv)
          (ConcreteCategory.bijective_of_isIso
            (FiniteTypeCommHopfAlgCat.baseChangeTensorProductIso K H₁ H₂).inv).2).comap
        (FiniteTypeCommHopfAlgCat.toBialgHom ιK) := by
  let _ := (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).property
  let _ := (FiniteTypeCommHopfAlgCat.tensorProduct
    (FiniteTypeCommHopfAlgCat.baseChange (K := K) H₁)
    (FiniteTypeCommHopfAlgCat.baseChange (K := K) H₂)).property
  let e := FiniteTypeCommHopfAlgCat.baseChangeTensorProductIso K H₁ H₂
  have h1 := baseChangeHopfIdeal_comap K ι.hom J
  apply ext
  intro x
  rw [h1, mem_comap, mem_comap, mem_comapOfSurjective]
  have hpt : (FiniteTypeCommHopfAlgCat.toBialgHom e.inv)
      (FiniteTypeCommHopfAlgCat.toBialgHom ιK x) =
      (CommHopfAlgCat.baseChangeMap (K := K) ι.hom).hom x := by
    apply (ConcreteCategory.bijective_of_isIso e.hom).1
    change (e.inv ≫ e.hom).hom.hom (FiniteTypeCommHopfAlgCat.toBialgHom ιK x) =
      (FiniteTypeCommHopfAlgCat.baseChangeMap (K := K) ι ≫ e.hom).hom.hom x
    rw [e.inv_hom_id, hcomp]
    rfl
  rw [hpt]

/-- Scalar extension commutes with `comap includeLeft` across `baseChangeTensorProductIso`. -/
theorem baseChangeHopfIdeal_comap_includeLeft
    (K : Type u) [Field K] [Algebra k K]
    (H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k)
    (J : HopfIdeal k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K)
        (J.comap (Bialgebra.TensorProduct.includeLeft (R := k) (H₁ := H₁) (H₂ := H₂))) =
      ((CommHopfAlgCat.baseChangeHopfIdeal (K := K) J).comapOfSurjective
          (FiniteTypeCommHopfAlgCat.toBialgHom
            (FiniteTypeCommHopfAlgCat.baseChangeTensorProductIso K H₁ H₂).inv)
          (ConcreteCategory.bijective_of_isIso
            (FiniteTypeCommHopfAlgCat.baseChangeTensorProductIso K H₁ H₂).inv).2).comap
        (Bialgebra.TensorProduct.includeLeft (R := K)
          (H₁ := FiniteTypeCommHopfAlgCat.baseChange (K := K) H₁)
          (H₂ := FiniteTypeCommHopfAlgCat.baseChange (K := K) H₂)) :=
  baseChangeHopfIdeal_comap_factor K H₁ H₂
    (FiniteTypeCommHopfAlgCat.includeLeft H₁ H₂)
    (FiniteTypeCommHopfAlgCat.includeLeft _ _)
    (FiniteTypeCommHopfAlgCat.baseChangeMap_includeLeft_comp_baseChangeTensorProductIso_hom K H₁ H₂)
    J

/-- Scalar extension commutes with `comap includeRight` across `baseChangeTensorProductIso`. -/
theorem baseChangeHopfIdeal_comap_includeRight
    (K : Type u) [Field K] [Algebra k K]
    (H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k)
    (J : HopfIdeal k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)) :
    CommHopfAlgCat.baseChangeHopfIdeal (K := K)
        (J.comap (Bialgebra.TensorProduct.includeRight (R := k) (H₁ := H₁) (H₂ := H₂))) =
      ((CommHopfAlgCat.baseChangeHopfIdeal (K := K) J).comapOfSurjective
          (FiniteTypeCommHopfAlgCat.toBialgHom
            (FiniteTypeCommHopfAlgCat.baseChangeTensorProductIso K H₁ H₂).inv)
          (ConcreteCategory.bijective_of_isIso
            (FiniteTypeCommHopfAlgCat.baseChangeTensorProductIso K H₁ H₂).inv).2).comap
        (Bialgebra.TensorProduct.includeRight (R := K)
          (H₁ := FiniteTypeCommHopfAlgCat.baseChange (K := K) H₁)
          (H₂ := FiniteTypeCommHopfAlgCat.baseChange (K := K) H₂)) :=
  baseChangeHopfIdeal_comap_factor K H₁ H₂
    (FiniteTypeCommHopfAlgCat.includeRight H₁ H₂)
    (FiniteTypeCommHopfAlgCat.includeRight _ _)
    (FiniteTypeCommHopfAlgCat.baseChangeMap_includeRight_comp_baseChangeTensorProductIso_hom
      K H₁ H₂)
    J

private theorem isParabolicOverAlgClosed_comap_factor
    {H H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k}
    (ι : H ⟶ FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)
    {J : HopfIdeal k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)}
    (hJ : IsParabolicOverAlgClosed k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂) J)
    (hB : ∀ {B : HopfIdeal k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)},
      IsBorelOverAlgClosed k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂) B →
        IsBorelOverAlgClosed k H (B.comap (FiniteTypeCommHopfAlgCat.toBialgHom ι))) :
    IsParabolicOverAlgClosed k H (J.comap (FiniteTypeCommHopfAlgCat.toBialgHom ι)) := by
  let _ := (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).property
  let g : H.obj ⟶ CommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj J :=
    ι.hom ≫ CommHopfAlgCat.mkQuotient _ J
  have hsmooth : smoothCommHopfAlgProperty k (CommHopfAlgCat.image g) :=
    smoothCommHopfAlgProperty.image g hJ.smooth
  rw [CommHopfAlgCat.image, ker_comp_mkQuotient] at hsmooth
  obtain ⟨B, hBorel, hJB⟩ := hJ.exists_le_isBorelOverAlgClosed
  exact (isParabolicOverAlgClosed_iff _ _ _).mpr ⟨hJ.isAlgClosed, hsmooth,
    B.comap (FiniteTypeCommHopfAlgCat.toBialgHom ι), hB hBorel, comap_mono _ hJB⟩

/-- Over an algebraically closed field, the left scheme-theoretic projection of a parabolic
subgroup of `H₁ ⊗[k] H₂` is parabolic in `H₁`. -/
theorem IsParabolicOverAlgClosed.comap_includeLeft
    {H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k}
    {J : HopfIdeal k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)}
    (hJ : IsParabolicOverAlgClosed k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂) J) :
    IsParabolicOverAlgClosed k H₁
      (J.comap (Bialgebra.TensorProduct.includeLeft (R := k) (H₁ := H₁) (H₂ := H₂))) :=
  isParabolicOverAlgClosed_comap_factor (FiniteTypeCommHopfAlgCat.includeLeft H₁ H₂) hJ
    IsBorelOverAlgClosed.comap_includeLeft

/-- Over an algebraically closed field, the right scheme-theoretic projection of a parabolic
subgroup of `H₁ ⊗[k] H₂` is parabolic in `H₂`. -/
theorem IsParabolicOverAlgClosed.comap_includeRight
    {H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k}
    {J : HopfIdeal k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)}
    (hJ : IsParabolicOverAlgClosed k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂) J) :
    IsParabolicOverAlgClosed k H₂
      (J.comap (Bialgebra.TensorProduct.includeRight (R := k) (H₁ := H₁) (H₂ := H₂))) :=
  isParabolicOverAlgClosed_comap_factor (FiniteTypeCommHopfAlgCat.includeRight H₁ H₂) hJ
    IsBorelOverAlgClosed.comap_includeRight

private theorem isParabolic_comap_factor
    {H H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k}
    (ι : H ⟶ FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)
    {J : HopfIdeal k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)}
    (hJ : @IsParabolic k _ (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj
      (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).property J)
    (hgeom : IsParabolicOverAlgClosed (AlgebraicClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := AlgebraicClosure k) H)
      (CommHopfAlgCat.baseChangeHopfIdeal (K := AlgebraicClosure k)
        (J.comap (FiniteTypeCommHopfAlgCat.toBialgHom ι)))) :
    IsParabolic k H.obj (J.comap (FiniteTypeCommHopfAlgCat.toBialgHom ι)) := by
  let _ : Algebra.FiniteType k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj :=
    (finiteTypeCommHopfAlgProperty_iff _).mp
      (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).property
  let g : H.obj ⟶ CommHopfAlgCat.quotient
      (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj J :=
    ι.hom ≫ CommHopfAlgCat.mkQuotient _ J
  have hsmooth : smoothCommHopfAlgProperty k (CommHopfAlgCat.image g) :=
    smoothCommHopfAlgProperty.image g hJ.smooth
  rw [CommHopfAlgCat.image, ker_comp_mkQuotient] at hsmooth
  exact (isParabolic_iff k H.obj _).mpr ⟨hsmooth, hgeom.exists_le_isBorelOverAlgClosed⟩

/-- Over an arbitrary field, the left scheme-theoretic projection of a parabolic subgroup of
`H₁ ⊗[k] H₂` is parabolic in `H₁`. -/
theorem IsParabolic.comap_includeLeft
    {H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k}
    {J : HopfIdeal k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)}
    (hJ : @IsParabolic k _ (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj
      (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).property J) :
    IsParabolic k H₁.obj
      (J.comap (Bialgebra.TensorProduct.includeLeft (R := k) (H₁ := H₁) (H₂ := H₂))) := by
  let _ : Algebra.FiniteType k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj :=
    (finiteTypeCommHopfAlgProperty_iff _).mp
      (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).property
  refine isParabolic_comap_factor (FiniteTypeCommHopfAlgCat.includeLeft H₁ H₂) hJ ?_
  let K := AlgebraicClosure k
  let e := FiniteTypeCommHopfAlgCat.baseChangeTensorProductIso K H₁ H₂
  have hJK : IsParabolicOverAlgClosed K (FiniteTypeCommHopfAlgCat.baseChange (K := K)
      (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂))
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) J) :=
    (isParabolic_iff_isParabolicOverAlgClosed_baseChange k _ J).mp hJ
  have hJK' := (hJK.comapOfIso e.symm).comap_includeLeft
  simp only [Iso.symm_hom] at hJK'
  rwa [← baseChangeHopfIdeal_comap_includeLeft K H₁ H₂ J] at hJK'

/-- Over an arbitrary field, the right scheme-theoretic projection of a parabolic subgroup of
`H₁ ⊗[k] H₂` is parabolic in `H₂`. -/
theorem IsParabolic.comap_includeRight
    {H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k}
    {J : HopfIdeal k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)}
    (hJ : @IsParabolic k _ (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj
      (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).property J) :
    IsParabolic k H₂.obj
      (J.comap (Bialgebra.TensorProduct.includeRight (R := k) (H₁ := H₁) (H₂ := H₂))) := by
  let _ : Algebra.FiniteType k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj :=
    (finiteTypeCommHopfAlgProperty_iff _).mp
      (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).property
  refine isParabolic_comap_factor (FiniteTypeCommHopfAlgCat.includeRight H₁ H₂) hJ ?_
  let K := AlgebraicClosure k
  let e := FiniteTypeCommHopfAlgCat.baseChangeTensorProductIso K H₁ H₂
  have hJK : IsParabolicOverAlgClosed K (FiniteTypeCommHopfAlgCat.baseChange (K := K)
      (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂))
      (CommHopfAlgCat.baseChangeHopfIdeal (K := K) J) :=
    (isParabolic_iff_isParabolicOverAlgClosed_baseChange k _ J).mp hJ
  have hJK' := (hJK.comapOfIso e.symm).comap_includeRight
  simp only [Iso.symm_hom] at hJK'
  rwa [← baseChangeHopfIdeal_comap_includeRight K H₁ H₂ J] at hJK'

private lemma exists_faithfullyFlat_pushout
    {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂] [CommRing R₃]
    [Algebra k R₁] [Algebra k R₂] [Algebra k R₃]
    (f : R₁ →ₐ[k] R₂) (g : R₁ →ₐ[k] R₃) (hf : f.toRingHom.FaithfullyFlat) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra k B) (π₂ : R₂ →ₐ[k] B) (ι₃ : R₃ →ₐ[k] B),
      Function.Injective ι₃ ∧ π₂.comp f = ι₃.comp g := by
  let _ : Algebra R₁ R₂ := f.toRingHom.toAlgebra
  let _ : Algebra R₁ R₃ := g.toRingHom.toAlgebra
  have _ : IsScalarTower k R₁ R₂ := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  have _ : IsScalarTower k R₁ R₃ := IsScalarTower.of_algebraMap_eq fun r ↦ (g.commutes r).symm
  have _ : Module.FaithfullyFlat R₁ R₂ := hf
  refine ⟨R₂ ⊗[R₁] R₃, inferInstance, inferInstance,
    (Algebra.TensorProduct.includeLeft (R := R₁) (S := R₁) (A := R₂) (B := R₃)).restrictScalars k,
    (Algebra.TensorProduct.includeRight (R := R₁) (A := R₂) (B := R₃)).restrictScalars k,
    fun _ _ h ↦ Module.FaithfullyFlat.tensorProduct_mk_injective (A := R₁) (B := R₂) R₃ h, ?_⟩
  ext x
  change (f x) ⊗ₜ[R₁] (1 : R₃) = (1 : R₂) ⊗ₜ[R₁] (g x)
  have hx₂ : f x = x • (1 : R₂) := by rw [Algebra.smul_def, mul_one]; rfl
  have hx₃ : g x = x • (1 : R₃) := by rw [Algebra.smul_def, mul_one]; rfl
  rw [hx₂, hx₃, TensorProduct.smul_tmul]

/-- If a closed subgroup `Q` of `H₁ ⊗[k] H₂` projects dominantly onto a smooth group `H₁`
(`Q.comap includeLeft = ⊥`), then its scheme-theoretic intersection `Q.map projectLeft` with
the left factor is normal in `H₁`. -/
theorem isNormal_map_projectLeft_of_comap_includeLeft_eq_bot
    {H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH₁ : smoothCommHopfAlgProperty k H₁.obj)
    {Q : HopfIdeal k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)}
    (hcomap : Q.comap
      (Bialgebra.TensorProduct.includeLeft (R := k) (H₁ := H₁) (H₂ := H₂)) = ⊥) :
    (Q.map (Bialgebra.TensorProduct.projectLeft (R := k) (H₁ := H₁) (H₂ := H₂))).IsNormal := by
  let P_ft := FiniteTypeCommHopfAlgCat.quotient (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂) Q
  let P_cat := P_ft.obj
  let _ : Algebra.FiniteType k P_cat := (finiteTypeCommHopfAlgProperty_iff _).mp P_ft.property
  let f₁ : H₁.obj ⟶ P_cat :=
    (FiniteTypeCommHopfAlgCat.includeLeft H₁ H₂).hom ≫ CommHopfAlgCat.mkQuotient _ Q
  have hinj : Function.Injective f₁.hom := by
    rw [RingHom.injective_iff_ker_eq_bot]
    have hker := ker_comp_mkQuotient (FiniteTypeCommHopfAlgCat.includeLeft H₁ H₂).hom Q
    ext x
    rw [RingHom.mem_ker, Ideal.mem_bot]
    have hx_iff : f₁.hom x = 0 ↔ x ∈ ker f₁.hom := (mem_ker f₁.hom).symm
    rw [hx_iff, hker]
    change x ∈ Q.comap (Bialgebra.TensorProduct.includeLeft (R := k) (H₁ := H₁) (H₂ := H₂)) ↔ x = 0
    rw [hcomap, mem_bot]
  have _ : Algebra.IsGeometricallyReduced k H₁.obj :=
    (geometricallyReducedCommHopfAlgProperty_of_smooth k H₁.obj hH₁).isGeometricallyReduced
  have hff : f₁.hom.toAlgHom.toRingHom.FaithfullyFlat :=
    (CommHopfAlgCat.faithfullyFlat_iff_injective_of_isGeometricallyReduced f₁).mpr hinj
  rw [CommHopfAlgCat.isNormal_iff_quotientPointsSubgroup_normal]
  intro A
  refine ⟨fun n hn g ↦ ?_⟩
  obtain ⟨B, _, _, πP, ιA, hιA_inj, hsq⟩ :=
    exists_faithfullyFlat_pushout f₁.hom.toAlgHom g.ofConv hff
  let Bcat := CommAlgCat.of k B
  let Hprod := (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj
  let p_B : WithConv (Hprod →ₐ[k] B) :=
    WithConv.toConv (πP.comp (_root_.CommHopfAlgCat.mkQuotient Hprod Q).hom.toAlgHom)
  have hp_mem : p_B ∈ CommHopfAlgCat.quotientPointsSubgroup Hprod Q Bcat := by
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro q hq
    change πP ((_root_.CommHopfAlgCat.mkQuotient Hprod Q).hom q) = 0
    rw [(_root_.CommHopfAlgCat.mkQuotient_eq_zero_iff Hprod Q q).mpr hq, map_zero]
  have hp_fst :
      (TauCeti.AffineGroup.Product.pointsMulEquiv (R := k) (H₁ := H₁) (H₂ := H₂) (A := Bcat)
        p_B).1 = AlgHom.mapValue (H := H₁.obj) ιA g := by
    apply WithConv.ofConv_injective
    apply AlgHom.ext
    intro x
    simp only [TauCeti.AffineGroup.Product.pointsMulEquiv_apply, BialgHom.mapDomain_apply,
      AlgHom.mapValue_apply, WithConv.ofConv_toConv, AlgHom.comp_apply]
    exact AlgHom.congr_fun hsq x
  let n_B : WithConv (Hprod →ₐ[k] B) :=
    TauCeti.AffineGroup.Product.pointsMulEquiv.symm (AlgHom.mapValue (H := H₁.obj) ιA n, 1)
  have hn_mem : n_B ∈ CommHopfAlgCat.quotientPointsSubgroup Hprod Q Bcat := by
    rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    intro q hq
    have hn_eq : n_B = toConv ((AlgHom.mapValue (H := H₁.obj) ιA n).ofConv.comp
        (Bialgebra.TensorProduct.projectLeft (R := k) (H₁ := H₁) (H₂ := H₂)).toAlgHom) :=
      (TauCeti.AffineGroup.Product.mapDomain_projectLeft (AlgHom.mapValue (H := H₁.obj) ιA n)).symm
    rw [hn_eq]
    have hqn : n.ofConv (Bialgebra.TensorProduct.projectLeft (R := k) q) = 0 :=
      (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hn _
        (mem_toIdeal.mp (by rw [map_toIdeal]; exact Ideal.mem_map_of_mem _ (mem_toIdeal.mpr hq)))
    simp only [WithConv.ofConv_toConv, AlgHom.comp_apply, AlgHom.mapValue_apply,
      BialgHom.coe_toAlgHom, hqn, map_zero]
  let u := p_B * n_B * p_B⁻¹
  have hu_mem : u ∈ CommHopfAlgCat.quotientPointsSubgroup Hprod Q Bcat :=
    (CommHopfAlgCat.quotientPointsSubgroup Hprod Q Bcat).mul_mem
      ((CommHopfAlgCat.quotientPointsSubgroup Hprod Q Bcat).mul_mem hp_mem hn_mem)
      ((CommHopfAlgCat.quotientPointsSubgroup Hprod Q Bcat).inv_mem hp_mem)
  have hu_eq : u = TauCeti.AffineGroup.Product.pointsMulEquiv.symm
      (AlgHom.mapValue (H := H₁.obj) ιA (g * n * g⁻¹), 1) := by
    let eP := TauCeti.AffineGroup.Product.pointsMulEquiv (R := k) (H₁ := H₁) (H₂ := H₂) (A := Bcat)
    apply eP.injective
    rw [MulEquiv.apply_symm_apply]
    have hn_pair : eP n_B = (AlgHom.mapValue (H := H₁.obj) ιA n, 1) :=
      MulEquiv.apply_symm_apply _ _
    have hp_inv : eP p_B⁻¹ = (eP p_B)⁻¹ := map_inv eP p_B
    dsimp only [u]
    rw [map_mul, map_mul, hp_inv, hn_pair]
    ext1
    · dsimp only [eP]
      simp only [Prod.fst_mul, Prod.fst_inv, hp_fst, map_mul, map_inv]
    · simp only [Prod.snd_mul, Prod.snd_inv, mul_one, mul_inv_cancel]
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro y hy
  rw [← mem_toIdeal, map_toIdeal] at hy
  have hle : Ideal.map
      (Bialgebra.TensorProduct.projectLeft (R := k) (H₁ := H₁) (H₂ := H₂) :
        Hprod →+* H₁.obj) Q.toIdeal ≤ RingHom.ker (g * n * g⁻¹).ofConv.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    have huq : u.ofConv q = 0 :=
      (CommHopfAlgCat.mem_quotientPointsSubgroup_iff _ _ _ _).mp hu_mem q (mem_toIdeal.mp hq)
    have hmap_eq : u = toConv ((AlgHom.mapValue (H := H₁.obj) ιA (g * n * g⁻¹)).ofConv.comp
        (Bialgebra.TensorProduct.projectLeft (R := k) (H₁ := H₁) (H₂ := H₂)).toAlgHom) :=
      hu_eq.trans
        (TauCeti.AffineGroup.Product.mapDomain_projectLeft
          (AlgHom.mapValue (H := H₁.obj) ιA (g * n * g⁻¹))).symm
    rw [hmap_eq] at huq
    simp only [WithConv.ofConv_toConv, AlgHom.comp_apply, AlgHom.mapValue_apply,
      BialgHom.coe_toAlgHom] at huq
    exact RingHom.mem_ker.mpr (hιA_inj (huq.trans (map_zero ιA).symm))
  exact RingHom.mem_ker.mp (hle hy)

/-- Symmetric right-factor version of `isNormal_map_projectLeft_of_comap_includeLeft_eq_bot`:
if `Q.comap includeRight = ⊥` and `H₂` is smooth, then `Q.map projectRight` is normal in `H₂`.
-/
theorem isNormal_map_projectRight_of_comap_includeRight_eq_bot
    {H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH₂ : smoothCommHopfAlgProperty k H₂.obj)
    {Q : HopfIdeal k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)}
    (hcomap : Q.comap
      (Bialgebra.TensorProduct.includeRight (R := k) (H₁ := H₁) (H₂ := H₂)) = ⊥) :
    (Q.map (Bialgebra.TensorProduct.projectRight (R := k) (H₁ := H₁) (H₂ := H₂))).IsNormal := by
  let c : H₁ ⊗[k] H₂ ≃ₐc[k] H₂ ⊗[k] H₁ := Bialgebra.TensorProduct.comm k H₁ H₂
  let Q' : HopfIdeal k (FiniteTypeCommHopfAlgCat.tensorProduct H₂ H₁) := Q.map c.toBialgHom
  have hc_inj : Q'.comap Bialgebra.TensorProduct.includeLeft = ⊥ := by
    apply ext
    intro y
    rw [mem_comap, mem_bot, ← mem_toIdeal, map_toIdeal]
    have hl : Bialgebra.TensorProduct.includeLeft (R := k) (H₁ := H₂) (H₂ := H₁) y =
        c.toBialgHom
          (Bialgebra.TensorProduct.includeRight (R := k) (H₁ := H₁) (H₂ := H₂) y) := by
      rw [Bialgebra.TensorProduct.includeLeft_apply, Bialgebra.TensorProduct.includeRight_apply]
      rfl
    have hcsurj : Function.Surjective (c.toBialgHom : H₁.obj ⊗[k] H₂.obj →+* H₂.obj ⊗[k] H₁.obj) :=
      c.surjective
    rw [hl, Ideal.mem_map_iff_of_surjective _ hcsurj]
    exact ⟨fun ⟨z, hz, hcz⟩ ↦ by
        rw [c.injective hcz, mem_toIdeal, ← mem_comap, hcomap, mem_bot] at hz
        exact hz,
      fun hy ↦ ⟨_, mem_toIdeal.mpr (by rw [← mem_comap, hcomap, mem_bot]; exact hy), rfl⟩⟩
  have hnorm :=
    isNormal_map_projectLeft_of_comap_includeLeft_eq_bot (H₁ := H₂) (H₂ := H₁) hH₂ hc_inj
  have hmap_eq : Q'.map (Bialgebra.TensorProduct.projectLeft (R := k) (H₁ := H₂) (H₂ := H₁)) =
      Q.map (Bialgebra.TensorProduct.projectRight (R := k) (H₁ := H₁) (H₂ := H₂)) := by
    rw [HopfIdeal.map_map]
    have hcomp : (Bialgebra.TensorProduct.projectLeft (R := k) (H₁ := H₂) (H₂ := H₁)).comp
        c.toBialgHom =
        Bialgebra.TensorProduct.projectRight (R := k) (H₁ := H₁) (H₂ := H₂) := by
      apply BialgHom.ext
      intro z
      refine TensorProduct.inductionOn z (fun x y ↦ ?_) (fun u v hu hv ↦ by
        rw [map_add, map_add, hu, hv])
      change Bialgebra.TensorProduct.projectLeft (R := k) (y ⊗ₜ[k] x) =
        Bialgebra.TensorProduct.projectRight (R := k) (x ⊗ₜ[k] y)
      simp
    apply ext
    intro z
    rw [← mem_toIdeal, ← mem_toIdeal, map_toIdeal, map_toIdeal, hcomp]
  rwa [← hmap_eq]

end BorelAndParabolicProjections

/-! ### 2. Parabolic Projections of Nontrivial Product Parabolics -/

section ProductParabolicProjections

/-- Over an arbitrary field, any nontrivial parabolic subgroup `Q ≠ ⊥` of the product
`H₁ ⊗[k] H₂` of two smooth geometrically connected finite-type affine groups projects to a
parabolic subgroup on each factor, with at least one factor projection nonzero. -/
theorem isParabolic_comap_includeLeft_and_right_of_ne_bot
    {k : Type u} [Field k]
    {H₁ H₂ : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH₁ : smoothCommHopfAlgProperty k H₁.obj)
    (hH₂ : smoothCommHopfAlgProperty k H₂.obj)
    (hc₁ : geometricallyConnectedCommHopfAlgProperty k H₁.obj)
    (hc₂ : geometricallyConnectedCommHopfAlgProperty k H₂.obj)
    (Q : HopfIdeal k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂))
    (hQ : @IsParabolic k _ (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj
      (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).property Q)
    (hQ_ne : Q ≠ ⊥) :
    IsParabolic k H₁.obj
        (Q.comap (Bialgebra.TensorProduct.includeLeft (R := k) (H₁ := H₁) (H₂ := H₂))) ∧
      IsParabolic k H₂.obj
        (Q.comap (Bialgebra.TensorProduct.includeRight (R := k) (H₁ := H₁) (H₂ := H₂))) ∧
      (Q.comap (Bialgebra.TensorProduct.includeLeft (R := k) (H₁ := H₁) (H₂ := H₂)) ≠ ⊥ ∨
        Q.comap (Bialgebra.TensorProduct.includeRight (R := k) (H₁ := H₁) (H₂ := H₂)) ≠ ⊥) := by
  let _ : Algebra.FiniteType k (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj :=
    (finiteTypeCommHopfAlgProperty_iff _).mp
      (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).property
  refine ⟨IsParabolic.comap_includeLeft hQ, IsParabolic.comap_includeRight hQ, ?_⟩
  by_contra hboth
  rw [not_or, not_ne_iff, not_ne_iff] at hboth
  rcases hboth with ⟨hL_bot, hR_bot⟩
  apply hQ_ne
  let K := AlgebraicClosure k
  let e := FiniteTypeCommHopfAlgCat.baseChangeTensorProductIso K H₁ H₂
  let H₁K := FiniteTypeCommHopfAlgCat.baseChange (K := K) H₁
  let H₂K := FiniteTypeCommHopfAlgCat.baseChange (K := K) H₂
  let _ : Algebra.FiniteType K (FiniteTypeCommHopfAlgCat.tensorProduct H₁K H₂K).obj :=
    (finiteTypeCommHopfAlgProperty_iff _).mp
      (FiniteTypeCommHopfAlgCat.tensorProduct H₁K H₂K).property
  let QK : HopfIdeal K (FiniteTypeCommHopfAlgCat.tensorProduct H₁K H₂K) :=
    (CommHopfAlgCat.baseChangeHopfIdeal (K := K) Q).comapOfSurjective
      (FiniteTypeCommHopfAlgCat.toBialgHom e.inv)
      (ConcreteCategory.bijective_of_isIso e.inv).2
  have hQK_par :
      IsParabolicOverAlgClosed K (FiniteTypeCommHopfAlgCat.tensorProduct H₁K H₂K) QK := by
    simpa only [Iso.symm_hom] using
      ((isParabolic_iff_isParabolicOverAlgClosed_baseChange k _ Q).mp hQ).comapOfIso e.symm
  obtain ⟨B, hB, hQB⟩ := hQK_par.exists_le_isBorelOverAlgClosed
  obtain ⟨hB_eq, hB₁, hB₂⟩ := hB.eq_prodIdeal
  let B₁ := B.comap (Bialgebra.TensorProduct.includeLeft (R := K) (H₁ := H₁K) (H₂ := H₂K))
  let B₂ := B.comap (Bialgebra.TensorProduct.includeRight (R := K) (H₁ := H₁K) (H₂ := H₂K))
  have hQL_bot : QK.comap
      (Bialgebra.TensorProduct.includeLeft (R := K) (H₁ := H₁K) (H₂ := H₂K)) = ⊥ := by
    rw [← baseChangeHopfIdeal_comap_includeLeft K H₁ H₂ Q, hL_bot]
    exact CommHopfAlgCat.baseChangeHopfIdeal_bot (K := K)
  have hQR_bot : QK.comap
      (Bialgebra.TensorProduct.includeRight (R := K) (H₁ := H₁K) (H₂ := H₂K)) = ⊥ := by
    rw [← baseChangeHopfIdeal_comap_includeRight K H₁ H₂ Q, hR_bot]
    exact CommHopfAlgCat.baseChangeHopfIdeal_bot (K := K)
  have hH₁K : smoothCommHopfAlgProperty K H₁K.obj := by
    let _ : Algebra.Smooth k H₁.obj := (smoothCommHopfAlgProperty_iff _).mp hH₁
    exact (smoothCommHopfAlgProperty_iff _).mpr inferInstance
  have hH₂K : smoothCommHopfAlgProperty K H₂K.obj := by
    let _ : Algebra.Smooth k H₂.obj := (smoothCommHopfAlgProperty_iff _).mp hH₂
    exact (smoothCommHopfAlgProperty_iff _).mpr inferInstance
  have hc₁K : geometricallyConnectedCommHopfAlgProperty K H₁K.obj :=
    geometricallyConnectedCommHopfAlgProperty.baseChange k K H₁.obj hc₁
  have hc₂K : geometricallyConnectedCommHopfAlgProperty K H₂K.obj :=
    geometricallyConnectedCommHopfAlgProperty.baseChange k K H₂.obj hc₂
  have hQL_le : QK.map (Bialgebra.TensorProduct.projectLeft (R := K) (H₁ := H₁K) (H₂ := H₂K)) ≤
      B₁ := by
    have hm := map_mono (Bialgebra.TensorProduct.projectLeft (R := K) (H₁ := H₁K) (H₂ := H₂K)) hQB
    rwa [hB_eq, map_projectLeft_prodIdeal] at hm
  have hQR_le : QK.map (Bialgebra.TensorProduct.projectRight (R := K) (H₁ := H₁K) (H₂ := H₂K)) ≤
      B₂ := by
    have hm := map_mono (Bialgebra.TensorProduct.projectRight (R := K) (H₁ := H₁K) (H₂ := H₂K)) hQB
    rwa [hB_eq, map_projectRight_prodIdeal] at hm
  have hQK_bot : QK = ⊥ :=
    eq_bot_of_map_projectLeft_eq_bot_of_map_projectRight_eq_bot
      (eq_bot_of_isNormal_of_le_isBorelOverAlgClosed hH₁K hc₁K
        (isNormal_map_projectLeft_of_comap_includeLeft_eq_bot hH₁K hQL_bot) hB₁ hQL_le)
      (eq_bot_of_isNormal_of_le_isBorelOverAlgClosed hH₂K hc₂K
        (isNormal_map_projectRight_of_comap_includeRight_eq_bot hH₂K hQR_bot) hB₂ hQR_le)
  have hbase_bot : CommHopfAlgCat.baseChangeHopfIdeal (K := K) Q = ⊥ := by
    apply ext
    intro x
    rw [mem_bot]
    refine ⟨fun hx ↦ ?_,
      fun hx ↦ hx ▸ (CommHopfAlgCat.baseChangeHopfIdeal (K := K) Q).toIdeal.zero_mem⟩
    have hcomp : ∀ z, FiniteTypeCommHopfAlgCat.toBialgHom e.inv
        (FiniteTypeCommHopfAlgCat.toBialgHom e.hom z) = z := fun z ↦ by
      change (e.hom ≫ e.inv).hom.hom z = z
      rw [e.hom_inv_id]
      rfl
    have hy : FiniteTypeCommHopfAlgCat.toBialgHom e.hom x ∈ QK := by
      rw [mem_comapOfSurjective, hcomp]
      exact hx
    rw [hQK_bot, mem_bot] at hy
    have hx0 := congrArg (FiniteTypeCommHopfAlgCat.toBialgHom e.inv) hy
    rw [hcomp, map_zero] at hx0
    exact hx0
  exact CommHopfAlgCat.baseChangeHopfIdeal_injective (K := K)
    (hbase_bot.trans (CommHopfAlgCat.baseChangeHopfIdeal_bot (K := K)).symm)

end ProductParabolicProjections

/-! ### 3. Active `[Nontrivial]` Witness and Disconnected Counterexample -/

section WitnessesAndCounterexamples

private lemma gl2_upperTriangular_ne_bot (K : Type) [Field K] :
    (TauCeti.GeneralLinear.UpperTriangular.definingHopfIdeal K 2 :
      HopfIdeal K (FiniteTypeCommHopfAlgCat.of K
        (TauCeti.GeneralLinear.coordinateHopfAlgebra K 2))) ≠ ⊥ := by
  intro hbot
  let x : TauCeti.GeneralLinear.coordinateHopfAlgebra K 2 :=
    TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv K 2
      (TauCeti.GeneralLinear.coordinateRingMap K 2 (MvPolynomial.X ((1 : Fin 2), (0 : Fin 2))))
  have hx_mem : x ∈ TauCeti.GeneralLinear.UpperTriangular.definingHopfIdeal K 2 := by
    rw [← mem_toIdeal, TauCeti.GeneralLinear.UpperTriangular.definingHopfIdeal_toIdeal]
    apply Ideal.subset_span
    rw [TauCeti.GeneralLinear.UpperTriangular.mem_definingRelationSet_iff]
    exact ⟨1, 0, by decide, rfl⟩
  rw [hbot] at hx_mem
  have hx_zero : x = 0 := hx_mem
  let sMat : Matrix (Fin 2) (Fin 2) K := ![![0, 1], ![1, 0]]
  have hdet : IsUnit sMat.det := by
    have hd : sMat.det = -1 := by rw [Matrix.det_fin_two]; norm_num [sMat]
    rw [hd]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  let sGL : GL (Fin 2) K := Matrix.GeneralLinearGroup.mk'' sMat hdet
  let g := (TauCeti.GeneralLinear.pointsMulEquiv (R := K) (A := K) 2).symm sGL
  have hval := congrArg (fun z ↦ g.ofConv z) hx_zero
  rw [map_zero] at hval
  have hentry : g.ofConv x = (sGL : Matrix (Fin 2) (Fin 2) K) 1 0 := by
    have hg := TauCeti.GeneralLinear.pointsMulEquiv_apply 2 g
    have hmat : ((TauCeti.GeneralLinear.pointToGeneralLinear 2 g : GL (Fin 2) K) :
        Matrix (Fin 2) (Fin 2) K) 1 0 = (sGL : Matrix (Fin 2) (Fin 2) K) 1 0 := by
      rw [← hg, MulEquiv.apply_symm_apply]
    simpa [x, TauCeti.GeneralLinear.pointToGeneralLinear_apply] using hmat
  have h1 : (sMat 1 0 : K) = 1 := by simp [sMat]
  have h1' : ((sGL : Matrix (Fin 2) (Fin 2) K) 1 0) = 1 := by simpa [sGL] using h1
  rw [hentry, h1'] at hval
  exact one_ne_zero hval

/-- Positive `[Nontrivial]` witness for `isParabolic_comap_includeLeft_and_right_of_ne_bot`:
over `ℚ`, `GL₂ × GL₂` has a nontrivial parabolic `Q ≠ ⊥` whose factor projections are parabolic
and at least one is nonzero. -/
theorem exists_gl2_prod_isParabolic_comap_ne_bot :
    ∃ (H₁ H₂ : FiniteTypeCommHopfAlgCat.{0, 0} ℚ)
      (Q : HopfIdeal ℚ (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)),
      smoothCommHopfAlgProperty ℚ H₁.obj ∧
        smoothCommHopfAlgProperty ℚ H₂.obj ∧
        geometricallyConnectedCommHopfAlgProperty ℚ H₁.obj ∧
        geometricallyConnectedCommHopfAlgProperty ℚ H₂.obj ∧
        @IsParabolic ℚ _ (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj
          (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).property Q ∧
        Q ≠ ⊥ ∧
        IsParabolic ℚ H₁.obj
          (Q.comap (Bialgebra.TensorProduct.includeLeft (R := ℚ) (H₁ := H₁) (H₂ := H₂))) ∧
        IsParabolic ℚ H₂.obj
          (Q.comap (Bialgebra.TensorProduct.includeRight (R := ℚ) (H₁ := H₁) (H₂ := H₂))) ∧
        (Q.comap (Bialgebra.TensorProduct.includeLeft (R := ℚ) (H₁ := H₁) (H₂ := H₂)) ≠ ⊥ ∨
          Q.comap (Bialgebra.TensorProduct.includeRight (R := ℚ) (H₁ := H₁) (H₂ := H₂)) ≠ ⊥) := by
  let H : FiniteTypeCommHopfAlgCat.{0, 0} ℚ :=
    FiniteTypeCommHopfAlgCat.of ℚ (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ 2)
  let P₁ : HopfIdeal ℚ H := TauCeti.GeneralLinear.UpperTriangular.definingHopfIdeal ℚ 2
  let Q : HopfIdeal ℚ (FiniteTypeCommHopfAlgCat.tensorProduct H H) := prodIdeal P₁ ⊥
  have hsm : smoothCommHopfAlgProperty ℚ H.obj :=
    (smoothCommHopfAlgProperty_iff _).mpr inferInstance
  have hc : geometricallyConnectedCommHopfAlgProperty ℚ H.obj :=
    TauCeti.GeneralLinear.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra ℚ 2
  have hQ_ne : Q ≠ ⊥ := (prodIdeal_bot_ne_bot_iff P₁).mpr (gl2_upperTriangular_ne_bot ℚ)
  have hQ_par : @IsParabolic ℚ _ (FiniteTypeCommHopfAlgCat.tensorProduct H H).obj
      (FiniteTypeCommHopfAlgCat.tensorProduct H H).property Q :=
    IsParabolic.prodIdeal_bot
      (TauCeti.GeneralLinear.UpperTriangular.isBorel_definingHopfIdeal ℚ 2).isParabolic hsm
  obtain ⟨hL, hR, hne⟩ :=
    isParabolic_comap_includeLeft_and_right_of_ne_bot hsm hsm hc hc Q hQ_par hQ_ne
  exact ⟨H, H, Q, hsm, hsm, hc, hc, hQ_par, hQ_ne, hL, hR, hne⟩

private lemma not_geometricallyConnected_constantMul2 (k : Type) [Field k] :
    ¬ geometricallyConnectedCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.of k
        (TauCeti.ConstantGroup.coordinateRing k (Multiplicative (ZMod 2)))).obj := by
  intro hc
  let G := Multiplicative (ZMod 2)
  let H : FiniteTypeCommHopfAlgCat.{0, 0} k :=
    FiniteTypeCommHopfAlgCat.of k (TauCeti.ConstantGroup.coordinateRing k G)
  let e := TauCeti.ConstantGroup.functionAlgEquiv k G
  have htriv := TauCeti.ConstantGroup.bialgHom_eq_unit_comp_counit_of_connected G
    hc.connectedSpace (BialgHom.id k H.obj)
  let g := e.symm (fun i : G ↦ if i = 1 then (1 : k) else 0)
  have hcounit : Coalgebra.counit (R := k) g = 1 := by
    rw [TauCeti.ConstantGroup.counit_apply, e.apply_symm_apply]
    simp
  have h0 := BialgHom.congr_fun htriv g
  have hval : ((Bialgebra.unitBialgHom k H.obj).comp (Bialgebra.counitBialgHom k H.obj)) g =
      algebraMap k H.obj 1 := by
    change algebraMap k H.obj (Coalgebra.counit (R := k) g) = _
    rw [hcounit]
  rw [BialgHom.id_apply, hval, map_one] at h0
  have h1 := congrArg (fun z : H.obj ↦ e z (Multiplicative.ofAdd (1 : ZMod 2))) h0
  have hne : (Multiplicative.ofAdd (1 : ZMod 2) : G) ≠ 1 := by decide
  rw [e.apply_symm_apply] at h1
  simp [hne] at h1

private lemma delta_idempotent {R G : Type*} [CommRing R] [Finite G] (g : G) :
    IsIdempotentElem (TauCeti.ConstantGroup.delta R G g) := by
  classical
  apply (TauCeti.ConstantGroup.functionAlgEquiv R G).injective
  ext x
  by_cases hx : x = g <;> simp [hx]

/-- Sharpness counterexample for `isParabolic_comap_includeLeft_and_right_of_ne_bot`: for the
disconnected smooth finite-type group `H := ConstantGroup (Multiplicative (ZMod 2))` over `ℚ`,
the diagonal subgroup `Q := ker (Bialgebra.mulBialgHom ℚ H)` is parabolic and nonzero (`Q ≠ ⊥`),
yet both factor projections `Q.comap includeLeft` and `Q.comap includeRight` vanish (`= ⊥`). -/
theorem exists_disconnected_isParabolic_ne_bot_comap_eq_bot :
    ∃ (H₁ H₂ : FiniteTypeCommHopfAlgCat.{0, 0} ℚ)
      (Q : HopfIdeal ℚ (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂)),
      smoothCommHopfAlgProperty ℚ H₁.obj ∧
        smoothCommHopfAlgProperty ℚ H₂.obj ∧
        (¬ geometricallyConnectedCommHopfAlgProperty ℚ H₁.obj ∧
          ¬ geometricallyConnectedCommHopfAlgProperty ℚ H₂.obj) ∧
        @IsParabolic ℚ _ (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).obj
          (FiniteTypeCommHopfAlgCat.tensorProduct H₁ H₂).property Q ∧
        Q ≠ ⊥ ∧
        Q.comap (Bialgebra.TensorProduct.includeLeft (R := ℚ) (H₁ := H₁) (H₂ := H₂)) = ⊥ ∧
        Q.comap (Bialgebra.TensorProduct.includeRight (R := ℚ) (H₁ := H₁) (H₂ := H₂)) = ⊥ := by
  let G := Multiplicative (ZMod 2)
  let H : FiniteTypeCommHopfAlgCat.{0, 0} ℚ :=
    FiniteTypeCommHopfAlgCat.of ℚ (TauCeti.ConstantGroup.coordinateRing ℚ G)
  let P := FiniteTypeCommHopfAlgCat.tensorProduct H H
  let _ : Algebra.FiniteType ℚ P.obj := (finiteTypeCommHopfAlgProperty_iff _).mp P.property
  let μ : P.obj ⟶ H.obj := _root_.CommHopfAlgCat.ofHom (Bialgebra.mulBialgHom ℚ H.obj)
  let Q : HopfIdeal ℚ P := ker μ.hom
  have hsm : smoothCommHopfAlgProperty ℚ H.obj := smoothCommHopfAlgProperty_of_charZero ℚ H.obj
  have hnotc := not_geometricallyConnected_constantMul2 ℚ
  have hL : Q.comap (FiniteTypeCommHopfAlgCat.toBialgHom
      (FiniteTypeCommHopfAlgCat.includeLeft H H)) = ⊥ := by
    apply ext
    intro x
    rw [mem_comap, mem_ker, mem_bot]
    change Bialgebra.mulBialgHom ℚ H.obj
      (Bialgebra.TensorProduct.includeLeft (R := ℚ) (H₁ := H.obj) (H₂ := H.obj) x) = 0 ↔ x = 0
    simp
  have hR : Q.comap (FiniteTypeCommHopfAlgCat.toBialgHom
      (FiniteTypeCommHopfAlgCat.includeRight H H)) = ⊥ := by
    apply ext
    intro x
    rw [mem_comap, mem_ker, mem_bot]
    change Bialgebra.mulBialgHom ℚ H.obj
      (Bialgebra.TensorProduct.includeRight (R := ℚ) (H₁ := H.obj) (H₂ := H.obj) x) = 0 ↔ x = 0
    simp
  have hQ_ne : Q ≠ ⊥ := by
    intro hbot
    let e := TauCeti.ConstantGroup.functionAlgEquiv ℚ G
    let g₁ : G := Multiplicative.ofAdd (1 : ZMod 2)
    let x := e.symm (fun i : G ↦ if i = 1 then (1 : ℚ) else 0)
    let z : P.obj := x ⊗ₜ[ℚ] (1 : H.obj) - (1 : H.obj) ⊗ₜ[ℚ] x
    have hzQ : z ∈ Q := by
      rw [mem_ker]
      change Bialgebra.mulBialgHom ℚ H.obj (x ⊗ₜ[ℚ] 1 - 1 ⊗ₜ[ℚ] x) = 0
      simp [map_sub]
    rw [hbot, mem_bot] at hzQ
    let evalPair : P.obj →ₐ[ℚ] ℚ :=
      Algebra.TensorProduct.lift (TauCeti.ConstantGroup.eval ℚ G 1)
        (TauCeti.ConstantGroup.eval ℚ G g₁) (fun _ _ ↦ .all _ _)
    have h0 := congrArg evalPair hzQ
    have hne : g₁ ≠ 1 := by decide
    have hx1 : TauCeti.ConstantGroup.eval ℚ G 1 x = 1 := by
      rw [TauCeti.ConstantGroup.eval_apply, e.apply_symm_apply]
      simp
    have hxg1 : TauCeti.ConstantGroup.eval ℚ G g₁ x = 0 := by
      rw [TauCeti.ConstantGroup.eval_apply, e.apply_symm_apply]
      simp [hne]
    change evalPair (x ⊗ₜ[ℚ] (1 : H.obj) - (1 : H.obj) ⊗ₜ[ℚ] x) = evalPair 0 at h0
    rw [map_sub, map_zero] at h0
    dsimp only [evalPair] at h0
    rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_one, map_one,
      mul_one, one_mul, hx1, hxg1, sub_zero] at h0
    exact one_ne_zero h0
  have hQ_par : IsParabolic ℚ P.obj Q := by
    let K := AlgebraicClosure ℚ
    let C := FiniteTypeCommHopfAlgCat.baseChange (K := K) P
    refine (isParabolic_iff ℚ P.obj Q).mpr
      ⟨smoothCommHopfAlgProperty_of_charZero ℚ _, augmentation K C, ?_, le_augmentation K C _⟩
    rw [isBorelOverAlgClosed_iff]
    refine ⟨inferInstance, isBorelCandidate_augmentation C, fun J hJ _ ↦ ?_⟩
    let f : C.obj ⟶ CommHopfAlgCat.quotient C.obj J := CommHopfAlgCat.mkQuotient C.obj J
    have hconn : ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.quotient C.obj J)) :=
      hJ.geometricallyConnected.connectedSpace
    let _ : ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.quotient C.obj J)) := hconn
    have hdelta_span : ∀ u : H.obj,
        u = ∑ g : G, TauCeti.ConstantGroup.functionAlgEquiv ℚ G u g •
          TauCeti.ConstantGroup.delta ℚ G g := by
      intro u
      apply (TauCeti.ConstantGroup.functionAlgEquiv ℚ G).injective
      ext h
      simp [Finset.sum_apply]
    have hgen : ∀ a b : G,
        f.hom ((1 : K) ⊗ₜ[ℚ] (TauCeti.ConstantGroup.delta ℚ G a ⊗ₜ[ℚ]
            TauCeti.ConstantGroup.delta ℚ G b)) =
          algebraMap K (CommHopfAlgCat.quotient C.obj J)
            (Coalgebra.counit (R := K) ((1 : K) ⊗ₜ[ℚ]
              (TauCeti.ConstantGroup.delta ℚ G a ⊗ₜ[ℚ] TauCeti.ConstantGroup.delta ℚ G b))) := by
      intro a b
      let da : H.obj := TauCeti.ConstantGroup.delta ℚ G a
      let db : H.obj := TauCeti.ConstantGroup.delta ℚ G b
      let pab : P.obj := da ⊗ₜ[ℚ] db
      let d : C.obj := (1 : K) ⊗ₜ[ℚ] pab
      have hidem : IsIdempotentElem (f.hom d) := by
        apply IsIdempotentElem.map
        change d * d = d
        dsimp only [d, pab]
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.TensorProduct.tmul_mul_tmul]
        congr 2
        · exact (delta_idempotent a).eq
        · exact (delta_idempotent b).eq
      rcases hidem.eq_zero_or_eq_one_of_preconnectedSpace with hz | ho
      · have hcounit : Coalgebra.counit (R := K) d = 0 := by
          have hc0 := congrArg (Coalgebra.counit (R := K)) hz
          simpa [CoalgHomClass.counit_comp_apply] using hc0
        rw [hz, hcounit, map_zero]
      · have hcounit : Coalgebra.counit (R := K) d = 1 := by
          have hc1 := congrArg (Coalgebra.counit (R := K)) ho
          simpa [CoalgHomClass.counit_comp_apply] using hc1
        rw [ho, hcounit, map_one]
    have htriv : ∀ z : C.obj,
        f.hom z = algebraMap K (CommHopfAlgCat.quotient C.obj J) (Coalgebra.counit (R := K) z) := by
      intro z
      refine TensorProduct.inductionOn z (fun r p ↦ ?_) (fun x y hx hy ↦ by simp [hx, hy])
      have hr : (r ⊗ₜ[ℚ] p : C.obj) = r • ((1 : K) ⊗ₜ[ℚ] p : C.obj) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hr, map_smul, map_smul, smul_eq_mul, map_mul, ← Algebra.smul_def]
      congr 1
      refine TensorProduct.inductionOn p (fun u v ↦ ?_)
        (fun u v hu hv ↦ by simp [TensorProduct.tmul_add, hu, hv])
      rw [hdelta_span u, hdelta_span v]
      simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
      rw [← algebraMap_smul K, map_smul, map_smul, hgen b a, smul_eq_mul,
        Algebra.smul_def, ← map_mul]
    intro x hx
    have hfx : f.hom x = 0 := by
      rw [htriv x, (mem_augmentation K C.obj).mp hx, map_zero]
    exact (CommHopfAlgCat.mkQuotient_eq_zero_iff C.obj J x).mp hfx
  exact ⟨H, H, Q, hsm, hsm, ⟨hnotc, hnotc⟩, hQ_par, hQ_ne, hL, hR⟩

end WitnessesAndCounterexamples

end TauCeti.HopfIdeal

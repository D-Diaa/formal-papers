module

public import PaperLib.Algebra.Tropical.Hypersurface.Configuration
public import PaperLib.Algebra.Tropical.Hypersurface.Defs
public import PaperLib.Algebra.Tropical.Hypersurface.EdgeHyperplane
public import PaperLib.Algebra.Tropical.RecessionFan
public import TauCeti.Geometry.Toric.Algebraic.Cone.Sublattice

import Mathlib.Algebra.Module.Submodule.Union
import TauCeti.Geometry.Convex.Cone.Face.Basic

/-!
# Saturated Cone Lattices, Rational Cones, and Outward Primitive Ridge Generators

This module develops finite subspace avoidance over infinite fields
(`Submodule.exists_mem_and_forall_notMem`), integral lattice embeddings of $\mathbb{Z}^n$ in
$\mathbb{R}^n$, saturated cone sublattices (`PointedCone.coneLattice`), lattice-rational
polyhedral cones (`PointedCone.IsRationalCone`), rational ray cones (`PointedCone.intRay`), and
outward primitive ridge generators along codimension-one extremal faces
(`PointedCone.IsOutwardRidgeGenerator`), including lattice-rank equality
$\mathrm{rk}_{\mathbb{Z}}(N_\sigma) = \dim(\sigma)$, existence and uniqueness modulo $N_\tau$ of
outward primitive ridge generators, and $2$D separation witnesses on $\mathbb{R}^2$.

## Main declarations

- `Submodule.exists_mem_and_forall_notMem`, `isIntegralLattice_intVecToRealAddHom`,
  `linearIndependent_intVecToReal_comp_iff`
- `PointedCone.coneLattice`, `PointedCone.IsRationalCone`, `PointedCone.intRay`,
  `PointedCone.IsRationalCone.isHPolyhedral`,
  `PointedCone.IsRationalCone.finrank_coneLattice_eq_coneDim`,
  `PointedCone.IsRationalCone.of_isFaceOf`
- `PointedCone.IsOutwardRidgeGenerator`,
  `PointedCone.sub_mem_coneLattice_of_isOutwardRidgeGenerator`,
  `PointedCone.IsRationalCone.exists_isOutwardRidgeGenerator`,
  `PointedCone.isOutwardRidgeGenerator_bot_intRay`
- `PointedCone.not_isRationalCone_strictHalfspaceCone2D`,
  `PointedCone.exists_isRationalCone_nontrivial`,
  `PointedCone.exists_not_isRationalCone_nontrivial`
-/

@[expose] public section

namespace Submodule

/-- Over an infinite field $K$, if a submodule $L \le V$ is not contained in $W_i$ for any $i \in S$
($S$ finite), then there exists $x \in L$ avoiding every $W_i$ ($i \in S$). -/
theorem exists_mem_and_forall_notMem {K V : Type*} [Field K] [Infinite K] [AddCommGroup V]
    [Module K V] {L : Submodule K V} {ι : Type*} (S : Finset ι) {W : ι → Submodule K V}
    (hW : ∀ i ∈ S, ¬ (L ≤ W i)) :
    ∃ x ∈ L, ∀ i ∈ S, x ∉ W i := by
  have hne : ∀ i : S, (W i.1).comap L.subtype ≠ ⊤ := fun i htop ↦
    hW i.1 i.2 fun x hx ↦ by
      have hmem : (⟨x, hx⟩ : L) ∈ (⊤ : Submodule K L) := trivial
      rw [← htop] at hmem
      exact hmem
  obtain ⟨⟨x, hxL⟩, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i : S ↦ (W i.1).comap L.subtype) hne
  exact ⟨x, hxL, fun i hi ↦ hx ⟨i, hi⟩⟩

end Submodule

/-- Coordinatewise casting `intVecToRealAddHom : (Fin n → ℤ) →+ (Fin n → ℝ)` exhibits
$\mathbb{Z}^n$ as an integral lattice in $\mathbb{R}^n$. -/
theorem isIntegralLattice_intVecToRealAddHom {n : ℕ} :
    TauCeti.Toric.IsIntegralLattice (intVecToRealAddHom (n := n)) :=
  TauCeti.Toric.isIntegralLattice_of_basis (Pi.basisFun ℤ (Fin n)) (Pi.basisFun ℝ (Fin n))
    fun j ↦ by ext i; simp [Pi.basisFun_apply, Pi.single_apply]

/-- A family of integer vectors $v_j \in \mathbb{Z}^n$ is $\mathbb{Z}$-linearly independent iff its
coordinatewise real image $j \mapsto \iota(v_j) \in \mathbb{R}^n$ is $\mathbb{R}$-linearly
independent. -/
@[simp]
theorem linearIndependent_intVecToReal_comp_iff {n : ℕ} {ι : Type*} {v : ι → Fin n → ℤ} :
    LinearIndependent ℝ (fun j ↦ intVecToReal (v j)) ↔ LinearIndependent ℤ v :=
  TauCeti.Toric.linearIndependent_comp_iff_of_liftBaseChange_injective
    isIntegralLattice_intVecToRealAddHom.isBaseChange.liftBaseChange_injective

namespace PointedCone

section

variable {n : ℕ}

/-- Saturated cone lattice $N_\sigma = \{v \in \mathbb{Z}^n \mid \iota(v) \in
\mathrm{span}_{\mathbb{R}}(\sigma)\} \le \mathbb{Z}^n$ of a pointed cone $\sigma \subseteq
\mathbb{R}^n$. -/
def coneLattice (σ : PointedCone ℝ (Fin n → ℝ)) : AddSubgroup (Fin n → ℤ) :=
  TauCeti.Toric.coneSublattice intVecToRealAddHom σ

/-- Defining formula for `PointedCone.coneLattice`. -/
lemma coneLattice_def (σ : PointedCone ℝ (Fin n → ℝ)) :
    σ.coneLattice = TauCeti.Toric.coneSublattice intVecToRealAddHom σ := rfl

/-- Membership in `σ.coneLattice` holds iff `intVecToReal v ∈ σ.coneSpan`. -/
@[simp, grind =]
lemma mem_coneLattice_iff {σ : PointedCone ℝ (Fin n → ℝ)} {v : Fin n → ℤ} :
    v ∈ σ.coneLattice ↔ intVecToReal v ∈ σ.coneSpan := by
  rw [coneLattice_def, TauCeti.Toric.mem_coneSublattice, coe_intVecToRealAddHom, coneSpan_def]

/-- Monotonicity of `PointedCone.coneLattice` with respect to cone inclusion. -/
lemma coneLattice_mono {σ τ : PointedCone ℝ (Fin n → ℝ)} (h : τ ≤ σ) :
    τ.coneLattice ≤ σ.coneLattice :=
  fun _ hv ↦ mem_coneLattice_iff.mpr (coneSpan_mono h (mem_coneLattice_iff.mp hv))

/-- Saturation of `coneLattice`: if $k \cdot v \in N_\sigma$ with $k \ne 0$ in $\mathbb{Z}$, then
$v \in N_\sigma$. -/
theorem mem_coneLattice_of_zsmul_mem {σ : PointedCone ℝ (Fin n → ℝ)} {k : ℤ} (hk : k ≠ 0)
    {v : Fin n → ℤ} (hv : k • v ∈ σ.coneLattice) : v ∈ σ.coneLattice := by
  rw [mem_coneLattice_iff] at hv ⊢
  rw [intVecToReal_zsmul] at hv
  simpa [inv_smul_smul₀ (Int.cast_ne_zero.mpr hk : (k : ℝ) ≠ 0)] using
    σ.coneSpan.smul_mem (k : ℝ)⁻¹ hv

/-- The saturated cone lattice of the zero cone $\bot$ is trivial. -/
@[simp] lemma coneLattice_bot : (⊥ : PointedCone ℝ (Fin n → ℝ)).coneLattice = ⊥ := by
  ext v; simp [← intVecToReal_zero]

/-- The saturated cone lattice of the full space cone $\top$ is all of $\mathbb{Z}^n$. -/
@[simp] lemma coneLattice_top : (⊤ : PointedCone ℝ (Fin n → ℝ)).coneLattice = ⊤ := by
  ext v; simp

/-- A pointed cone $\sigma \subseteq \mathbb{R}^n$ is *rational* (`PointedCone.IsRationalCone`) if
it is the conical hull of finitely many integer vectors in $\mathbb{Z}^n$. -/
def IsRationalCone (σ : PointedCone ℝ (Fin n → ℝ)) : Prop :=
  TauCeti.Toric.IsLatticeRational intVecToRealAddHom σ

/-- Defining formula for `PointedCone.IsRationalCone`. -/
lemma isRationalCone_def (σ : PointedCone ℝ (Fin n → ℝ)) :
    σ.IsRationalCone = TauCeti.Toric.IsLatticeRational intVecToRealAddHom σ := rfl

/-- Explicit finite-generator characterization of `PointedCone.IsRationalCone`. -/
@[grind =] theorem isRationalCone_iff {σ : PointedCone ℝ (Fin n → ℝ)} :
    σ.IsRationalCone ↔
      ∃ S : Finset (Fin n → ℤ),
        σ = PointedCone.hull ℝ (intVecToReal '' (S : Set (Fin n → ℤ))) := by
  rw [isRationalCone_def, TauCeti.Toric.isLatticeRational_iff, coe_intVecToRealAddHom]

/-- Rational ray cone $\mathbb{R}_{\ge 0} \iota(v) \subseteq \mathbb{R}^n$ generated by
$v \in \mathbb{Z}^n$. -/
def intRay (v : Fin n → ℤ) : PointedCone ℝ (Fin n → ℝ) :=
  PointedCone.hull ℝ ({intVecToReal v} : Set (Fin n → ℝ))

/-- Defining formula for `PointedCone.intRay`. -/
lemma intRay_def (v : Fin n → ℤ) :
    intRay v = PointedCone.hull ℝ ({intVecToReal v} : Set (Fin n → ℝ)) := rfl

/-- The zero cone $\bot$ is rational. -/
@[simp] lemma isRationalCone_bot : (⊥ : PointedCone ℝ (Fin n → ℝ)).IsRationalCone :=
  TauCeti.Toric.isLatticeRational_bot intVecToRealAddHom

/-- The conical hull of the image of any finite set of integer vectors is rational. -/
@[simp] lemma isRationalCone_hull_image (S : Finset (Fin n → ℤ)) :
    (PointedCone.hull ℝ (intVecToReal '' (S : Set (Fin n → ℤ)))).IsRationalCone :=
  isRationalCone_iff.mpr ⟨S, rfl⟩

/-- The conical hull of a single integer vector image is rational. -/
@[simp] lemma isRationalCone_hull_singleton (v : Fin n → ℤ) :
    (PointedCone.hull ℝ ({intVecToReal v} : Set (Fin n → ℝ))).IsRationalCone :=
  isRationalCone_iff.mpr ⟨{v}, by simp⟩

/-- Every rational ray cone `PointedCone.intRay v` is a rational cone. -/
@[simp] lemma isRationalCone_intRay (v : Fin n → ℤ) : (intRay v).IsRationalCone :=
  isRationalCone_hull_singleton v

/-- Every rational cone is finitely generated over $\mathbb{R}_{\ge 0}$. -/
theorem IsRationalCone.fg {σ : PointedCone ℝ (Fin n → ℝ)} (hσ : σ.IsRationalCone) :
    σ.FG :=
  TauCeti.Toric.IsLatticeRational.fg hσ

/-- Every rational cone in $\mathbb{R}^n$ is H-polyhedral. -/
theorem IsRationalCone.isHPolyhedral {σ : PointedCone ℝ (Fin n → ℝ)}
    (hσ : σ.IsRationalCone) : σ.IsHPolyhedral :=
  (isHPolyhedral_iff_fg σ).mpr hσ.fg

/-- The join $\sigma \sqcup \tau$ of two rational cones is rational. -/
theorem IsRationalCone.sup {σ τ : PointedCone ℝ (Fin n → ℝ)}
    (hσ : σ.IsRationalCone) (hτ : τ.IsRationalCone) : (σ ⊔ τ).IsRationalCone :=
  TauCeti.Toric.IsLatticeRational.sup hσ hτ

/-- Every extremal face $\tau \preceq \sigma$ of a rational cone $\sigma$ is rational. -/
theorem IsRationalCone.of_isFaceOf {σ τ : PointedCone ℝ (Fin n → ℝ)}
    (hσ : σ.IsRationalCone) (hτ : τ.IsFaceOf σ) : τ.IsRationalCone :=
  TauCeti.Toric.IsLatticeRational.of_isFaceOf hσ hτ

private noncomputable def addSubgroupToIntSubmoduleEquiv {G : Type*} [AddCommGroup G]
    (H : AddSubgroup G) : H ≃ₗ[ℤ] H.toIntSubmodule :=
  AddEquiv.toIntLinearEquiv (AddEquiv.refl H)

/-- Every saturated cone lattice $N_\sigma$ is a free $\mathbb{Z}$-module. -/
instance instModuleFreeConeLattice (σ : PointedCone ℝ (Fin n → ℝ)) :
    Module.Free ℤ σ.coneLattice :=
  Module.Free.of_equiv (addSubgroupToIntSubmoduleEquiv σ.coneLattice).symm

/-- Every saturated cone lattice $N_\sigma$ is a finitely generated $\mathbb{Z}$-module. -/
instance instModuleFiniteConeLattice (σ : PointedCone ℝ (Fin n → ℝ)) :
    Module.Finite ℤ σ.coneLattice :=
  Module.Finite.equiv (addSubgroupToIntSubmoduleEquiv σ.coneLattice).symm

private lemma linearIndependent_coneLattice_chooseBasis (σ : PointedCone ℝ (Fin n → ℝ)) :
    LinearIndependent ℝ (fun j : Module.Free.ChooseBasisIndex ℤ σ.coneLattice ↦
      (⟨intVecToReal (Module.Free.chooseBasis ℤ σ.coneLattice j).1,
        mem_coneLattice_iff.mp
          (Module.Free.chooseBasis ℤ σ.coneLattice j).2⟩ : σ.coneSpan)) :=
  LinearIndependent.of_comp σ.coneSpan.subtype <| linearIndependent_intVecToReal_comp_iff.mpr <|
    (Module.Free.chooseBasis ℤ σ.coneLattice).linearIndependent.map'
      σ.coneLattice.subtype.toIntLinearMap (LinearMap.ker_eq_bot.mpr Subtype.val_injective)

/-- For every pointed cone $\sigma \subseteq \mathbb{R}^n$, $\mathrm{rk}_{\mathbb{Z}}(N_\sigma) \le
\dim(\sigma)$. -/
theorem finrank_coneLattice_le_coneDim (σ : PointedCone ℝ (Fin n → ℝ)) :
    Module.finrank ℤ σ.coneLattice ≤ σ.coneDim := by
  rw [Module.finrank_eq_card_chooseBasisIndex, coneDim_def]
  exact (linearIndependent_coneLattice_chooseBasis σ).fintype_card_le_finrank

/-- For rational $\sigma \subseteq \mathbb{R}^n$, $\mathrm{span}_{\mathbb{R}}(\iota(N_\sigma)) =
\mathrm{span}_{\mathbb{R}}(\sigma)$. -/
theorem IsRationalCone.span_image_coneLattice {σ : PointedCone ℝ (Fin n → ℝ)}
    (hσ : σ.IsRationalCone) :
    Submodule.span ℝ (intVecToReal '' (σ.coneLattice : Set (Fin n → ℤ))) = σ.coneSpan := by
  refine le_antisymm
    (Submodule.span_le.mpr fun _ ⟨v, hv, h⟩ ↦ h ▸ mem_coneLattice_iff.mp hv) ?_
  obtain ⟨S, hS⟩ := isRationalCone_iff.mp hσ
  have h1 : σ.coneSpan ≤ Submodule.span ℝ (intVecToReal '' (S : Set (Fin n → ℤ))) := by
    rw [coneSpan_def, hS]; exact Submodule.span_le.mpr (PointedCone.hull_le_span ℝ _)
  refine h1.trans
    (Submodule.span_mono fun _ ⟨v, hv, h⟩ ↦ ⟨v, mem_coneLattice_iff.mpr ?_, h⟩)
  rw [coneSpan_def, hS]; exact Submodule.subset_span (PointedCone.subset_hull ⟨v, hv, rfl⟩)

/-- Every rational cone $\sigma \subseteq \mathbb{R}^n$ satisfies
$\mathrm{rk}_{\mathbb{Z}}(N_\sigma) = \dim(\sigma)$. -/
theorem IsRationalCone.finrank_coneLattice_eq_coneDim {σ : PointedCone ℝ (Fin n → ℝ)}
    (hσ : σ.IsRationalCone) : Module.finrank ℤ σ.coneLattice = σ.coneDim := by
  let b := Module.Free.chooseBasis ℤ σ.coneLattice
  let c : Module.Free.ChooseBasisIndex ℤ σ.coneLattice → σ.coneSpan :=
    fun j ↦ ⟨intVecToReal (b j).1, mem_coneLattice_iff.mp (b j).2⟩
  have hlic : LinearIndependent ℝ c := linearIndependent_coneLattice_chooseBasis σ
  have hspanc : (⊤ : Submodule ℝ σ.coneSpan) ≤ Submodule.span ℝ (Set.range c) := by
    rintro ⟨x, hx⟩ -
    have hx_img :
        x ∈ Submodule.span ℝ (intVecToReal '' (σ.coneLattice : Set (Fin n → ℤ))) :=
      hσ.span_image_coneLattice.symm ▸ hx
    let W : Submodule ℝ (Fin n → ℝ) :=
      Submodule.span ℝ (Set.range fun j ↦ intVecToReal (b j).1)
    have hsub :
        intVecToReal '' (σ.coneLattice : Set (Fin n → ℤ)) ⊆ (W : Set (Fin n → ℝ)) := by
      rintro _ ⟨v, hv, rfl⟩
      let d := b.equivFun ⟨v, hv⟩
      have hv_eq : v = ∑ j, d j • (b j).1 := by
        have hrepr : (⟨v, hv⟩ : σ.coneLattice) = ∑ j, d j • b j :=
          (b.sum_equivFun ⟨v, hv⟩).symm
        exact (congrArg Subtype.val hrepr).trans (map_sum σ.coneLattice.subtype _ _)
      have hvR : intVecToReal v = ∑ j, (d j : ℝ) • intVecToReal (b j).1 := by
        change intVecToRealAddHom v = _
        rw [hv_eq, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [coe_intVecToRealAddHom, intVecToReal_zsmul]
      exact hvR ▸ W.sum_mem fun j _ ↦ W.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
    have hx' : x ∈ W := Submodule.span_le.mpr hsub hx_img
    have himg : Submodule.map σ.coneSpan.subtype (Submodule.span ℝ (Set.range c)) = W := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rcases Submodule.mem_map.mp (himg ▸ hx') with ⟨y, hy, hyx⟩
    exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy
  rw [Module.finrank_eq_card_chooseBasisIndex, coneDim_def,
    Module.finrank_eq_card_basis (Module.Basis.mk hlic hspanc)]

/-- A pointed cone in $\mathbb{R}^n$ of dimension $0$ is the zero cone $\bot$. -/
theorem eq_bot_of_coneDim_eq_zero {σ : PointedCone ℝ (Fin n → ℝ)} (h : σ.coneDim = 0) :
    σ = ⊥ := by
  have hspan : σ.coneSpan = ⊥ := Submodule.finrank_eq_zero.mp h
  exact le_bot_iff.mp fun x hx ↦ (Submodule.mem_bot _).mp (hspan ▸ σ.subset_coneSpan hx)

/-- Every vector in $\mathrm{span}_{\mathbb{R}}(\tau)$ is a difference $t_1 - t_2$ with
$t_1, t_2 \in \tau$. -/
theorem mem_coneSpan_iff_exists_sub {τ : PointedCone ℝ (Fin n → ℝ)} {z : Fin n → ℝ} :
    z ∈ τ.coneSpan ↔ ∃ t₁ ∈ τ, ∃ t₂ ∈ τ, z = t₁ - t₂ := by
  let S : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {w | ∃ t₁ ∈ τ, ∃ t₂ ∈ τ, w = t₁ - t₂}
      zero_mem' := ⟨0, τ.zero_mem, 0, τ.zero_mem, (sub_zero 0).symm⟩
      add_mem' := by
        rintro _ _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩ ⟨s₁, hs₁, s₂, hs₂, rfl⟩
        exact ⟨t₁ + s₁, τ.add_mem ht₁ hs₁, t₂ + s₂, τ.add_mem ht₂ hs₂,
          by abel⟩
      smul_mem' := by
        rintro c _ ⟨t₁, ht₁, t₂, ht₂, rfl⟩
        rcases le_or_gt 0 c with hc | hc
        · exact ⟨c • t₁, PointedCone.smul_mem τ hc ht₁,
            c • t₂, PointedCone.smul_mem τ hc ht₂, smul_sub c t₁ t₂⟩
        · have hnc : 0 ≤ -c := neg_nonneg.mpr hc.le
          refine ⟨(-c) • t₂, PointedCone.smul_mem τ hnc ht₂,
            (-c) • t₁, PointedCone.smul_mem τ hnc ht₁, ?_⟩
          rw [neg_smul, neg_smul, smul_sub]; abel }
  have h_eq : τ.coneSpan = S :=
    le_antisymm (Submodule.span_le.mpr fun x hx ↦ ⟨x, hx, 0, τ.zero_mem, (sub_zero x).symm⟩)
      fun _ ⟨t₁, ht₁, t₂, ht₂, h⟩ ↦
        h ▸ τ.coneSpan.sub_mem (τ.subset_coneSpan ht₁) (τ.subset_coneSpan ht₂)
  rw [h_eq]; rfl

/-- An extremal face $\tau \preceq \sigma$ is cut out inside $\sigma$ by its linear span:
$x \in \sigma$ and $x \in \mathrm{span}_{\mathbb{R}}(\tau)$ imply $x \in \tau$. -/
theorem IsFaceOf.mem_of_mem_coneSpan {σ τ : PointedCone ℝ (Fin n → ℝ)}
    (hτ : τ.IsFaceOf σ) {x : Fin n → ℝ} (hxσ : x ∈ σ) (hxτ : x ∈ τ.coneSpan) :
    x ∈ τ := by
  obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := mem_coneSpan_iff_exists_sub.mp hxτ
  exact hτ.mem_of_add_mem_left hxσ (hτ.le ht₂) (by simpa using ht₁)

/-- An extremal face $\tau \preceq \sigma$ satisfies $\sigma \sqcap
\mathrm{ofSubmodule}(\mathrm{span}_{\mathbb{R}}(\tau)) = \tau$. -/
theorem IsFaceOf.inf_coneSpan_eq {σ τ : PointedCone ℝ (Fin n → ℝ)} (hτ : τ.IsFaceOf σ) :
    σ ⊓ PointedCone.ofSubmodule τ.coneSpan = τ :=
  le_antisymm (fun _ ⟨hxσ, hxτ⟩ ↦ hτ.mem_of_mem_coneSpan hxσ hxτ)
    (le_inf hτ.le τ.le_coneSpan)

/-- A lattice vector $v \in \mathbb{Z}^n$ is an *outward primitive ridge generator* of $\sigma$
along an extremal face $\tau \preceq \sigma$ (`PointedCone.IsOutwardRidgeGenerator`) if
$\dim(\tau) + 1 = \dim(\sigma)$, $\iota(v) \notin \mathrm{span}_{\mathbb{R}}(\tau)$,
$\iota(v) + y \in \sigma$ for some $y \in \mathrm{span}_{\mathbb{R}}(\tau)$, and
$N_\sigma = N_\tau + \mathbb{Z} v$. -/
def IsOutwardRidgeGenerator (σ τ : PointedCone ℝ (Fin n → ℝ)) (v : Fin n → ℤ) : Prop :=
  τ.IsFaceOf σ ∧ τ.coneDim + 1 = σ.coneDim ∧ intVecToReal v ∉ τ.coneSpan ∧
    (∃ y ∈ τ.coneSpan, intVecToReal v + y ∈ σ) ∧
    σ.coneLattice = τ.coneLattice ⊔ AddSubgroup.zmultiples v

/-- Equivalence unfolding `PointedCone.IsOutwardRidgeGenerator`. -/
@[grind =]
lemma isOutwardRidgeGenerator_iff {σ τ : PointedCone ℝ (Fin n → ℝ)} {v : Fin n → ℤ} :
    σ.IsOutwardRidgeGenerator τ v ↔
      τ.IsFaceOf σ ∧ τ.coneDim + 1 = σ.coneDim ∧ intVecToReal v ∉ τ.coneSpan ∧
        (∃ y ∈ τ.coneSpan, intVecToReal v + y ∈ σ) ∧
        σ.coneLattice = τ.coneLattice ⊔ AddSubgroup.zmultiples v := Iff.rfl

/-- An outward primitive ridge generator along $\tau$ witnesses $\tau \preceq \sigma$. -/
lemma IsOutwardRidgeGenerator.isFaceOf {σ τ : PointedCone ℝ (Fin n → ℝ)} {v : Fin n → ℤ}
    (h : σ.IsOutwardRidgeGenerator τ v) : τ.IsFaceOf σ := h.1

/-- An outward primitive ridge generator along $\tau$ witnesses $\dim(\tau) + 1 = \dim(\sigma)$. -/
lemma IsOutwardRidgeGenerator.coneDim_add_one {σ τ : PointedCone ℝ (Fin n → ℝ)}
    {v : Fin n → ℤ} (h : σ.IsOutwardRidgeGenerator τ v) : τ.coneDim + 1 = σ.coneDim := h.2.1

/-- An outward primitive ridge generator $v$ satisfies $\iota(v) \notin
\mathrm{span}_{\mathbb{R}}(\tau)$. -/
lemma IsOutwardRidgeGenerator.notMem_coneSpan {σ τ : PointedCone ℝ (Fin n → ℝ)}
    {v : Fin n → ℤ} (h : σ.IsOutwardRidgeGenerator τ v) :
    intVecToReal v ∉ τ.coneSpan := h.2.2.1

/-- An outward primitive ridge generator $v$ admits $y \in \mathrm{span}_{\mathbb{R}}(\tau)$ with
$\iota(v) + y \in \sigma$. -/
lemma IsOutwardRidgeGenerator.exists_add_mem {σ τ : PointedCone ℝ (Fin n → ℝ)}
    {v : Fin n → ℤ} (h : σ.IsOutwardRidgeGenerator τ v) :
    ∃ y ∈ τ.coneSpan, intVecToReal v + y ∈ σ := h.2.2.2.1

/-- An outward primitive ridge generator $v$ generates $N_\sigma = N_\tau + \mathbb{Z} v$. -/
lemma IsOutwardRidgeGenerator.coneLattice_eq {σ τ : PointedCone ℝ (Fin n → ℝ)}
    {v : Fin n → ℤ} (h : σ.IsOutwardRidgeGenerator τ v) :
    σ.coneLattice = τ.coneLattice ⊔ AddSubgroup.zmultiples v := h.2.2.2.2

/-- Every outward primitive ridge generator of $\sigma$ along $\tau$ belongs to $N_\sigma$. -/
lemma IsOutwardRidgeGenerator.mem_coneLattice {σ τ : PointedCone ℝ (Fin n → ℝ)}
    {v : Fin n → ℤ} (h : σ.IsOutwardRidgeGenerator τ v) : v ∈ σ.coneLattice :=
  h.coneLattice_eq ▸ AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples v)

/-- **Uniqueness of outward primitive ridge generators modulo $N_\tau$**: any two outward primitive
ridge generators $v_1, v_2$ of $\sigma$ along $\tau$ satisfy $v_1 - v_2 \in N_\tau$. -/
theorem sub_mem_coneLattice_of_isOutwardRidgeGenerator {σ τ : PointedCone ℝ (Fin n → ℝ)}
    {v₁ v₂ : Fin n → ℤ}
    (h₁ : σ.IsOutwardRidgeGenerator τ v₁) (h₂ : σ.IsOutwardRidgeGenerator τ v₂) :
    v₁ - v₂ ∈ τ.coneLattice := by
  rcases AddSubgroup.mem_sup.mp (h₁.coneLattice_eq ▸ h₂.mem_coneLattice) with
    ⟨t₁, ht₁, z₁, hz₁, h_eq₂⟩
  rcases AddSubgroup.mem_sup.mp (h₂.coneLattice_eq ▸ h₁.mem_coneLattice) with
    ⟨t₂, ht₂, z₂, hz₂, h_eq₁⟩
  obtain ⟨a, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz₁
  obtain ⟨b, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz₂
  have hrel : (1 - b * a) • v₁ = t₂ + b • t₁ := by
    ext i
    have hi₁ := congrFun h_eq₁ i; have hi₂ := congrFun h_eq₂ i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi₁ hi₂ ⊢
    have hmul_eq : b * v₂ i = b * (t₁ i + a * v₁ i) := by rw [hi₂]
    linarith
  have hba : 1 - b * a = 0 := by
    by_contra hne
    have hmem : (1 - b * a) • v₁ ∈ τ.coneLattice :=
      hrel ▸ τ.coneLattice.add_mem ht₂ (τ.coneLattice.zsmul_mem ht₁ b)
    exact h₁.notMem_coneSpan (mem_coneLattice_iff.mp (mem_coneLattice_of_zsmul_mem hne hmem))
  have hmul : b * a = 1 := by omega
  have ha_cases : a = 1 ∨ a = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hmul with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases ha_cases with rfl | rfl
  · have hdiff : v₁ - v₂ = -t₁ := by rw [← h_eq₂, one_smul]; abel
    exact hdiff ▸ τ.coneLattice.neg_mem ht₁
  · exfalso
    have hsum_lat : v₁ + v₂ ∈ τ.coneLattice := by
      have hsum : v₁ + v₂ = t₁ := by rw [← h_eq₂, neg_one_smul]; abel
      exact hsum ▸ ht₁
    obtain ⟨y₁, hy₁, hx₁⟩ := h₁.exists_add_mem
    obtain ⟨y₂, hy₂, hx₂⟩ := h₂.exists_add_mem
    have hsum_span : (intVecToReal v₁ + y₁) + (intVecToReal v₂ + y₂) ∈ τ.coneSpan := by
      have heq : (intVecToReal v₁ + y₁) + (intVecToReal v₂ + y₂) =
          intVecToReal (v₁ + v₂) + (y₁ + y₂) := by rw [intVecToReal_add]; abel
      exact heq ▸ τ.coneSpan.add_mem (mem_coneLattice_iff.mp hsum_lat)
        (τ.coneSpan.add_mem hy₁ hy₂)
    have hsum_τ := h₁.isFaceOf.mem_of_mem_coneSpan (σ.add_mem hx₁ hx₂) hsum_span
    have hx₁_τ := h₁.isFaceOf.mem_of_add_mem_left hx₁ hx₂ hsum_τ
    exact h₁.notMem_coneSpan
      (by simpa using τ.coneSpan.sub_mem (τ.subset_coneSpan hx₁_τ) hy₁)

/-- **Existence of outward primitive ridge generators**: every rational cone $\sigma \subseteq
\mathbb{R}^n$ and extremal face $\tau \preceq \sigma$ with $\dim(\tau) + 1 = \dim(\sigma)$ admit an
outward primitive ridge generator $v \in \mathbb{Z}^n$. -/
theorem IsRationalCone.exists_isOutwardRidgeGenerator {σ τ : PointedCone ℝ (Fin n → ℝ)}
    (hσ : σ.IsRationalCone) (hτ : τ.IsFaceOf σ) (hdim : τ.coneDim + 1 = σ.coneDim) :
    ∃ v : Fin n → ℤ, σ.IsOutwardRidgeGenerator τ v := by
  classical
  let M : Submodule ℤ (Fin n → ℤ) := σ.coneLattice.toIntSubmodule
  let K : Submodule ℤ (Fin n → ℤ) := τ.coneLattice.toIntSubmodule
  have hKM : K ≤ M := coneLattice_mono hτ.le
  let K' : Submodule ℤ M := K.comap M.subtype
  let Q := M ⧸ K'
  have : Module.IsTorsionFree ℤ Q := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro k q hkq
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [or_iff_not_imp_left]; intro hk
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hkq
      exact (Submodule.Quotient.mk_eq_zero K').mpr (mem_coneLattice_of_zsmul_mem hk hkq)
  have : Module.Free ℤ Q := inferInstance
  let bQ := Module.Free.chooseBasis ℤ Q
  choose liftQ hliftQ using fun j ↦ Submodule.Quotient.mk_surjective K' (bQ j)
  let sec : Q →ₗ[ℤ] M := bQ.constr ℤ liftQ
  have hsec : ∀ q : Q, Submodule.mkQ K' (sec q) = q := fun q ↦
    LinearMap.congr_fun (bQ.ext fun j ↦ by
      change Submodule.mkQ K' (bQ.constr ℤ liftQ (bQ j)) = bQ j
      rw [Module.Basis.constr_basis]; exact hliftQ j :
      (Submodule.mkQ K').comp sec = LinearMap.id) q
  let splitEquiv : M ≃ₗ[ℤ] K' × Q :=
    { toFun x := (⟨x - sec (Submodule.mkQ K' x), (Submodule.Quotient.mk_eq_zero K').mp (by
        change Submodule.mkQ K' (x - sec (Submodule.mkQ K' x)) = 0
        rw [map_sub, hsec, sub_self])⟩, Submodule.mkQ K' x)
      map_add' x y := Prod.ext (Subtype.ext (by simp [map_add]; abel)) (map_add _ x y)
      map_smul' r x := Prod.ext (Subtype.ext (by simp [smul_sub])) (map_smul _ r x)
      invFun p := K'.subtype p.1 + sec p.2
      left_inv x := by simp
      right_inv := fun ⟨⟨k, hk⟩, q⟩ ↦ by
        have hmk0 : Submodule.mkQ K' k = 0 := (Submodule.Quotient.mk_eq_zero K').mpr hk
        refine Prod.ext (Subtype.ext ?_) ?_
        · change (k + sec q) - sec (Submodule.mkQ K' (k + sec q)) = k
          rw [map_add, hmk0, zero_add, hsec, add_sub_cancel_right]
        · change Submodule.mkQ K' (k + sec q) = q
          rw [map_add, hmk0, zero_add, hsec] }
  have hcardM : Module.finrank ℤ M = Module.finrank ℤ K' + Module.finrank ℤ Q := by
    rw [splitEquiv.finrank_eq, Module.finrank_prod]
  have hcardK' : Module.finrank ℤ K' = τ.coneDim := by
    rw [(Submodule.comapSubtypeEquivOfLe hKM).finrank_eq,
      ← (addSubgroupToIntSubmoduleEquiv τ.coneLattice).finrank_eq,
      (hσ.of_isFaceOf hτ).finrank_coneLattice_eq_coneDim]
  have hcardM' : Module.finrank ℤ M = σ.coneDim := by
    rw [← (addSubgroupToIntSubmoduleEquiv σ.coneLattice).finrank_eq,
      hσ.finrank_coneLattice_eq_coneDim]
  have hcardQ : Fintype.card (Module.Free.ChooseBasisIndex ℤ Q) = 1 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex]; omega
  obtain ⟨j₀, hj₀⟩ := Fintype.card_eq_one_iff.mp hcardQ
  let v₀ : Fin n → ℤ := (liftQ j₀).1
  have hv₀_notMem : intVecToReal v₀ ∉ τ.coneSpan := fun hmem ↦
    bQ.ne_zero j₀ ((hliftQ j₀).symm.trans
      ((Submodule.Quotient.mk_eq_zero K').mpr (mem_coneLattice_iff.mpr hmem)))
  have hlat₀ : σ.coneLattice = τ.coneLattice ⊔ AddSubgroup.zmultiples v₀ := by
    refine le_antisymm (fun u hu ↦ ?_) (sup_le (coneLattice_mono hτ.le) ?_)
    · let x : M := ⟨u, hu⟩
      let c := bQ.equivFun (Submodule.mkQ K' x)
      have hmk_sub : Submodule.mkQ K' (x - c j₀ • liftQ j₀) = 0 := by
        have hrepr := bQ.sum_equivFun (Submodule.mkQ K' x)
        have huniq : (∑ j, c j • bQ j) = c j₀ • bQ j₀ :=
          Finset.sum_eq_single j₀ (fun j _ hj ↦ absurd (hj₀ j) hj)
            (fun hnot ↦ absurd (Finset.mem_univ j₀) hnot)
        rw [huniq] at hrepr
        rw [map_sub, map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, hliftQ j₀]
        exact sub_eq_zero.mpr hrepr.symm
      have hsubK : u - c j₀ • v₀ ∈ τ.coneLattice :=
        (Submodule.Quotient.mk_eq_zero K').mp hmk_sub
      have hu_eq : u = (u - c j₀ • v₀) + c j₀ • v₀ := by abel
      exact hu_eq ▸ AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left hsubK)
        (AddSubgroup.mem_sup_right (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples v₀) _))
    · rw [AddSubgroup.zmultiples_le]; exact (liftQ j₀).2
  obtain ⟨x, hxσ, hxτ⟩ : ∃ x ∈ σ, x ∉ τ.coneSpan := by
    by_contra! hsub
    have hdim_le : σ.coneDim ≤ τ.coneDim := Submodule.finrank_mono (Submodule.span_le.mpr hsub)
    omega
  have hspan_sup : σ.coneSpan ≤ τ.coneSpan ⊔ Submodule.span ℝ {intVecToReal v₀} := by
    rw [← hσ.span_image_coneLattice]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨u, hu, rfl⟩
    rcases AddSubgroup.mem_sup.mp (hlat₀ ▸ hu) with ⟨t, ht, z, hz, rfl⟩
    obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
    rw [intVecToReal_add, intVecToReal_zsmul]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (mem_coneLattice_iff.mp ht))
      (Submodule.mem_sup_right (Submodule.smul_mem _ (k : ℝ) (Submodule.subset_span rfl)))
  rcases Submodule.mem_sup.mp (hspan_sup (σ.subset_coneSpan hxσ)) with
    ⟨y₀, hy₀, _, hy_span, rfl⟩
  rcases Submodule.mem_span_singleton.mp hy_span with ⟨c, rfl⟩
  have hc0 : c ≠ 0 := by rintro rfl; simp only [zero_smul, add_zero] at hxτ; exact hxτ hy₀
  rcases lt_or_gt_of_ne hc0 with hneg | hpos
  · have hnc : 0 < -c := neg_pos.mpr hneg
    refine ⟨-v₀, hτ, hdim, fun hm ↦ hv₀_notMem (by
      rw [intVecToReal_neg] at hm; simpa using τ.coneSpan.neg_mem hm),
      ⟨(-c)⁻¹ • y₀, τ.coneSpan.smul_mem (-c)⁻¹ hy₀, ?_⟩,
      by rwa [AddSubgroup.zmultiples_neg]⟩
    have hsmul := PointedCone.smul_mem σ (inv_nonneg.mpr hnc.le) hxσ
    have heq : (-c)⁻¹ • (y₀ + c • intVecToReal v₀) =
        intVecToReal (-v₀) + (-c)⁻¹ • y₀ := by
      rw [smul_add, smul_smul, intVecToReal_neg]
      have hinv : (-c)⁻¹ * c = -1 := by field_simp [ne_of_gt hnc]
      rw [hinv, neg_one_smul, add_comm]
    rwa [heq] at hsmul
  · refine ⟨v₀, hτ, hdim, hv₀_notMem,
      ⟨c⁻¹ • y₀, τ.coneSpan.smul_mem c⁻¹ hy₀, ?_⟩, hlat₀⟩
    have hsmul := PointedCone.smul_mem σ (inv_nonneg.mpr hpos.le) hxσ
    have heq :
        c⁻¹ • (y₀ + c • intVecToReal v₀) = intVecToReal v₀ + c⁻¹ • y₀ := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ (ne_of_gt hpos), one_smul, add_comm]
    rwa [heq] at hsmul

end

/-- Non-tautology witness: `strictHalfspaceCone2D` is not a rational cone in $\mathbb{R}^2$. -/
theorem not_isRationalCone_strictHalfspaceCone2D : ¬ strictHalfspaceCone2D.IsRationalCone :=
  fun h ↦ not_isHPolyhedral_strictHalfspaceCone2D h.isHPolyhedral

/-- Positive witness for `PointedCone.IsRationalCone` on nontrivial $\mathbb{R}^2$. -/
theorem exists_isRationalCone_nontrivial :
    ∃ (_ : Nontrivial (Fin 2 → ℝ)) (C : PointedCone ℝ (Fin 2 → ℝ)),
      C ≠ ⊥ ∧ C ≠ ⊤ ∧ C.IsRationalCone := by
  refine ⟨inferInstance, intRay ![1, 0], ?_, ?_, isRationalCone_intRay ![1, 0]⟩
  · intro hbot
    have hmem :
        intVecToReal (![1, 0] : Fin 2 → ℤ) ∈ (⊥ : PointedCone ℝ (Fin 2 → ℝ)) :=
      hbot ▸ PointedCone.subset_hull rfl
    have h0 := congrFun ((Submodule.mem_bot _).mp hmem) 0; simp at h0
  · intro htop
    have hmem : (![-1, 0] : Fin 2 → ℝ) ∈ intRay (![1, 0] : Fin 2 → ℤ) := by
      rw [htop]; trivial
    obtain ⟨c, hc, hcv⟩ := PointedCone.mem_hull_singleton.mp hmem
    have h0 := congrFun hcv 0; simp at h0; linarith

/-- Negative witness for `PointedCone.IsRationalCone` on nontrivial $\mathbb{R}^2$. -/
theorem exists_not_isRationalCone_nontrivial :
    ∃ (_ : Nontrivial (Fin 2 → ℝ)) (C : PointedCone ℝ (Fin 2 → ℝ)),
      ¬ C.IsRationalCone :=
  ⟨inferInstance, strictHalfspaceCone2D, not_isRationalCone_strictHalfspaceCone2D⟩

/-- Any integer vector $v \in \mathbb{Z}^n$ with a coordinate equal to $\pm 1$ is an outward
primitive ridge generator of the ray cone `intRay v` along the zero face $\bot$. -/
lemma isOutwardRidgeGenerator_bot_intRay {n : ℕ} {v : Fin n → ℤ} {i₀ : Fin n}
    (hv : v i₀ = 1 ∨ v i₀ = -1) : (intRay v).IsOutwardRidgeGenerator ⊥ v := by
  have hv_ne : intVecToReal v ≠ 0 := fun h0 ↦ by
    have hi := congrFun h0 i₀
    rcases hv with h1 | hm1
    · simp [h1] at hi
    · simp [hm1] at hi
  have hspan : (intRay v).coneSpan = Submodule.span ℝ ({intVecToReal v} : Set (Fin n → ℝ)) :=
    le_antisymm (Submodule.span_le.mpr (PointedCone.hull_le_span ℝ _))
      (Submodule.span_mono PointedCone.subset_hull)
  have hdim : (intRay v).coneDim = 1 := by rw [coneDim_def, hspan, finrank_span_singleton hv_ne]
  have hface : (⊥ : PointedCone ℝ (Fin n → ℝ)).IsFaceOf (intRay v) :=
    (TauCeti.Toric.isToricCone_hull_singleton intVecToRealAddHom v).salient.bot_isFaceOf
  refine ⟨hface, by rw [coneDim_bot, hdim], by rwa [coneSpan_bot, Submodule.mem_bot],
    ⟨0, by simp, by simp [intRay]⟩, ?_⟩
  rw [coneLattice_bot, bot_sup_eq]
  refine le_antisymm (fun u hu ↦ ?_) ?_
  · rw [mem_coneLattice_iff, hspan, Submodule.mem_span_singleton] at hu
    obtain ⟨c, hc⟩ := hu
    have hi := congrFun hc i₀
    simp only [Pi.smul_apply, intVecToReal_apply, smul_eq_mul] at hi
    rcases hv with h1 | hm1
    · have hc_eq : c = (u i₀ : ℝ) := by rw [h1, Int.cast_one, mul_one] at hi; exact hi
      rw [hc_eq, ← intVecToReal_zsmul, intVecToReal_inj] at hc
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨u i₀, hc⟩
    · have hc_eq : c = ((-u i₀ : ℤ) : ℝ) := by
        rw [hm1, Int.cast_neg, Int.cast_one] at hi; push_cast; linarith
      rw [hc_eq, ← intVecToReal_zsmul, intVecToReal_inj] at hc
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨-u i₀, hc⟩
  · rw [AddSubgroup.zmultiples_le, mem_coneLattice_iff, hspan]; exact Submodule.subset_span rfl

end PointedCone

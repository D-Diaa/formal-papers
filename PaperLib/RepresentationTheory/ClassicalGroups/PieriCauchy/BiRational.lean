module

public import PaperLib.RepresentationTheory.Tensor.External
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.RepresentationTheory.ClassicalGroups.Rational
public import TauCeti.RepresentationTheory.Semisimple
public import TauCeti.Topology.Algebra.UnitaryGroup

import TauCeti.RepresentationTheory.ClassicalGroups.UnitaryTrick

/-!
# Bi-Rational Representations and Unitary Product-Torus Determination

For $\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$, this module introduces
bi-rational representations via rationality along both factor inclusions, establishes their closure
properties and separation witnesses, and extends Weyl's unitarian trick to the product unitary group
$\mathrm{U}(m) \times \mathrm{U}(n)$:

- `TauCeti.IsBiRationalRep` defines bi-rational representations of
  $\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$ via rationality along both factor
  inclusions, closed under `externalTensor`, finite `directSum`, `symmetricPower`, and
  `exteriorPower`, with `[Nontrivial]` positive and negative witnesses
  (`TauCeti.isBiRationalRep_externalTensor_stdRep`,
  `TauCeti.not_isBiRationalRep_conjDetLeftRep`).
- Restriction to $\mathrm{U}(m) \times \mathrm{U}(n)$ has continuous matrix coefficients,
  preserves subrepresentations and intertwiners, yields complete reducibility, and determines
  bi-rational representations up to equivalence by product-torus characters
  (`TauCeti.IsBiRationalRep.nonempty_equiv_of_forall_character_diagGL_eq`).

## Main declarations

- `TauCeti.IsBiRationalRep`, `TauCeti.isBiRationalRep_def`, `TauCeti.isBiRationalRep_iff`,
  `TauCeti.IsBiRationalRep.left`, `TauCeti.IsBiRationalRep.right`, `TauCeti.IsBiRationalRep.finite`,
  `TauCeti.IsRationalRep.isBiRationalRep_externalTensor`, `TauCeti.IsBiRationalRep.directSum`,
  `TauCeti.IsBiRationalRep.symmetricPower`, `TauCeti.IsBiRationalRep.exteriorPower`,
  `TauCeti.isBiRationalRep_externalTensor_stdRep`,
  `TauCeti.isBiRationalRep_symmetricPower_externalTensor_stdRep`,
  `TauCeti.isBiRationalRep_exteriorPower_externalTensor_stdRep`,
  `TauCeti.conjDetLeftRep`, `TauCeti.not_isBiRationalRep_conjDetLeftRep`: bi-rational
  representations, closure properties, and separation witnesses.
- `TauCeti.IsBiRationalRep.continuous_dual_apply_toUnits`,
  `TauCeti.IsBiRationalRep.apply_mem_of_forall_unitary`,
  `TauCeti.IsBiRationalRep.subrepresentationOrderIso`,
  `TauCeti.IsBiRationalRep.isSemisimpleRepresentation`,
  `TauCeti.IsBiRationalRep.isIntertwiningMap_of_comp_toUnits`,
  `TauCeti.IsBiRationalRep.intertwiningMapEquiv`,
  `TauCeti.IsBiRationalRep.nonempty_equiv_of_forall_character_diagGL_eq`: two-factor unitarian
  trick and determination by product-torus characters.
-/

public section

open Matrix
open TauCeti.Matrix.GeneralLinearGroup

namespace TauCeti

/-! ### Bi-Rational Representations of Product General Linear Groups -/

section BiRationalDefs

variable {m n : ℕ} {W : Type*} [AddCommMonoid W] [Module ℂ W]

/-- A representation $\pi$ of $\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$ on a
$\mathbb{C}$-vector space $W$ is **bi-rational** if both its left-factor restriction
$g \mapsto \pi(g, 1)$ and its right-factor restriction $h \mapsto \pi(1, h)$ are rational
representations. -/
def IsBiRationalRep (π : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W) : Prop :=
  IsRationalRep (π.comp (MonoidHom.inl (GL (Fin m) ℂ) (GL (Fin n) ℂ))) ∧
    IsRationalRep (π.comp (MonoidHom.inr (GL (Fin m) ℂ) (GL (Fin n) ℂ)))

/-- Unfolding equality for `TauCeti.IsBiRationalRep`. -/
theorem isBiRationalRep_def (π : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W) :
    IsBiRationalRep π =
      (IsRationalRep (π.comp (MonoidHom.inl (GL (Fin m) ℂ) (GL (Fin n) ℂ))) ∧
        IsRationalRep (π.comp (MonoidHom.inr (GL (Fin m) ℂ) (GL (Fin n) ℂ)))) := by
  rfl

/-- Logical equivalence unfolding `TauCeti.IsBiRationalRep` into left- and right-factor
rationality. -/
@[simp, grind =]
theorem isBiRationalRep_iff (π : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W) :
    IsBiRationalRep π ↔
      IsRationalRep (π.comp (MonoidHom.inl (GL (Fin m) ℂ) (GL (Fin n) ℂ))) ∧
        IsRationalRep (π.comp (MonoidHom.inr (GL (Fin m) ℂ) (GL (Fin n) ℂ))) :=
  Iff.rfl

variable {π : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W}

/-- Left-factor rationality of a bi-rational representation. -/
theorem IsBiRationalRep.left (h : IsBiRationalRep π) :
    IsRationalRep (π.comp (MonoidHom.inl (GL (Fin m) ℂ) (GL (Fin n) ℂ))) :=
  h.1

/-- Right-factor rationality of a bi-rational representation. -/
theorem IsBiRationalRep.right (h : IsBiRationalRep π) :
    IsRationalRep (π.comp (MonoidHom.inr (GL (Fin m) ℂ) (GL (Fin n) ℂ))) :=
  h.2

/-- The carrier space of a bi-rational representation is finite-dimensional over $\mathbb{C}$. -/
theorem IsBiRationalRep.finite (h : IsBiRationalRep π) : Module.Finite ℂ W :=
  h.left.finite

end BiRationalDefs

section BiRationalClosure

private theorem isRationalRep_trivial {p : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
    [Module.Finite ℂ W] :
    IsRationalRep (Representation.trivial ℂ (GL (Fin p) ℂ) W) := by
  refine isRationalRep_iff_forall_dual_apply_mem_rationalFunctions.mpr fun f w ↦ ?_
  have heq : (fun g : GL (Fin p) ℂ ↦ f ((Representation.trivial ℂ (GL (Fin p) ℂ) W) g w)) =
      algebraMap ℂ (GL (Fin p) ℂ → ℂ) (f w) := rfl
  rw [heq]
  exact Subalgebra.algebraMap_mem _ _

/-- **External tensor products of rational representations are bi-rational.** -/
theorem IsRationalRep.isBiRationalRep_externalTensor {m n : ℕ}
    {V₁ V₂ : Type*} [AddCommMonoid V₁] [Module ℂ V₁] [AddCommMonoid V₂] [Module ℂ V₂]
    {ρ : Representation ℂ (GL (Fin m) ℂ) V₁} {σ : Representation ℂ (GL (Fin n) ℂ) V₂}
    (hρ : IsRationalRep ρ) (hσ : IsRationalRep σ) :
    IsBiRationalRep (ρ.externalTensor σ) := by
  let _ : AddCommGroup V₁ := Module.addCommMonoidToAddCommGroup ℂ
  let _ : AddCommGroup V₂ := Module.addCommMonoidToAddCommGroup ℂ
  have := hρ.finite
  have := hσ.finite
  refine ⟨?_, ?_⟩
  · rw [Representation.externalTensor_comp_inl]
    exact hρ.tprod isRationalRep_trivial
  · rw [Representation.externalTensor_comp_inr]
    exact isRationalRep_trivial.tprod hσ

/-- **Finite direct sums of bi-rational representations are bi-rational.** -/
theorem IsBiRationalRep.directSum {m n : ℕ} {ι : Type*} [Finite ι] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    {σ : ∀ i, Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) (V i)}
    (h : ∀ i, IsBiRationalRep (σ i)) :
    IsBiRationalRep (Representation.directSum σ) := by
  have hinl : (Representation.directSum σ).comp (MonoidHom.inl _ _) =
      Representation.directSum fun i ↦ (σ i).comp (MonoidHom.inl _ _) := rfl
  have hinr : (Representation.directSum σ).comp (MonoidHom.inr _ _) =
      Representation.directSum fun i ↦ (σ i).comp (MonoidHom.inr _ _) := rfl
  exact ⟨hinl ▸ IsRationalRep.directSum fun i ↦ (h i).left,
    hinr ▸ IsRationalRep.directSum fun i ↦ (h i).right⟩

/-- **Symmetric powers of bi-rational representations are bi-rational.** -/
theorem IsBiRationalRep.symmetricPower {m n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W}
    (h : IsBiRationalRep π) (d : ℕ) :
    IsBiRationalRep (π.symmetricPower d) := by
  have hinl : (π.symmetricPower d).comp (MonoidHom.inl _ _) =
      Representation.symmetricPower (π.comp (MonoidHom.inl _ _)) d := by ext g : 1; simp
  have hinr : (π.symmetricPower d).comp (MonoidHom.inr _ _) =
      Representation.symmetricPower (π.comp (MonoidHom.inr _ _)) d := by ext g : 1; simp
  exact ⟨hinl ▸ h.left.symmetricPower d, hinr ▸ h.right.symmetricPower d⟩

/-- **Exterior powers of bi-rational representations are bi-rational.** -/
theorem IsBiRationalRep.exteriorPower {m n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W}
    (h : IsBiRationalRep π) (d : ℕ) :
    IsBiRationalRep (π.exteriorPower d) := by
  have hinl : (π.exteriorPower d).comp (MonoidHom.inl _ _) =
      Representation.exteriorPower (π.comp (MonoidHom.inl _ _)) d := by ext g : 1; simp
  have hinr : (π.exteriorPower d).comp (MonoidHom.inr _ _) =
      Representation.exteriorPower (π.comp (MonoidHom.inr _ _)) d := by ext g : 1; simp
  exact ⟨hinl ▸ h.left.exteriorPower d, hinr ▸ h.right.exteriorPower d⟩

/-- The external tensor product $\mathrm{std}_m \boxtimes \mathrm{std}_n$ on
$\mathbb{C}^m \otimes_{\mathbb{C}} \mathbb{C}^n$ is bi-rational. -/
theorem isBiRationalRep_externalTensor_stdRep (m n : ℕ) :
    IsBiRationalRep ((stdRep ℂ m).externalTensor (stdRep ℂ n)) :=
  (isPolynomialRep_stdRep m).isRationalRep.isBiRationalRep_externalTensor
    (isPolynomialRep_stdRep n).isRationalRep

/-- For every $m, n, d \in \mathbb{N}$, $\mathrm{Sym}^d(\mathrm{std}_m \boxtimes \mathrm{std}_n)$
is a bi-rational representation of $\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$. -/
theorem isBiRationalRep_symmetricPower_externalTensor_stdRep (m n d : ℕ) :
    IsBiRationalRep (((stdRep ℂ m).externalTensor (stdRep ℂ n)).symmetricPower d) :=
  (isBiRationalRep_externalTensor_stdRep m n).symmetricPower d

/-- For every $m, n, d \in \mathbb{N}$, $\bigwedge^d(\mathrm{std}_m \boxtimes \mathrm{std}_n)$ is a
bi-rational representation of $\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$. -/
theorem isBiRationalRep_exteriorPower_externalTensor_stdRep (m n d : ℕ) :
    IsBiRationalRep (((stdRep ℂ m).externalTensor (stdRep ℂ n)).exteriorPower d) :=
  (isBiRationalRep_externalTensor_stdRep m n).exteriorPower d

/-- The one-dimensional representation of $\mathrm{GL}_m(\mathbb{C}) \times
\mathrm{GL}_n(\mathbb{C})$ on $\mathbb{C}$ acting by the complex-conjugated left determinant
$(g, h) \mapsto \overline{\det(g)} \cdot \mathrm{id}_{\mathbb{C}}$. -/
def conjDetLeftRep (m n : ℕ) : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) ℂ where
  toFun g := (starRingEnd ℂ (g.1 : Matrix (Fin m) (Fin m) ℂ).det) • LinearMap.id
  map_one' := by simp [Module.End.one_eq_id]
  map_mul' g h := LinearMap.ext fun x ↦ by
    simp only [Prod.fst_mul, Units.val_mul, det_mul, map_mul, mul_apply_eq_comp,
      LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    ring

/-- Unfolding identity for `TauCeti.conjDetLeftRep`. -/
theorem conjDetLeftRep_def (m n : ℕ) (g : GL (Fin m) ℂ × GL (Fin n) ℂ) :
    conjDetLeftRep m n g =
      (starRingEnd ℂ (g.1 : Matrix (Fin m) (Fin m) ℂ).det) • LinearMap.id := by
  rfl

/-- Pointwise evaluation of `TauCeti.conjDetLeftRep` on $z \in \mathbb{C}$. -/
@[simp, grind =]
theorem conjDetLeftRep_apply (m n : ℕ) (g : GL (Fin m) ℂ × GL (Fin n) ℂ) (z : ℂ) :
    conjDetLeftRep m n g z = starRingEnd ℂ (g.1 : Matrix (Fin m) (Fin m) ℂ).det * z := by
  simp [conjDetLeftRep_def]

/-- **Negative separation witness for `IsBiRationalRep`**: on the nontrivial carrier $\mathbb{C}$,
the complex-conjugated determinant representation `conjDetLeftRep 1 1` of
$\mathrm{GL}_1(\mathbb{C}) \times \mathrm{GL}_1(\mathbb{C})$ is not bi-rational. -/
theorem not_isBiRationalRep_conjDetLeftRep : ¬ IsBiRationalRep (conjDetLeftRep 1 1) := by
  rintro ⟨hleft, -⟩
  have hmem := hleft.dual_apply_mem_rationalFunctions (LinearMap.id : Module.Dual ℂ ℂ) (1 : ℂ)
  have hmem1 : (fun g : GL (Fin 1) ℂ ↦ (g : Matrix (Fin 1) (Fin 1) ℂ) 0 0) ∈
      rationalFunctions ℂ 1 :=
    polynomialFunctions_le_rationalFunctions (entry_mem_polynomialFunctions 0 0)
  have heq : (fun g : GL (Fin 1) ℂ ↦
      (LinearMap.id : Module.Dual ℂ ℂ)
        (((conjDetLeftRep 1 1).comp (MonoidHom.inl _ _)) g (1 : ℂ))) *
      (fun g : GL (Fin 1) ℂ ↦ (g : Matrix (Fin 1) (Fin 1) ℂ) 0 0) =
      algebraMap ℂ (GL (Fin 1) ℂ → ℂ) 1 := by
    refine eq_of_mem_rationalFunctions_of_forall_unitary
      (Subalgebra.mul_mem _ hmem hmem1) (Subalgebra.algebraMap_mem _ _) fun u ↦ ?_
    have hu : star ((u : Matrix (Fin 1) (Fin 1) ℂ) 0 0) *
        (u : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 1 := by
      simpa [Matrix.mul_apply] using congr_fun₂ (Matrix.mem_unitaryGroup_iff'.mp u.2) 0 0
    simpa [conjDetLeftRep_apply, Complex.star_def] using hu
  have h2 := congrFun heq (diagGL fun _ ↦ Units.mk0 (2 : ℂ) (by norm_num))
  simp only [Pi.mul_apply, LinearMap.id_coe, id_eq, MonoidHom.comp_apply, MonoidHom.inl_apply,
    conjDetLeftRep_apply, mul_one, det_fin_one, diagGL_coe, diagonal_apply_eq, Units.val_mk0,
    map_ofNat, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h2
  norm_num at h2

end BiRationalClosure

/-! ### Unitary Determination of Bi-Rational Representations by Product Torus Characters -/

namespace IsBiRationalRep

section UnitaryTrick

variable {m n : ℕ} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W}

/-- Restricting a bi-rational representation of $\mathrm{GL}_m(\mathbb{C}) \times
\mathrm{GL}_n(\mathbb{C})$ to $\mathrm{U}(m) \times \mathrm{U}(n)$ along
$\mathrm{toUnits} \times \mathrm{toUnits}$ yields continuous matrix coefficients. -/
theorem continuous_dual_apply_toUnits (h : IsBiRationalRep π) (f : Module.Dual ℂ W) (w : W) :
    Continuous fun u : Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ ↦
      f (π ((Unitary.toUnits.prodMap Unitary.toUnits) u) w) := by
  have := h.finite
  let b := Module.finBasis ℂ W
  have heq : (fun u : Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ ↦
      f (π ((Unitary.toUnits.prodMap Unitary.toUnits) u) w)) =
      fun u ↦ ∑ i, f ((π.comp (MonoidHom.inl _ _)) (Unitary.toUnits u.1) (b i)) *
        b.coord i ((π.comp (MonoidHom.inr _ _)) (Unitary.toUnits u.2) w) := by
    funext ⟨u₁, u₂⟩
    have hmul : (Unitary.toUnits u₁, Unitary.toUnits u₂) =
        MonoidHom.inl (GL (Fin m) ℂ) (GL (Fin n) ℂ) (Unitary.toUnits u₁) *
          MonoidHom.inr (GL (Fin m) ℂ) (GL (Fin n) ℂ) (Unitary.toUnits u₂) := by simp
    change f (π (Unitary.toUnits u₁, Unitary.toUnits u₂) w) = _
    rw [hmul, map_mul, mul_apply_eq_comp]
    conv_lhs => rw [← b.sum_repr (π (MonoidHom.inr _ _ (Unitary.toUnits u₂)) w)]
    simp only [map_sum, map_smul, smul_eq_mul, MonoidHom.comp_apply, Module.Basis.coord_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [heq]
  have hterm (i : Fin (Module.finrank ℂ W)) :
      Continuous fun u : Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ ↦
        f ((π.comp (MonoidHom.inl _ _)) (Unitary.toUnits u.1) (b i)) *
          b.coord i ((π.comp (MonoidHom.inr _ _)) (Unitary.toUnits u.2) w) :=
    Continuous.mul ((h.left.continuous_dual_apply_toUnits f (b i)).comp continuous_fst)
      ((h.right.continuous_dual_apply_toUnits (b.coord i) w).comp continuous_snd)
  fun_prop

/-- A subspace invariant under $\mathrm{U}(m) \times \mathrm{U}(n)$ is invariant under all of
$\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$. -/
theorem apply_mem_of_forall_unitary (h : IsBiRationalRep π) {p : Submodule ℂ W}
    (hp : ∀ u : Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ,
      ∀ v ∈ p, π ((Unitary.toUnits.prodMap Unitary.toUnits) u) v ∈ p)
    (g : GL (Fin m) ℂ × GL (Fin n) ℂ) {v : W} (hv : v ∈ p) :
    π g v ∈ p := by
  have hleft (g₁ : GL (Fin m) ℂ) {w : W} (hw : w ∈ p) : π (g₁, 1) w ∈ p :=
    h.left.apply_mem_of_forall_unitary (fun u₁ x hx ↦ by simpa using hp (u₁, 1) x hx) g₁ hw
  have hright (g₂ : GL (Fin n) ℂ) {w : W} (hw : w ∈ p) : π (1, g₂) w ∈ p :=
    h.right.apply_mem_of_forall_unitary (fun u₂ x hx ↦ by simpa using hp (1, u₂) x hx) g₂ hw
  have hprod : g = (g.1, 1) * (1, g.2) := by ext <;> simp
  rw [hprod, map_mul, mul_apply_eq_comp]
  exact hleft g.1 (hright g.2 hv)

/-- **Invariant subspaces of a bi-rational representation coincide with those of its restriction
to $\mathrm{U}(m) \times \mathrm{U}(n)$.** -/
def subrepresentationOrderIso (h : IsBiRationalRep π) :
    Subrepresentation
        (π.comp (Unitary.toUnits.prodMap Unitary.toUnits :
          Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ →*
            GL (Fin m) ℂ × GL (Fin n) ℂ))
      ≃o Subrepresentation π where
  toFun S :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule g _ hv :=
        h.apply_mem_of_forall_unitary (fun u _ hw ↦ S.apply_mem_toSubmodule u hw) g hv }
  invFun S :=
    { toSubmodule := S.toSubmodule
      apply_mem_toSubmodule u _ hv :=
        S.apply_mem_toSubmodule ((Unitary.toUnits.prodMap Unitary.toUnits) u) hv }
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_rel_iff' := Iff.rfl

/-- Underlying submodule of `h.subrepresentationOrderIso S`. -/
@[simp, grind =]
theorem subrepresentationOrderIso_apply_toSubmodule (h : IsBiRationalRep π)
    (S : Subrepresentation
      (π.comp (Unitary.toUnits.prodMap Unitary.toUnits :
        Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ →*
          GL (Fin m) ℂ × GL (Fin n) ℂ))) :
    (h.subrepresentationOrderIso S).toSubmodule = S.toSubmodule := by
  rfl

/-- Underlying submodule of `h.subrepresentationOrderIso.symm S`. -/
@[simp, grind =]
theorem subrepresentationOrderIso_symm_apply_toSubmodule (h : IsBiRationalRep π)
    (S : Subrepresentation π) :
    (h.subrepresentationOrderIso.symm S).toSubmodule = S.toSubmodule := by
  rfl

/-- **Every bi-rational representation of $\mathrm{GL}_m(\mathbb{C}) \times
\mathrm{GL}_n(\mathbb{C})$ is completely reducible.** -/
theorem isSemisimpleRepresentation (h : IsBiRationalRep π) : π.IsSemisimpleRepresentation := by
  have := h.finite
  exact h.subrepresentationOrderIso.complementedLattice_iff.mp
    (Representation.isSemisimpleRepresentation_of_continuous _ h.continuous_dual_apply_toUnits)

section Intertwining

variable {W' : Type*} [AddCommGroup W'] [Module ℂ W']
  {π' : Representation ℂ (GL (Fin m) ℂ × GL (Fin n) ℂ) W'}

/-- A $\mathbb{C}$-linear map between bi-rational representations intertwining $\mathrm{U}(m)
\times \mathrm{U}(n)$ intertwines all of $\mathrm{GL}_m(\mathbb{C}) \times
\mathrm{GL}_n(\mathbb{C})$. -/
theorem isIntertwiningMap_of_comp_toUnits (hπ : IsBiRationalRep π) (hπ' : IsBiRationalRep π')
    {φ : W →ₗ[ℂ] W'}
    (hφ : Representation.IsIntertwiningMap
      (π.comp (Unitary.toUnits.prodMap Unitary.toUnits :
        Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ →*
          GL (Fin m) ℂ × GL (Fin n) ℂ))
      (π'.comp (Unitary.toUnits.prodMap Unitary.toUnits)) φ) :
    π.IsIntertwiningMap π' φ := by
  have hleft : Representation.IsIntertwiningMap (π.comp (MonoidHom.inl _ _))
      (π'.comp (MonoidHom.inl _ _)) φ :=
    hπ.left.isIntertwiningMap_of_comp_toUnits hπ'.left
      ⟨fun u₁ w ↦ by simpa using hφ.isIntertwining (u₁, 1) w⟩
  have hright : Representation.IsIntertwiningMap (π.comp (MonoidHom.inr _ _))
      (π'.comp (MonoidHom.inr _ _)) φ :=
    hπ.right.isIntertwiningMap_of_comp_toUnits hπ'.right
      ⟨fun u₂ w ↦ by simpa using hφ.isIntertwining (1, u₂) w⟩
  refine ⟨fun g w ↦ ?_⟩
  have hprod : g = (g.1, 1) * (1, g.2) := by ext <;> simp
  rw [hprod, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
  exact (hleft.isIntertwining g.1 (π (1, g.2) w)).trans
    (congrArg (π' (g.1, 1)) (hright.isIntertwining g.2 w))

/-- **Intertwining maps between bi-rational representations coincide with those between their
restrictions to $\mathrm{U}(m) \times \mathrm{U}(n)$.** -/
noncomputable def intertwiningMapEquiv (hπ : IsBiRationalRep π) (hπ' : IsBiRationalRep π') :
    Representation.IntertwiningMap
        (π.comp (Unitary.toUnits.prodMap Unitary.toUnits :
          Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ →*
            GL (Fin m) ℂ × GL (Fin n) ℂ))
        (π'.comp (Unitary.toUnits.prodMap Unitary.toUnits)) ≃ₗ[ℂ]
      Representation.IntertwiningMap π π' where
  toFun φ := φ.toLinearMap.intertwiningMap_of_isIntertwiningMap π π'
    (hπ.isIntertwiningMap_of_comp_toUnits hπ'
      ⟨fun u w ↦ by simpa using Representation.IntertwiningMap.isIntertwining _ _ φ u w⟩
      ).isIntertwining
  invFun φ := φ.toLinearMap.intertwiningMap_of_isIntertwiningMap _ _ fun u w ↦ by
    simpa using
      Representation.IntertwiningMap.isIntertwining _ _ φ
        ((Unitary.toUnits.prodMap Unitary.toUnits) u) w
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Underlying map of `hπ.intertwiningMapEquiv hπ' φ`. -/
@[simp, grind =]
theorem coe_intertwiningMapEquiv_apply (hπ : IsBiRationalRep π) (hπ' : IsBiRationalRep π')
    (φ : Representation.IntertwiningMap
      (π.comp (Unitary.toUnits.prodMap Unitary.toUnits :
        Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ →*
          GL (Fin m) ℂ × GL (Fin n) ℂ))
      (π'.comp (Unitary.toUnits.prodMap Unitary.toUnits))) :
    ⇑(hπ.intertwiningMapEquiv hπ' φ) = ⇑φ := by
  rfl

/-- Underlying map of `(hπ.intertwiningMapEquiv hπ').symm φ`. -/
@[simp, grind =]
theorem coe_intertwiningMapEquiv_symm_apply (hπ : IsBiRationalRep π) (hπ' : IsBiRationalRep π')
    (φ : Representation.IntertwiningMap π π') :
    ⇑((hπ.intertwiningMapEquiv hπ').symm φ) = ⇑φ := by
  rfl

/-- **Bi-rational representations are determined up to equivalence by their characters on the
product diagonal torus.** If $\pi_1$ and $\pi_2$ are bi-rational representations of
$\mathrm{GL}_m(\mathbb{C}) \times \mathrm{GL}_n(\mathbb{C})$ whose characters agree at
$(\mathrm{diag}(u), \mathrm{diag}(v))$ for all $u \in (\mathbb{C}^\times)^m$ and
$v \in (\mathbb{C}^\times)^n$, then $\pi_1$ and $\pi_2$ are equivalent. -/
theorem nonempty_equiv_of_forall_character_diagGL_eq (hπ : IsBiRationalRep π)
    (hπ' : IsBiRationalRep π')
    (h : ∀ (u : Fin m → ℂˣ) (v : Fin n → ℂˣ),
      π.character (diagGL u, diagGL v) = π'.character (diagGL u, diagGL v)) :
    Nonempty (π.Equiv π') := by
  have := hπ.finite
  have := hπ'.finite
  let ιU : Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ →*
      GL (Fin m) ℂ × GL (Fin n) ℂ := Unitary.toUnits.prodMap Unitary.toUnits
  let πu : Representation ℂ
      (Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ) W := π.comp ιU
  let π'u : Representation ℂ
      (Matrix.unitaryGroup (Fin m) ℂ × Matrix.unitaryGroup (Fin n) ℂ) W' := π'.comp ιU
  have : πu.IsSemisimpleRepresentation :=
    Representation.isSemisimpleRepresentation_of_continuous πu hπ.continuous_dual_apply_toUnits
  have : π'u.IsSemisimpleRepresentation :=
    Representation.isSemisimpleRepresentation_of_continuous π'u hπ'.continuous_dual_apply_toUnits
  have hchar : πu.character = π'u.character := funext fun ⟨u₁, u₂⟩ ↦ by
    obtain ⟨z₁, hz₁⟩ := exists_isConj_unitaryTorusHom u₁
    obtain ⟨z₂, hz₂⟩ := exists_isConj_unitaryTorusHom u₂
    obtain ⟨c₁, hc₁⟩ := isConj_iff.mp hz₁
    obtain ⟨c₂, hc₂⟩ := isConj_iff.mp hz₂
    have hconj : (c₁, c₂) * (u₁, u₂) * (c₁, c₂)⁻¹ =
        (unitaryTorusHom (Fin m) z₁, unitaryTorusHom (Fin n) z₂) := Prod.ext hc₁ hc₂
    rw [← Representation.char_conj πu (u₁, u₂) (c₁, c₂),
      ← Representation.char_conj π'u (u₁, u₂) (c₁, c₂), hconj]
    simpa [πu, π'u, ιU, Representation.character, toUnits_unitaryTorusHom] using h _ _
  obtain ⟨e⟩ :=
    Representation.nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation πu π'u hchar
  exact ⟨.mk e.toLinearEquiv (hπ.intertwiningMapEquiv hπ' e.toIntertwiningMap).isIntertwining'⟩

end Intertwining

end UnitaryTrick

end IsBiRationalRep

end TauCeti

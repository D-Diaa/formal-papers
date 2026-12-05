module

public import PaperLib.GroupTheory.ComplexReflectionGroup.Exponents
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.RingQuot
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Maps.OpenQuotient
import TauCeti.LinearAlgebra.Determinant.FiniteOrder

/-!
# Hyperplane Complements, Complex Braid Groups, and BMR Hecke Algebras

For a complex normed space $V$ and $W \le \mathrm{GL}_{\mathbb{C}}(V)$, this module builds:
1. `Subgroup.hyperplaneComplement`, `Subgroup.orbitComplement`, `Subgroup.orbitComplementMk`, and
   `ComplexReflectionGroup.ComplexBraidGroup` ($B(W, x_0) = \pi_1(X(W)/W, \bar{x}_0)$).
2. `Subgroup.hyperplaneStabilizer`, `Subgroup.IsDistinguishedReflection`,
   `Subgroup.distinguishedReflections`, `Subgroup.meridianLoop`, `Subgroup.IsBraidedReflection`.
3. `ComplexReflectionGroup.DistinguishedConjClass`, `ComplexReflectionGroup.BMRGenericRing`,
   `ComplexReflectionGroup.bmrParam`, `ComplexReflectionGroup.BMRHeckeRel`,
   `ComplexReflectionGroup.BMRHeckeAlgebra`, and basepoint-change isomorphisms.
4. `ComplexReflectionGroup.natCard_imprimitiveGroupG_complex`, empty-arrangement contractibility,
   base case $W = \bot$, and non-reflection sharpness $W = \{\pm \mathrm{id}_{\mathbb{C}^2}\}$.

## Main declarations

- `Subgroup.hyperplaneComplement`, `Subgroup.orbitComplement`, `Subgroup.orbitComplementMk`,
  `ComplexReflectionGroup.ComplexBraidGroup`, `ComplexReflectionGroup.complexBraidMulEquivOfPath`,
  `ComplexReflectionGroup.complexBraidMulEquiv`, `Subgroup.hyperplaneStabilizer`,
  `Subgroup.IsDistinguishedReflection`, `Subgroup.distinguishedReflections`,
  `Subgroup.isCyclic_hyperplaneStabilizer`, `Subgroup.meridianLoop`,
  `Subgroup.existsUnique_isDistinguishedReflection_of_mem_reflectingHyperplanes`,
  `Subgroup.IsBraidedReflection`, `Subgroup.exists_isBraidedReflection`,
  `ComplexReflectionGroup.DistinguishedConjClass`, `ComplexReflectionGroup.BMRGenericRing`,
  `ComplexReflectionGroup.bmrParam`, `ComplexReflectionGroup.BMRHeckeRel`,
  `ComplexReflectionGroup.BMRHeckeAlgebra`, `ComplexReflectionGroup.bmrHeckeAlgEquivOfPath`,
  `ComplexReflectionGroup.bmrHeckeAlgEquiv`,
  `ComplexReflectionGroup.natCard_imprimitiveGroupG_complex`,
  `ComplexReflectionGroup.bmrHeckeAlgEquivGenericRing`, `ComplexReflectionGroup.bmrHeckeBasisBot`,
  `ComplexReflectionGroup.not_nonempty_basis_bmrHeckeAlgebra_zpowers_scalarLinearEquiv_neg_one`.
-/

@[expose] public section

open CategoryTheory

section Helpers
private lemma mem_and_mem_of_add_smul_mem {K E : Type*} [DivisionRing K] [AddCommGroup E]
    [Module K E] {p : Submodule K E} {x d : E} {c₁ c₂ : K} (hc : c₁ ≠ c₂)
    (h₁ : x + c₁ • d ∈ p) (h₂ : x + c₂ • d ∈ p) : d ∈ p ∧ x ∈ p := by
  have hd : d ∈ p := by
    have hsub : (c₁ - c₂) • d ∈ p := by
      rw [sub_smul]; simpa [add_sub_add_left_eq_sub] using p.sub_mem h₁ h₂
    simpa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hc)] using p.smul_mem (c₁ - c₂)⁻¹ hsub
  exact ⟨hd, by simpa using p.sub_mem h₁ (p.smul_mem c₁ hd)⟩

private lemma exists_notMem_biUnion_of_ne_top {K E : Type*} [DivisionRing K] [Infinite K]
    [AddCommGroup E] [Module K E] {S : Set (Submodule K E)} (hfin : S.Finite)
    (hproper : ∀ p ∈ S, p ≠ ⊤) : ∃ v : E, ∀ p ∈ S, v ∉ p := by
  classical
  induction S, hfin using Set.Finite.induction_on with
  | empty => exact ⟨0, fun _ hp ↦ hp.elim⟩
  | @insert q T _ hT ih =>
    obtain ⟨x, hx⟩ := ih (fun p hp ↦ hproper p (Set.mem_insert_of_mem q hp))
    obtain ⟨d, hd⟩ : ∃ d : E, d ∉ q := by
      by_contra h; push Not at h
      exact hproper q (Set.mem_insert q T) (eq_top_iff.mpr fun v _ ↦ h v)
    have hq : {c : K | x + c • d ∈ q}.Finite := Set.Subsingleton.finite fun _ h₁ _ h₂ ↦
      Decidable.byContradiction fun hc ↦ hd (mem_and_mem_of_add_smul_mem hc h₁ h₂).1
    have hT' : ∀ p ∈ T, {c : K | x + c • d ∈ p}.Finite := fun p hp ↦ Set.Subsingleton.finite
      fun _ h₁ _ h₂ ↦ Decidable.byContradiction fun hc ↦
        hx p hp (mem_and_mem_of_add_smul_mem hc h₁ h₂).2
    obtain ⟨c, hc⟩ := (hq.union (hT.biUnion hT')).infinite_compl.nonempty
    exact ⟨x + c • d, fun p hp ↦ (Set.mem_insert_iff.mp hp).elim
      (fun heq hmem ↦ hc (Or.inl (heq ▸ hmem)))
      (fun hpT hmem ↦ hc (Or.inr (Set.mem_biUnion hpT hmem)))⟩

private lemma joinedIn_compl_finite_zero_one {F : Set ℂ} (hF : F.Finite)
    (h0 : (0 : ℂ) ∉ F) (h1 : (1 : ℂ) ∉ F) : JoinedIn Fᶜ (0 : ℂ) (1 : ℂ) := by
  obtain ⟨r, hr⟩ := (hF.image (fun z : ℂ ↦ z.im / (z.re * (1 - z.re)))).infinite_compl.nonempty
  let γ : unitInterval → ℂ := fun t ↦ (t : ℂ) + (r : ℂ) * ((t : ℂ) * (1 - (t : ℂ))) * Complex.I
  have hc : Continuous (fun t : unitInterval ↦ (t : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_subtype_val
  refine ⟨⟨⟨γ, hc.add (((continuous_const.mul (hc.mul (continuous_const.sub hc)))).mul
      continuous_const)⟩, by simp [γ], by simp [γ]⟩, fun t hz ↦ ?_⟩
  rcases eq_or_ne ((t : ℝ) * (1 - (t : ℝ))) 0 with ht | ht
  · rcases mul_eq_zero.mp ht with ht0 | ht1
    · exact h0 (by simpa [γ, ht0] using hz)
    · exact h1 (by simpa [γ, show (t : ℝ) = 1 by linarith] using hz)
  · exact hr ⟨γ t, hz, by
      have hre : (γ t).re = (t : ℝ) := by simp [γ]
      have him : (γ t).im = r * ((t : ℝ) * (1 - (t : ℝ))) := by simp [γ, mul_assoc]
      dsimp only; rw [hre, him, mul_div_cancel_right₀ r ht]⟩

private lemma fundamentalGroupMulEquivOfPath_trans {X : Type*} [TopologicalSpace X]
    {a b c : X} (p : Path a b) (q : Path b c) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath (p.trans q) =
      (FundamentalGroup.fundamentalGroupMulEquivOfPath p).trans
        (FundamentalGroup.fundamentalGroupMulEquivOfPath q) := by
  ext g : 1
  have h : (Groupoid.isoEquivHom (FundamentalGroupoid.mk a) (FundamentalGroupoid.mk c)).symm
      ⟦p.trans q⟧ =
      ((Groupoid.isoEquivHom (FundamentalGroupoid.mk a) (FundamentalGroupoid.mk b)).symm ⟦p⟧) ≪≫
        ((Groupoid.isoEquivHom (FundamentalGroupoid.mk b)
          (FundamentalGroupoid.mk c)).symm ⟦q⟧) := Iso.ext (Path.Homotopic.Quotient.mk_trans p q)
  exact (congr_arg (fun α ↦ α.conj g) h).trans (Iso.trans_conj _ _ g)

private lemma fundamentalGroupMulEquivOfPath_symm {X : Type*} [TopologicalSpace X]
    {a b : X} (p : Path a b) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm =
      FundamentalGroup.fundamentalGroupMulEquivOfPath p.symm := by
  refine MulEquiv.ext fun g ↦ (FundamentalGroup.fundamentalGroupMulEquivOfPath p).injective ?_
  rw [MulEquiv.apply_symm_apply, ← MulEquiv.trans_apply, ← fundamentalGroupMulEquivOfPath_trans]
  have h : (Groupoid.isoEquivHom (FundamentalGroupoid.mk b) (FundamentalGroupoid.mk b)).symm
      ⟦p.symm.trans p⟧ = Iso.refl (FundamentalGroupoid.mk b) :=
    Iso.ext (Path.Homotopic.Quotient.symm_trans ⟦p⟧)
  exact ((congr_arg (fun α ↦ α.conj g) h).trans (Iso.refl_conj g)).symm
end Helpers

/-! ### 1. Hyperplane Complement, Orbit Space, and Complex Braid Group -/

namespace Subgroup
section HyperplaneComplement
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (W : Subgroup (V ≃ₗ[ℂ] V))
/-- The hyperplane arrangement complement $X(W) = V \setminus \bigcup_{H \in \mathcal{A}(W)} H$. -/
def hyperplaneComplement : Set V := {v : V | ∀ H ∈ W.reflectingHyperplanes, v ∉ H}

theorem hyperplaneComplement_def :
    W.hyperplaneComplement = {v : V | ∀ H ∈ W.reflectingHyperplanes, v ∉ H} := rfl

@[simp, grind =] theorem mem_hyperplaneComplement_iff {W : Subgroup (V ≃ₗ[ℂ] V)} {v : V} :
    v ∈ W.hyperplaneComplement ↔ ∀ H ∈ W.reflectingHyperplanes, v ∉ H := Iff.rfl

/-- Action of $w \in W$ on $V$ preserves membership in `W.hyperplaneComplement`. -/
@[grind =] theorem smul_mem_hyperplaneComplement_iff (w : W) (v : V) :
    w • v ∈ W.hyperplaneComplement ↔ v ∈ W.hyperplaneComplement := by
  refine ⟨fun hwv H hH hv ↦ hwv (H.map w.1.toLinearMap)
      (W.map_mem_reflectingHyperplanes w.2 hH) ⟨v, hv, rfl⟩, fun hv H hH hwv ↦ ?_⟩
  have hmem : w.1⁻¹ (w.1 v) ∈ H.map w.1⁻¹.toLinearMap := ⟨w.1 v, hwv, rfl⟩
  exact hv (H.map w.1⁻¹.toLinearMap) (W.map_mem_reflectingHyperplanes (W.inv_mem w.2) hH)
    (by simpa using hmem)

/-- Restricted group action of $W$ on $X(W)$. -/
instance instMulActionHyperplaneComplement : MulAction W W.hyperplaneComplement where
  smul w x := ⟨w • x.1, (W.smul_mem_hyperplaneComplement_iff w x.1).mpr x.2⟩
  one_smul x := Subtype.ext (one_smul W x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)

/-- On finite-dimensional $V$, $W$ acts continuously on $X(W)$. -/
instance instContinuousConstSMulHyperplaneComplement [FiniteDimensional ℂ V] :
    ContinuousConstSMul W W.hyperplaneComplement :=
  ⟨fun w ↦ Continuous.subtype_mk
    (w.1.toLinearMap.continuous_of_finiteDimensional.comp continuous_subtype_val) _⟩

/-- The orbit quotient space $X(W)/W$. -/
def orbitComplement : Type _ := MulAction.orbitRel.Quotient W W.hyperplaneComplement

/-- Quotient topology on `W.orbitComplement`. -/
instance instTopologicalSpaceOrbitComplement : TopologicalSpace W.orbitComplement :=
  inferInstanceAs (TopologicalSpace (MulAction.orbitRel.Quotient W W.hyperplaneComplement))

/-- Canonical quotient projection $q_W : X(W) \to X(W)/W$. -/
def orbitComplementMk : W.hyperplaneComplement → W.orbitComplement := Quotient.mk _

theorem continuous_orbitComplementMk : Continuous W.orbitComplementMk := continuous_quot_mk

@[simp] theorem orbitComplementMk_smul (w : W) (x : W.hyperplaneComplement) :
    W.orbitComplementMk (w • x) = W.orbitComplementMk x := Quotient.sound ⟨w, rfl⟩

theorem isOpenQuotientMap_orbitComplementMk [ContinuousConstSMul W W.hyperplaneComplement] :
    IsOpenQuotientMap W.orbitComplementMk := MulAction.isOpenQuotientMap_quotientMk
section FiniteGroup
variable [Finite W]
theorem finite_reflectingHyperplanes : W.reflectingHyperplanes.Finite := by
  rw [W.reflectingHyperplanes_eq_linearRepresentation]; exact Finset.finite_toSet _

/-- For finite $W \le \mathrm{GL}_{\mathbb{C}}(V)$, $X(W)$ is nonempty. -/
theorem nonempty_hyperplaneComplement : W.hyperplaneComplement.Nonempty :=
  exists_notMem_biUnion_of_ne_top W.finite_reflectingHyperplanes
    fun _ hH htop ↦ W.top_notMem_reflectingHyperplanes (htop ▸ hH)

/-- Nonemptiness of `W.hyperplaneComplement` for finite $W$. -/
instance instNonemptyHyperplaneComplement : Nonempty W.hyperplaneComplement :=
  W.nonempty_hyperplaneComplement.to_subtype

/-- Nonemptiness of `W.orbitComplement` for finite $W$. -/
instance instNonemptyOrbitComplement : Nonempty W.orbitComplement :=
  ⟨W.orbitComplementMk (Classical.arbitrary W.hyperplaneComplement)⟩

/-- On finite-dimensional $V$, $X(W)$ is open in $V$ for finite $W$. -/
theorem isOpen_hyperplaneComplement [FiniteDimensional ℂ V] : IsOpen W.hyperplaneComplement := by
  have heq : W.hyperplaneComplement = (⋃ H ∈ W.reflectingHyperplanes, (H : Set V))ᶜ := by
    ext v; simp only [mem_hyperplaneComplement_iff, Set.mem_compl_iff, Set.mem_iUnion,
      SetLike.mem_coe, not_exists]
  rw [heq]; exact (W.finite_reflectingHyperplanes.isClosed_biUnion
    fun H _ ↦ H.isClosed_of_finiteDimensional).isOpen_compl

/-- For finite $W \le \mathrm{GL}_{\mathbb{C}}(V)$, $X(W)$ is path-connected. -/
theorem isPathConnected_hyperplaneComplement : IsPathConnected W.hyperplaneComplement := by
  classical
  set x := W.nonempty_hyperplaneComplement.some
  have hx : x ∈ W.hyperplaneComplement := W.nonempty_hyperplaneComplement.some_mem
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  let φ : ℂ → V := fun z ↦ x + z • (y - x)
  let F : Set ℂ := ⋃ H ∈ W.reflectingHyperplanes, {z : ℂ | φ z ∈ H}
  have hF : F.Finite := W.finite_reflectingHyperplanes.biUnion fun H hH ↦
    Set.Subsingleton.finite fun _ h₁ _ h₂ ↦
      Decidable.byContradiction fun hz ↦ hx H hH (mem_and_mem_of_add_smul_mem hz h₁ h₂).2
  have h0 : (0 : ℂ) ∉ F := fun h ↦ by
    rcases Set.mem_iUnion₂.mp h with ⟨H, hH, hz⟩; exact hx H hH (by simpa [φ] using hz)
  have h1 : (1 : ℂ) ∉ F := fun h ↦ by
    rcases Set.mem_iUnion₂.mp h with ⟨H, hH, hz⟩; exact hy H hH (by simpa [φ] using hz)
  obtain ⟨γ, hγ⟩ := joinedIn_compl_finite_zero_one hF h0 h1
  exact ⟨⟨⟨fun t ↦ φ (γ t),
      (continuous_const.add (continuous_id.smul continuous_const)).comp γ.continuous⟩,
    by simp [φ], by simp [φ]⟩, fun t H hH hmem ↦ hγ t (Set.mem_biUnion hH hmem)⟩

/-- Path-connected space structure on `W.hyperplaneComplement` for finite $W$. -/
instance instPathConnectedSpaceHyperplaneComplement : PathConnectedSpace W.hyperplaneComplement :=
  isPathConnected_iff_pathConnectedSpace.mp W.isPathConnected_hyperplaneComplement

/-- For finite $W \le \mathrm{GL}_{\mathbb{C}}(V)$, $X(W)/W$ is path-connected. -/
instance instPathConnectedSpaceOrbitComplement : PathConnectedSpace W.orbitComplement :=
  Quotient.instPathConnectedSpace
end FiniteGroup
end HyperplaneComplement
/-- The trivial subgroup $\bot \le \mathrm{GL}_{\mathbb{C}}(V)$ acts continuously on $X(\bot)$. -/
instance instContinuousConstSMulHyperplaneComplementBot {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] : ContinuousConstSMul (⊥ : Subgroup (V ≃ₗ[ℂ] V))
      (⊥ : Subgroup (V ≃ₗ[ℂ] V)).hyperplaneComplement :=
  ⟨fun w ↦ by
    have hfun : (fun x : (⊥ : Subgroup (V ≃ₗ[ℂ] V)).hyperplaneComplement ↦ w • x) = id := by
      ext x; change w.1 x.1 = x.1; rw [Subgroup.mem_bot.mp w.2]; rfl
    rw [hfun]; exact continuous_id⟩
end Subgroup

namespace ComplexReflectionGroup
section ComplexBraidGroup
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
/-- The complex braid group $B(W, x_0) = \pi_1(X(W)/W, \bar{x}_0)$. -/
abbrev ComplexBraidGroup (W : Subgroup (V ≃ₗ[ℂ] V)) (x₀ : W.hyperplaneComplement) : Type _ :=
  FundamentalGroup W.orbitComplement (W.orbitComplementMk x₀)

/-- Basepoint-change isomorphism $B(W, x_0) \simeq_* B(W, x_1)$ along $p : x_0 \leadsto x_1$. -/
noncomputable def complexBraidMulEquivOfPath {W : Subgroup (V ≃ₗ[ℂ] V)}
    {x₀ x₁ : W.hyperplaneComplement} (p : Path x₀ x₁) :
    ComplexBraidGroup W x₀ ≃* ComplexBraidGroup W x₁ :=
  FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map W.continuous_orbitComplementMk)

@[simp] theorem complexBraidMulEquivOfPath_refl {W : Subgroup (V ≃ₗ[ℂ] V)}
    (x₀ : W.hyperplaneComplement) :
    complexBraidMulEquivOfPath (Path.refl x₀) = MulEquiv.refl (ComplexBraidGroup W x₀) := by
  ext g : 1; exact Iso.refl_conj g

theorem complexBraidMulEquivOfPath_trans {W : Subgroup (V ≃ₗ[ℂ] V)}
    {x₀ x₁ x₂ : W.hyperplaneComplement} (p : Path x₀ x₁) (q : Path x₁ x₂) :
    complexBraidMulEquivOfPath (p.trans q) =
      (complexBraidMulEquivOfPath p).trans (complexBraidMulEquivOfPath q) := by
  simp only [complexBraidMulEquivOfPath, Path.map_trans, fundamentalGroupMulEquivOfPath_trans]

@[simp] theorem complexBraidMulEquivOfPath_symm {W : Subgroup (V ≃ₗ[ℂ] V)}
    {x₀ x₁ : W.hyperplaneComplement} (p : Path x₀ x₁) :
    (complexBraidMulEquivOfPath p).symm = complexBraidMulEquivOfPath p.symm := by
  simp only [complexBraidMulEquivOfPath, fundamentalGroupMulEquivOfPath_symm, Path.map_symm]

/-- Basepoint-change isomorphism $B(W, x_0) \simeq_* B(W, x_1)$ for finite $W$. -/
noncomputable def complexBraidMulEquiv (W : Subgroup (V ≃ₗ[ℂ] V)) [Finite W]
    (x₀ x₁ : W.hyperplaneComplement) : ComplexBraidGroup W x₀ ≃* ComplexBraidGroup W x₁ :=
  complexBraidMulEquivOfPath (PathConnectedSpace.somePath x₀ x₁)
end ComplexBraidGroup
end ComplexReflectionGroup

/-! ### 2. Hyperplane Stabilizers, Distinguished Reflections, and Meridian Braided Reflections -/

namespace Subgroup
section DistinguishedReflections
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
/-- Pointwise stabilizer $W_H = \{w \in W \mid H \le V^w\} \le \mathrm{GL}_{\mathbb{C}}(V)$. -/
def hyperplaneStabilizer (W : Subgroup (V ≃ₗ[ℂ] V)) (H : Submodule ℂ V) :
    Subgroup (V ≃ₗ[ℂ] V) where
  carrier := {w ∈ W | H ≤ (w : V →ₗ[ℂ] V).fixedSubmodule}
  one_mem' := ⟨W.one_mem, fun _ _ ↦ rfl⟩
  mul_mem' {g h} := fun ⟨hgW, hgH⟩ ⟨hhW, hhH⟩ ↦
    ⟨W.mul_mem hgW hhW, fun x hx ↦ LinearMap.mem_fixedSubmodule_iff.mpr <| by
      have hhx : h x = x := LinearMap.mem_fixedSubmodule_iff.mp (hhH hx)
      have hgx : g x = x := LinearMap.mem_fixedSubmodule_iff.mp (hgH hx)
      change g (h x) = x; rw [hhx, hgx]⟩
  inv_mem' {g} := fun ⟨hgW, hgH⟩ ↦
    ⟨W.inv_mem hgW, fun x hx ↦ LinearMap.mem_fixedSubmodule_iff.mpr <| by
      simpa using congr_arg g.symm (LinearMap.mem_fixedSubmodule_iff.mp (hgH hx)).symm⟩

@[simp, grind =] theorem mem_hyperplaneStabilizer_iff {W : Subgroup (V ≃ₗ[ℂ] V)}
    {H : Submodule ℂ V} {w : V ≃ₗ[ℂ] V} :
    w ∈ W.hyperplaneStabilizer H ↔ w ∈ W ∧ H ≤ (w : V →ₗ[ℂ] V).fixedSubmodule := Iff.rfl

/-- Conjugation by $w \in W$ maps $W_H$ onto $W_{w(H)}$. -/
theorem map_conj_hyperplaneStabilizer {W : Subgroup (V ≃ₗ[ℂ] V)} {w : V ≃ₗ[ℂ] V} (hw : w ∈ W)
    (H : Submodule ℂ V) :
    (W.hyperplaneStabilizer H).map (MulAut.conj w).toMonoidHom =
      W.hyperplaneStabilizer (H.map w.toLinearMap) := by
  ext g; simp only [mem_map, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply,
    mem_hyperplaneStabilizer_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, ⟨huW, huH⟩, rfl⟩
    refine ⟨W.mul_mem (W.mul_mem hw huW) (W.inv_mem hw), fun _ ⟨x, hx, hx'⟩ ↦ ?_⟩
    subst hx'; refine LinearMap.mem_fixedSubmodule_iff.mpr ?_
    have hux : u x = x := LinearMap.mem_fixedSubmodule_iff.mp (huH hx)
    change w (u (w.symm (w x))) = w x; rw [w.symm_apply_apply, hux]
  · rintro ⟨hgW, hgH⟩
    refine ⟨w⁻¹ * g * w, ⟨W.mul_mem (W.mul_mem (W.inv_mem hw) hgW) hw, fun x hx ↦ ?_⟩, by group⟩
    refine LinearMap.mem_fixedSubmodule_iff.mpr ?_
    have hgwx : g (w x) = w x :=
      LinearMap.mem_fixedSubmodule_iff.mp (hgH (Submodule.mem_map_of_mem hx))
    change w.symm (g (w x)) = x; rw [hgwx, w.symm_apply_apply]

/-- Distinguished reflection: $s \in \mathcal{R}(W)$ of finite order with $\langle s \rangle =
W_{V^s}$ and $\det(s) = e^{2\pi i / \mathrm{ord}(s)}$. -/
def IsDistinguishedReflection (W : Subgroup (V ≃ₗ[ℂ] V)) (s : V ≃ₗ[ℂ] V) : Prop :=
  s ∈ W.reflections ∧ IsOfFinOrder s ∧
    Subgroup.zpowers s = W.hyperplaneStabilizer (s : V →ₗ[ℂ] V).fixedSubmodule ∧
    LinearMap.det (s : V →ₗ[ℂ] V) = ComplexReflectionGroup.primRootComplex (orderOf s)

@[grind =] theorem isDistinguishedReflection_iff {W : Subgroup (V ≃ₗ[ℂ] V)} {s : V ≃ₗ[ℂ] V} :
    W.IsDistinguishedReflection s ↔ s ∈ W.reflections ∧ IsOfFinOrder s ∧
      Subgroup.zpowers s = W.hyperplaneStabilizer (s : V →ₗ[ℂ] V).fixedSubmodule ∧
      LinearMap.det (s : V →ₗ[ℂ] V) = ComplexReflectionGroup.primRootComplex (orderOf s) := Iff.rfl

/-- The set $\mathcal{R}^*(W)$ of distinguished reflections of $W$. -/
def distinguishedReflections (W : Subgroup (V ≃ₗ[ℂ] V)) : Set (V ≃ₗ[ℂ] V) :=
  {s | W.IsDistinguishedReflection s}

@[simp, grind =] theorem mem_distinguishedReflections_iff {W : Subgroup (V ≃ₗ[ℂ] V)}
    {s : V ≃ₗ[ℂ] V} : s ∈ W.distinguishedReflections ↔ W.IsDistinguishedReflection s := Iff.rfl

namespace IsDistinguishedReflection
variable {W : Subgroup (V ≃ₗ[ℂ] V)} {s : V ≃ₗ[ℂ] V}
theorem mem (hs : W.IsDistinguishedReflection s) : s ∈ W := (mem_reflections_iff.mp hs.1).1

theorem isReflection (hs : W.IsDistinguishedReflection s) : s.IsReflection :=
  (mem_reflections_iff.mp hs.1).2

theorem zpowers_eq (hs : W.IsDistinguishedReflection s) :
    Subgroup.zpowers s = W.hyperplaneStabilizer (s : V →ₗ[ℂ] V).fixedSubmodule := hs.2.2.1

theorem det_eq (hs : W.IsDistinguishedReflection s) :
    LinearMap.det (s : V →ₗ[ℂ] V) = ComplexReflectionGroup.primRootComplex (orderOf s) := hs.2.2.2

/-- Every distinguished reflection has multiplicative order at least $2$. -/
theorem two_le_orderOf (hs : W.IsDistinguishedReflection s) : 2 ≤ orderOf s := by
  have := hs.2.1.orderOf_pos
  have : orderOf s ≠ 1 := fun h1 ↦ hs.isReflection.ne_one (orderOf_eq_one_iff.mp h1); omega

/-- Existence of $s \in \mathcal{R}^*(W)$ forces $\dim_{\mathbb{C}} V < \infty$. -/
theorem finiteDimensional (hs : W.IsDistinguishedReflection s) : FiniteDimensional ℂ V := by
  have h2 := hs.two_le_orderOf
  have hdet_ne : LinearMap.det (s : V →ₗ[ℂ] V) ≠ 1 :=
    hs.det_eq ▸ (ComplexReflectionGroup.isPrimitiveRoot_primRootComplex (by omega)).ne_one h2
  by_cases H : ∃ t : Finset V, Nonempty (Module.Basis t ℂ V)
  · rcases H with ⟨_, ⟨b⟩⟩; exact Module.Finite.of_basis b
  · classical exact False.elim <| hdet_ne <|
      LinearMap.det_cases (P := (· = 1)) (s : V →ₗ[ℂ] V) (fun t b ↦ False.elim (H ⟨t, ⟨b⟩⟩)) rfl

/-- For $s \in \mathcal{R}^*(W)$, $V = V^s \oplus \mathrm{im}(\mathrm{id}_V - s)$. -/
theorem isCompl_fixedSubmodule_range (hs : W.IsDistinguishedReflection s) :
    IsCompl (s : V →ₗ[ℂ] V).fixedSubmodule (LinearMap.range (LinearMap.id - s.toLinearMap)) := by
  have : FiniteDimensional ℂ V := hs.finiteDimensional
  set H := (s : V →ₗ[ℂ] V).fixedSubmodule; set L := LinearMap.range (LinearMap.id - s.toLinearMap)
  have hdisj : Disjoint H L := by
    rw [Submodule.disjoint_def]; rintro y hyH ⟨v, hv⟩
    have hv' : v - s v = y := hv; have hfix : s y = y := LinearMap.mem_fixedSubmodule_iff.mp hyH
    have hpow : ∀ k : ℕ, (s ^ k) y = y := fun k ↦ by
      induction k with | zero => simp | succ _ ihk => rw [pow_succ', mul_apply_eq_comp, ihk, hfix]
    have htel : ∀ k : ℕ, v - (s ^ k) v = (k : ℂ) • y := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        calc v - (s ^ (k + 1)) v = (v - (s ^ k) v) + (s ^ k) (v - s v) := by
               rw [pow_succ, mul_apply_eq_comp, map_sub]; abel
          _ = ((k + 1 : ℕ) : ℂ) • y := by rw [ih, hv', hpow]; push_cast; rw [add_smul, one_smul]
    have hm := htel (orderOf s)
    rw [pow_orderOf_eq_one, show (1 : V ≃ₗ[ℂ] V) v = v from rfl, sub_self] at hm
    exact (smul_eq_zero.mp hm.symm).resolve_left
      (Nat.cast_ne_zero.mpr (by have := hs.two_le_orderOf; omega))
  refine ⟨hdisj, codisjoint_iff.mpr <| Submodule.eq_top_of_finrank_eq ?_⟩
  have := Submodule.finrank_sup_add_finrank_inf_eq H L
  have : Module.finrank ℂ (↥(H ⊓ L)) = 0 := by rw [hdisj.eq_bot, finrank_bot]
  have hker := s.fixedSubmodule_eq_ker_id_sub ▸
    LinearMap.finrank_range_add_finrank_ker (LinearMap.id - s.toLinearMap)
  change Module.finrank ℂ L + Module.finrank ℂ H = Module.finrank ℂ V at hker; omega

/-- Action of $s \in \mathcal{R}^*(W)$ on $\mathrm{im}(\mathrm{id}_V - s)$ by
$e^{2\pi i / o(s)}$. -/
theorem apply_eq_primRootComplex_smul (hs : W.IsDistinguishedReflection s) {y : V}
    (hy : y ∈ LinearMap.range (LinearMap.id - s.toLinearMap)) :
    s y = ComplexReflectionGroup.primRootComplex (orderOf s) • y := by
  have : FiniteDimensional ℂ V := hs.finiteDimensional
  set H := (s : V →ₗ[ℂ] V).fixedSubmodule; set L := LinearMap.range (LinearMap.id - s.toLinearMap)
  have hL_fin1 : Module.finrank ℂ L = 1 := (LinearEquiv.isReflection_iff s).mp hs.isReflection
  obtain ⟨u, _, hu_span⟩ := finrank_eq_one_iff'.mp hL_fin1
  obtain ⟨c, hc⟩ := hu_span ⟨s u.1, by
    rcases u.2 with ⟨v, hv⟩; exact ⟨s v, by simpa [map_sub] using congr_arg s hv⟩⟩
  have hsu : s u.1 = c • u.1 := (congr_arg Subtype.val hc).symm
  have hs_on_L : ∀ z : L, s z.1 = c • z.1 := fun z ↦ by
    obtain ⟨a, rfl⟩ := hu_span z; rw [Submodule.coe_smul_of_tower, map_smul, hsu, smul_comm]
  let e := Submodule.prodEquivOfIsCompl H L hs.isCompl_fixedSubmodule_range
  have hprod : e.symm.toLinearMap ∘ₗ s.toLinearMap ∘ₗ e.toLinearMap =
      LinearMap.prodMap LinearMap.id (c • LinearMap.id) := by
    apply LinearMap.ext; rintro ⟨xH, xL⟩; apply e.injective
    simp only [e, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      Submodule.coe_prodEquivOfIsCompl', LinearMap.prodMap_apply, LinearMap.id_apply,
      LinearMap.smul_apply, map_add, LinearMap.mem_fixedSubmodule_iff.mp xH.2, hs_on_L xL]; rfl
  have hdet_c : LinearMap.det (s : V →ₗ[ℂ] V) = c := by
    have hconj := LinearMap.det_conj s.toLinearMap e.symm
    rw [LinearEquiv.symm_symm, hprod, LinearMap.det_prodMap, LinearMap.det_id, one_mul,
      LinearMap.det_smul, LinearMap.det_id, mul_one, hL_fin1, pow_one] at hconj; exact hconj.symm
  rw [← hdet_c.symm.trans hs.det_eq]; exact hs_on_L ⟨y, hy⟩

/-- Conjugation by $w \in W$ preserves `IsDistinguishedReflection`. -/
theorem conj (hs : W.IsDistinguishedReflection s) {w : V ≃ₗ[ℂ] V} (hw : w ∈ W) :
    W.IsDistinguishedReflection (w * s * w⁻¹) := by
  have hord : orderOf (w * s * w⁻¹) = orderOf s := (MulAut.conj w).orderOf_eq s
  have hfix : (s : V →ₗ[ℂ] V).fixedSubmodule.map w.toLinearMap =
      ((w * s * w⁻¹ : V ≃ₗ[ℂ] V) : V →ₗ[ℂ] V).fixedSubmodule := w.map_fixedSubmodule (by ext; simp)
  refine ⟨mem_reflections_iff.mpr ⟨W.mul_mem (W.mul_mem hw hs.mem) (W.inv_mem hw),
      (LinearEquiv.isReflection_conj_iff w s).mpr hs.isReflection⟩,
    isOfFinOrder_iff_pow_eq_one.mpr ⟨orderOf s, hs.2.1.orderOf_pos, by
      change (MulAut.conj w s) ^ orderOf s = 1
      rw [← map_pow, pow_orderOf_eq_one, map_one]⟩, ?_, ?_⟩
  · have hz := congr_arg (Subgroup.map (MulAut.conj w).toMonoidHom) hs.zpowers_eq
    rw [MonoidHom.map_zpowers, W.map_conj_hyperplaneStabilizer hw, hfix] at hz; exact hz
  · have hlin : ((w * s * w⁻¹ : V ≃ₗ[ℂ] V) : V →ₗ[ℂ] V) =
        w.toLinearMap ∘ₗ s.toLinearMap ∘ₗ w.symm.toLinearMap := rfl
    rw [hlin, LinearMap.det_conj, hord]; exact hs.det_eq
end IsDistinguishedReflection
end DistinguishedReflections

section FiniteStabilizer
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (W : Subgroup (V ≃ₗ[ℂ] V))
/-- Determinant homomorphism $\det|_{W_H} : W_H \to^* \mu_{|W_H|}(\mathbb{C})$. -/
noncomputable def hyperplaneStabilizerDetHom (H : Submodule ℂ V) :
    W.hyperplaneStabilizer H →* rootsOfUnity (Nat.card (W.hyperplaneStabilizer H)) ℂ where
  toFun g := ⟨g.1.det, (mem_rootsOfUnity _ _).mpr <| by
    rw [← map_pow, show g.1 ^ Nat.card (W.hyperplaneStabilizer H) = 1 from
      congr_arg Subtype.val (pow_card_eq_one' (G := W.hyperplaneStabilizer H) (x := g)), map_one]⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp

/-- Finiteness of `W.hyperplaneStabilizer H` for finite $W$. -/
instance instFiniteHyperplaneStabilizer [Finite W] (H : Submodule ℂ V) :
    Finite (W.hyperplaneStabilizer H) :=
  Finite.of_injective (Subgroup.inclusion (fun _ hw ↦ hw.1 :
    W.hyperplaneStabilizer H ≤ W)) (Subgroup.inclusion_injective _)

/-- For $H \in \mathcal{A}(W)$, $|W_H| \ge 2$. -/
theorem two_le_natCard_hyperplaneStabilizer [Finite W] {H : Submodule ℂ V}
    (hH : H ∈ W.reflectingHyperplanes) : 2 ≤ Nat.card (W.hyperplaneStabilizer H) := by
  rcases hH with ⟨r, hr, rfl⟩; rcases mem_reflections_iff.mp hr with ⟨hrW, hrRefl⟩
  have : Nontrivial (W.hyperplaneStabilizer (r : V →ₗ[ℂ] V).fixedSubmodule) :=
    ⟨⟨1, (W.hyperplaneStabilizer _).one_mem⟩, ⟨r, ⟨hrW, le_rfl⟩⟩,
      fun h ↦ hrRefl.ne_one (congr_arg Subtype.val h).symm⟩
  exact Finite.one_lt_card
section FiniteDim
variable [Finite W] [FiniteDimensional ℂ V]
/-- Bijectivity of `W.hyperplaneStabilizerDetHom H` for $H \in \mathcal{A}(W)$. -/
theorem bijective_hyperplaneStabilizerDetHom {H : Submodule ℂ V}
    (hH : H ∈ W.reflectingHyperplanes) : Function.Bijective (W.hyperplaneStabilizerDetHom H) := by
  set m := Nat.card (W.hyperplaneStabilizer H)
  have hm2 : 2 ≤ m := W.two_le_natCard_hyperplaneStabilizer hH
  have : NeZero m := ⟨by omega⟩
  have hinj : Function.Injective (W.hyperplaneStabilizerDetHom H) := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]; intro g hg
    have hdet1 : LinearMap.det (g.1 : V →ₗ[ℂ] V) = 1 := by
      simpa [hyperplaneStabilizerDetHom, LinearEquiv.coe_det] using
        congr_arg (fun u : rootsOfUnity m ℂ ↦ ((u : ℂˣ) : ℂ)) hg
    have hcoe : ∀ k : ℕ, ((g.1 : V →ₗ[ℂ] V) ^ k) = ((g.1 ^ k : V ≃ₗ[ℂ] V) : V →ₗ[ℂ] V) := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => ext x; change ((g.1 : V →ₗ[ℂ] V) ^ k) (g.1 x) = (g.1 ^ k) (g.1 x); rw [ih]; rfl
    have hpow1 : (g.1 : V →ₗ[ℂ] V) ^ m = 1 := by
      rw [hcoe m, show g.1 ^ m = 1 from
        congr_arg Subtype.val (pow_card_eq_one' (G := W.hyperplaneStabilizer H) (x := g))]; rfl
    exact Subtype.ext <| LinearEquiv.toLinearMap_inj.mp <|
      LinearMap.eq_one_of_det_eq_one_of_pow_eq_one (g.1 : V →ₗ[ℂ] V) H
        (W.finrank_quotient_of_mem_reflectingHyperplanes hH)
        (fun x hx ↦ LinearMap.mem_fixedSubmodule_iff.mp (g.2.2 hx))
        hdet1 (Nat.cast_ne_zero.mpr (by omega)) hpow1
  exact (Nat.bijective_iff_injective_and_card _).mpr ⟨hinj, (Complex.card_rootsOfUnity m).symm⟩

/-- Determinant isomorphism $\det|_{W_H} : W_H \simeq_* \mu_{|W_H|}(\mathbb{C})$. -/
noncomputable def hyperplaneStabilizerDetMulEquiv {H : Submodule ℂ V}
    (hH : H ∈ W.reflectingHyperplanes) :
    W.hyperplaneStabilizer H ≃* rootsOfUnity (Nat.card (W.hyperplaneStabilizer H)) ℂ :=
  MulEquiv.ofBijective (W.hyperplaneStabilizerDetHom H) (W.bijective_hyperplaneStabilizerDetHom hH)

@[simp] theorem coe_hyperplaneStabilizerDetMulEquiv_apply {H : Submodule ℂ V}
    (hH : H ∈ W.reflectingHyperplanes) (g : W.hyperplaneStabilizer H) :
    (((W.hyperplaneStabilizerDetMulEquiv hH g :
        rootsOfUnity (Nat.card (W.hyperplaneStabilizer H)) ℂ) : ℂˣ) : ℂ) =
      LinearMap.det (g.1 : V →ₗ[ℂ] V) := LinearEquiv.coe_det g.1

/-- Every $H \in \mathcal{A}(W)$ admits a unique $s \in \mathcal{R}^*(W)$ with $V^s = H$. -/
theorem existsUnique_isDistinguishedReflection_of_mem_reflectingHyperplanes
    {H : Submodule ℂ V} (hH : H ∈ W.reflectingHyperplanes) :
    ∃! s : V ≃ₗ[ℂ] V, W.IsDistinguishedReflection s ∧ (s : V →ₗ[ℂ] V).fixedSubmodule = H := by
  set m := Nat.card (W.hyperplaneStabilizer H)
  have hm2 : 2 ≤ m := W.two_le_natCard_hyperplaneStabilizer hH
  have : NeZero m := ⟨by omega⟩
  have : Finite (rootsOfUnity m ℂ) :=
    Nat.finite_of_card_ne_zero (by rw [Complex.card_rootsOfUnity m]; omega)
  let e := W.hyperplaneStabilizerDetMulEquiv hH
  have hprim := ComplexReflectionGroup.isPrimitiveRoot_primRootUnits (m := m) (by omega)
  let ζ : rootsOfUnity m ℂ := ⟨ComplexReflectionGroup.primRootUnits m,
    (mem_rootsOfUnity m _).mpr hprim.pow_eq_one⟩
  have hord_ζ : orderOf ζ = m :=
    (orderOf_injective (rootsOfUnity m ℂ).subtype (Subgroup.subtype_injective _) ζ).symm.trans
      hprim.eq_orderOf.symm
  let s₀ : W.hyperplaneStabilizer H := e.symm ζ
  have hs₀_ord : orderOf s₀.1 = m :=
    ((orderOf_injective (W.hyperplaneStabilizer H).subtype
      (Subgroup.subtype_injective _) s₀).trans (e.symm.orderOf_eq ζ)).trans hord_ζ
  have hs₀_ne1 : s₀.1 ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at hs₀_ord; omega
  have hH_fin : Module.finrank ℂ H + 1 = Module.finrank ℂ V := by
    have := W.finrank_quotient_of_mem_reflectingHyperplanes hH
    have := Submodule.finrank_quotient_add_finrank H; omega
  have hs₀_fix : (s₀.1 : V →ₗ[ℂ] V).fixedSubmodule = H := by
    have hle : H ≤ (s₀.1 : V →ₗ[ℂ] V).fixedSubmodule := s₀.2.2
    have hne_top : (s₀.1 : V →ₗ[ℂ] V).fixedSubmodule ≠ ⊤ := fun htop ↦ hs₀_ne1
      (LinearEquiv.ext fun x ↦ LinearMap.mem_fixedSubmodule_iff.mp (htop ▸ Submodule.mem_top))
    have := Submodule.finrank_lt hne_top; have := Submodule.finrank_mono hle
    exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  have hs₀_zpow : Subgroup.zpowers s₀.1 = W.hyperplaneStabilizer H := by
    have hzpow_ζ : Subgroup.zpowers ζ = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord_ζ, Complex.card_rootsOfUnity m])
    ext g; refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ (W.hyperplaneStabilizer H).zpow_mem s₀.2 k, fun hg ↦ ?_⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hzpow_ζ.symm ▸ Subgroup.mem_top (e ⟨g, hg⟩))
    have hsub : s₀ ^ k = ⟨g, hg⟩ := e.injective (by rw [map_zpow, e.apply_symm_apply, hk])
    exact ⟨k, by simpa using congr_arg Subtype.val hsub⟩
  have hs₀_det : LinearMap.det (s₀.1 : V →ₗ[ℂ] V) =
      ComplexReflectionGroup.primRootComplex (orderOf s₀.1) := by
    rw [hs₀_ord, ← coe_hyperplaneStabilizerDetMulEquiv_apply W hH s₀, e.apply_symm_apply]
    exact ComplexReflectionGroup.val_primRootUnits m
  refine ⟨s₀.1, ⟨⟨mem_reflections_iff.mpr ⟨s₀.2.1,
      (LinearEquiv.isReflection_iff_finrank_fixedSubmodule_add_one s₀.1).mpr
        ⟨hs₀_ne1, by rw [hs₀_fix]; exact hH_fin⟩⟩,
    orderOf_pos_iff.mp (by omega), by rw [hs₀_fix]; exact hs₀_zpow, hs₀_det⟩, hs₀_fix⟩, ?_⟩
  rintro s' ⟨hs', hfix'⟩
  have hs'_mem : s' ∈ W.hyperplaneStabilizer H := by
    rw [← hfix', ← hs'.zpowers_eq]; exact Subgroup.mem_zpowers s'
  have hs'_ord : orderOf s' = m := by rw [← Nat.card_zpowers, hs'.zpowers_eq, hfix']
  have hdet_eq : e ⟨s', hs'_mem⟩ = ζ := by
    ext; change (((e ⟨s', hs'_mem⟩ : rootsOfUnity m ℂ) : ℂˣ) : ℂ) =
      ComplexReflectionGroup.primRootComplex m
    rw [coe_hyperplaneStabilizerDetMulEquiv_apply, hs'.det_eq, hs'_ord]
  exact congr_arg Subtype.val (e.injective (hdet_eq.trans (e.apply_symm_apply ζ).symm))

/-- For every $H \in \mathcal{A}(W)$ of finite $W$ on finite-dimensional $V$, $W_H$ is cyclic. -/
theorem isCyclic_hyperplaneStabilizer {H : Submodule ℂ V} (hH : H ∈ W.reflectingHyperplanes) :
    IsCyclic (W.hyperplaneStabilizer H) := by
  obtain ⟨s, ⟨hs, hfix⟩, -⟩ :=
    W.existsUnique_isDistinguishedReflection_of_mem_reflectingHyperplanes hH
  have hzpow : Subgroup.zpowers s = W.hyperplaneStabilizer H := by rw [← hfix]; exact hs.zpowers_eq
  refine isCyclic_iff_exists_zpowers_eq_top.mpr ⟨⟨s, hzpow ▸ Subgroup.mem_zpowers s⟩, ?_⟩
  ext g; simp only [mem_top, iff_true]
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (by rw [hzpow]; exact g.2)
  exact ⟨k, Subtype.ext hk⟩
end FiniteDim
end FiniteStabilizer

section BraidedReflections
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] (W : Subgroup (V ≃ₗ[ℂ] V))
/-- Nonzero points $y_H + z y_\perp$ ($0 < \|z\| \le 1$) of a normal tubular disk lie in $X(W)$. -/
theorem mem_hyperplaneComplement_add_smul_of_tubular {s : V ≃ₗ[ℂ] V}
    (hs : s ∈ W.distinguishedReflections) {y_H y_perp : V}
    (hy_H : y_H ∈ (s : V →ₗ[ℂ] V).fixedSubmodule)
    (hy_perp : y_perp ∈ LinearMap.range (LinearMap.id - s.toLinearMap)) (hy_perp_ne : y_perp ≠ 0)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ H' ∈ W.reflectingHyperplanes,
      H' ≠ (s : V →ₗ[ℂ] V).fixedSubmodule → y_H + z • y_perp ∉ H')
    {z : ℂ} (hz_ne : z ≠ 0) (hz_le : ‖z‖ ≤ 1) : y_H + z • y_perp ∈ W.hyperplaneComplement := by
  intro H' hH' hmem
  by_cases hne : H' = (s : V →ₗ[ℂ] V).fixedSubmodule
  · subst hne
    have hzero : z • y_perp = 0 := Submodule.disjoint_def.mp
      hs.isCompl_fixedSubmodule_range.disjoint _
      (by simpa using (s : V →ₗ[ℂ] V).fixedSubmodule.sub_mem hmem hy_H)
      (Submodule.smul_mem _ z hy_perp)
    exact (smul_eq_zero.mp hzero).elim hz_ne hy_perp_ne
  · exact hdisk z hz_le H' hH' hne hmem

/-- Every point along the $1/\mathrm{ord}(s)$-turn meridian around $V^s$ lies in $X(W)$. -/
theorem mem_hyperplaneComplement_meridian {s : V ≃ₗ[ℂ] V}
    (hs : s ∈ W.distinguishedReflections) {y_H y_perp : V}
    (hy_H : y_H ∈ (s : V →ₗ[ℂ] V).fixedSubmodule)
    (hy_perp : y_perp ∈ LinearMap.range (LinearMap.id - s.toLinearMap)) (hy_perp_ne : y_perp ≠ 0)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ H' ∈ W.reflectingHyperplanes,
      H' ≠ (s : V →ₗ[ℂ] V).fixedSubmodule → y_H + z • y_perp ∉ H') (t : unitInterval) :
    y_H + Complex.exp (2 * Real.pi * Complex.I * (t : ℝ) / (orderOf s : ℂ)) • y_perp ∈
      W.hyperplaneComplement :=
  W.mem_hyperplaneComplement_add_smul_of_tubular hs hy_H hy_perp hy_perp_ne hdisk
    (Complex.exp_ne_zero _) (by
      rw [show 2 * Real.pi * Complex.I * ((t : ℝ) : ℂ) / (orderOf s : ℂ) =
        ((2 * Real.pi * (t : ℝ) / (orderOf s : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I])

/-- Projected $1/\mathrm{ord}(s)$-turn meridian loop in $X(W)/W$ around $V^s$. -/
noncomputable def meridianLoop {s : V ≃ₗ[ℂ] V} (hs : s ∈ W.distinguishedReflections)
    {y_H y_perp : V} (hy_H : y_H ∈ (s : V →ₗ[ℂ] V).fixedSubmodule)
    (hy_perp : y_perp ∈ LinearMap.range (LinearMap.id - s.toLinearMap)) (hy_perp_ne : y_perp ≠ 0)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ H' ∈ W.reflectingHyperplanes,
      H' ≠ (s : V →ₗ[ℂ] V).fixedSubmodule → y_H + z • y_perp ∉ H') :
    Path
      (W.orbitComplementMk ⟨y_H + y_perp, by
        simpa using W.mem_hyperplaneComplement_meridian hs hy_H hy_perp hy_perp_ne hdisk 0⟩)
      (W.orbitComplementMk ⟨y_H + y_perp, by
        simpa using W.mem_hyperplaneComplement_meridian hs hy_H hy_perp hy_perp_ne hdisk 0⟩) where
  toFun t := W.orbitComplementMk ⟨y_H +
      Complex.exp (2 * Real.pi * Complex.I * (t : ℝ) / (orderOf s : ℂ)) • y_perp,
    W.mem_hyperplaneComplement_meridian hs hy_H hy_perp hy_perp_ne hdisk t⟩
  continuous_toFun := W.continuous_orbitComplementMk.comp <| Continuous.subtype_mk
    (continuous_const.add <| (Complex.continuous_exp.comp
      ((continuous_const.mul
        (Complex.continuous_ofReal.comp continuous_subtype_val)).div_const _)).smul
      continuous_const) _
  source' := by congr 1; apply Subtype.ext; simp
  target' := by
    have hs' : W.IsDistinguishedReflection s := hs
    have hy_H' : s y_H = y_H := LinearMap.mem_fixedSubmodule_iff.mp hy_H
    have hexp : Complex.exp (2 * Real.pi * Complex.I * ((1 : unitInterval) : ℝ) / (orderOf s : ℂ)) =
        ComplexReflectionGroup.primRootComplex (orderOf s) := congr_arg Complex.exp (by simp)
    have hsmul : (⟨s, hs'.mem⟩ : W) • (⟨y_H + y_perp, by
        simpa using W.mem_hyperplaneComplement_meridian hs hy_H hy_perp hy_perp_ne hdisk 0⟩ :
          W.hyperplaneComplement) =
        ⟨y_H + Complex.exp (2 * Real.pi * Complex.I * ((1 : unitInterval) : ℝ) /
            (orderOf s : ℂ)) • y_perp,
          W.mem_hyperplaneComplement_meridian hs hy_H hy_perp hy_perp_ne hdisk 1⟩ := by
      apply Subtype.ext
      change s (y_H + y_perp) = y_H +
        Complex.exp (2 * Real.pi * Complex.I * ((1 : unitInterval) : ℝ) / (orderOf s : ℂ)) • y_perp
      rw [map_add, hy_H', hs'.apply_eq_primRootComplex_smul hy_perp, hexp]
    rw [← hsmul, orbitComplementMk_smul]

/-- Braided reflection predicate in $B(W, x_0)$ associated to $s \in \mathcal{R}^*(W)$. -/
def IsBraidedReflection (x₀ : W.hyperplaneComplement) (s : V ≃ₗ[ℂ] V)
    (σ : ComplexReflectionGroup.ComplexBraidGroup W x₀) : Prop :=
  ∃ (hs : s ∈ W.distinguishedReflections) (y_H y_perp : V)
    (hy_H : y_H ∈ (s : V →ₗ[ℂ] V).fixedSubmodule)
    (hy_perp : y_perp ∈ LinearMap.range (LinearMap.id - s.toLinearMap)) (hy_perp_ne : y_perp ≠ 0)
    (hdisk : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ H' ∈ W.reflectingHyperplanes,
      H' ≠ (s : V →ₗ[ℂ] V).fixedSubmodule → y_H + z • y_perp ∉ H')
    (γ : Path x₀ ⟨y_H + y_perp, by
      simpa using W.mem_hyperplaneComplement_meridian hs hy_H hy_perp hy_perp_ne hdisk 0⟩),
    σ = (ComplexReflectionGroup.complexBraidMulEquivOfPath γ).symm
      (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk (W.meridianLoop hs hy_H hy_perp hy_perp_ne hdisk)))

private lemma isBraidedReflection_of_path {W : Subgroup (V ≃ₗ[ℂ] V)}
    {x₀ x₁ : W.hyperplaneComplement} (p : Path x₀ x₁) {s : V ≃ₗ[ℂ] V}
    {σ : ComplexReflectionGroup.ComplexBraidGroup W x₀} (hσ : W.IsBraidedReflection x₀ s σ) :
    W.IsBraidedReflection x₁ s (ComplexReflectionGroup.complexBraidMulEquivOfPath p σ) := by
  rcases hσ with ⟨hs, y_H, y_perp, hy_H, hy_perp, hy_perp_ne, hdisk, γ, rfl⟩
  refine ⟨hs, y_H, y_perp, hy_H, hy_perp, hy_perp_ne, hdisk, p.symm.trans γ, ?_⟩
  apply (ComplexReflectionGroup.complexBraidMulEquivOfPath (p.symm.trans γ)).injective
  rw [MulEquiv.apply_symm_apply, ComplexReflectionGroup.complexBraidMulEquivOfPath_trans,
    MulEquiv.trans_apply, ← ComplexReflectionGroup.complexBraidMulEquivOfPath_symm,
    MulEquiv.symm_apply_apply, MulEquiv.apply_symm_apply]

/-- Basepoint-change maps braided reflections bijectively along paths in $X(W)$. -/
theorem isBraidedReflection_complexBraidMulEquivOfPath_iff {W : Subgroup (V ≃ₗ[ℂ] V)}
    {x₀ x₁ : W.hyperplaneComplement} (p : Path x₀ x₁) {s : V ≃ₗ[ℂ] V}
    {σ : ComplexReflectionGroup.ComplexBraidGroup W x₀} :
    W.IsBraidedReflection x₁ s (ComplexReflectionGroup.complexBraidMulEquivOfPath p σ) ↔
      W.IsBraidedReflection x₀ s σ :=
  ⟨fun h ↦ by
    simpa [← ComplexReflectionGroup.complexBraidMulEquivOfPath_symm] using
      isBraidedReflection_of_path p.symm h, isBraidedReflection_of_path p⟩

/-- For finite $W$, every $x_0 \in X(W)$ and $s \in \mathcal{R}^*(W)$ admit a braided reflection. -/
theorem exists_isBraidedReflection [Finite W] (x₀ : W.hyperplaneComplement) {s : V ≃ₗ[ℂ] V}
    (hs : s ∈ W.distinguishedReflections) :
    ∃ σ : ComplexReflectionGroup.ComplexBraidGroup W x₀, W.IsBraidedReflection x₀ s σ := by
  have hs' : W.IsDistinguishedReflection s := hs
  have : FiniteDimensional ℂ V := hs'.finiteDimensional
  set H := (s : V →ₗ[ℂ] V).fixedSubmodule; set L := LinearMap.range (LinearMap.id - s.toLinearMap)
  let others : Set (Submodule ℂ V) := {H' ∈ W.reflectingHyperplanes | H' ≠ H}
  have hothers_fin : others.Finite := W.finite_reflectingHyperplanes.subset fun _ h ↦ h.1
  have hproper : ∀ q ∈ (fun H' : Submodule ℂ V ↦ H'.comap H.subtype) '' others, q ≠ ⊤ := by
    rintro _ ⟨H', ⟨hH'W, hH'ne⟩, rfl⟩ htop
    have hle : H ≤ H' := fun x hx ↦ by
      have hx_top : (⟨x, hx⟩ : H) ∈ (⊤ : Submodule ℂ H) := Submodule.mem_top
      rwa [← htop, Submodule.mem_comap, Submodule.coe_subtype] at hx_top
    have hfin_H :=
      ((LinearEquiv.isReflection_iff_finrank_fixedSubmodule_add_one s).mp hs'.isReflection).2
    change Module.finrank ℂ H + 1 = Module.finrank ℂ V at hfin_H
    have hfin_H' : Module.finrank ℂ H' + 1 = Module.finrank ℂ V := by
      have := W.finrank_quotient_of_mem_reflectingHyperplanes hH'W
      have := Submodule.finrank_quotient_add_finrank H'; omega
    exact hH'ne (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
  obtain ⟨y_H_sub, hy_H_avoid⟩ := exists_notMem_biUnion_of_ne_top (hothers_fin.image _) hproper
  let y_H : V := y_H_sub.1; have hy_H : y_H ∈ H := y_H_sub.2
  have hopen : IsOpen (⋃ H' ∈ others, (H' : Set V))ᶜ :=
    (hothers_fin.isClosed_biUnion fun H' _ ↦ H'.isClosed_of_finiteDimensional).isOpen_compl
  have hy_notMem : y_H ∈ (⋃ H' ∈ others, (H' : Set V))ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_iUnion, SetLike.mem_coe, not_exists]
    exact fun H' hH' hmem ↦ hy_H_avoid (H'.comap H.subtype) ⟨H', hH', rfl⟩ hmem
  obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hopen y_H hy_notMem
  obtain ⟨u, hu_ne, -⟩ :=
    finrank_eq_one_iff'.mp ((LinearEquiv.isReflection_iff s).mp hs'.isReflection)
  have hu_val_ne : (u : V) ≠ 0 := fun h0 ↦ hu_ne (Subtype.ext h0)
  let r₀ : ℝ := ε / (2 * ‖(u : V)‖); have hr₀_pos : 0 < r₀ := by positivity
  let y_perp : V := (r₀ : ℂ) • (u : V)
  have hy_perp : y_perp ∈ L := Submodule.smul_mem L (r₀ : ℂ) u.2
  have hy_perp_ne : y_perp ≠ 0 := smul_ne_zero (Complex.ofReal_ne_zero.mpr hr₀_pos.ne') hu_val_ne
  have hy_perp_norm : ‖y_perp‖ < ε := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos]
    calc r₀ * ‖(u : V)‖ = ε / 2 := by
           dsimp only [r₀]; field_simp [(norm_pos_iff.mpr hu_val_ne).ne']
      _ < ε := half_lt_self hε_pos
  have hdisk : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ H' ∈ W.reflectingHyperplanes,
      H' ≠ H → y_H + z • y_perp ∉ H' := fun z hz H' hH' hne hmem ↦ by
    refine hball ?_ (Set.mem_biUnion ⟨hH', hne⟩ hmem)
    rw [Metric.mem_ball, dist_self_add_left, norm_smul]
    exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans_lt (by simpa using hy_perp_norm)
  let γ := PathConnectedSpace.somePath x₀ ⟨y_H + y_perp, by
    simpa using W.mem_hyperplaneComplement_meridian hs hy_H hy_perp hy_perp_ne hdisk 0⟩
  exact ⟨_, hs, y_H, y_perp, hy_H, hy_perp, hy_perp_ne, hdisk, γ, rfl⟩
end BraidedReflections
end Subgroup

/-! ### 3. Broué–Malle–Rouquier Generic Ring and Hecke Algebra -/

namespace ComplexReflectionGroup
section BMRGenericRingAndHeckeAlgebra
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
/-- $W$-conjugacy equivalence relation on $\mathcal{R}^*(W)$. -/
def distinguishedConjSetoid (W : Subgroup (V ≃ₗ[ℂ] V)) : Setoid W.distinguishedReflections where
  r s s' := ∃ w ∈ W, w * s.1 * w⁻¹ = s'.1
  iseqv := { refl := fun _ ↦ ⟨1, W.one_mem, by simp⟩
             symm := fun ⟨w, hw, h⟩ ↦ ⟨w⁻¹, W.inv_mem hw, by rw [← h]; group⟩
             trans := fun ⟨w₁, hw₁, h₁⟩ ⟨w₂, hw₂, h₂⟩ ↦
               ⟨w₂ * w₁, W.mul_mem hw₂ hw₁, by rw [← h₂, ← h₁]; group⟩ }

/-- Quotient $\mathcal{C}^*(W) = \mathcal{R}^*(W) / {\sim_W}$ of distinguished reflections. -/
def DistinguishedConjClass (W : Subgroup (V ≃ₗ[ℂ] V)) : Type _ :=
  Quotient (distinguishedConjSetoid W)

/-- Quotient constructor $\mathcal{R}^*(W) \to \mathcal{C}^*(W)$. -/
def DistinguishedConjClass.mk {W : Subgroup (V ≃ₗ[ℂ] V)} (s : W.distinguishedReflections) :
    DistinguishedConjClass W := Quotient.mk (distinguishedConjSetoid W) s

/-- Common multiplicative order $o(c)$ of $c = [s] \in \mathcal{C}^*(W)$. -/
noncomputable def DistinguishedConjClass.order {W : Subgroup (V ≃ₗ[ℂ] V)} :
    DistinguishedConjClass W → ℕ :=
  Quotient.lift (fun s : W.distinguishedReflections ↦ orderOf s.1)
    fun s _ ⟨w, _, h⟩ ↦ by rw [← h]; exact ((MulAut.conj w).orderOf_eq s.1).symm

@[simp, grind =] theorem DistinguishedConjClass.order_mk {W : Subgroup (V ≃ₗ[ℂ] V)}
    (s : W.distinguishedReflections) : (DistinguishedConjClass.mk s).order = orderOf s.1 := rfl

/-- Every $c \in \mathcal{C}^*(W)$ satisfies $2 \le o(c)$. -/
theorem DistinguishedConjClass.two_le_order {W : Subgroup (V ≃ₗ[ℂ] V)}
    (c : DistinguishedConjClass W) : 2 ≤ c.order :=
  Quotient.inductionOn c fun s ↦ s.2.two_le_orderOf

private lemma sigma_order_mk_eq {W : Subgroup (V ≃ₗ[ℂ] V)} {c₁ c₂ : DistinguishedConjClass W}
    (hc : c₁ = c₂) {j : ℕ} (hj₁ : j < c₁.order) (hj₂ : j < c₂.order) :
    (⟨c₁, ⟨j, hj₁⟩⟩ : Σ c : DistinguishedConjClass W, Fin c.order) = ⟨c₂, ⟨j, hj₂⟩⟩ := by
  subst hc; rfl

/-- Multiplicative submonoid generated by $\{a_{c, 0}\}_{c \in \mathcal{C}^*(W)}$. -/
noncomputable def bmrZeroSubmonoid (W : Subgroup (V ≃ₗ[ℂ] V)) :
    Submonoid (MvPolynomial (Σ c : DistinguishedConjClass W, Fin c.order) ℤ) :=
  Submonoid.closure {MvPolynomial.X ⟨c, ⟨0, Nat.lt_of_lt_of_le (by decide) c.two_le_order⟩⟩ |
    c : DistinguishedConjClass W}

private lemma zero_notMem_bmrZeroSubmonoid (W : Subgroup (V ≃ₗ[ℂ] V)) :
    (0 : MvPolynomial (Σ c : DistinguishedConjClass W, Fin c.order) ℤ) ∉ bmrZeroSubmonoid W := by
  suffices hne : ∀ p ∈ bmrZeroSubmonoid W, p ≠ 0 from fun h0 ↦ hne 0 h0 rfl
  intro p hp; induction hp using Submonoid.closure_induction with
  | mem _ hx => rcases hx with ⟨_, rfl⟩; exact MvPolynomial.X_ne_zero _
  | one => exact one_ne_zero
  | mul _ _ _ _ ihx ihy => exact mul_ne_zero ihx ihy

/-- The Broué–Malle–Rouquier generic Laurent-polynomial parameter ring $R(W)$. -/
noncomputable def BMRGenericRing (W : Subgroup (V ≃ₗ[ℂ] V)) : Type _ :=
  Localization (bmrZeroSubmonoid W)

/-- Commutative ring structure on `BMRGenericRing W`. -/
noncomputable instance instCommRingBMRGenericRing (W : Subgroup (V ≃ₗ[ℂ] V)) :
    CommRing (BMRGenericRing W) := inferInstanceAs (CommRing (Localization (bmrZeroSubmonoid W)))

/-- Inhabited instance on `BMRGenericRing W`. -/
noncomputable instance instInhabitedBMRGenericRing (W : Subgroup (V ≃ₗ[ℂ] V)) :
    Inhabited (BMRGenericRing W) := ⟨0⟩

/-- Polynomial algebra structure on `BMRGenericRing W`. -/
noncomputable instance instAlgebraMvPolynomialBMRGenericRing (W : Subgroup (V ≃ₗ[ℂ] V)) :
    Algebra (MvPolynomial (Σ c : DistinguishedConjClass W, Fin c.order) ℤ) (BMRGenericRing W) :=
  inferInstanceAs (Algebra (MvPolynomial (Σ c : DistinguishedConjClass W, Fin c.order) ℤ)
    (Localization (bmrZeroSubmonoid W)))

/-- Localization structure of `BMRGenericRing W` at `bmrZeroSubmonoid W`. -/
instance instIsLocalizationBMRGenericRing (W : Subgroup (V ≃ₗ[ℂ] V)) :
    IsLocalization (bmrZeroSubmonoid W) (BMRGenericRing W) :=
  inferInstanceAs (IsLocalization (bmrZeroSubmonoid W) (Localization (bmrZeroSubmonoid W)))

/-- `BMRGenericRing W` is nontrivial for every $W \le \mathrm{GL}_{\mathbb{C}}(V)$. -/
instance instNontrivialBMRGenericRing (W : Subgroup (V ≃ₗ[ℂ] V)) :
    Nontrivial (BMRGenericRing W) := by
  refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
  have heq : algebraMap (MvPolynomial (Σ c : DistinguishedConjClass W, Fin c.order) ℤ)
      (BMRGenericRing W) 0 =
      algebraMap (MvPolynomial (Σ c : DistinguishedConjClass W, Fin c.order) ℤ)
      (BMRGenericRing W) 1 := by rw [map_zero, map_one]; exact h01
  obtain ⟨m, hm⟩ := (IsLocalization.eq_iff_exists (bmrZeroSubmonoid W) (BMRGenericRing W)).mp heq
  rw [mul_zero, mul_one] at hm; exact zero_notMem_bmrZeroSubmonoid W (hm ▸ m.2)

/-- `BMRGenericRing W` is an integral domain for every $W \le \mathrm{GL}_{\mathbb{C}}(V)$. -/
instance instIsDomainBMRGenericRing (W : Subgroup (V ≃ₗ[ℂ] V)) : IsDomain (BMRGenericRing W) :=
  let _ : NoZeroDivisors (BMRGenericRing W) :=
    IsLocalization.noZeroDivisors (S := BMRGenericRing W) (bmrZeroSubmonoid W)
  NoZeroDivisors.to_isDomain (BMRGenericRing W)

/-- Generic parameter $a_{s, i} \in R(W)$ for $s \in \mathcal{R}^*(W)$ and $i < \mathrm{ord}(s)$. -/
noncomputable def bmrParam (W : Subgroup (V ≃ₗ[ℂ] V)) (s : W.distinguishedReflections)
    (i : Fin (orderOf s.1)) : BMRGenericRing W :=
  algebraMap (MvPolynomial (Σ c : DistinguishedConjClass W, Fin c.order) ℤ) (BMRGenericRing W)
    (MvPolynomial.X ⟨DistinguishedConjClass.mk s, i⟩)

/-- $W$-conjugate distinguished reflections share equal parameters $a_{s, i} = a_{s', i}$. -/
theorem bmrParam_conj {W : Subgroup (V ≃ₗ[ℂ] V)} {s s' : W.distinguishedReflections}
    {w : V ≃ₗ[ℂ] V} (hw : w ∈ W) (hconj : w * s.1 * w⁻¹ = s'.1) {j : ℕ}
    (hj : j < orderOf s.1) (hj' : j < orderOf s'.1) :
    bmrParam W s ⟨j, hj⟩ = bmrParam W s' ⟨j, hj'⟩ :=
  congr_arg
    (algebraMap (MvPolynomial (Σ c : DistinguishedConjClass W, Fin c.order) ℤ) (BMRGenericRing W))
    (congr_arg MvPolynomial.X (sigma_order_mk_eq (Quotient.sound ⟨w, hw, hconj⟩) hj hj'))

/-- For every $s \in \mathcal{R}^*(W)$, $a_{s, 0}$ is invertible in `BMRGenericRing W`. -/
theorem isUnit_bmrParam_zero (W : Subgroup (V ≃ₗ[ℂ] V)) (s : W.distinguishedReflections) :
    IsUnit (bmrParam W s ⟨0, Nat.lt_of_lt_of_le (by decide) s.2.two_le_orderOf⟩) := by
  let x₀ : bmrZeroSubmonoid W := ⟨MvPolynomial.X ⟨DistinguishedConjClass.mk s,
    ⟨0, Nat.lt_of_lt_of_le (by decide) s.2.two_le_orderOf⟩⟩,
    Submonoid.subset_closure ⟨DistinguishedConjClass.mk s, rfl⟩⟩
  exact IsLocalization.map_units (BMRGenericRing W) x₀

/-- Defining deformed order relations of $\mathcal{H}(W, x_0)$ on $R(W)[B(W, x_0)]$. -/
inductive BMRHeckeRel (W : Subgroup (V ≃ₗ[ℂ] V)) (x₀ : W.hyperplaneComplement) :
    MonoidAlgebra (BMRGenericRing W) (ComplexBraidGroup W x₀) →
      MonoidAlgebra (BMRGenericRing W) (ComplexBraidGroup W x₀) → Prop
  | order_rel (s : W.distinguishedReflections) (σ : ComplexBraidGroup W x₀)
      (hσ : W.IsBraidedReflection x₀ s.1 σ) :
      BMRHeckeRel W x₀
        (MonoidAlgebra.of (BMRGenericRing W) (ComplexBraidGroup W x₀) σ ^ orderOf s.1)
        (∑ i : Fin (orderOf s.1),
          algebraMap (BMRGenericRing W)
            (MonoidAlgebra (BMRGenericRing W) (ComplexBraidGroup W x₀)) (bmrParam W s i) *
            MonoidAlgebra.of (BMRGenericRing W) (ComplexBraidGroup W x₀) σ ^ (i : ℕ))

/-- The Broué–Malle–Rouquier generic Hecke algebra $\mathcal{H}(W, x_0)$ based at $x_0 \in X(W)$. -/
noncomputable def BMRHeckeAlgebra (W : Subgroup (V ≃ₗ[ℂ] V)) (x₀ : W.hyperplaneComplement) :
    Type _ := RingQuot (BMRHeckeRel W x₀)

namespace BMRHeckeAlgebra
section InstancesAndPresentation
variable {W : Subgroup (V ≃ₗ[ℂ] V)} {x₀ : W.hyperplaneComplement}
/-- Ring structure on `BMRHeckeAlgebra W x₀`. -/
noncomputable instance instRing : Ring (BMRHeckeAlgebra W x₀) :=
  inferInstanceAs (Ring (RingQuot (BMRHeckeRel W x₀)))

/-- Inhabited instance on `BMRHeckeAlgebra W x₀`. -/
noncomputable instance instInhabited : Inhabited (BMRHeckeAlgebra W x₀) :=
  inferInstanceAs (Inhabited (RingQuot (BMRHeckeRel W x₀)))

/-- Algebra structure on `BMRHeckeAlgebra W x₀` over any commutative semiring under $R(W)$. -/
noncomputable instance (priority := 900) instAlgebra' {S : Type*} [CommSemiring S]
    [Algebra S (BMRGenericRing W)] : Algebra S (BMRHeckeAlgebra W x₀) :=
  inferInstanceAs (Algebra S (RingQuot (BMRHeckeRel W x₀)))

/-- Canonical `BMRGenericRing W`-algebra structure on `BMRHeckeAlgebra W x₀`. -/
noncomputable instance instAlgebra : Algebra (BMRGenericRing W) (BMRHeckeAlgebra W x₀) :=
  inferInstance

/-- Scalar tower compatibility for `BMRHeckeAlgebra W x₀`. -/
instance instIsScalarTower {S T : Type*} [CommSemiring S] [CommSemiring T] [SMul S T]
    [Algebra S (BMRGenericRing W)] [Algebra T (BMRGenericRing W)]
    [IsScalarTower S T (BMRGenericRing W)] : IsScalarTower S T (BMRHeckeAlgebra W x₀) :=
  inferInstanceAs (IsScalarTower S T (RingQuot (BMRHeckeRel W x₀)))

/-- Commuting scalar actions on `BMRHeckeAlgebra W x₀`. -/
instance instSMulCommClass {S T : Type*} [CommSemiring S] [CommSemiring T]
    [Algebra S (BMRGenericRing W)] [Algebra T (BMRGenericRing W)] :
    SMulCommClass S T (BMRHeckeAlgebra W x₀) :=
  inferInstanceAs (SMulCommClass S T (RingQuot (BMRHeckeRel W x₀)))

variable (W x₀) in
/-- Canonical quotient $R(W)$-algebra homomorphism $R(W)[B(W, x_0)] \to \mathcal{H}(W, x_0)$. -/
noncomputable def mkAlgHom :
    MonoidAlgebra (BMRGenericRing W) (ComplexBraidGroup W x₀) →ₐ[BMRGenericRing W]
      BMRHeckeAlgebra W x₀ := RingQuot.mkAlgHom (BMRGenericRing W) (BMRHeckeRel W x₀)

variable (W x₀) in
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom W x₀) :=
  RingQuot.mkAlgHom_surjective (BMRGenericRing W) (BMRHeckeRel W x₀)

theorem mkAlgHom_rel {x y : MonoidAlgebra (BMRGenericRing W) (ComplexBraidGroup W x₀)}
    (h : BMRHeckeRel W x₀ x y) : mkAlgHom W x₀ x = mkAlgHom W x₀ y :=
  RingQuot.mkAlgHom_rel (BMRGenericRing W) h

variable (W x₀) in
/-- Canonical multiplicative homomorphism $B(W, x_0) \to^* \mathcal{H}(W, x_0)$. -/
noncomputable def ofBraid : ComplexBraidGroup W x₀ →* BMRHeckeAlgebra W x₀ :=
  (mkAlgHom W x₀).toMonoidHom.comp (MonoidAlgebra.of (BMRGenericRing W) (ComplexBraidGroup W x₀))

variable (W x₀) in
@[simp, grind =] theorem mkAlgHom_of (σ : ComplexBraidGroup W x₀) :
    mkAlgHom W x₀ (MonoidAlgebra.of (BMRGenericRing W) (ComplexBraidGroup W x₀) σ) =
      ofBraid W x₀ σ := rfl

/-- Deformed order relation in `BMRHeckeAlgebra W x₀` for any braided reflection $\sigma$. -/
theorem ofBraid_pow_orderOf (s : W.distinguishedReflections) {σ : ComplexBraidGroup W x₀}
    (hσ : W.IsBraidedReflection x₀ s.1 σ) :
    ofBraid W x₀ σ ^ orderOf s.1 = ∑ i : Fin (orderOf s.1),
      algebraMap (BMRGenericRing W) (BMRHeckeAlgebra W x₀) (bmrParam W s i) *
        ofBraid W x₀ σ ^ (i : ℕ) := by
  simpa only [map_pow, map_sum, map_mul, AlgHom.commutes, mkAlgHom_of] using
    mkAlgHom_rel (BMRHeckeRel.order_rel s σ hσ)

/-- Universal property of `BMRHeckeAlgebra W x₀` out of $B(W, x_0)$. -/
noncomputable def lift {A : Type*} [Semiring A] [Algebra (BMRGenericRing W) A]
    (f : ComplexBraidGroup W x₀ →* A)
    (hrel : ∀ (s : W.distinguishedReflections) (σ : ComplexBraidGroup W x₀),
      W.IsBraidedReflection x₀ s.1 σ → f σ ^ orderOf s.1 = ∑ i : Fin (orderOf s.1),
        algebraMap (BMRGenericRing W) A (bmrParam W s i) * f σ ^ (i : ℕ)) :
    BMRHeckeAlgebra W x₀ →ₐ[BMRGenericRing W] A :=
  RingQuot.liftAlgHom (BMRGenericRing W)
    ⟨MonoidAlgebra.lift (BMRGenericRing W) A (ComplexBraidGroup W x₀) f, by
      rintro _ _ ⟨s, σ, hσ⟩
      simpa only [map_pow, map_sum, map_mul, AlgHom.commutes, MonoidAlgebra.lift_of] using
        hrel s σ hσ⟩

@[simp, grind =] theorem lift_ofBraid {A : Type*} [Semiring A] [Algebra (BMRGenericRing W) A]
    (f : ComplexBraidGroup W x₀ →* A)
    (hrel : ∀ (s : W.distinguishedReflections) (σ : ComplexBraidGroup W x₀),
      W.IsBraidedReflection x₀ s.1 σ → f σ ^ orderOf s.1 = ∑ i : Fin (orderOf s.1),
        algebraMap (BMRGenericRing W) A (bmrParam W s i) * f σ ^ (i : ℕ))
    (σ : ComplexBraidGroup W x₀) : lift f hrel (ofBraid W x₀ σ) = f σ :=
  (RingQuot.liftAlgHom_mkAlgHom_apply (BMRGenericRing W) _ _ _).trans (MonoidAlgebra.lift_of f σ)

/-- $R(W)$-algebra homomorphisms out of `BMRHeckeAlgebra W x₀` are determined on `ofBraid W x₀`. -/
@[ext high] theorem hom_ext {A : Type*} [Semiring A] [Algebra (BMRGenericRing W) A]
    {F G : BMRHeckeAlgebra W x₀ →ₐ[BMRGenericRing W] A}
    (h : ∀ σ : ComplexBraidGroup W x₀, F (ofBraid W x₀ σ) = G (ofBraid W x₀ σ)) : F = G :=
  RingQuot.ringQuot_ext' (BMRGenericRing W) F G <|
    (MonoidAlgebra.lift (BMRGenericRing W) A (ComplexBraidGroup W x₀)).symm.injective
      (MonoidHom.ext h)
end InstancesAndPresentation
end BMRHeckeAlgebra

/-- Basepoint-change $R(W)$-algebra isomorphism along $p : x_0 \leadsto x_1$ in $X(W)$. -/
noncomputable def bmrHeckeAlgEquivOfPath {W : Subgroup (V ≃ₗ[ℂ] V)}
    {x₀ x₁ : W.hyperplaneComplement} (p : Path x₀ x₁) :
    BMRHeckeAlgebra W x₀ ≃ₐ[BMRGenericRing W] BMRHeckeAlgebra W x₁ :=
  let fwd {a b : W.hyperplaneComplement} (q : Path a b) :
      BMRHeckeAlgebra W a →ₐ[BMRGenericRing W] BMRHeckeAlgebra W b :=
    BMRHeckeAlgebra.lift ((BMRHeckeAlgebra.ofBraid W b).comp
        (complexBraidMulEquivOfPath q).toMonoidHom)
      fun s σ hσ ↦ BMRHeckeAlgebra.ofBraid_pow_orderOf (σ := complexBraidMulEquivOfPath q σ) s
        ((W.isBraidedReflection_complexBraidMulEquivOfPath_iff q).mpr hσ)
  AlgEquiv.ofAlgHom (fwd p) (fwd p.symm)
    (by ext σ; simp [fwd, ← complexBraidMulEquivOfPath_symm])
    (by ext σ; simp [fwd, ← complexBraidMulEquivOfPath_symm])

@[simp] theorem bmrHeckeAlgEquivOfPath_ofBraid {W : Subgroup (V ≃ₗ[ℂ] V)}
    {x₀ x₁ : W.hyperplaneComplement} (p : Path x₀ x₁) (σ : ComplexBraidGroup W x₀) :
    bmrHeckeAlgEquivOfPath p (BMRHeckeAlgebra.ofBraid W x₀ σ) =
      BMRHeckeAlgebra.ofBraid W x₁ (complexBraidMulEquivOfPath p σ) :=
  BMRHeckeAlgebra.lift_ofBraid _ _ σ

/-- Basepoint-change $R(W)$-algebra isomorphism for finite $W \le \mathrm{GL}_{\mathbb{C}}(V)$. -/
noncomputable def bmrHeckeAlgEquiv (W : Subgroup (V ≃ₗ[ℂ] V)) [Finite W]
    (x₀ x₁ : W.hyperplaneComplement) :
    BMRHeckeAlgebra W x₀ ≃ₐ[BMRGenericRing W] BMRHeckeAlgebra W x₁ :=
  bmrHeckeAlgEquivOfPath (PathConnectedSpace.somePath x₀ x₁)
end BMRGenericRingAndHeckeAlgebra

/-! ### 4. Imprimitive Order Formula, Empty-Arrangement Contractibility, Base Case & Sharpness -/

section ImprimitiveCardinality
/-- For $1 \le m$ and any $n \in \mathbb{N}$, $|G(m, 1, n)| = m^n n!$. -/
theorem natCard_imprimitiveGroupG1_complex {m n : ℕ} (hm : 1 ≤ m) :
    Nat.card (imprimitiveGroupG1 ℂ (Fin n) m) = m ^ n * n.factorial := by
  have : NeZero m := ⟨by omega⟩
  let eProd : ((Fin n → rootsOfUnity m ℂ) ⋊[monomialWreathMulAut (R := ℂ) (ι := Fin n) m]
      Equiv.Perm (Fin n)) ≃ (Fin n → rootsOfUnity m ℂ) × Equiv.Perm (Fin n) :=
    ⟨fun x ↦ (x.left, x.right), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr (monomialSemidirectMulEquiv (R := ℂ) (ι := Fin n) m).symm.toEquiv,
    Nat.card_congr eProd, Nat.card_prod, Nat.card_fun, Complex.card_rootsOfUnity m,
    Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin,
    Nat.card_eq_fintype_card (α := Equiv.Perm (Fin n)), Fintype.card_perm, Fintype.card_fin]

/-- For $1 \le d$, $1 \le e$, and $1 \le n$, $|G(de, e, n)| = d^n e^{n-1} n!$. -/
theorem natCard_imprimitiveGroupG_complex {d e n : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (hn : 1 ≤ n) :
    Nat.card (imprimitiveGroupG ℂ (Fin n) d e) = d ^ n * e ^ (n - 1) * n.factorial := by
  have hde : 1 ≤ d * e := Nat.mul_pos hd he
  have : NeZero e := ⟨by omega⟩; have : NeZero (d * e) := ⟨by omega⟩
  set G1 := imprimitiveGroupG1 ℂ (Fin n) (d * e)
  set K := (imprimitiveGroupG ℂ (Fin n) d e).subgroupOf G1
  let χ : G1 →* ℂˣ := (powMonoidHom d).comp (imprimitiveDiagDetChar (R := ℂ) (ι := Fin n) (d * e))
  have hcard_K : Nat.card K = Nat.card (imprimitiveGroupG ℂ (Fin n) d e) :=
    Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (imprimitiveGroupG_le_imprimitiveGroupG1 d e)).toEquiv
  have hrange_le : χ.range ≤ rootsOfUnity e ℂ := by
    rintro _ ⟨⟨g, hg⟩, rfl⟩; rcases mem_imprimitiveGroupG1_iff.mp hg with ⟨u, _, rfl⟩
    rw [mem_rootsOfUnity]; change ((imprimitiveDiagDetChar (d * e) ⟨_, hg⟩) ^ d) ^ e = 1
    rw [imprimitiveDiagDetChar_monomialLinearEquiv, ← pow_mul, ← Finset.prod_pow]
    exact Finset.prod_eq_one fun i _ ↦ (mem_rootsOfUnity (d * e) (u i : ℂˣ)).mp (u i).2
  have hprim_de := isPrimitiveRoot_primRootUnits (m := d * e) (by omega)
  let ζ_de : ℂˣ := primRootUnits (d * e); let i₀ : Fin n := ⟨0, hn⟩
  let u₀ : Fin n → rootsOfUnity (d * e) ℂ :=
    Pi.mulSingle i₀ ⟨ζ_de, (mem_rootsOfUnity (d * e) ζ_de).mpr hprim_de.pow_eq_one⟩
  have hζ_mem : ζ_de ^ d ∈ χ.range := by
    refine ⟨⟨_, mem_imprimitiveGroupG1_iff.mpr ⟨u₀, 1, rfl⟩⟩, ?_⟩
    change (imprimitiveDiagDetChar (d * e) ⟨_, _⟩) ^ d = ζ_de ^ d
    rw [imprimitiveDiagDetChar_monomialLinearEquiv]; congr 1
    rw [Finset.prod_eq_single i₀]
    · simp [u₀]
    · intro j _ hj; simp [show u₀ j = 1 from Pi.mulSingle_eq_of_ne hj _]
    · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
  have : Finite (rootsOfUnity e ℂ) :=
    Nat.finite_of_card_ne_zero (by rw [Complex.card_rootsOfUnity e]; omega)
  have : Finite χ.range :=
    Finite.of_injective (Subgroup.inclusion hrange_le) (Subgroup.inclusion_injective _)
  have hcard_range : Nat.card χ.range = e := le_antisymm
    (by rw [← Complex.card_rootsOfUnity e]; exact Subgroup.card_le_of_le hrange_le)
    (by rw [(hprim_de.pow hde rfl).eq_orderOf, ← Nat.card_zpowers]
        exact Subgroup.card_le_of_le (Subgroup.zpowers_le.mpr hζ_mem))
  have hK_ker : K = χ.ker := imprimitiveGroupG_eq_ker_pow_imprimitiveDiagDetChar d e
  have hlagrange := Subgroup.card_mul_index K
  rw [hcard_K, Subgroup.index, hK_ker,
    Nat.card_congr (QuotientGroup.quotientKerEquivRange χ).toEquiv,
    hcard_range, natCard_imprimitiveGroupG1_complex hde] at hlagrange
  have hpow : (d * e) ^ n * n.factorial = (d ^ n * e ^ (n - 1) * n.factorial) * e := by
    rw [mul_pow, show e ^ n = e ^ (n - 1) * e by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]]; ring
  exact Nat.eq_of_mul_eq_mul_right he (hlagrange.trans hpow)
end ImprimitiveCardinality
end ComplexReflectionGroup

namespace Subgroup
section EmptyArrangementContractible
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
/-- When $\mathcal{A}(W) = \emptyset$, $\mathcal{R}^*(W) = \emptyset$. -/
theorem distinguishedReflections_eq_empty_of_reflectingHyperplanes_eq_empty
    {W : Subgroup (V ≃ₗ[ℂ] V)} (h : W.reflectingHyperplanes = ∅) :
    W.distinguishedReflections = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦
    Set.eq_empty_iff_forall_notMem.mp h (s : V →ₗ[ℂ] V).fixedSubmodule ⟨s, hs.1, rfl⟩

/-- When $\mathcal{A}(W) = \emptyset$ and $W$ acts continuously on $X(W)$, $X(W)/W$ is
contractible. -/
theorem contractibleSpace_orbitComplement_of_continuousConstSMul {W : Subgroup (V ≃ₗ[ℂ] V)}
    [ContinuousConstSMul W W.hyperplaneComplement] (hA : W.reflectingHyperplanes = ∅) :
    ContractibleSpace W.orbitComplement := by
  have hmem : ∀ v : V, v ∈ W.hyperplaneComplement := fun v ↦ by simp [hA]
  let H : unitInterval × W.orbitComplement → W.orbitComplement := fun p ↦
    Quotient.liftOn p.2 (fun x ↦ W.orbitComplementMk ⟨((1 : ℝ) - (p.1 : ℝ)) • x.1, hmem _⟩)
      fun a b ⟨w, hw⟩ ↦ Quotient.sound ⟨w, Subtype.ext <| by
        change w.1.toLinearMap (((1 : ℝ) - (p.1 : ℝ)) • b.1) = ((1 : ℝ) - (p.1 : ℝ)) • a.1
        rw [← congr_arg Subtype.val hw, w.1.toLinearMap.map_smul_of_tower]; rfl⟩
  have hq : IsOpenQuotientMap (Prod.map (id : unitInterval → unitInterval) W.orbitComplementMk) :=
    ⟨Function.surjective_id.prodMap Quotient.mk_surjective,
      continuous_id.prodMap W.continuous_orbitComplementMk,
      IsOpenMap.id.prodMap W.isOpenQuotientMap_orbitComplementMk.isOpenMap⟩
  have hH_cont : Continuous H := hq.continuous_comp_iff.mp <|
    W.continuous_orbitComplementMk.comp <| Continuous.subtype_mk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd))) _
  refine (contractible_iff_id_nullhomotopic W.orbitComplement).mpr
    ⟨W.orbitComplementMk ⟨0, hmem 0⟩, ⟨{
      toContinuousMap := ⟨H, hH_cont⟩
      map_zero_left := fun q ↦ Quotient.inductionOn q fun x ↦ by
        change W.orbitComplementMk ⟨((1 : ℝ) - 0) • x.1, hmem _⟩ = W.orbitComplementMk x
        congr 1; apply Subtype.ext; simp
      map_one_left := fun q ↦ Quotient.inductionOn q fun x ↦ by
        change W.orbitComplementMk ⟨((1 : ℝ) - 1) • x.1, hmem _⟩ = W.orbitComplementMk ⟨0, hmem 0⟩
        congr 1; apply Subtype.ext; simp }⟩⟩

/-- On finite-dimensional $V$, if $\mathcal{A}(W) = \emptyset$, then $X(W)/W$ is contractible. -/
theorem contractibleSpace_orbitComplement_of_reflectingHyperplanes_eq_empty
    [FiniteDimensional ℂ V] {W : Subgroup (V ≃ₗ[ℂ] V)} (hA : W.reflectingHyperplanes = ∅) :
    ContractibleSpace W.orbitComplement :=
  contractibleSpace_orbitComplement_of_continuousConstSMul hA

/-- For $\bot \le \mathrm{GL}_{\mathbb{C}}(V)$, $X(\bot)/\bot$ is contractible. -/
instance instContractibleSpaceOrbitComplementBot :
    ContractibleSpace (⊥ : Subgroup (V ≃ₗ[ℂ] V)).orbitComplement :=
  contractibleSpace_orbitComplement_of_continuousConstSMul reflectingHyperplanes_bot
end EmptyArrangementContractible
end Subgroup

namespace ComplexReflectionGroup
section EmptyArrangementBaseAndSharpness
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
/-- When $\mathcal{A}(W) = \emptyset$, $R(W) \simeq_{+\ast} \mathbb{Z}$. -/
noncomputable def bmrGenericRingEquivIntOfReflectingHyperplanesEqEmpty
    {W : Subgroup (V ≃ₗ[ℂ] V)} (hA : W.reflectingHyperplanes = ∅) :
    BMRGenericRing W ≃+* ℤ := by
  have hempty := Subgroup.distinguishedReflections_eq_empty_of_reflectingHyperplanes_eq_empty hA
  have : IsEmpty W.distinguishedReflections :=
    ⟨fun s ↦ Set.eq_empty_iff_forall_notMem.mp hempty s.1 s.2⟩
  have : IsEmpty (DistinguishedConjClass W) := ⟨fun c ↦ Quotient.inductionOn c isEmptyElim⟩
  have : IsEmpty (Σ c : DistinguishedConjClass W, Fin c.order) := ⟨fun p ↦ isEmptyElim p.1⟩
  let g := (MvPolynomial.isEmptyAlgEquiv ℤ (Σ c : DistinguishedConjClass W, Fin c.order)).toRingHom
  have hg_units : ∀ y : bmrZeroSubmonoid W, IsUnit (g y.1) := by
    rintro ⟨y, hy⟩
    have hy1 : y = 1 := by
      induction hy using Submonoid.closure_induction with
      | mem _ hx => rcases hx with ⟨c, -⟩; exact isEmptyElim c
      | one => rfl
      | mul _ _ _ _ ih₁ ih₂ => rw [ih₁, ih₂, mul_one]
    change IsUnit (g y); rw [hy1, map_one]; exact isUnit_one
  exact RingEquiv.ofRingHom
    (IsLocalization.lift (M := bmrZeroSubmonoid W) (S := BMRGenericRing W) hg_units)
    (Int.castRingHom (BMRGenericRing W)) (RingHom.ext_int _ _) <| by
      apply IsLocalization.ringHom_ext (bmrZeroSubmonoid W)
      exact MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i ↦ isEmptyElim i

/-- When $\mathcal{A}(W) = \emptyset$ and $B(W, x_0)$ is subsingleton,
$\mathcal{H}(W, x_0) \simeq_{\mathrm{Alg}_{R(W)}} R(W)$. -/
noncomputable def bmrHeckeAlgEquivGenericRing {W : Subgroup (V ≃ₗ[ℂ] V)}
    (hA : W.reflectingHyperplanes = ∅) (x₀ : W.hyperplaneComplement)
    [Subsingleton (ComplexBraidGroup W x₀)] :
    BMRHeckeAlgebra W x₀ ≃ₐ[BMRGenericRing W] BMRGenericRing W := by
  have hempty := Subgroup.distinguishedReflections_eq_empty_of_reflectingHyperplanes_eq_empty hA
  refine (AlgEquiv.ofAlgHom
    (BMRHeckeAlgebra.lift (MonoidAlgebra.of (BMRGenericRing W) (ComplexBraidGroup W x₀))
      fun s _ _ ↦ False.elim (Set.eq_empty_iff_forall_notMem.mp hempty s.1 s.2))
    (BMRHeckeAlgebra.mkAlgHom W x₀)
    (by refine (MonoidAlgebra.lift _ _ _).symm.injective (MonoidHom.ext fun σ ↦ ?_)
        change BMRHeckeAlgebra.lift _ _ (BMRHeckeAlgebra.mkAlgHom W x₀ (MonoidAlgebra.of _ _ σ)) =
          MonoidAlgebra.of _ _ σ
        rw [BMRHeckeAlgebra.mkAlgHom_of, BMRHeckeAlgebra.lift_ofBraid])
    (by ext σ; change BMRHeckeAlgebra.mkAlgHom W x₀
          (BMRHeckeAlgebra.lift _ _ (BMRHeckeAlgebra.ofBraid W x₀ σ)) =
          BMRHeckeAlgebra.ofBraid W x₀ σ
        rw [BMRHeckeAlgebra.lift_ofBraid]; rfl)).trans
      (MonoidAlgebra.uniqueAlgEquiv (BMRGenericRing W) (ComplexBraidGroup W x₀))

/-- On finite-dimensional $V$, if $\mathcal{A}(W) = \emptyset$, then
$\mathcal{H}(W, x_0) \simeq_{\mathrm{Alg}_{R(W)}} R(W)$. -/
noncomputable def bmrHeckeAlgEquivGenericRingOfReflectingHyperplanesEqEmpty [FiniteDimensional ℂ V]
    {W : Subgroup (V ≃ₗ[ℂ] V)} (hA : W.reflectingHyperplanes = ∅)
    (x₀ : W.hyperplaneComplement) :
    BMRHeckeAlgebra W x₀ ≃ₐ[BMRGenericRing W] BMRGenericRing W :=
  have := Subgroup.contractibleSpace_orbitComplement_of_reflectingHyperplanes_eq_empty hA
  bmrHeckeAlgEquivGenericRing hA x₀

/-- For $W = \bot$, $\mathcal{H}(\bot, x_0) \simeq_{\mathrm{Alg}_{R(\bot)}} R(\bot)$. -/
noncomputable def bmrHeckeAlgEquivBot (x₀ : (⊥ : Subgroup (V ≃ₗ[ℂ] V)).hyperplaneComplement) :
    BMRHeckeAlgebra (⊥ : Subgroup (V ≃ₗ[ℂ] V)) x₀ ≃ₐ[BMRGenericRing (⊥ : Subgroup (V ≃ₗ[ℂ] V))]
      BMRGenericRing (⊥ : Subgroup (V ≃ₗ[ℂ] V)) :=
  bmrHeckeAlgEquivGenericRing Subgroup.reflectingHyperplanes_bot x₀

/-- Standard Lean axioms base case: `BMRHeckeAlgebra ⊥ x₀` admits an explicit $\bot$-indexed
$R(\bot)$-basis. -/
noncomputable def bmrHeckeBasisBot (x₀ : (⊥ : Subgroup (V ≃ₗ[ℂ] V)).hyperplaneComplement) :
    Module.Basis (⊥ : Subgroup (V ≃ₗ[ℂ] V)) (BMRGenericRing (⊥ : Subgroup (V ≃ₗ[ℂ] V)))
      (BMRHeckeAlgebra (⊥ : Subgroup (V ≃ₗ[ℂ] V)) x₀) :=
  (Module.Basis.singleton (⊥ : Subgroup (V ≃ₗ[ℂ] V))
    (BMRGenericRing (⊥ : Subgroup (V ≃ₗ[ℂ] V)))).map (bmrHeckeAlgEquivBot x₀).symm.toLinearEquiv

/-- Standard Lean axioms base case: `BMRHeckeAlgebra ⊥ x₀` is a free $R(\bot)$-module. -/
theorem free_bmrHeckeAlgebra_bot (x₀ : (⊥ : Subgroup (V ≃ₗ[ℂ] V)).hyperplaneComplement) :
    Module.Free (BMRGenericRing (⊥ : Subgroup (V ≃ₗ[ℂ] V)))
      (BMRHeckeAlgebra (⊥ : Subgroup (V ≃ₗ[ℂ] V)) x₀) :=
  Module.Free.of_basis (bmrHeckeBasisBot x₀)

/-- Standard Lean axioms base case:
$\mathrm{rk}_{R(\bot)}\, \mathcal{H}(\bot, x_0) = |\bot| = 1$. -/
theorem finrank_bmrHeckeAlgebra_bot (x₀ : (⊥ : Subgroup (V ≃ₗ[ℂ] V)).hyperplaneComplement) :
    Module.finrank (BMRGenericRing (⊥ : Subgroup (V ≃ₗ[ℂ] V)))
      (BMRHeckeAlgebra (⊥ : Subgroup (V ≃ₗ[ℂ] V)) x₀) =
      Nat.card (⊥ : Subgroup (V ≃ₗ[ℂ] V)) := by
  rw [Module.finrank_eq_card_basis (bmrHeckeBasisBot x₀), Fintype.card_unique, Nat.card_unique]

/-- Central inversion subgroup $\langle -\mathrm{id}_{\mathbb{C}^2} \rangle \le
\mathrm{GL}_2(\mathbb{C})$. -/
abbrev centralInversionSubgroup : Subgroup ((Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ)) :=
  Subgroup.zpowers (scalarLinearEquiv ℂ (Fin 2 → ℂ) (-1 : ℂˣ))

/-- $\langle -\mathrm{id}_{\mathbb{C}^2} \rangle \le \mathrm{GL}_2(\mathbb{C})$ has order $2$. -/
theorem natCard_zpowers_scalarLinearEquiv_neg_one : Nat.card centralInversionSubgroup = 2 := by
  rw [Nat.card_zpowers]; refine orderOf_eq_prime ?_ fun h1 ↦ ?_
  · rw [sq, ← map_mul, show (-1 : ℂˣ) * (-1 : ℂˣ) = 1 by ext; norm_num, map_one]
  · have hval := congr_fun (LinearEquiv.congr_fun h1 ![1, 0]) 0
    norm_num [scalarLinearEquiv_apply] at hval

/-- Finiteness of $\langle -\mathrm{id}_{\mathbb{C}^2} \rangle \le \mathrm{GL}_2(\mathbb{C})$. -/
instance instFiniteZpowersScalarLinearEquivNegOne : Finite centralInversionSubgroup :=
  Nat.finite_of_card_ne_zero (by rw [natCard_zpowers_scalarLinearEquiv_neg_one]; decide)

private lemma reflections_centralInversionSubgroup :
    centralInversionSubgroup.reflections = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun g hg ↦ ?_
  rcases Subgroup.mem_reflections_iff.mp hg with ⟨hgW, hgRefl⟩
  rcases Subgroup.mem_zpowers_iff.mp hgW with ⟨k, rfl⟩; rw [← map_zpow] at hgRefl
  exact not_isReflection_scalarLinearEquiv_of_one_lt_finrank
    (by rw [Module.finrank_pi, Fintype.card_fin]; decide) ((-1 : ℂˣ) ^ k) hgRefl

/-- $\langle -\mathrm{id}_{\mathbb{C}^2} \rangle \le \mathrm{GL}_2(\mathbb{C})$ is not a reflection
group. -/
theorem not_isReflectionGroup_zpowers_scalarLinearEquiv_neg_one :
    ¬ centralInversionSubgroup.IsReflectionGroup := by
  rw [Subgroup.isReflectionGroup_iff, Subgroup.reflectionSubgroup_def,
    reflections_centralInversionSubgroup, Subgroup.closure_empty]
  intro hbot
  have h1 : scalarLinearEquiv ℂ (Fin 2 → ℂ) (-1 : ℂˣ) = 1 :=
    Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers _)
  have hval := congr_fun (LinearEquiv.congr_fun h1 ![1, 0]) 0
  norm_num [scalarLinearEquiv_apply] at hval

/-- For $W = \langle -\mathrm{id}_{\mathbb{C}^2} \rangle$, $\mathrm{rk}_{R(W)}\, \mathcal{H}(W, x_0)
= 1$. -/
theorem finrank_bmrHeckeAlgebra_zpowers_scalarLinearEquiv_neg_one
    (x₀ : centralInversionSubgroup.hyperplaneComplement) :
    Module.finrank (BMRGenericRing centralInversionSubgroup)
      (BMRHeckeAlgebra centralInversionSubgroup x₀) = 1 := by
  have hA : centralInversionSubgroup.reflectingHyperplanes = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨s, hs, _⟩ ↦
      Set.eq_empty_iff_forall_notMem.mp reflections_centralInversionSubgroup s hs
  rw [(bmrHeckeAlgEquivGenericRingOfReflectingHyperplanesEqEmpty hA x₀).toLinearEquiv.finrank_eq,
    Module.finrank_self]

/-- Sharpness: $\mathrm{rk}_{R(W)}\, \mathcal{H}(W, x_0) \neq |W|$ for
$W = \langle -\mathrm{id}_{\mathbb{C}^2} \rangle$. -/
theorem finrank_bmrHeckeAlgebra_ne_natCard_zpowers_scalarLinearEquiv_neg_one
    (x₀ : centralInversionSubgroup.hyperplaneComplement) :
    Module.finrank (BMRGenericRing centralInversionSubgroup)
      (BMRHeckeAlgebra centralInversionSubgroup x₀) ≠ Nat.card centralInversionSubgroup := by
  rw [finrank_bmrHeckeAlgebra_zpowers_scalarLinearEquiv_neg_one,
    natCard_zpowers_scalarLinearEquiv_neg_one]; decide

/-- Sharpness: $\mathcal{H}(W, x_0)$ has no $W$-indexed basis for
$W = \langle -\mathrm{id}_{\mathbb{C}^2} \rangle$. -/
theorem not_nonempty_basis_bmrHeckeAlgebra_zpowers_scalarLinearEquiv_neg_one
    (x₀ : centralInversionSubgroup.hyperplaneComplement) :
    ¬ Nonempty (Module.Basis centralInversionSubgroup (BMRGenericRing centralInversionSubgroup)
      (BMRHeckeAlgebra centralInversionSubgroup x₀)) := by
  rintro ⟨b⟩; let _ := Fintype.ofFinite centralInversionSubgroup
  have h1 := finrank_bmrHeckeAlgebra_zpowers_scalarLinearEquiv_neg_one x₀
  rw [Module.finrank_eq_card_basis b, ← Nat.card_eq_fintype_card,
    natCard_zpowers_scalarLinearEquiv_neg_one] at h1; omega
end EmptyArrangementBaseAndSharpness
end ComplexReflectionGroup
end

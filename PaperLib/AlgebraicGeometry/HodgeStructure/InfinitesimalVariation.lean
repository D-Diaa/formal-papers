module

public import PaperLib.AlgebraicGeometry.HodgeStructure.LengthTwoExtension
public import PaperLib.AlgebraicGeometry.HodgeStructure.PeriodDomain
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# Infinitesimal Variations of Pure and Mixed Hodge Structures and the $\delta e$ Invariant

Domain-agnostic Hodge-theoretic infrastructure under standard Lean axioms for unpolarized
infinitesimal variations of pure and mixed Hodge structures and the infinitesimal invariant
$\delta e$ of an extension of variations of Hodge structures:

1. **Unpolarized infinitesimal variations of pure and mixed Hodge structures**:
   `symmetricAlgebraEndAlgHom` and `commute_iff_exists_symmetricAlgebra_algHom` bridging pairwise
   commuting endomorphisms with $\mathrm{Sym}_{\mathbb{C}}(T)$-module structures,
   `HodgeStructureOn.IsInfinitesimalVariation`, associated graded Higgs actions
   `gradedFiltrationAction`, `higgsEnd`, and `higgsPiece` compatible with `pieceGradedEquiv` and
   `Polarization.IsInfinitesimalVHS`, and `MixedHodgeStructure.IsInfinitesimalVariation` inducing a
   pure infinitesimal variation on every weight-graded piece `complexGradedHodgeStructure k`.
2. **The infinitesimal invariant $\delta e$ of an extension of variations of Hodge structures**:
   the induced internal-hom connection `internalHomConnection`, the two-step Koszul cochain complex
   `deltaExtComplexD0` and `deltaExtComplexD1` into `AlternatingMap ℂ T _ (Fin 2)` with
   `deltaExtComplex_d1_comp_d0` ($d_1 \circ d_0 = 0$), the lifted cocycle `deltaExtCocycle` and its
   coboundary shift law, the canonical cohomology invariant `deltaExtensionInvariant` in
   `DeltaExtensionCohomology`, differentiation of the Carlson extension parameter when
   $\nabla \mu_{\mathbb{Z}} = 0$, vanishing under horizontal splittings, and a concrete nontrivial
   Kummer-type witness on $\mathbb{Z}(1)$ and $\mathbb{Z}(0)$ with $\delta e \ne 0$.

## Main declarations

* `TauCeti.Hodge.symmetricAlgebraEndAlgHom`,
  `TauCeti.Hodge.commute_iff_exists_symmetricAlgebra_algHom`,
  `TauCeti.Hodge.HodgeStructureOn.IsInfinitesimalVariation`,
  `TauCeti.Hodge.HodgeStructureOn.IsInfinitesimalVariation.gradedFiltrationAction`,
  `TauCeti.Hodge.HodgeStructureOn.IsInfinitesimalVariation.higgsEnd`,
  `TauCeti.Hodge.HodgeStructureOn.IsInfinitesimalVariation.higgsPiece`,
  `TauCeti.Hodge.Polarization.isInfinitesimalVHS_range_higgsEnd`,
  `TauCeti.Hodge.MixedHodgeStructure.IsInfinitesimalVariation`,
  `TauCeti.Hodge.MixedHodgeStructure.IsInfinitesimalVariation.complexGraded`.
* `TauCeti.Hodge.internalHomConnection`,
  `TauCeti.Hodge.HodgeStructureOn.IsInfinitesimalVariation.internalHom`,
  `TauCeti.Hodge.deltaExtComplexD0`, `TauCeti.Hodge.deltaExtComplexD1`,
  `TauCeti.Hodge.deltaExtComplex_d1_comp_d0`, `TauCeti.Hodge.DeltaExtensionCohomology`,
  `TauCeti.Hodge.deltaExtCocycle`, `TauCeti.Hodge.deltaExtensionInvariant`,
  `TauCeti.Hodge.deltaExtensionInvariant_eq_zero_of_exists_flat_hodgeSection`,
  `TauCeti.Hodge.deltaExtensionInvariant_tateKummer_ne_zero`.
-/

public section

namespace TauCeti.Hodge

open IsBaseChange

universe u₁ v₁ w₁ u₂ v₂ w₂ u₃ v₃ w₃ uT

/-! ### 3. Unpolarized infinitesimal variations of pure and mixed Hodge structures -/

section InfinitesimalVariations

section SymmetricAlgebraBridge

variable {T : Type uT} {W : Type w₁} [AddCommGroup T] [Module ℂ T] [AddCommGroup W] [Module ℂ W]

private theorem mul_comm_of_mem_adjoin_range {nabla : T →ₗ[ℂ] Module.End ℂ W}
    (hcomm : ∀ t₁ t₂ : T, Commute (nabla t₁) (nabla t₂)) {x y : Module.End ℂ W}
    (hx : x ∈ Algebra.adjoin ℂ (Set.range nabla)) (hy : y ∈ Algebra.adjoin ℂ (Set.range nabla)) :
    Commute x y := by
  induction hx using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨t₁, rfl⟩ := ha
    induction hy using Algebra.adjoin_induction with
    | mem b hb => obtain ⟨t₂, rfl⟩ := hb; exact hcomm t₁ t₂
    | algebraMap c => exact Algebra.commute_algebraMap_right c (nabla t₁)
    | add u v _ _ ihu ihv => exact ihu.add_right ihv
    | mul u v _ _ ihu ihv => exact ihu.mul_right ihv
  | algebraMap c => exact Algebra.commute_algebraMap_left c y
  | add u v _ _ ihu ihv => exact ihu.add_left ihv
  | mul u v _ _ ihu ihv => exact ihu.mul_left ihv

/-- Canonical `ℂ`-algebra map $\mathrm{Sym}_{\mathbb{C}}(T) \to \mathrm{End}_{\mathbb{C}}(W)$
extending `nabla : T →ₗ[ℂ] Module.End ℂ W` with pairwise commuting values. -/
noncomputable def symmetricAlgebraEndAlgHom (nabla : T →ₗ[ℂ] Module.End ℂ W)
    (hcomm : ∀ t₁ t₂ : T, Commute (nabla t₁) (nabla t₂)) :
    _root_.SymmetricAlgebra ℂ T →ₐ[ℂ] Module.End ℂ W :=
  let S : Subalgebra ℂ (Module.End ℂ W) := Algebra.adjoin ℂ (Set.range nabla)
  let instCR : CommRing S :=
    { (inferInstance : Ring S) with
      mul_comm := fun a b ↦ Subtype.ext (mul_comm_of_mem_adjoin_range hcomm a.2 b.2) }
  S.val.comp (@_root_.SymmetricAlgebra.lift ℂ T _ _ _ S instCR.toCommSemiring S.algebra
    (nabla.codRestrict S.toSubmodule fun t ↦ Algebra.subset_adjoin ⟨t, rfl⟩))

/-- Evaluation of `symmetricAlgebraEndAlgHom` on generators `SymmetricAlgebra.ι ℂ T t`. -/
@[simp, grind =] theorem symmetricAlgebraEndAlgHom_apply_ι (nabla : T →ₗ[ℂ] Module.End ℂ W)
    (hcomm : ∀ t₁ t₂ : T, Commute (nabla t₁) (nabla t₂)) (t : T) :
    symmetricAlgebraEndAlgHom nabla hcomm (_root_.SymmetricAlgebra.ι ℂ T t) = nabla t := by
  let S : Subalgebra ℂ (Module.End ℂ W) := Algebra.adjoin ℂ (Set.range nabla)
  let instCR : CommRing S :=
    { (inferInstance : Ring S) with
      mul_comm := fun a b ↦ Subtype.ext (mul_comm_of_mem_adjoin_range hcomm a.2 b.2) }
  exact congrArg Subtype.val
    (@_root_.SymmetricAlgebra.lift_ι_apply ℂ T _ _ _ S instCR.toCommSemiring S.algebra
      (nabla.codRestrict S.toSubmodule fun s ↦ Algebra.subset_adjoin ⟨s, rfl⟩) t)

/-- Composition of `symmetricAlgebraEndAlgHom` with `SymmetricAlgebra.ι ℂ T` recovers `nabla`. -/
@[simp] theorem symmetricAlgebraEndAlgHom_comp_ι (nabla : T →ₗ[ℂ] Module.End ℂ W)
    (hcomm : ∀ t₁ t₂ : T, Commute (nabla t₁) (nabla t₂)) :
    (symmetricAlgebraEndAlgHom nabla hcomm).toLinearMap ∘ₗ _root_.SymmetricAlgebra.ι ℂ T = nabla :=
  LinearMap.ext (symmetricAlgebraEndAlgHom_apply_ι nabla hcomm)

/-- Uniqueness of the `ℂ`-algebra lift
$\mathrm{Sym}_{\mathbb{C}}(T) \to \mathrm{End}_{\mathbb{C}}(W)$ extending `nabla`. -/
theorem symmetricAlgebraEndAlgHom_unique {nabla : T →ₗ[ℂ] Module.End ℂ W}
    (hcomm : ∀ t₁ t₂ : T, Commute (nabla t₁) (nabla t₂))
    {Φ : _root_.SymmetricAlgebra ℂ T →ₐ[ℂ] Module.End ℂ W}
    (hΦ : Φ.toLinearMap ∘ₗ _root_.SymmetricAlgebra.ι ℂ T = nabla) :
    Φ = symmetricAlgebraEndAlgHom nabla hcomm :=
  AlgHom.ext fun x ↦ by
    induction x using _root_.SymmetricAlgebra.induction with
    | algebraMap c => simp
    | ι t =>
      exact (DFunLike.congr_fun hΦ t).trans
        (symmetricAlgebraEndAlgHom_apply_ι nabla hcomm t).symm
    | mul u v ihu ihv => simp [ihu, ihv]
    | add u v ihu ihv => simp [ihu, ihv]

/-- Pairwise commutativity of `nabla : T →ₗ[ℂ] Module.End ℂ W` is equivalent to the existence of a
`ℂ`-algebra homomorphism $\mathrm{Sym}_{\mathbb{C}}(T) \to \mathrm{End}_{\mathbb{C}}(W)$ extending
`nabla` (making `W` a $\mathrm{Sym}_{\mathbb{C}}(T)$-module via `Module.compHom`). -/
theorem commute_iff_exists_symmetricAlgebra_algHom (nabla : T →ₗ[ℂ] Module.End ℂ W) :
    (∀ t₁ t₂ : T, Commute (nabla t₁) (nabla t₂)) ↔
      ∃ Φ : _root_.SymmetricAlgebra ℂ T →ₐ[ℂ] Module.End ℂ W,
        Φ.toLinearMap ∘ₗ _root_.SymmetricAlgebra.ι ℂ T = nabla := by
  refine ⟨fun hcomm ↦ ⟨symmetricAlgebraEndAlgHom nabla hcomm,
    symmetricAlgebraEndAlgHom_comp_ι nabla hcomm⟩, fun ⟨Φ, hΦ⟩ t₁ t₂ ↦ ?_⟩
  have h1 : Φ (_root_.SymmetricAlgebra.ι ℂ T t₁) = nabla t₁ := LinearMap.congr_fun hΦ t₁
  have h2 : Φ (_root_.SymmetricAlgebra.ι ℂ T t₂) = nabla t₂ := LinearMap.congr_fun hΦ t₂
  rw [commute_iff_eq, ← h1, ← h2, ← map_mul, mul_comm, map_mul]

/-- Explicit $\mathrm{Sym}_{\mathbb{C}}(T)$-module structure on `W` induced by a commuting action
`nabla : T →ₗ[ℂ] Module.End ℂ W`. -/
@[instance_reducible]
noncomputable def symmetricAlgebraModule (nabla : T →ₗ[ℂ] Module.End ℂ W)
    (hcomm : ∀ t₁ t₂ : T, Commute (nabla t₁) (nabla t₂)) :
    Module (_root_.SymmetricAlgebra ℂ T) W :=
  Module.compHom W (symmetricAlgebraEndAlgHom nabla hcomm).toRingHom

end SymmetricAlgebraBridge

namespace HodgeStructureOn

variable {W : Type w₁} {T : Type uT} [AddCommGroup W] [Module ℂ W] [AddCommGroup T] [Module ℂ T]
  {ω : Conjugation W} {n : ℤ}

/-- An **unpolarized infinitesimal variation of pure Hodge structure** on `hs` along a tangent
`ℂ`-vector space `T` is a `ℂ`-linear map `nabla : T →ₗ[ℂ] Module.End ℂ W` whose values pairwise
commute and satisfy Griffiths transversality `(hs.F p).map (nabla t) ≤ hs.F (p - 1)`. -/
def IsInfinitesimalVariation (hs : HodgeStructureOn W ω n)
    (nabla : T →ₗ[ℂ] Module.End ℂ W) : Prop :=
  (∀ t₁ t₂ : T, Commute (nabla t₁) (nabla t₂)) ∧
    ∀ (t : T) (p : ℤ), (hs.F p).map (nabla t) ≤ hs.F (p - 1)

/-- Unfolding identity for `HodgeStructureOn.IsInfinitesimalVariation`. -/
theorem isInfinitesimalVariation_def (hs : HodgeStructureOn W ω n)
    (nabla : T →ₗ[ℂ] Module.End ℂ W) :
    hs.IsInfinitesimalVariation nabla =
      ((∀ t₁ t₂ : T, Commute (nabla t₁) (nabla t₂)) ∧
        ∀ (t : T) (p : ℤ), (hs.F p).map (nabla t) ≤ hs.F (p - 1)) := by rfl

/-- Characterization of `HodgeStructureOn.IsInfinitesimalVariation`. -/
@[simp, grind =] theorem isInfinitesimalVariation_iff (hs : HodgeStructureOn W ω n)
    (nabla : T →ₗ[ℂ] Module.End ℂ W) :
    hs.IsInfinitesimalVariation nabla ↔
      (∀ t₁ t₂ : T, Commute (nabla t₁) (nabla t₂)) ∧
        ∀ (t : T) (p : ℤ), (hs.F p).map (nabla t) ≤ hs.F (p - 1) := by rfl

/-- Internal-hom characterization: Griffiths transversality is equivalent to
`∀ t, nabla t ∈ (hs.internalHom hs).F (-1)`. -/
theorem isInfinitesimalVariation_iff_mem_internalHom_F (hs : HodgeStructureOn W ω n)
    (nabla : T →ₗ[ℂ] Module.End ℂ W) :
    hs.IsInfinitesimalVariation nabla ↔
      (∀ t₁ t₂ : T, Commute (nabla t₁) (nabla t₂)) ∧
        ∀ t : T, nabla t ∈ (hs.internalHom hs).F (-1) := by
  rw [isInfinitesimalVariation_iff]
  refine and_congr_right' ⟨fun h t ↦ ?_, fun h t p ↦ ?_⟩
  · rw [mem_internalHom_F_iff]; intro q x hx
    rw [show -1 + q = q - 1 by ring]; exact h t q ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    simpa only [show -1 + p = p - 1 by ring] using
      (mem_internalHom_F_iff hs hs (nabla t)).mp (h t) p x hx

/-- $\mathrm{Sym}_{\mathbb{C}}(T)$-algebra characterization of
`HodgeStructureOn.IsInfinitesimalVariation`. -/
theorem isInfinitesimalVariation_iff_exists_symmetricAlgebra_algHom
    (hs : HodgeStructureOn W ω n) (nabla : T →ₗ[ℂ] Module.End ℂ W) :
    hs.IsInfinitesimalVariation nabla ↔
      (∃ Φ : _root_.SymmetricAlgebra ℂ T →ₐ[ℂ] Module.End ℂ W,
        Φ.toLinearMap ∘ₗ _root_.SymmetricAlgebra.ι ℂ T = nabla) ∧
      ∀ t : T, nabla t ∈ (hs.internalHom hs).F (-1) := by
  rw [isInfinitesimalVariation_iff_mem_internalHom_F, commute_iff_exists_symmetricAlgebra_algHom]

/-- The zero connection `0 : T →ₗ[ℂ] Module.End ℂ W` is an infinitesimal variation of `hs`. -/
theorem isInfinitesimalVariation_zero (hs : HodgeStructureOn W ω n) :
    hs.IsInfinitesimalVariation (0 : T →ₗ[ℂ] Module.End ℂ W) :=
  ⟨fun _ _ ↦ Commute.zero_left _, fun _ _ ↦ by simp⟩

namespace IsInfinitesimalVariation

variable {hs : HodgeStructureOn W ω n} {nabla : T →ₗ[ℂ] Module.End ℂ W}

/-- Pairwise commutativity `Commute (nabla t₁) (nabla t₂)` of an infinitesimal variation. -/
theorem commute (hnabla : hs.IsInfinitesimalVariation nabla) (t₁ t₂ : T) :
    Commute (nabla t₁) (nabla t₂) :=
  hnabla.1 t₁ t₂

/-- Composition commutativity `nabla t₁ ∘ₗ nabla t₂ = nabla t₂ ∘ₗ nabla t₁`. -/
theorem comp_comm (hnabla : hs.IsInfinitesimalVariation nabla) (t₁ t₂ : T) :
    nabla t₁ ∘ₗ nabla t₂ = nabla t₂ ∘ₗ nabla t₁ :=
  hnabla.commute t₁ t₂

/-- Submodule Griffiths transversality `(hs.F p).map (nabla t) ≤ hs.F (p - 1)`. -/
theorem map_F_le (hnabla : hs.IsInfinitesimalVariation nabla) (t : T) (p : ℤ) :
    (hs.F p).map (nabla t) ≤ hs.F (p - 1) :=
  hnabla.2 t p

/-- Elementwise Griffiths transversality `x ∈ hs.F p → nabla t x ∈ hs.F (p - 1)`. -/
theorem map_mem_F (hnabla : hs.IsInfinitesimalVariation nabla) (t : T) {p : ℤ} {x : W}
    (hx : x ∈ hs.F p) : nabla t x ∈ hs.F (p - 1) :=
  hnabla.map_F_le t p ⟨x, hx, rfl⟩

/-- Internal-hom membership `nabla t ∈ (hs.internalHom hs).F (-1)`. -/
theorem mem_internalHom_F (hnabla : hs.IsInfinitesimalVariation nabla) (t : T) :
    nabla t ∈ (hs.internalHom hs).F (-1) :=
  ((hs.isInfinitesimalVariation_iff_mem_internalHom_F nabla).mp hnabla).2 t

/-- Associated graded Higgs map $T \to \mathrm{Hom}_{\mathbb{C}}(\mathrm{gr}_F^p W,
\mathrm{gr}_F^{p-1} W)$ on Hodge filtration quotients. -/
noncomputable def gradedFiltrationAction (hnabla : hs.IsInfinitesimalVariation nabla) (p : ℤ) :
    T →ₗ[ℂ]
      ((hs.F p ⧸ (hs.F (p + 1)).submoduleOf (hs.F p)) →ₗ[ℂ]
        (hs.F (p - 1) ⧸ (hs.F (p - 1 + 1)).submoduleOf (hs.F (p - 1)))) where
  toFun t := Submodule.mapQ ((hs.F (p + 1)).submoduleOf (hs.F p))
    ((hs.F (p - 1 + 1)).submoduleOf (hs.F (p - 1)))
    ((nabla t ∘ₗ (hs.F p).subtype).codRestrict (hs.F (p - 1)) fun x ↦ hnabla.map_mem_F t x.2)
    fun x hx ↦ by
      simpa only [Submodule.mem_comap, Submodule.submoduleOf, LinearMap.codRestrict_apply,
        LinearMap.comp_apply, Submodule.coe_subtype, show p - 1 + 1 = p + 1 - 1 by ring] using
        hnabla.map_mem_F t hx
  map_add' t₁ t₂ := by
    refine LinearMap.ext fun z ↦ Submodule.Quotient.induction_on _ z fun x ↦ ?_
    simp only [LinearMap.add_apply, Submodule.mapQ_apply, ← Submodule.Quotient.mk_add]
    congr 1; exact Subtype.ext (by simp)
  map_smul' c t := by
    refine LinearMap.ext fun z ↦ Submodule.Quotient.induction_on _ z fun x ↦ ?_
    simp only [LinearMap.smul_apply, RingHom.id_apply, Submodule.mapQ_apply,
      ← Submodule.Quotient.mk_smul]
    congr 1; exact Subtype.ext (by simp)

/-- Evaluation of `gradedFiltrationAction` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp] theorem gradedFiltrationAction_mk (hnabla : hs.IsInfinitesimalVariation nabla) (p : ℤ)
    (t : T) (x : hs.F p) :
    hnabla.gradedFiltrationAction p t (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨nabla t x.1, hnabla.map_mem_F t x.2⟩ := by rfl

/-- Two-step commutativity of `gradedFiltrationAction` along $T$. -/
theorem gradedFiltrationAction_comm (hnabla : hs.IsInfinitesimalVariation nabla) (p : ℤ)
    (t₁ t₂ : T) :
    hnabla.gradedFiltrationAction (p - 1) t₁ ∘ₗ hnabla.gradedFiltrationAction p t₂ =
      hnabla.gradedFiltrationAction (p - 1) t₂ ∘ₗ hnabla.gradedFiltrationAction p t₁ := by
  refine LinearMap.ext fun z ↦ Submodule.Quotient.induction_on _ z fun x ↦ ?_
  simp only [LinearMap.comp_apply, gradedFiltrationAction_mk]
  congr 1; exact Subtype.ext (DFunLike.congr_fun (hnabla.comp_comm t₁ t₂) x.1)

/-- Degree-`(-1)` homogeneous Higgs projection $\theta(t) = \pi_{-1}(\nabla_t) \in
\mathcal{E}^{-1, 1}$. -/
noncomputable def higgsEnd (_hnabla : hs.IsInfinitesimalVariation nabla) :
    T →ₗ[ℂ] Module.End ℂ W :=
  (hs.internalHom hs).proj (-1) ∘ₗ nabla

/-- Evaluation of `higgsEnd` on `x ∈ hs.piece p` via `hs.proj (p - 1)`. -/
theorem higgsEnd_apply_of_mem_piece (hnabla : hs.IsInfinitesimalVariation nabla) (t : T) {p : ℤ}
    {x : W} (hx : x ∈ hs.piece p) :
    hnabla.higgsEnd t x = hs.proj (p - 1) (nabla t x) := by
  change (hs.internalHom hs).proj (-1) (nabla t) x = _
  rw [hs.internalHom_proj_apply_apply hs (nabla t) hx, show p + -1 = p - 1 by ring]

/-- Every value `hnabla.higgsEnd t` lies in `(hs.internalHom hs).piece (-1)`. -/
theorem higgsEnd_mem_piece (hnabla : hs.IsInfinitesimalVariation nabla) (t : T) :
    hnabla.higgsEnd t ∈ (hs.internalHom hs).piece (-1) :=
  (hs.internalHom hs).proj_mem (-1) (nabla t)

/-- The homogeneous Higgs operators `hnabla.higgsEnd t` pairwise commute. -/
theorem commute_higgsEnd (hnabla : hs.IsInfinitesimalVariation nabla) (t₁ t₂ : T) :
    Commute (hnabla.higgsEnd t₁) (hnabla.higgsEnd t₂) := by
  have hstep : ∀ (s₁ s₂ : T) (p : ℤ) {x : W}, x ∈ hs.piece p →
      (hnabla.higgsEnd s₁ * hnabla.higgsEnd s₂) x = hs.proj (p - 2) (nabla s₁ (nabla s₂ x)) :=
    fun s₁ s₂ p x hx ↦ by
      change hnabla.higgsEnd s₁ (hnabla.higgsEnd s₂ x) = _
      rw [hnabla.higgsEnd_apply_of_mem_piece s₂ hx,
        hnabla.higgsEnd_apply_of_mem_piece s₁ (hs.proj_mem (p - 1) (nabla s₂ x)),
        show p - 1 - 1 = p - 2 by ring]
      have hrem : nabla s₂ x - hs.proj (p - 1) (nabla s₂ x) ∈ hs.F (p - 1 + 1) :=
        hs.sub_proj_mem_F_succ (hnabla.map_mem_F s₂ (hs.piece_le_F p hx))
      have hmap : nabla s₁ (nabla s₂ x - hs.proj (p - 1) (nabla s₂ x)) ∈ hs.F (p - 1) := by
        simpa only [show p - 1 + 1 - 1 = p - 1 by ring] using hnabla.map_mem_F s₁ hrem
      have hzero := hs.proj_eq_zero_of_mem_F_of_lt hmap (by omega : p - 2 < p - 1)
      rw [map_sub, map_sub, sub_eq_zero] at hzero; exact hzero.symm
  rw [commute_iff_eq]
  refine hs.addHom_ext_of_piece fun p x hx ↦ ?_
  rw [hstep t₁ t₂ p hx, hstep t₂ t₁ p hx]
  exact congrArg (hs.proj (p - 2)) (DFunLike.congr_fun (hnabla.comp_comm t₁ t₂) x)

/-- The homogeneous Higgs action `hnabla.higgsEnd` is itself a pure infinitesimal variation on
`hs`. -/
theorem isInfinitesimalVariation_higgsEnd (hnabla : hs.IsInfinitesimalVariation nabla) :
    hs.IsInfinitesimalVariation hnabla.higgsEnd :=
  (hs.isInfinitesimalVariation_iff_mem_internalHom_F _).mpr
    ⟨hnabla.commute_higgsEnd,
      fun t ↦ (hs.internalHom hs).piece_le_F (-1) (hnabla.higgsEnd_mem_piece t)⟩

/-- Componentwise Higgs action $T \to \mathrm{Hom}_{\mathbb{C}}(H^{p, n-p}, H^{p-1, n-p+1})$. -/
noncomputable def higgsPiece (hnabla : hs.IsInfinitesimalVariation nabla) (p : ℤ) :
    T →ₗ[ℂ] (hs.piece p →ₗ[ℂ] hs.piece (p - 1)) where
  toFun t := (hnabla.higgsEnd t ∘ₗ (hs.piece p).subtype).codRestrict (hs.piece (p - 1)) fun x ↦ by
    simpa only [LinearMap.comp_apply, Submodule.coe_subtype, show p + -1 = p - 1 by ring] using
      hs.map_mem_piece_of_mem_internalHom_piece hs (hnabla.higgsEnd_mem_piece t) x.2
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

/-- Underlying vector of `hnabla.higgsPiece p t x` in `W`. -/
@[simp, grind =] theorem coe_higgsPiece_apply (hnabla : hs.IsInfinitesimalVariation nabla) (p : ℤ)
    (t : T) (x : hs.piece p) :
    (hnabla.higgsPiece p t x : W) = hs.proj (p - 1) (nabla t x.1) :=
  hnabla.higgsEnd_apply_of_mem_piece t x.2

/-- Compatibility of `higgsPiece` and `gradedFiltrationAction` under `hs.pieceGradedEquiv`. -/
theorem pieceGradedEquiv_higgsPiece (hnabla : hs.IsInfinitesimalVariation nabla) (p : ℤ) (t : T)
    (x : hs.piece p) :
    hs.pieceGradedEquiv (p - 1) (hnabla.higgsPiece p t x) =
      hnabla.gradedFiltrationAction p t (hs.pieceGradedEquiv p x) := by
  rw [hs.pieceGradedEquiv_apply, hs.pieceGradedEquiv_apply, gradedFiltrationAction_mk,
    Submodule.Quotient.eq, Submodule.submoduleOf, Submodule.mem_comap]
  simp only [Submodule.coe_subtype, AddSubgroupClass.coe_sub, coe_higgsPiece_apply]
  exact Submodule.neg_mem _ (hs.sub_proj_mem_F_succ (hnabla.map_mem_F t (hs.piece_le_F p x.2)))
    |> fun h ↦ by simpa only [neg_sub] using h

end IsInfinitesimalVariation

end HodgeStructureOn

namespace Polarization

variable {V : Type u₁} {Vℂ : Type w₁} {T : Type uT} [AddCommGroup V] [AddCommGroup Vℂ] [Module ℂ Vℂ]
  [AddCommGroup T] [Module ℂ T] {ιℂ : V →ₗ[ℤ] Vℂ} {hℂ : IsBaseChange ℂ ιℂ} {n : ℤ}
  {hs : HodgeStructure hℂ n}

/-- If `nabla` is an unpolarized infinitesimal variation of `hs` landing in
`P.infinitesimalIsometries`, its homogeneous Higgs projection `hnabla.higgsEnd` spans a polarized
`P.IsInfinitesimalVHS`. -/
theorem isInfinitesimalVHS_range_higgsEnd (P : Polarization hℂ hs) {nabla : T →ₗ[ℂ] Module.End ℂ Vℂ}
    (hnabla : hs.IsInfinitesimalVariation nabla)
    (hiso : ∀ t : T, nabla t ∈ P.infinitesimalIsometries) :
    P.IsInfinitesimalVHS (LinearMap.range hnabla.higgsEnd) := by
  rw [isInfinitesimalVHS_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    rw [P.horizontalSubspace_def, P.mem_liePiece_iff]
    exact ⟨P.isSubstructure_infinitesimalIsometries.proj_mem (hiso t) (-1),
      hnabla.higgsEnd_mem_piece t⟩
  · rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩
    exact sub_eq_zero.mpr (hnabla.commute_higgsEnd t₁ t₂)

/-- `LinearMap.range nabla` satisfies `P.IsInfinitesimalVHS` if and only if `nabla` is an
unpolarized infinitesimal variation of `hs` whose values lie in `P.horizontalSubspace`. -/
theorem isInfinitesimalVHS_range_iff (P : Polarization hℂ hs) (nabla : T →ₗ[ℂ] Module.End ℂ Vℂ) :
    P.IsInfinitesimalVHS (LinearMap.range nabla) ↔
      hs.IsInfinitesimalVariation nabla ∧ ∀ t : T, nabla t ∈ P.horizontalSubspace := by
  rw [isInfinitesimalVHS_iff, HodgeStructureOn.isInfinitesimalVariation_iff_mem_internalHom_F]
  refine ⟨fun ⟨hle, hcomm⟩ ↦ ⟨⟨fun t₁ t₂ ↦ ?_, fun t ↦ ?_⟩, fun t ↦ hle ⟨t, rfl⟩⟩,
    fun ⟨⟨hcomm, _⟩, hhor⟩ ↦ ⟨?_, ?_⟩⟩
  · exact sub_eq_zero.mp (hcomm (nabla t₁) ⟨t₁, rfl⟩ (nabla t₂) ⟨t₂, rfl⟩)
  · have hmem : nabla t ∈ P.horizontalSubspace := hle ⟨t, rfl⟩
    rw [P.horizontalSubspace_def, P.mem_liePiece_iff] at hmem
    exact (HodgeStructureOn.internalHom hs hs).piece_le_F (-1) hmem.2
  · rintro _ ⟨t, rfl⟩; exact hhor t
  · rintro _ ⟨t₁, rfl⟩ _ ⟨t₂, rfl⟩; exact sub_eq_zero.mpr (hcomm t₁ t₂)

/-- Submodule bridge between `P.IsInfinitesimalVHS` and `HodgeStructureOn.IsInfinitesimalVariation`.
-/
theorem isInfinitesimalVHS_iff_isInfinitesimalVariation_subtype (P : Polarization hℂ hs)
    (a : Submodule ℂ (Vℂ →ₗ[ℂ] Vℂ)) :
    P.IsInfinitesimalVHS a ↔
      hs.IsInfinitesimalVariation a.subtype ∧ a ≤ P.horizontalSubspace := by
  have h := P.isInfinitesimalVHS_range_iff a.subtype
  rw [Submodule.range_subtype] at h
  rw [h]
  exact and_congr_right' ⟨fun h x hx ↦ h ⟨x, hx⟩, fun h x ↦ h x.2⟩

end Polarization

namespace MixedHodgeStructure

variable {Vℤ : Type u₁} {Vℚ : Type v₁} {Vℂ : Type w₁} {T : Type uT}
  [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
  [AddCommGroup T] [Module ℂ T] {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
  {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}

/-- An **unpolarized infinitesimal variation of mixed Hodge structure** on `mhs` along `T` is a
`ℂ`-linear map `nabla : T →ₗ[ℂ] Module.End ℂ Vℂ` with pairwise commuting values preserving every
complexified weight step `mhs.WC k` and satisfying Griffiths transversality
`(mhs.F p).map (nabla t) ≤ mhs.F (p - 1)`. -/
def IsInfinitesimalVariation (mhs : MixedHodgeStructure hℚ hℂ)
    (nabla : T →ₗ[ℂ] Module.End ℂ Vℂ) : Prop :=
  (∀ t₁ t₂ : T, Commute (nabla t₁) (nabla t₂)) ∧
    (∀ (t : T) (k : ℤ), (mhs.WC k).map (nabla t) ≤ mhs.WC k) ∧
    ∀ (t : T) (p : ℤ), (mhs.F p).map (nabla t) ≤ mhs.F (p - 1)

/-- Unfolding identity for `MixedHodgeStructure.IsInfinitesimalVariation`. -/
theorem isInfinitesimalVariation_def (mhs : MixedHodgeStructure hℚ hℂ)
    (nabla : T →ₗ[ℂ] Module.End ℂ Vℂ) :
    mhs.IsInfinitesimalVariation nabla =
      ((∀ t₁ t₂ : T, Commute (nabla t₁) (nabla t₂)) ∧
        (∀ (t : T) (k : ℤ), (mhs.WC k).map (nabla t) ≤ mhs.WC k) ∧
        ∀ (t : T) (p : ℤ), (mhs.F p).map (nabla t) ≤ mhs.F (p - 1)) := by rfl

/-- Characterization of `MixedHodgeStructure.IsInfinitesimalVariation`. -/
@[simp, grind =] theorem isInfinitesimalVariation_iff (mhs : MixedHodgeStructure hℚ hℂ)
    (nabla : T →ₗ[ℂ] Module.End ℂ Vℂ) :
    mhs.IsInfinitesimalVariation nabla ↔
      (∀ t₁ t₂ : T, Commute (nabla t₁) (nabla t₂)) ∧
        (∀ (t : T) (k : ℤ), (mhs.WC k).map (nabla t) ≤ mhs.WC k) ∧
        ∀ (t : T) (p : ℤ), (mhs.F p).map (nabla t) ≤ mhs.F (p - 1) := by rfl

/-- On `ofPure hs`, mixed and pure infinitesimal variations coincide. -/
theorem ofPure_isInfinitesimalVariation_iff {n : ℤ} (hs : HodgeStructure hℂ n)
    (nabla : T →ₗ[ℂ] Module.End ℂ Vℂ) :
    (MixedHodgeStructure.ofPure hℚ hℂ hs).IsInfinitesimalVariation nabla ↔
      hs.IsInfinitesimalVariation nabla := by
  rw [isInfinitesimalVariation_iff, HodgeStructureOn.isInfinitesimalVariation_iff,
    MixedHodgeStructure.ofPure_F]
  refine ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, fun t k ↦ ?_, h3⟩⟩
  rcases lt_or_ge k n with hkn | hkn
  · rw [ofPure_WC_eq_bot_of_lt hℚ hℂ hs hkn, Submodule.map_bot]
  · rw [ofPure_WC_eq_top_of_le hℚ hℂ hs hkn]; exact le_top

/-- The zero connection is an infinitesimal variation on any mixed Hodge structure. -/
theorem isInfinitesimalVariation_zero (mhs : MixedHodgeStructure hℚ hℂ) :
    mhs.IsInfinitesimalVariation (0 : T →ₗ[ℂ] Module.End ℂ Vℂ) :=
  ⟨fun _ _ ↦ Commute.zero_left _, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

namespace IsInfinitesimalVariation

variable {mhs : MixedHodgeStructure hℚ hℂ} {nabla : T →ₗ[ℂ] Module.End ℂ Vℂ}

/-- Pairwise commutativity `Commute (nabla t₁) (nabla t₂)`. -/
theorem commute (hnabla : mhs.IsInfinitesimalVariation nabla) (t₁ t₂ : T) :
    Commute (nabla t₁) (nabla t₂) :=
  hnabla.1 t₁ t₂

/-- Composition commutativity `nabla t₁ ∘ₗ nabla t₂ = nabla t₂ ∘ₗ nabla t₁`. -/
theorem comp_comm (hnabla : mhs.IsInfinitesimalVariation nabla) (t₁ t₂ : T) :
    nabla t₁ ∘ₗ nabla t₂ = nabla t₂ ∘ₗ nabla t₁ :=
  hnabla.commute t₁ t₂

/-- Weight filtration stability `(mhs.WC k).map (nabla t) ≤ mhs.WC k`. -/
theorem map_WC_le (hnabla : mhs.IsInfinitesimalVariation nabla) (t : T) (k : ℤ) :
    (mhs.WC k).map (nabla t) ≤ mhs.WC k :=
  hnabla.2.1 t k

/-- Elementwise weight stability `x ∈ mhs.WC k → nabla t x ∈ mhs.WC k`. -/
theorem map_mem_WC (hnabla : mhs.IsInfinitesimalVariation nabla) (t : T) {k : ℤ} {x : Vℂ}
    (hx : x ∈ mhs.WC k) : nabla t x ∈ mhs.WC k :=
  hnabla.map_WC_le t k ⟨x, hx, rfl⟩

/-- Hodge filtration Griffiths transversality `(mhs.F p).map (nabla t) ≤ mhs.F (p - 1)`. -/
theorem map_F_le (hnabla : mhs.IsInfinitesimalVariation nabla) (t : T) (p : ℤ) :
    (mhs.F p).map (nabla t) ≤ mhs.F (p - 1) :=
  hnabla.2.2 t p

/-- Elementwise Griffiths transversality `x ∈ mhs.F p → nabla t x ∈ mhs.F (p - 1)`. -/
theorem map_mem_F (hnabla : mhs.IsInfinitesimalVariation nabla) (t : T) {p : ℤ} {x : Vℂ}
    (hx : x ∈ mhs.F p) : nabla t x ∈ mhs.F (p - 1) :=
  hnabla.map_F_le t p ⟨x, hx, rfl⟩

/-- Induced `ℂ`-linear connection on the `k`-th complex weight-graded piece $\mathrm{gr}_k^W V$. -/
noncomputable def gradedConnection (hnabla : mhs.IsInfinitesimalVariation nabla) (k : ℤ) :
    T →ₗ[ℂ] Module.End ℂ (weightGradedComplex mhs.WC k) where
  toFun t := weightGradedComplexMap mhs.WC mhs.WC (nabla t) (fun j _ hx ↦ hnabla.map_mem_WC t hx) k
  map_add' t₁ t₂ := by
    refine LinearMap.ext fun u ↦ Submodule.Quotient.induction_on _ u fun x ↦ ?_
    simp only [LinearMap.add_apply, weightGradedComplexMap_mk, ← Submodule.Quotient.mk_add]
    congr 1; exact Subtype.ext (by simp)
  map_smul' c t := by
    refine LinearMap.ext fun u ↦ Submodule.Quotient.induction_on _ u fun x ↦ ?_
    simp only [LinearMap.smul_apply, RingHom.id_apply, weightGradedComplexMap_mk,
      ← Submodule.Quotient.mk_smul]
    congr 1; exact Subtype.ext (by simp)

/-- Evaluation of `gradedConnection` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp, grind =] theorem gradedConnection_mk (hnabla : mhs.IsInfinitesimalVariation nabla) (k : ℤ)
    (t : T) (x : mhs.WC k) :
    hnabla.gradedConnection k t (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨nabla t x.1, hnabla.map_mem_WC t x.2⟩ :=
  weightGradedComplexMap_mk mhs.WC mhs.WC (nabla t) (fun _ _ hx ↦ hnabla.map_mem_WC t hx) k x

/-- An infinitesimal variation of `mhs` canonically induces a pure infinitesimal variation on every
weight-graded piece `mhs.complexGradedHodgeStructure k`. -/
theorem complexGraded (hnabla : mhs.IsInfinitesimalVariation nabla) (k : ℤ) :
    (mhs.complexGradedHodgeStructure k).IsInfinitesimalVariation (hnabla.gradedConnection k) := by
  refine ⟨fun t₁ t₂ ↦ ?_, fun t p ↦ ?_⟩
  · rw [commute_iff_eq]
    refine LinearMap.ext fun u ↦ Submodule.Quotient.induction_on _ u fun x ↦ ?_
    change hnabla.gradedConnection k t₁ (hnabla.gradedConnection k t₂ (Submodule.Quotient.mk x)) =
      hnabla.gradedConnection k t₂ (hnabla.gradedConnection k t₁ (Submodule.Quotient.mk x))
    simp only [gradedConnection_mk]
    congr 1; exact Subtype.ext (DFunLike.congr_fun (hnabla.comp_comm t₁ t₂) x.1)
  · rintro _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, mhs.complexGradedHodgeStructure_F, mem_complexGradedF_iff] at hu
    obtain ⟨y, hy, rfl⟩ := hu
    rw [gradedConnection_mk]
    exact mhs.mk_mem_complexGradedHodgeStructure_F k (p - 1) ⟨nabla t y.1, hnabla.map_mem_WC t y.2⟩
      (hnabla.map_mem_F t hy)

end IsInfinitesimalVariation

end MixedHodgeStructure

end InfinitesimalVariations

/-! ### 4. The infinitesimal invariant `δe` of an extension of variations of Hodge structures -/

section DeltaExtensionInvariant

section ComplexCocycle

variable {Aℂ : Type w₁} {Bℂ : Type w₂} {Cℂ : Type w₃} {T : Type uT}
  [AddCommGroup Aℂ] [Module ℂ Aℂ] [AddCommGroup Bℂ] [Module ℂ Bℂ]
  [AddCommGroup Cℂ] [Module ℂ Cℂ] [AddCommGroup T] [Module ℂ T]
  {ωA : Conjugation Aℂ} {ωC : Conjugation Cℂ} {nA nC : ℤ}

/-- Induced connection $\nabla_{\mathrm{Hom}}(t)(\varphi) = \nabla_A(t) \circ \varphi -
\varphi \circ \nabla_C(t)$ on `Cℂ →ₗ[ℂ] Aℂ`. -/
def internalHomConnection (nablaC : T →ₗ[ℂ] Module.End ℂ Cℂ) (nablaA : T →ₗ[ℂ] Module.End ℂ Aℂ) :
    T →ₗ[ℂ] Module.End ℂ (Cℂ →ₗ[ℂ] Aℂ) where
  toFun t :=
    { toFun := fun φ ↦ nablaA t ∘ₗ φ - φ ∘ₗ nablaC t
      map_add' := fun φ₁ φ₂ ↦ by ext c; simp; abel
      map_smul' := fun r φ ↦ by ext c; simp [smul_sub] }
  map_add' t₁ t₂ := by ext φ c; simp; abel
  map_smul' r t := by ext φ c; simp [smul_sub]

/-- Evaluation of `internalHomConnection nablaC nablaA t` at `φ : Cℂ →ₗ[ℂ] Aℂ`. -/
@[simp, grind =] theorem internalHomConnection_apply (nablaC : T →ₗ[ℂ] Module.End ℂ Cℂ)
    (nablaA : T →ₗ[ℂ] Module.End ℂ Aℂ) (t : T) (φ : Cℂ →ₗ[ℂ] Aℂ) :
    internalHomConnection nablaC nablaA t φ = nablaA t ∘ₗ φ - φ ∘ₗ nablaC t := by rfl

/-- Pointwise evaluation of `internalHomConnection nablaC nablaA t φ` at `c : Cℂ`. -/
theorem internalHomConnection_apply_apply (nablaC : T →ₗ[ℂ] Module.End ℂ Cℂ)
    (nablaA : T →ₗ[ℂ] Module.End ℂ Aℂ) (t : T) (φ : Cℂ →ₗ[ℂ] Aℂ) (c : Cℂ) :
    internalHomConnection nablaC nablaA t φ c = nablaA t (φ c) - φ (nablaC t c) := by rfl

/-- If `nablaC` and `nablaA` are pure infinitesimal variations on `hsC` and `hsA`, then
`internalHomConnection nablaC nablaA` is a pure infinitesimal variation on `hsC.internalHom hsA`. -/
theorem HodgeStructureOn.IsInfinitesimalVariation.internalHom
    {hsC : HodgeStructureOn Cℂ ωC nC} {hsA : HodgeStructureOn Aℂ ωA nA}
    {nablaC : T →ₗ[ℂ] Module.End ℂ Cℂ} {nablaA : T →ₗ[ℂ] Module.End ℂ Aℂ}
    (hC : hsC.IsInfinitesimalVariation nablaC) (hA : hsA.IsInfinitesimalVariation nablaA) :
    (hsC.internalHom hsA).IsInfinitesimalVariation (internalHomConnection nablaC nablaA) := by
  refine ⟨fun t₁ t₂ ↦ ?_, fun t p ↦ ?_⟩
  · rw [commute_iff_eq]
    refine LinearMap.ext fun φ ↦ LinearMap.ext fun c ↦ ?_
    change internalHomConnection nablaC nablaA t₁ (internalHomConnection nablaC nablaA t₂ φ) c =
      internalHomConnection nablaC nablaA t₂ (internalHomConnection nablaC nablaA t₁ φ) c
    simp only [internalHomConnection_apply_apply, map_sub]
    have hA12 : nablaA t₁ (nablaA t₂ (φ c)) = nablaA t₂ (nablaA t₁ (φ c)) :=
      DFunLike.congr_fun (hA.comp_comm t₁ t₂) (φ c)
    have hC12 : φ (nablaC t₂ (nablaC t₁ c)) = φ (nablaC t₁ (nablaC t₂ c)) :=
      congrArg φ (DFunLike.congr_fun (hC.comp_comm t₂ t₁) c)
    rw [hA12, hC12]; abel
  · rintro _ ⟨φ, hφ, rfl⟩
    rw [SetLike.mem_coe, HodgeStructureOn.mem_internalHom_F_iff] at hφ
    rw [HodgeStructureOn.mem_internalHom_F_iff]
    intro q c hc
    rw [internalHomConnection_apply_apply]
    have h1 : nablaA t (φ c) ∈ hsA.F (p - 1 + q) := by
      simpa only [show p + q - 1 = p - 1 + q by ring] using hA.map_mem_F t (hφ q c hc)
    have h2 : φ (nablaC t c) ∈ hsA.F (p - 1 + q) := by
      simpa only [show p + (q - 1) = p - 1 + q by ring] using hφ (q - 1) _ (hC.map_mem_F t hc)
    exact Submodule.sub_mem _ h1 h2

/-- First differential $d_0 : F^0 \underline{\mathrm{Hom}}(C, A) \to
\mathrm{Hom}_{\mathbb{C}}(T, F^{-1} \underline{\mathrm{Hom}}(C, A))$, $s \mapsto
(t \mapsto \nabla_{\mathrm{Hom}}(t)(s))$. -/
@[expose] noncomputable def deltaExtComplexD0 {hsC : HodgeStructureOn Cℂ ωC nC}
    {hsA : HodgeStructureOn Aℂ ωA nA} {nablaC : T →ₗ[ℂ] Module.End ℂ Cℂ}
    {nablaA : T →ₗ[ℂ] Module.End ℂ Aℂ} (hC : hsC.IsInfinitesimalVariation nablaC)
    (hA : hsA.IsInfinitesimalVariation nablaA) :
    (hsC.internalHom hsA).F 0 →ₗ[ℂ] (T →ₗ[ℂ] (hsC.internalHom hsA).F (-1)) where
  toFun s :=
    { toFun := fun t ↦ ⟨internalHomConnection nablaC nablaA t s.1,
        by simpa using (hC.internalHom hA).map_mem_F t s.2⟩
      map_add' := fun t₁ t₂ ↦ Subtype.ext (by simp)
      map_smul' := fun r t ↦ Subtype.ext (by simp) }
  map_add' s₁ s₂ := LinearMap.ext fun t ↦ Subtype.ext <| LinearMap.ext fun c ↦ by simp; abel
  map_smul' r s := LinearMap.ext fun t ↦ Subtype.ext <| LinearMap.ext fun c ↦ by simp [smul_sub]

/-- Underlying endomorphism of `deltaExtComplexD0 hC hA s t`. -/
@[simp, grind =]
theorem coe_deltaExtComplexD0_apply {hsC : HodgeStructureOn Cℂ ωC nC}
    {hsA : HodgeStructureOn Aℂ ωA nA} {nablaC : T →ₗ[ℂ] Module.End ℂ Cℂ}
    {nablaA : T →ₗ[ℂ] Module.End ℂ Aℂ} (hC : hsC.IsInfinitesimalVariation nablaC)
    (hA : hsA.IsInfinitesimalVariation nablaA) (s : (hsC.internalHom hsA).F 0) (t : T) :
    (deltaExtComplexD0 hC hA s t : Cℂ →ₗ[ℂ] Aℂ) = internalHomConnection nablaC nablaA t s.1 := rfl

/-- Second Koszul/exterior differential
$d_1 : \mathrm{Hom}_{\mathbb{C}}(T, F^{-1} \underline{\mathrm{Hom}}(C, A)) \to
\bigwedge^2 T^* \otimes F^{-2} \underline{\mathrm{Hom}}(C, A)$ sending $\alpha$ to
$(t_0, t_1) \mapsto \nabla_{\mathrm{Hom}}(t_0)(\alpha(t_1)) -
\nabla_{\mathrm{Hom}}(t_1)(\alpha(t_0))$. -/
noncomputable def deltaExtComplexD1 {hsC : HodgeStructureOn Cℂ ωC nC}
    {hsA : HodgeStructureOn Aℂ ωA nA} {nablaC : T →ₗ[ℂ] Module.End ℂ Cℂ}
    {nablaA : T →ₗ[ℂ] Module.End ℂ Aℂ} (hC : hsC.IsInfinitesimalVariation nablaC)
    (hA : hsA.IsInfinitesimalVariation nablaA) :
    (T →ₗ[ℂ] (hsC.internalHom hsA).F (-1)) →ₗ[ℂ]
      AlternatingMap ℂ T ((hsC.internalHom hsA).F (-2)) (Fin 2) where
  toFun α :=
    let B : T →ₗ[ℂ] T →ₗ[ℂ] (hsC.internalHom hsA).F (-2) :=
      { toFun := fun t₀ ↦
          { toFun := fun t₁ ↦
              ⟨internalHomConnection nablaC nablaA t₀ (α t₁).1 -
                internalHomConnection nablaC nablaA t₁ (α t₀).1,
                Submodule.sub_mem _
                  (by simpa [show (-1 : ℤ) - 1 = -2 by rfl] using
                    (hC.internalHom hA).map_mem_F t₀ (α t₁).2)
                  (by simpa [show (-1 : ℤ) - 1 = -2 by rfl] using
                    (hC.internalHom hA).map_mem_F t₁ (α t₀).2)⟩
            map_add' := fun u v ↦ Subtype.ext <| LinearMap.ext fun c ↦ by simp; abel
            map_smul' := fun r u ↦ Subtype.ext <| LinearMap.ext fun c ↦ by simp [smul_sub] }
        map_add' := fun u v ↦ LinearMap.ext fun w ↦ Subtype.ext <|
          LinearMap.ext fun c ↦ by simp; abel
        map_smul' := fun r u ↦ LinearMap.ext fun w ↦ Subtype.ext <|
          LinearMap.ext fun c ↦ by simp [smul_sub] }
    { toFun := fun v ↦ B (v 0) (v 1)
      map_update_add' := fun v i x y ↦ by
        fin_cases i
        · simp [Function.update_self]
        · simp [Function.update_self]
      map_update_smul' := fun v i r x ↦ by
        fin_cases i
        · simp [Function.update_self]
        · simp [Function.update_self]
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        have hv01 : v 0 = v 1 := by
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact hv
          · exact hv.symm
          · exact absurd rfl hij
        rw [hv01]; exact Subtype.ext (sub_self _) }
  map_add' α₁ α₂ := AlternatingMap.ext fun v ↦ Subtype.ext <| LinearMap.ext fun c ↦ by simp; abel
  map_smul' r α := AlternatingMap.ext fun v ↦ Subtype.ext <| LinearMap.ext fun c ↦ by
    simp [smul_sub]

/-- Underlying endomorphism of `deltaExtComplexD1 hC hA α v`. -/
@[simp, grind =] theorem coe_deltaExtComplexD1_apply {hsC : HodgeStructureOn Cℂ ωC nC}
    {hsA : HodgeStructureOn Aℂ ωA nA} {nablaC : T →ₗ[ℂ] Module.End ℂ Cℂ}
    {nablaA : T →ₗ[ℂ] Module.End ℂ Aℂ} (hC : hsC.IsInfinitesimalVariation nablaC)
    (hA : hsA.IsInfinitesimalVariation nablaA) (α : T →ₗ[ℂ] (hsC.internalHom hsA).F (-1))
    (v : Fin 2 → T) :
    (deltaExtComplexD1 hC hA α v : Cℂ →ₗ[ℂ] Aℂ) =
      internalHomConnection nablaC nablaA (v 0) (α (v 1)).1 -
        internalHomConnection nablaC nablaA (v 1) (α (v 0)).1 := by rfl

/-- **Cochain complex identity** $d_1 \circ d_0 = 0$, derived from flatness of
`internalHomConnection`. -/
@[simp] theorem deltaExtComplex_d1_comp_d0 {hsC : HodgeStructureOn Cℂ ωC nC}
    {hsA : HodgeStructureOn Aℂ ωA nA} {nablaC : T →ₗ[ℂ] Module.End ℂ Cℂ}
    {nablaA : T →ₗ[ℂ] Module.End ℂ Aℂ} (hC : hsC.IsInfinitesimalVariation nablaC)
    (hA : hsA.IsInfinitesimalVariation nablaA) :
    deltaExtComplexD1 hC hA ∘ₗ deltaExtComplexD0 hC hA = 0 := by
  refine LinearMap.ext fun s ↦ AlternatingMap.ext fun v ↦ Subtype.ext ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, zero_apply,
    Submodule.coe_zero, coe_deltaExtComplexD1_apply, coe_deltaExtComplexD0_apply]
  exact sub_eq_zero.mpr (DFunLike.congr_fun ((hC.internalHom hA).comp_comm (v 0) (v 1)) s.1)

/-- Coboundaries `range d₀` lie in cocycles `ker d₁`. -/
theorem range_deltaExtComplexD0_le_ker_deltaExtComplexD1 {hsC : HodgeStructureOn Cℂ ωC nC}
    {hsA : HodgeStructureOn Aℂ ωA nA} {nablaC : T →ₗ[ℂ] Module.End ℂ Cℂ}
    {nablaA : T →ₗ[ℂ] Module.End ℂ Aℂ} (hC : hsC.IsInfinitesimalVariation nablaC)
    (hA : hsA.IsInfinitesimalVariation nablaA) :
    LinearMap.range (deltaExtComplexD0 hC hA) ≤ LinearMap.ker (deltaExtComplexD1 hC hA) := by
  rintro _ ⟨s, rfl⟩
  rw [LinearMap.mem_ker, ← LinearMap.comp_apply, deltaExtComplex_d1_comp_d0, LinearMap.zero_apply]

/-- Cohomology group $\ker(d_1) / \mathrm{im}(d_0)$ housing the infinitesimal invariant $\delta e$
of extensions of `hsC` by `hsA`. -/
abbrev DeltaExtensionCohomology {hsC : HodgeStructureOn Cℂ ωC nC}
    {hsA : HodgeStructureOn Aℂ ωA nA} {nablaC : T →ₗ[ℂ] Module.End ℂ Cℂ}
    {nablaA : T →ₗ[ℂ] Module.End ℂ Aℂ} (hC : hsC.IsInfinitesimalVariation nablaC)
    (hA : hsA.IsInfinitesimalVariation nablaA) : Type _ :=
  LinearMap.ker (deltaExtComplexD1 hC hA) ⧸
    (LinearMap.range (deltaExtComplexD0 hC hA)).submoduleOf
      (LinearMap.ker (deltaExtComplexD1 hC hA))

/-- Cocycle $\alpha(\mu_F) \in \ker(d_1)$ attached to a complex Hodge section `μ_F : Cℂ →ₗ[ℂ] Bℂ`
of a horizontal short exact sequence $0 \to A_{\mathbb{C}} \xrightarrow{f} B_{\mathbb{C}}
\xrightarrow{g} C_{\mathbb{C}} \to 0$, uniquely characterized by
$f \circ \alpha(\mu_F)(t) = \nabla_B(t) \circ \mu_F - \mu_F \circ \nabla_C(t)$. -/
noncomputable def deltaExtCocycle {hsC : HodgeStructureOn Cℂ ωC nC}
    {hsA : HodgeStructureOn Aℂ ωA nA} {FB : ℤ → Submodule ℂ Bℂ}
    {f : Aℂ →ₗ[ℂ] Bℂ} {g : Bℂ →ₗ[ℂ] Cℂ}
    (hf_inj : Function.Injective f) (hexact : LinearMap.range f = LinearMap.ker g)
    (hf_strict : ∀ (p : ℤ) (a : Aℂ), f a ∈ FB p ↔ a ∈ hsA.F p)
    {nablaC : T →ₗ[ℂ] Module.End ℂ Cℂ} {nablaB : T →ₗ[ℂ] Module.End ℂ Bℂ}
    {nablaA : T →ₗ[ℂ] Module.End ℂ Aℂ}
    (hC : hsC.IsInfinitesimalVariation nablaC) (hA : hsA.IsInfinitesimalVariation nablaA)
    (hB_comm : ∀ t₁ t₂ : T, Commute (nablaB t₁) (nablaB t₂))
    (hB_trans : ∀ (t : T) (p : ℤ), (FB p).map (nablaB t) ≤ FB (p - 1))
    (hf_horiz : ∀ t : T, nablaB t ∘ₗ f = f ∘ₗ nablaA t)
    (hg_horiz : ∀ t : T, g ∘ₗ nablaB t = nablaC t ∘ₗ g)
    (μ_F : Cℂ →ₗ[ℂ] Bℂ) (hμ_sec : g ∘ₗ μ_F = LinearMap.id)
    (hμ_F : ∀ p : ℤ, (hsC.F p).map μ_F ≤ FB p) :
    LinearMap.ker (deltaExtComplexD1 hC hA) := by
  have hmem_range : ∀ (t : T) (c : Cℂ),
      (nablaB t ∘ₗ μ_F - μ_F ∘ₗ nablaC t) c ∈ LinearMap.range f := fun t c ↦ by
    rw [hexact, LinearMap.mem_ker, LinearMap.sub_apply, map_sub, ← LinearMap.comp_apply,
      ← LinearMap.comp_assoc, hg_horiz t, LinearMap.comp_assoc, ← LinearMap.comp_apply,
      hμ_sec, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, ← LinearMap.comp_apply g μ_F, hμ_sec, LinearMap.id_apply, sub_self]
  let liftFn : T → (Cℂ →ₗ[ℂ] Aℂ) := fun t ↦
    (LinearEquiv.ofInjective f hf_inj).symm.toLinearMap ∘ₗ
      (nablaB t ∘ₗ μ_F - μ_F ∘ₗ nablaC t).codRestrict (LinearMap.range f) (hmem_range t)
  have hlift_eq : ∀ t : T, f ∘ₗ liftFn t = nablaB t ∘ₗ μ_F - μ_F ∘ₗ nablaC t := fun t ↦
    LinearMap.ext fun c ↦ congrArg Subtype.val
      ((LinearEquiv.ofInjective f hf_inj).apply_symm_apply ⟨_, hmem_range t c⟩)
  have hlift_F : ∀ t : T, liftFn t ∈ (hsC.internalHom hsA).F (-1) := fun t ↦ by
    rw [HodgeStructureOn.mem_internalHom_F_iff]
    intro p c hc
    rw [show -1 + p = p - 1 by ring, ← hf_strict]
    change (f ∘ₗ liftFn t) c ∈ FB (p - 1)
    rw [hlift_eq t, LinearMap.sub_apply]
    exact Submodule.sub_mem _ (hB_trans t p ⟨μ_F c, hμ_F p ⟨c, hc, rfl⟩, rfl⟩)
      (hμ_F (p - 1) ⟨nablaC t c, hC.map_mem_F t hc, rfl⟩)
  let α : T →ₗ[ℂ] (hsC.internalHom hsA).F (-1) :=
    { toFun := fun t ↦ ⟨liftFn t, hlift_F t⟩
      map_add' := fun t₁ t₂ ↦ Subtype.ext <| LinearMap.ext fun c ↦ hf_inj <| by
        change (f ∘ₗ liftFn (t₁ + t₂)) c = f (liftFn t₁ c + liftFn t₂ c)
        rw [hlift_eq, map_add f, ← LinearMap.comp_apply f (liftFn t₁),
          ← LinearMap.comp_apply f (liftFn t₂), hlift_eq, hlift_eq]
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_add]
        abel
      map_smul' := fun r t ↦ Subtype.ext <| LinearMap.ext fun c ↦ hf_inj <| by
        change (f ∘ₗ liftFn (r • t)) c = f (r • liftFn t c)
        rw [hlift_eq, map_smul f, ← LinearMap.comp_apply f (liftFn t), hlift_eq]
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_smul,
          smul_sub] }
  refine ⟨α, LinearMap.mem_ker.mpr <| AlternatingMap.ext fun v ↦ Subtype.ext <|
    LinearMap.ext fun c ↦ hf_inj ?_⟩
  simp only [LinearMap.zero_apply, zero_apply, Submodule.coe_zero, map_zero,
    coe_deltaExtComplexD1_apply]
  have hexpand : ∀ s₁ s₂ : T,
      f (internalHomConnection nablaC nablaA s₁ (α s₂).1 c) =
        nablaB s₁ (nablaB s₂ (μ_F c)) - nablaB s₁ (μ_F (nablaC s₂ c)) -
          nablaB s₂ (μ_F (nablaC s₁ c)) + μ_F (nablaC s₂ (nablaC s₁ c)) := fun s₁ s₂ ↦ by
    change f (nablaA s₁ (liftFn s₂ c) - liftFn s₂ (nablaC s₁ c)) = _
    rw [map_sub, ← LinearMap.comp_apply f (nablaA s₁), ← hf_horiz s₁, LinearMap.comp_apply,
      ← LinearMap.comp_apply f (liftFn s₂), ← LinearMap.comp_apply f (liftFn s₂), hlift_eq s₂]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]; abel
  rw [LinearMap.sub_apply, map_sub, hexpand (v 0) (v 1), hexpand (v 1) (v 0)]
  have hB01 : nablaB (v 0) (nablaB (v 1) (μ_F c)) = nablaB (v 1) (nablaB (v 0) (μ_F c)) :=
    DFunLike.congr_fun (hB_comm (v 0) (v 1)) (μ_F c)
  have hC01 : μ_F (nablaC (v 1) (nablaC (v 0) c)) = μ_F (nablaC (v 0) (nablaC (v 1) c)) :=
    congrArg μ_F (DFunLike.congr_fun (hC.comp_comm (v 1) (v 0)) c)
  rw [hB01, hC01]; abel

/-- Defining lifting equation $f \circ \alpha(\mu_F)(t) = \nabla_B(t) \circ \mu_F -
\mu_F \circ \nabla_C(t)$ for `deltaExtCocycle`. -/
@[simp] theorem comp_coe_deltaExtCocycle {hsC : HodgeStructureOn Cℂ ωC nC}
    {hsA : HodgeStructureOn Aℂ ωA nA} {FB : ℤ → Submodule ℂ Bℂ}
    {f : Aℂ →ₗ[ℂ] Bℂ} {g : Bℂ →ₗ[ℂ] Cℂ}
    (hf_inj : Function.Injective f) (hexact : LinearMap.range f = LinearMap.ker g)
    (hf_strict : ∀ (p : ℤ) (a : Aℂ), f a ∈ FB p ↔ a ∈ hsA.F p)
    {nablaC : T →ₗ[ℂ] Module.End ℂ Cℂ} {nablaB : T →ₗ[ℂ] Module.End ℂ Bℂ}
    {nablaA : T →ₗ[ℂ] Module.End ℂ Aℂ}
    (hC : hsC.IsInfinitesimalVariation nablaC) (hA : hsA.IsInfinitesimalVariation nablaA)
    (hB_comm : ∀ t₁ t₂ : T, Commute (nablaB t₁) (nablaB t₂))
    (hB_trans : ∀ (t : T) (p : ℤ), (FB p).map (nablaB t) ≤ FB (p - 1))
    (hf_horiz : ∀ t : T, nablaB t ∘ₗ f = f ∘ₗ nablaA t)
    (hg_horiz : ∀ t : T, g ∘ₗ nablaB t = nablaC t ∘ₗ g)
    (μ_F : Cℂ →ₗ[ℂ] Bℂ) (hμ_sec : g ∘ₗ μ_F = LinearMap.id)
    (hμ_F : ∀ p : ℤ, (hsC.F p).map μ_F ≤ FB p) (t : T) :
    f ∘ₗ ((deltaExtCocycle hf_inj hexact hf_strict hC hA hB_comm hB_trans hf_horiz hg_horiz
        μ_F hμ_sec hμ_F).1 t : Cℂ →ₗ[ℂ] Aℂ) =
      nablaB t ∘ₗ μ_F - μ_F ∘ₗ nablaC t := by
  refine LinearMap.ext fun c ↦ ?_
  have hmem : (nablaB t ∘ₗ μ_F - μ_F ∘ₗ nablaC t) c ∈ LinearMap.range f := by
    rw [hexact, LinearMap.mem_ker, LinearMap.sub_apply, map_sub, ← LinearMap.comp_apply,
      ← LinearMap.comp_assoc, hg_horiz t, LinearMap.comp_assoc, ← LinearMap.comp_apply,
      hμ_sec, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.comp_apply, ← LinearMap.comp_apply g μ_F, hμ_sec, LinearMap.id_apply, sub_self]
  exact congrArg Subtype.val
    ((LinearEquiv.ofInjective f hf_inj).apply_symm_apply
      (⟨(nablaB t ∘ₗ μ_F - μ_F ∘ₗ nablaC t) c, hmem⟩ : LinearMap.range f))

/-- **Coboundary shift law**: modifying a Hodge section `μ_F` by `f ∘ₗ s_F` for
`s_F ∈ (hsC.internalHom hsA).F 0` shifts `deltaExtCocycle` by `deltaExtComplexD0 hC hA s_F`. -/
theorem deltaExtCocycle_add_comp {hsC : HodgeStructureOn Cℂ ωC nC}
    {hsA : HodgeStructureOn Aℂ ωA nA} {FB : ℤ → Submodule ℂ Bℂ}
    {f : Aℂ →ₗ[ℂ] Bℂ} {g : Bℂ →ₗ[ℂ] Cℂ}
    (hf_inj : Function.Injective f) (hexact : LinearMap.range f = LinearMap.ker g)
    (hf_strict : ∀ (p : ℤ) (a : Aℂ), f a ∈ FB p ↔ a ∈ hsA.F p)
    {nablaC : T →ₗ[ℂ] Module.End ℂ Cℂ} {nablaB : T →ₗ[ℂ] Module.End ℂ Bℂ}
    {nablaA : T →ₗ[ℂ] Module.End ℂ Aℂ}
    (hC : hsC.IsInfinitesimalVariation nablaC) (hA : hsA.IsInfinitesimalVariation nablaA)
    (hB_comm : ∀ t₁ t₂ : T, Commute (nablaB t₁) (nablaB t₂))
    (hB_trans : ∀ (t : T) (p : ℤ), (FB p).map (nablaB t) ≤ FB (p - 1))
    (hf_horiz : ∀ t : T, nablaB t ∘ₗ f = f ∘ₗ nablaA t)
    (hg_horiz : ∀ t : T, g ∘ₗ nablaB t = nablaC t ∘ₗ g)
    (μ_F : Cℂ →ₗ[ℂ] Bℂ) (hμ_sec : g ∘ₗ μ_F = LinearMap.id)
    (hμ_F : ∀ p : ℤ, (hsC.F p).map μ_F ≤ FB p)
    (s_F : (hsC.internalHom hsA).F 0)
    (hμ'_sec : g ∘ₗ (μ_F + f ∘ₗ s_F.1) = LinearMap.id)
    (hμ'_F : ∀ p : ℤ, (hsC.F p).map (μ_F + f ∘ₗ s_F.1) ≤ FB p) :
    (deltaExtCocycle hf_inj hexact hf_strict hC hA hB_comm hB_trans hf_horiz hg_horiz
        (μ_F + f ∘ₗ s_F.1) hμ'_sec hμ'_F).1 =
      (deltaExtCocycle hf_inj hexact hf_strict hC hA hB_comm hB_trans hf_horiz hg_horiz
        μ_F hμ_sec hμ_F).1 + deltaExtComplexD0 hC hA s_F := by
  refine LinearMap.ext fun t ↦ Subtype.ext <| LinearMap.ext fun c ↦ hf_inj ?_
  have h1 := DFunLike.congr_fun
    (comp_coe_deltaExtCocycle hf_inj hexact hf_strict hC hA hB_comm hB_trans hf_horiz hg_horiz
      (μ_F + f ∘ₗ s_F.1) hμ'_sec hμ'_F t) c
  have h2 := DFunLike.congr_fun
    (comp_coe_deltaExtCocycle hf_inj hexact hf_strict hC hA hB_comm hB_trans hf_horiz hg_horiz
      μ_F hμ_sec hμ_F t) c
  change (f ∘ₗ ((deltaExtCocycle hf_inj hexact hf_strict hC hA hB_comm hB_trans hf_horiz hg_horiz
      (μ_F + f ∘ₗ s_F.1) hμ'_sec hμ'_F).1 t : Cℂ →ₗ[ℂ] Aℂ)) c =
    f (((deltaExtCocycle hf_inj hexact hf_strict hC hA hB_comm hB_trans hf_horiz hg_horiz
        μ_F hμ_sec hμ_F).1 t : Cℂ →ₗ[ℂ] Aℂ) c +
      (deltaExtComplexD0 hC hA s_F t : Cℂ →ₗ[ℂ] Aℂ) c)
  rw [h1, map_add, ← LinearMap.comp_apply f, h2, coe_deltaExtComplexD0_apply,
    internalHomConnection_apply_apply, map_sub, ← LinearMap.comp_apply f (nablaA t), ← hf_horiz t]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_add]; abel

/-- Any two complex Hodge sections `μ_F` and `μ_F'` define the same cohomology class in
`DeltaExtensionCohomology hC hA`. -/
theorem mk_deltaExtCocycle_eq {hsC : HodgeStructureOn Cℂ ωC nC}
    {hsA : HodgeStructureOn Aℂ ωA nA} {FB : ℤ → Submodule ℂ Bℂ}
    {f : Aℂ →ₗ[ℂ] Bℂ} {g : Bℂ →ₗ[ℂ] Cℂ}
    (hf_inj : Function.Injective f) (hexact : LinearMap.range f = LinearMap.ker g)
    (hf_strict : ∀ (p : ℤ) (a : Aℂ), f a ∈ FB p ↔ a ∈ hsA.F p)
    {nablaC : T →ₗ[ℂ] Module.End ℂ Cℂ} {nablaB : T →ₗ[ℂ] Module.End ℂ Bℂ}
    {nablaA : T →ₗ[ℂ] Module.End ℂ Aℂ}
    (hC : hsC.IsInfinitesimalVariation nablaC) (hA : hsA.IsInfinitesimalVariation nablaA)
    (hB_comm : ∀ t₁ t₂ : T, Commute (nablaB t₁) (nablaB t₂))
    (hB_trans : ∀ (t : T) (p : ℤ), (FB p).map (nablaB t) ≤ FB (p - 1))
    (hf_horiz : ∀ t : T, nablaB t ∘ₗ f = f ∘ₗ nablaA t)
    (hg_horiz : ∀ t : T, g ∘ₗ nablaB t = nablaC t ∘ₗ g)
    (μ_F : Cℂ →ₗ[ℂ] Bℂ) (hμ_sec : g ∘ₗ μ_F = LinearMap.id)
    (hμ_F : ∀ p : ℤ, (hsC.F p).map μ_F ≤ FB p)
    (μ_F' : Cℂ →ₗ[ℂ] Bℂ) (hμ'_sec : g ∘ₗ μ_F' = LinearMap.id)
    (hμ'_F : ∀ p : ℤ, (hsC.F p).map μ_F' ≤ FB p) :
    (Submodule.Quotient.mk
      (deltaExtCocycle hf_inj hexact hf_strict hC hA hB_comm hB_trans hf_horiz hg_horiz
        μ_F' hμ'_sec hμ'_F) : DeltaExtensionCohomology hC hA) =
      Submodule.Quotient.mk
        (deltaExtCocycle hf_inj hexact hf_strict hC hA hB_comm hB_trans hf_horiz hg_horiz
          μ_F hμ_sec hμ_F) := by
  have hdiff : ∀ c : Cℂ, (μ_F' - μ_F) c ∈ LinearMap.range f := fun c ↦ by
    rw [hexact, LinearMap.mem_ker, LinearMap.sub_apply, map_sub, ← LinearMap.comp_apply, hμ'_sec,
      ← LinearMap.comp_apply, hμ_sec, sub_self]
  let s : Cℂ →ₗ[ℂ] Aℂ :=
    (LinearEquiv.ofInjective f hf_inj).symm.toLinearMap ∘ₗ
      (μ_F' - μ_F).codRestrict (LinearMap.range f) hdiff
  have hs_eq : f ∘ₗ s = μ_F' - μ_F := LinearMap.ext fun c ↦
    congrArg Subtype.val ((LinearEquiv.ofInjective f hf_inj).apply_symm_apply ⟨_, hdiff c⟩)
  have hs_mem : s ∈ (hsC.internalHom hsA).F 0 := by
    rw [HodgeStructureOn.mem_internalHom_F_iff]; intro p c hc; rw [zero_add, ← hf_strict]
    change (f ∘ₗ s) c ∈ FB p; rw [hs_eq, LinearMap.sub_apply]
    exact Submodule.sub_mem _ (hμ'_F p ⟨c, hc, rfl⟩) (hμ_F p ⟨c, hc, rfl⟩)
  have hμ'_eq : μ_F' = μ_F + f ∘ₗ s := by rw [hs_eq]; abel
  rw [Submodule.Quotient.eq]
  refine ⟨⟨s, hs_mem⟩, ?_⟩
  change deltaExtComplexD0 hC hA ⟨s, hs_mem⟩ =
    (deltaExtCocycle hf_inj hexact hf_strict hC hA hB_comm hB_trans hf_horiz hg_horiz
        μ_F' hμ'_sec hμ'_F).1 -
      (deltaExtCocycle hf_inj hexact hf_strict hC hA hB_comm hB_trans hf_horiz hg_horiz
        μ_F hμ_sec hμ_F).1
  have hμ'_sec' : g ∘ₗ (μ_F + f ∘ₗ s) = LinearMap.id := hμ'_eq ▸ hμ'_sec
  have hμ'_F' : ∀ p : ℤ, (hsC.F p).map (μ_F + f ∘ₗ s) ≤ FB p := hμ'_eq ▸ hμ'_F
  have hadd := deltaExtCocycle_add_comp hf_inj hexact hf_strict hC hA hB_comm hB_trans
    hf_horiz hg_horiz μ_F hμ_sec hμ_F ⟨s, hs_mem⟩ hμ'_sec' hμ'_F'
  have heq_coc :
      (deltaExtCocycle hf_inj hexact hf_strict hC hA hB_comm hB_trans hf_horiz hg_horiz
        μ_F' hμ'_sec hμ'_F).1 =
      (deltaExtCocycle hf_inj hexact hf_strict hC hA hB_comm hB_trans hf_horiz hg_horiz
        (μ_F + f ∘ₗ s) hμ'_sec' hμ'_F').1 := by
    congr 2
  rw [heq_coc, hadd, add_sub_cancel_left]

/-- **Differentiation of the Carlson parameter (general frame)**: if `μ_ℤ : Cℂ →ₗ[ℂ] Bℂ` satisfies
`nablaB t ∘ₗ μ_ℤ - μ_ℤ ∘ₗ nablaC t = f ∘ₗ de t` and `μ_F - μ_ℤ = f ∘ₗ e`, then
`α(μ_F) t = de t + internalHomConnection nablaC nablaA t e`. -/
theorem deltaExtCocycle_eq_add_internalHomConnection {hsC : HodgeStructureOn Cℂ ωC nC}
    {hsA : HodgeStructureOn Aℂ ωA nA} {FB : ℤ → Submodule ℂ Bℂ}
    {f : Aℂ →ₗ[ℂ] Bℂ} {g : Bℂ →ₗ[ℂ] Cℂ}
    (hf_inj : Function.Injective f) (hexact : LinearMap.range f = LinearMap.ker g)
    (hf_strict : ∀ (p : ℤ) (a : Aℂ), f a ∈ FB p ↔ a ∈ hsA.F p)
    {nablaC : T →ₗ[ℂ] Module.End ℂ Cℂ} {nablaB : T →ₗ[ℂ] Module.End ℂ Bℂ}
    {nablaA : T →ₗ[ℂ] Module.End ℂ Aℂ}
    (hC : hsC.IsInfinitesimalVariation nablaC) (hA : hsA.IsInfinitesimalVariation nablaA)
    (hB_comm : ∀ t₁ t₂ : T, Commute (nablaB t₁) (nablaB t₂))
    (hB_trans : ∀ (t : T) (p : ℤ), (FB p).map (nablaB t) ≤ FB (p - 1))
    (hf_horiz : ∀ t : T, nablaB t ∘ₗ f = f ∘ₗ nablaA t)
    (hg_horiz : ∀ t : T, g ∘ₗ nablaB t = nablaC t ∘ₗ g)
    (μ_F : Cℂ →ₗ[ℂ] Bℂ) (hμ_sec : g ∘ₗ μ_F = LinearMap.id)
    (hμ_F : ∀ p : ℤ, (hsC.F p).map μ_F ≤ FB p)
    {μ_ℤ : Cℂ →ₗ[ℂ] Bℂ} {de : T → (Cℂ →ₗ[ℂ] Aℂ)}
    (hde : ∀ t : T, nablaB t ∘ₗ μ_ℤ - μ_ℤ ∘ₗ nablaC t = f ∘ₗ de t)
    {e : Cℂ →ₗ[ℂ] Aℂ} (he : μ_F - μ_ℤ = f ∘ₗ e) (t : T) :
    ((deltaExtCocycle hf_inj hexact hf_strict hC hA hB_comm hB_trans hf_horiz hg_horiz
        μ_F hμ_sec hμ_F).1 t : Cℂ →ₗ[ℂ] Aℂ) =
      de t + internalHomConnection nablaC nablaA t e := by
  refine LinearMap.ext fun c ↦ hf_inj ?_
  have hcomp := DFunLike.congr_fun
    (comp_coe_deltaExtCocycle hf_inj hexact hf_strict hC hA hB_comm hB_trans hf_horiz hg_horiz
      μ_F hμ_sec hμ_F t) c
  have hμF_eq : μ_F = μ_ℤ + f ∘ₗ e := by rw [← he]; abel
  change (f ∘ₗ _) c = f (de t c + internalHomConnection nablaC nablaA t e c)
  rw [hcomp, hμF_eq]
  have hde_c := DFunLike.congr_fun (hde t) c
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_add, map_sub,
    internalHomConnection_apply_apply] at hde_c ⊢
  have hfA : nablaB t (f (e c)) = f (nablaA t (e c)) := DFunLike.congr_fun (hf_horiz t) (e c)
  rw [hfA]
  calc nablaB t (μ_ℤ c) + f (nablaA t (e c)) - (μ_ℤ (nablaC t c) + f (e (nablaC t c)))
      = (nablaB t (μ_ℤ c) - μ_ℤ (nablaC t c)) + (f (nablaA t (e c)) - f (e (nablaC t c))) := by
          abel
    _ = f (de t c) + (f (nablaA t (e c)) - f (e (nablaC t c))) := by rw [hde_c]

/-- **Differentiation of the Carlson parameter ($\nabla \mu_{\mathbb{Z}} = 0$)**: when `μ_ℤ` is a
$\nabla$-horizontal framing (`nablaB t ∘ₗ μ_ℤ = μ_ℤ ∘ₗ nablaC t`) and `μ_F - μ_ℤ = f ∘ₗ e`,
the cocycle is given directly by `α(μ_F) t = internalHomConnection nablaC nablaA t e`. -/
theorem deltaExtCocycle_eq_internalHomConnection {hsC : HodgeStructureOn Cℂ ωC nC}
    {hsA : HodgeStructureOn Aℂ ωA nA} {FB : ℤ → Submodule ℂ Bℂ}
    {f : Aℂ →ₗ[ℂ] Bℂ} {g : Bℂ →ₗ[ℂ] Cℂ}
    (hf_inj : Function.Injective f) (hexact : LinearMap.range f = LinearMap.ker g)
    (hf_strict : ∀ (p : ℤ) (a : Aℂ), f a ∈ FB p ↔ a ∈ hsA.F p)
    {nablaC : T →ₗ[ℂ] Module.End ℂ Cℂ} {nablaB : T →ₗ[ℂ] Module.End ℂ Bℂ}
    {nablaA : T →ₗ[ℂ] Module.End ℂ Aℂ}
    (hC : hsC.IsInfinitesimalVariation nablaC) (hA : hsA.IsInfinitesimalVariation nablaA)
    (hB_comm : ∀ t₁ t₂ : T, Commute (nablaB t₁) (nablaB t₂))
    (hB_trans : ∀ (t : T) (p : ℤ), (FB p).map (nablaB t) ≤ FB (p - 1))
    (hf_horiz : ∀ t : T, nablaB t ∘ₗ f = f ∘ₗ nablaA t)
    (hg_horiz : ∀ t : T, g ∘ₗ nablaB t = nablaC t ∘ₗ g)
    (μ_F : Cℂ →ₗ[ℂ] Bℂ) (hμ_sec : g ∘ₗ μ_F = LinearMap.id)
    (hμ_F : ∀ p : ℤ, (hsC.F p).map μ_F ≤ FB p)
    {μ_ℤ : Cℂ →ₗ[ℂ] Bℂ} (hμℤ_flat : ∀ t : T, nablaB t ∘ₗ μ_ℤ = μ_ℤ ∘ₗ nablaC t)
    {e : Cℂ →ₗ[ℂ] Aℂ} (he : μ_F - μ_ℤ = f ∘ₗ e) (t : T) :
    ((deltaExtCocycle hf_inj hexact hf_strict hC hA hB_comm hB_trans hf_horiz hg_horiz
        μ_F hμ_sec hμ_F).1 t : Cℂ →ₗ[ℂ] Aℂ) =
      internalHomConnection nablaC nablaA t e := by
  simpa using deltaExtCocycle_eq_add_internalHomConnection hf_inj hexact hf_strict hC hA hB_comm
    hB_trans hf_horiz hg_horiz μ_F hμ_sec hμ_F (de := fun _ ↦ 0)
    (fun s ↦ by rw [hμℤ_flat s, sub_self, LinearMap.comp_zero]) he t

end ComplexCocycle

section MixedShortExactInvariant

variable {Aℤ : Type u₁} {Aℚ : Type v₁} {Aℂ : Type w₁}
  {Bℤ : Type u₂} {Bℚ : Type v₂} {Bℂ : Type w₂}
  {Cℤ : Type u₃} {Cℚ : Type v₃} {Cℂ : Type w₃} {T : Type uT}
  [AddCommGroup Aℤ] [AddCommGroup Aℚ] [Module ℚ Aℚ] [AddCommGroup Aℂ] [Module ℂ Aℂ]
  [AddCommGroup Bℤ] [AddCommGroup Bℚ] [Module ℚ Bℚ] [AddCommGroup Bℂ] [Module ℂ Bℂ]
  [AddCommGroup Cℤ] [AddCommGroup Cℚ] [Module ℚ Cℚ] [AddCommGroup Cℂ] [Module ℂ Cℂ]
  [AddCommGroup T] [Module ℂ T]
  {ιAℚ : Aℤ →ₗ[ℤ] Aℚ} {ιAℂ : Aℤ →ₗ[ℤ] Aℂ}
  {ιBℚ : Bℤ →ₗ[ℤ] Bℚ} {ιBℂ : Bℤ →ₗ[ℤ] Bℂ}
  {ιCℚ : Cℤ →ₗ[ℤ] Cℚ} {ιCℂ : Cℤ →ₗ[ℤ] Cℂ}
  {hAℚ : IsBaseChange ℚ ιAℚ} {hAℂ : IsBaseChange ℂ ιAℂ}
  {hBℚ : IsBaseChange ℚ ιBℚ} {hBℂ : IsBaseChange ℂ ιBℂ}
  {hCℚ : IsBaseChange ℚ ιCℚ} {hCℂ : IsBaseChange ℂ ιCℂ}

/-- Equality of complex kernel and image for a short exact sequence of mixed Hodge structures. -/
theorem exact_toLinearMap_of_rat {mhsA : MixedHodgeStructure hAℚ hAℂ}
    {mhsB : MixedHodgeStructure hBℚ hBℂ} {mhsC : MixedHodgeStructure hCℚ hCℂ}
    (f : MixedHodgeStructure.Hom mhsA mhsB) (g : MixedHodgeStructure.Hom mhsB mhsC)
    (hexact : LinearMap.range f.toRatLinearMap = LinearMap.ker g.toRatLinearMap) :
    LinearMap.range f.toLinearMap = LinearMap.ker g.toLinearMap := by
  rw [f.range_toLinearMap, g.ker_toLinearMap, hexact]

/-- Complex injectivity and Hodge filtration strictness for an injective morphism from a pure
Hodge structure into a mixed Hodge structure. -/
theorem injective_and_strict_of_pure_hom {nA : ℤ} {hsA : HodgeStructure hAℂ nA}
    {mhsB : MixedHodgeStructure hBℚ hBℂ}
    (f : MixedHodgeStructure.Hom (MixedHodgeStructure.ofPure hAℚ hAℂ hsA) mhsB)
    (hf_inj : Function.Injective f.toRatLinearMap) :
    Function.Injective f.toLinearMap ∧
      ∀ (p : ℤ) (a : Aℂ), f.toLinearMap a ∈ mhsB.F p ↔ a ∈ hsA.F p := by
  have hinjC : Function.Injective f.toLinearMap := LinearMap.ker_eq_bot.mp <| by
    rw [f.ker_toLinearMap, LinearMap.ker_eq_bot.mpr hf_inj, rationalToComplexSubmodule_bot]
  refine ⟨hinjC, fun p a ↦ ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩⟩
  · have hmem : f.toLinearMap a ∈ LinearMap.range f.toLinearMap ⊓ mhsB.F p :=
      ⟨LinearMap.mem_range_self _ a, ha⟩
    rw [f.range_inf_F_eq_map_F, MixedHodgeStructure.ofPure_F] at hmem
    obtain ⟨a', ha', heq⟩ := hmem
    exact hinjC heq ▸ ha'
  · rw [MixedHodgeStructure.Hom.toLinearMap_def]
    exact f.map_mem_F p a (by rw [MixedHodgeStructure.ofPure_F]; exact ha)

/-- **Canonical infinitesimal extension invariant $\delta e$** in `DeltaExtensionCohomology hC hA`
attached to any short exact sequence $0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0$ of
infinitesimal variations of mixed Hodge structures with $A$ and $C$ pure (defined unconditionally
without finite-dimensionality via Deligne strictness). -/
noncomputable def deltaExtensionInvariant {nA nC : ℤ} {hsA : HodgeStructure hAℂ nA}
    {hsC : HodgeStructure hCℂ nC} {mhsB : MixedHodgeStructure hBℚ hBℂ}
    (f : MixedHodgeStructure.Hom (MixedHodgeStructure.ofPure hAℚ hAℂ hsA) mhsB)
    (g : MixedHodgeStructure.Hom mhsB (MixedHodgeStructure.ofPure hCℚ hCℂ hsC))
    (hf_inj : Function.Injective f.toRatLinearMap)
    (hg_surj : Function.Surjective g.toRatLinearMap)
    (hexact : LinearMap.range f.toRatLinearMap = LinearMap.ker g.toRatLinearMap)
    {nablaC : T →ₗ[ℂ] Module.End ℂ Cℂ} {nablaB : T →ₗ[ℂ] Module.End ℂ Bℂ}
    {nablaA : T →ₗ[ℂ] Module.End ℂ Aℂ}
    (hC : hsC.IsInfinitesimalVariation nablaC) (hB : mhsB.IsInfinitesimalVariation nablaB)
    (hA : hsA.IsInfinitesimalVariation nablaA)
    (hf_horiz : ∀ t : T, nablaB t ∘ₗ f.toLinearMap = f.toLinearMap ∘ₗ nablaA t)
    (hg_horiz : ∀ t : T, g.toLinearMap ∘ₗ nablaB t = nablaC t ∘ₗ g.toLinearMap) :
    DeltaExtensionCohomology hC hA :=
  let hsec := g.exists_hodgeSection_of_surjective hg_surj
  have hf := injective_and_strict_of_pure_hom f hf_inj
  Submodule.Quotient.mk <|
    deltaExtCocycle hf.1 (exact_toLinearMap_of_rat f g hexact) hf.2 hC hA hB.commute hB.map_F_le
      hf_horiz hg_horiz (Classical.choose hsec) (Classical.choose_spec hsec).1
      (Classical.choose_spec hsec).2

/-- For *any* complex Hodge section `μ_F` of `g`, `deltaExtensionInvariant` equals the cohomology
class of `deltaExtCocycle ... μ_F`. -/
theorem deltaExtensionInvariant_eq_mk_deltaExtCocycle {nA nC : ℤ} {hsA : HodgeStructure hAℂ nA}
    {hsC : HodgeStructure hCℂ nC} {mhsB : MixedHodgeStructure hBℚ hBℂ}
    (f : MixedHodgeStructure.Hom (MixedHodgeStructure.ofPure hAℚ hAℂ hsA) mhsB)
    (g : MixedHodgeStructure.Hom mhsB (MixedHodgeStructure.ofPure hCℚ hCℂ hsC))
    (hf_inj : Function.Injective f.toRatLinearMap)
    (hg_surj : Function.Surjective g.toRatLinearMap)
    (hexact : LinearMap.range f.toRatLinearMap = LinearMap.ker g.toRatLinearMap)
    {nablaC : T →ₗ[ℂ] Module.End ℂ Cℂ} {nablaB : T →ₗ[ℂ] Module.End ℂ Bℂ}
    {nablaA : T →ₗ[ℂ] Module.End ℂ Aℂ}
    (hC : hsC.IsInfinitesimalVariation nablaC) (hB : mhsB.IsInfinitesimalVariation nablaB)
    (hA : hsA.IsInfinitesimalVariation nablaA)
    (hf_horiz : ∀ t : T, nablaB t ∘ₗ f.toLinearMap = f.toLinearMap ∘ₗ nablaA t)
    (hg_horiz : ∀ t : T, g.toLinearMap ∘ₗ nablaB t = nablaC t ∘ₗ g.toLinearMap)
    (μ_F : Cℂ →ₗ[ℂ] Bℂ) (hμ_sec : g.toLinearMap ∘ₗ μ_F = LinearMap.id)
    (hμ_F : ∀ p : ℤ, (hsC.F p).map μ_F ≤ mhsB.F p) :
    deltaExtensionInvariant f g hf_inj hg_surj hexact hC hB hA hf_horiz hg_horiz =
      Submodule.Quotient.mk
        (deltaExtCocycle (injective_and_strict_of_pure_hom f hf_inj).1
          (exact_toLinearMap_of_rat f g hexact)
          (injective_and_strict_of_pure_hom f hf_inj).2 hC hA hB.commute hB.map_F_le
          hf_horiz hg_horiz μ_F hμ_sec hμ_F) :=
  mk_deltaExtCocycle_eq _ _ _ hC hA hB.commute hB.map_F_le hf_horiz hg_horiz
    μ_F hμ_sec hμ_F _ _ _

/-- **Splitting vanishing criterion (complex horizontal Hodge section)**: if `g` admits a complex
Hodge section `μ : Cℂ →ₗ[ℂ] Bℂ` that commutes with `nabla` (`∀ t, nablaB t ∘ₗ μ = μ ∘ₗ nablaC t`),
then `deltaExtensionInvariant = 0`. -/
theorem deltaExtensionInvariant_eq_zero_of_exists_flat_hodgeSection {nA nC : ℤ}
    {hsA : HodgeStructure hAℂ nA} {hsC : HodgeStructure hCℂ nC}
    {mhsB : MixedHodgeStructure hBℚ hBℂ}
    (f : MixedHodgeStructure.Hom (MixedHodgeStructure.ofPure hAℚ hAℂ hsA) mhsB)
    (g : MixedHodgeStructure.Hom mhsB (MixedHodgeStructure.ofPure hCℚ hCℂ hsC))
    (hf_inj : Function.Injective f.toRatLinearMap)
    (hg_surj : Function.Surjective g.toRatLinearMap)
    (hexact : LinearMap.range f.toRatLinearMap = LinearMap.ker g.toRatLinearMap)
    {nablaC : T →ₗ[ℂ] Module.End ℂ Cℂ} {nablaB : T →ₗ[ℂ] Module.End ℂ Bℂ}
    {nablaA : T →ₗ[ℂ] Module.End ℂ Aℂ}
    (hC : hsC.IsInfinitesimalVariation nablaC) (hB : mhsB.IsInfinitesimalVariation nablaB)
    (hA : hsA.IsInfinitesimalVariation nablaA)
    (hf_horiz : ∀ t : T, nablaB t ∘ₗ f.toLinearMap = f.toLinearMap ∘ₗ nablaA t)
    (hg_horiz : ∀ t : T, g.toLinearMap ∘ₗ nablaB t = nablaC t ∘ₗ g.toLinearMap)
    (hsplit : ∃ μ : Cℂ →ₗ[ℂ] Bℂ, g.toLinearMap ∘ₗ μ = LinearMap.id ∧
      (∀ p : ℤ, (hsC.F p).map μ ≤ mhsB.F p) ∧ ∀ t : T, nablaB t ∘ₗ μ = μ ∘ₗ nablaC t) :
    deltaExtensionInvariant f g hf_inj hg_surj hexact hC hB hA hf_horiz hg_horiz = 0 := by
  obtain ⟨μ, hμ_sec, hμ_F, hμ_flat⟩ := hsplit
  rw [deltaExtensionInvariant_eq_mk_deltaExtCocycle f g hf_inj hg_surj hexact hC hB hA
    hf_horiz hg_horiz μ hμ_sec hμ_F]
  have h0 : deltaExtCocycle (injective_and_strict_of_pure_hom f hf_inj).1
      (exact_toLinearMap_of_rat f g hexact)
      (injective_and_strict_of_pure_hom f hf_inj).2 hC hA hB.commute hB.map_F_le
      hf_horiz hg_horiz μ hμ_sec hμ_F = 0 := by
    refine Subtype.ext <| LinearMap.ext fun t ↦ Subtype.ext <| LinearMap.ext fun c ↦
      (injective_and_strict_of_pure_hom f hf_inj).1 ?_
    have hc := DFunLike.congr_fun
      (comp_coe_deltaExtCocycle (injective_and_strict_of_pure_hom f hf_inj).1
        (exact_toLinearMap_of_rat f g hexact)
        (injective_and_strict_of_pure_hom f hf_inj).2 hC hA hB.commute hB.map_F_le
        hf_horiz hg_horiz μ hμ_sec hμ_F t) c
    change (f.toLinearMap ∘ₗ _) c = f.toLinearMap 0
    rw [hc, hμ_flat t, sub_self, LinearMap.zero_apply, map_zero]
  rw [h0, Submodule.Quotient.mk_zero]

/-- **Splitting vanishing criterion (mixed-Hodge section)**: if the extension splits via a
$\nabla$-horizontal morphism of mixed Hodge structures `s : ofPure hsC → mhsB` (`g.comp s = id`),
then `deltaExtensionInvariant = 0`. -/
theorem deltaExtensionInvariant_eq_zero_of_exists_section {nA nC : ℤ}
    {hsA : HodgeStructure hAℂ nA} {hsC : HodgeStructure hCℂ nC}
    {mhsB : MixedHodgeStructure hBℚ hBℂ}
    (f : MixedHodgeStructure.Hom (MixedHodgeStructure.ofPure hAℚ hAℂ hsA) mhsB)
    (g : MixedHodgeStructure.Hom mhsB (MixedHodgeStructure.ofPure hCℚ hCℂ hsC))
    (hf_inj : Function.Injective f.toRatLinearMap)
    (hg_surj : Function.Surjective g.toRatLinearMap)
    (hexact : LinearMap.range f.toRatLinearMap = LinearMap.ker g.toRatLinearMap)
    {nablaC : T →ₗ[ℂ] Module.End ℂ Cℂ} {nablaB : T →ₗ[ℂ] Module.End ℂ Bℂ}
    {nablaA : T →ₗ[ℂ] Module.End ℂ Aℂ}
    (hC : hsC.IsInfinitesimalVariation nablaC) (hB : mhsB.IsInfinitesimalVariation nablaB)
    (hA : hsA.IsInfinitesimalVariation nablaA)
    (hf_horiz : ∀ t : T, nablaB t ∘ₗ f.toLinearMap = f.toLinearMap ∘ₗ nablaA t)
    (hg_horiz : ∀ t : T, g.toLinearMap ∘ₗ nablaB t = nablaC t ∘ₗ g.toLinearMap)
    (hsplit : ∃ s : MixedHodgeStructure.Hom (MixedHodgeStructure.ofPure hCℚ hCℂ hsC) mhsB,
      g.comp s = MixedHodgeStructure.Hom.id (MixedHodgeStructure.ofPure hCℚ hCℂ hsC) ∧
        ∀ t : T, nablaB t ∘ₗ s.toLinearMap = s.toLinearMap ∘ₗ nablaC t) :
    deltaExtensionInvariant f g hf_inj hg_surj hexact hC hB hA hf_horiz hg_horiz = 0 := by
  obtain ⟨s, hs_id, hs_flat⟩ := hsplit
  refine deltaExtensionInvariant_eq_zero_of_exists_flat_hodgeSection f g hf_inj hg_surj hexact
    hC hB hA hf_horiz hg_horiz ⟨s.toLinearMap, ?_, fun p ↦ ?_, hs_flat⟩
  · refine LinearMap.ext fun c ↦ ?_
    simpa using congrArg (fun φ : MixedHodgeStructure.Hom _ _ ↦ φ c) hs_id
  · simpa only [MixedHodgeStructure.ofPure_F] using s.map_F_le p

end MixedShortExactInvariant

section TateKummerWitness

/-- Infinitesimal Kummer connection $\nabla_B(t)(a, c) = (t \cdot c, 0)$ along $T = \mathbb{C}$ on
the Carlson extension of $\mathbb{Z}(0)$ by $\mathbb{Z}(1)$ at $\psi = 0$. -/
@[expose] def tateKummerConnection : ℂ →ₗ[ℂ] Module.End ℂ (ℂ × ℂ) where
  toFun t :=
    { toFun := fun x ↦ (t * x.2, 0)
      map_add' := fun x y ↦ Prod.ext (mul_add t x.2 y.2) (add_zero 0).symm
      map_smul' := fun r x ↦ Prod.ext (by simp; ring) (mul_zero r).symm }
  map_add' t₁ t₂ := LinearMap.ext fun x ↦ Prod.ext (add_mul t₁ t₂ x.2) (add_zero 0).symm
  map_smul' r t := LinearMap.ext fun x ↦ Prod.ext (mul_assoc r t x.2) (smul_zero r).symm

/-- Evaluation of `tateKummerConnection t` at `x : ℂ × ℂ`. -/
@[simp, grind =] theorem tateKummerConnection_apply (t : ℂ) (x : ℂ × ℂ) :
    tateKummerConnection t x = (t * x.2, 0) := rfl

/-- `tateKummerConnection` is an infinitesimal variation of mixed Hodge structure on
`carlsonHomExtension ... (tate 1) (tate 0) ... 0`. -/
theorem isInfinitesimalVariation_tateKummerConnection :
    (carlsonHomExtension (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
      (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap (tate 1) (tate 0)
      (by decide) 0).IsInfinitesimalVariation tateKummerConnection := by
  refine ⟨fun t₁ t₂ ↦ ?_, fun t k ↦ ?_, fun t p ↦ ?_⟩
  · rw [commute_iff_eq]; exact LinearMap.ext fun x ↦ by simp
  · rw [MixedHodgeStructure.WC_def, carlsonHomExtension_WQ, carlsonHomWeightFiltration_def]
    split_ifs
    · rw [rationalToComplexSubmodule_bot, Submodule.map_bot]
    · rw [rationalToComplexSubmodule_prod (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
          (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap,
        rationalToComplexSubmodule_top, rationalToComplexSubmodule_bot]
      rintro _ ⟨⟨a, c⟩, ⟨_, hc⟩, rfl⟩
      have hc0 : c = 0 := hc; subst hc0; simp
    · rw [rationalToComplexSubmodule_top]; exact le_top
  · rintro _ ⟨x, hx, rfl⟩
    rw [carlsonHomExtension_F] at hx ⊢
    rw [SetLike.mem_coe, mem_carlsonHomHodgeFiltration_iff_sub] at hx
    rw [mem_carlsonHomHodgeFiltration_iff_sub]
    rcases le_or_gt p 0 with hp | hp
    · exact ⟨by simp [tate_F, show p - 1 ≤ -1 by omega], Submodule.zero_mem _⟩
    · have hx2 : x.2 = 0 := by
        have hm := hx.2; rwa [show (tate 0).F p = ⊥ by simp [tate_F, hp], Submodule.mem_bot] at hm
      rw [tateKummerConnection_apply, hx2, mul_zero]; exact ⟨by simp, Submodule.zero_mem _⟩

/-- **Non-vanishing witness for $\delta e$**: on the infinitesimal Kummer variation of
$0 \to \mathbb{Z}(1) \to B_0 \to \mathbb{Z}(0) \to 0$, `deltaExtensionInvariant` is nonzero (so no
$\nabla$-horizontal Hodge section exists, even though the pointwise Carlson class is `0`). -/
theorem deltaExtensionInvariant_tateKummer_ne_zero :
    deltaExtensionInvariant
      (carlsonHomInl (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
        (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap (tate 1) (tate 0) (by decide) 0)
      (carlsonHomSnd (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
        (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap (tate 1) (tate 0) (by decide) 0)
      (by rw [carlsonHomInl_toRatLinearMap]; exact LinearMap.inl_injective)
      (show Function.Surjective _ from fun q ↦ ⟨(0, q), by rw [carlsonHomSnd_toRatLinearMap]; rfl⟩)
      (range_carlsonHomInl_eq_ker_carlsonHomSnd _ _ _ _ (tate 1) (tate 0) (by decide) 0)
      ((tate 0).isInfinitesimalVariation_zero (T := ℂ))
      isInfinitesimalVariation_tateKummerConnection
      ((tate 1).isInfinitesimalVariation_zero (T := ℂ))
      (fun t ↦ LinearMap.ext fun a ↦ by simp)
      (fun t ↦ LinearMap.ext fun x ↦ by simp) ≠ 0 := by
  rw [deltaExtensionInvariant_eq_mk_deltaExtCocycle _ _ _ _ _ _ _ _ _ _
    (carlsonHomHodgeSection 0) (LinearMap.ext fun c ↦ by rw [carlsonHomSnd_toLinearMap]; simp)
    (fun p ↦ by rw [carlsonHomExtension_F]; exact map_F_carlsonHomHodgeSection_le _ _ 0 p)]
  rw [ne_eq, Submodule.Quotient.mk_eq_zero]
  rintro ⟨s, hs⟩
  have hs0 : s.1 = 0 := by
    refine LinearMap.ext fun c ↦ ?_
    have hmem := (HodgeStructureOn.mem_internalHom_F_iff (tate 0) (tate 1) s.1).mp s.2 0 c
      (by simp [tate_F])
    rwa [zero_add, show (tate 1).F 0 = ⊥ by simp [tate_F], Submodule.mem_bot] at hmem
  have hd0 : deltaExtComplexD0 ((tate 0).isInfinitesimalVariation_zero (T := ℂ))
      ((tate 1).isInfinitesimalVariation_zero (T := ℂ)) s = 0 := by
    refine LinearMap.ext fun t ↦ Subtype.ext <| LinearMap.ext fun c ↦ ?_
    simp [hs0]
  rw [hd0] at hs
  have heval := DFunLike.congr_fun
    (comp_coe_deltaExtCocycle
      (f := (carlsonHomInl (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
        (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap (tate 1) (tate 0)
        (by decide) 0).toLinearMap)
      (g := (carlsonHomSnd (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap
        (IsBaseChange.linearMap ℤ ℚ) isBaseChange_tateLatticeMap (tate 1) (tate 0)
        (by decide) 0).toLinearMap)
      (injective_and_strict_of_pure_hom _
        (by rw [carlsonHomInl_toRatLinearMap]; exact LinearMap.inl_injective)).1
      (exact_toLinearMap_of_rat _ _
        (range_carlsonHomInl_eq_ker_carlsonHomSnd _ _ _ _ (tate 1) (tate 0) (by decide) 0))
      (injective_and_strict_of_pure_hom _
        (by rw [carlsonHomInl_toRatLinearMap]; exact LinearMap.inl_injective)).2
      ((tate 0).isInfinitesimalVariation_zero (T := ℂ))
      ((tate 1).isInfinitesimalVariation_zero (T := ℂ))
      isInfinitesimalVariation_tateKummerConnection.commute
      isInfinitesimalVariation_tateKummerConnection.map_F_le
      (fun t ↦ LinearMap.ext fun a ↦ by simp)
      (fun t ↦ LinearMap.ext fun x ↦ by simp)
      (carlsonHomHodgeSection 0)
      (LinearMap.ext fun c ↦ by rw [carlsonHomSnd_toLinearMap]; simp)
      (fun p ↦ by rw [carlsonHomExtension_F]; exact map_F_carlsonHomHodgeSection_le _ _ 0 p)
      (1 : ℂ)) (1 : ℂ)
  have hcoc0 := hs.symm
  rw [Submodule.coe_subtype] at hcoc0
  rw [hcoc0] at heval
  have hfst := congrArg Prod.fst heval
  simp [tateKummerConnection] at hfst

/-- Nontriviality witness for `DeltaExtensionCohomology` on $\mathbb{Z}(0)$ and $\mathbb{Z}(1)$. -/
theorem nontrivial_deltaExtensionCohomology_tate :
    Nontrivial (DeltaExtensionCohomology
      ((tate 0).isInfinitesimalVariation_zero (T := ℂ))
      ((tate 1).isInfinitesimalVariation_zero (T := ℂ))) :=
  ⟨_, 0, deltaExtensionInvariant_tateKummer_ne_zero⟩

end TateKummerWitness

end DeltaExtensionInvariant

end TauCeti.Hodge

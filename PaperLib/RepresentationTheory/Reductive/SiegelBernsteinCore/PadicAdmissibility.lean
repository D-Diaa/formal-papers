module

public import PaperLib.RepresentationTheory.Reductive.CartanDecomposition
public import PaperLib.RepresentationTheory.Reductive.Jacquet.Basic
public import PaperLib.RepresentationTheory.Reductive.Jacquet.Frobenius
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Basic
public import PaperLib.RepresentationTheory.SmoothAdmissible.Schur
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.NumberTheory.LocalField.Topology

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Order.Zorn
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Instances.Matrix

/-!
# Iwasawa Jacquet Finite-Generation and Parabolic Admissibility Descent

This module establishes unconditional Jacquet-functor finite generation and parabolic
admissibility descent for smooth representations of locally profinite and `p`-adic reductive groups
under standard Lean axioms:

1. `Representation.IsSmooth.jacquet_fg_of_isIrreducible_iwasawa`: under an Iwasawa decomposition
   `G = P * K₀` with `K₀` compact open, the normalized Jacquet module of any irreducible smooth
   representation is finitely generated over `MonoidAlgebra k M`.
2. `Representation.exists_irreducible_quotient_of_fg_nontrivial`: every nontrivial finitely
   generated representation admits an irreducible quotient.
3. `Representation.isAdmissible_of_not_isSupercuspidalAlong_iwasawa`: parabolic admissibility
   descent via Frobenius reciprocity.
4. `Representation.finrank_eq_one_and_isAdmissible_of_isIrreducible_commGroup`: irreducible smooth
   representations of second-countable commutative groups over uncountable algebraically closed
   fields are 1-dimensional and admissible.
5. Unconditional Borel non-supercuspidal admissibility for `GL_n(F)` and `SL_n(F)`
   (`PadicReductive.isAdmissible_gl_of_not_isSupercuspidal_borel`,
   `PadicReductive.isAdmissible_sl_of_not_isSupercuspidal_borel`) plus a non-degenerate witness on
   `GL_2(ℚ_[3])`.
-/

public section

open ValuativeRel IsNonarchimedeanLocalField
open scoped Topology Pointwise Cardinal

private instance instUncountableComplex : Uncountable ℂ :=
  Function.Embedding.uncountable ⟨Complex.ofReal, Complex.ofReal_injective⟩

/-! ### Section 1: Iwasawa Jacquet Finite-Generation and Parabolic Admissibility Descent -/

namespace PaperLib.Representation

open _root_.Representation

section IwasawaJacquetFG

variable {k G M V : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group M] [AddCommGroup V] [Module k V]

/-- Under an Iwasawa decomposition `G = P * K₀` with `K₀` compact open, the normalized Jacquet
module `Representation.jacquet P π hπ δ ρ` of any irreducible smooth representation `ρ` is finitely
generated as a `MonoidAlgebra k M`-module. -/
theorem IsSmooth.jacquet_fg_of_isIrreducible_iwasawa
    {P : Subgroup G} {π : P →* M} (hπ : Function.Surjective π) (δ : M →* kˣ)
    {K₀ : OpenSubgroup G} (hK₀ : IsCompact (K₀ : Set G))
    (hIwasawa : (P : Set G) * (K₀ : Set G) = Set.univ)
    {ρ : Representation k G V} (hρ : ρ.IsSmooth) [hIrr : ρ.IsIrreducible] :
    Module.Finite (MonoidAlgebra k M) (Representation.jacquet P π hπ δ ρ).asModule := by
  classical
  rw [isSmooth_iff] at hρ
  have _ : Nontrivial V := hIrr.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  obtain ⟨U, hU⟩ := hρ v₀
  obtain ⟨t, ht⟩ := hK₀.elim_finite_subcover (fun x : G ↦ (fun u : G ↦ x * u) '' (U : Set G))
    (fun x ↦ (Homeomorph.mulLeft x).isOpenMap _ U.isOpen)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, 1, U.one_mem, mul_one x⟩)
  let q := Representation.jacquet P π hπ δ ρ
  let gen : Finset q.asModule :=
    t.image fun x ↦ (asModuleEquiv q).symm (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype)
      (ρ x v₀))
  have hspan_V : Submodule.span k (Set.range fun g : G ↦ ρ g v₀) = ⊤ := by
    let S : Subrepresentation ρ :=
      { toSubmodule := Submodule.span k (Set.range fun g : G ↦ ρ g v₀)
        apply_mem_toSubmodule g := by
          have hle : Submodule.span k (Set.range fun x : G ↦ ρ x v₀) ≤
              (Submodule.span k (Set.range fun x : G ↦ ρ x v₀)).comap (ρ g) := by
            rw [Submodule.span_le]
            rintro _ ⟨x, rfl⟩
            rw [SetLike.mem_coe, Submodule.mem_comap, ← mul_apply_eq_comp, ← map_mul]
            exact Submodule.subset_span ⟨g * x, rfl⟩
          exact fun v hv ↦ hle hv }
    have hS_ne : S ≠ ⊥ := fun hbot ↦ hv₀ <| by
      have hv₀_mem : v₀ ∈ S.toSubmodule := Submodule.subset_span ⟨1, by simp⟩
      rwa [hbot, Subrepresentation.toSubmodule_bot, Submodule.mem_bot] at hv₀_mem
    exact congrArg Subrepresentation.toSubmodule
      ((IsSimpleOrder.eq_bot_or_eq_top S).resolve_left hS_ne)
  have hmem_span : ∀ v : V, (asModuleEquiv q).symm
      (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) v) ∈
      Submodule.span (MonoidAlgebra k M) (gen : Set q.asModule) := by
    intro v
    have hv_mem : v ∈ Submodule.span k (Set.range fun g : G ↦ ρ g v₀) :=
      hspan_V.symm ▸ Submodule.mem_top
    induction hv_mem using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨g, rfl⟩ := hy
      obtain ⟨p, hpP, x₀, hx₀K, rfl⟩ := Set.mem_mul.mp (hIwasawa.symm ▸ Set.mem_univ g)
      obtain ⟨x, hxt, hxmem⟩ := Set.mem_iUnion₂.mp (ht hx₀K)
      obtain ⟨u, huU, rfl⟩ := hxmem
      have hρ_eq : ρ (p * (x * u)) v₀ = ρ p (ρ x v₀) := by
        rw [map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp, hU u huU]
      dsimp only
      rw [hρ_eq]
      let p' : P := ⟨p, hpP⟩
      let a : MonoidAlgebra k M := MonoidAlgebra.single (π p') (δ (π p') : k)
      let y₀ : q.asModule := (asModuleEquiv q).symm
        (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) (ρ x v₀))
      have hsmul : a • y₀ = (asModuleEquiv q).symm
          (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) (ρ p (ρ x v₀))) := by
        apply (asModuleEquiv q).injective
        rw [LinearEquiv.apply_symm_apply]
        change q.asAlgebraHom a (asModuleEquiv q y₀) = _
        rw [LinearEquiv.apply_symm_apply]
        simp only [a, q, asAlgebraHom_single, LinearMap.smul_apply, jacquet_apply_mk, p']
        rw [← Units.smul_def, ← mul_smul, mul_inv_cancel, one_smul]
      rw [← hsmul]
      exact Submodule.smul_mem _ a
        (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, hxt, rfl⟩)))
    | zero => simp only [map_zero, Submodule.zero_mem]
    | add _ _ _ _ ih₁ ih₂ => simp only [map_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c y _ ih =>
      simp only [map_smul]
      let z : q.asModule := (asModuleEquiv q).symm
        (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) y)
      have hsm : c • z = MonoidAlgebra.single (1 : M) c • z := by
        apply (asModuleEquiv q).injective
        rw [map_smul]
        change c • asModuleEquiv q z = q.asAlgebraHom (MonoidAlgebra.single 1 c) (asModuleEquiv q z)
        simp only [asAlgebraHom_single, LinearMap.smul_apply, map_one, one_apply_eq_self]
      exact hsm ▸ Submodule.smul_mem _ (MonoidAlgebra.single (1 : M) c) ih
  have hgen_span : Submodule.span (MonoidAlgebra k M) (gen : Set q.asModule) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro w
    obtain ⟨v, hv⟩ := Coinvariants.mk_surjective (ρ.comp (unipotentRad P π).subtype)
      (asModuleEquiv q w)
    rw [show w = (asModuleEquiv q).symm (Coinvariants.mk (ρ.comp (unipotentRad P π).subtype) v)
      by rw [hv, LinearEquiv.symm_apply_apply]]
    exact hmem_span v
  exact Module.Finite.of_fg_top ⟨gen, hgen_span⟩

end IwasawaJacquetFG

section IrreducibleQuotient

universe u v w

variable {k : Type u} {M : Type v} {W : Type w} [Field k] [Group M]
  [AddCommGroup W] [Module k W]

/-- Every nontrivial representation `σ` over a field `k` that is finitely generated as a
`MonoidAlgebra k M`-module admits a surjective intertwining map onto an irreducible representation
in the same universe. -/
theorem exists_irreducible_quotient_of_fg_nontrivial
    {σ : Representation k M W} [Nontrivial W]
    (hfg : Module.Finite (MonoidAlgebra k M) σ.asModule) :
    ∃ (Q : Type w) (_ : AddCommGroup Q) (_ : Module k Q) (τ : Representation k M Q)
      (_ : τ.IsIrreducible) (ψ : IntertwiningMap σ τ), Function.Surjective ψ := by
  classical
  obtain ⟨s, hs⟩ := hfg.fg_top
  let proper : Set (Submodule (MonoidAlgebra k M) σ.asModule) := {S | S ≠ ⊤}
  have hchain : ∀ c ⊆ proper, IsChain (· ≤ ·) c → ∃ ub ∈ proper, ∀ S ∈ c, S ≤ ub := by
    intro c hc hch
    by_cases hne : c.Nonempty
    · refine ⟨sSup c, ?_, fun S hS ↦ le_sSup hS⟩
      intro htop
      have hdir : DirectedOn (· ≤ ·) c := hch.directedOn
      have hmem : ∀ x ∈ s, ∃ S ∈ c, x ∈ S := fun x _ ↦
        (Submodule.mem_sSup_of_directed hne hdir).mp (htop.symm ▸ Submodule.mem_top)
      have hex : ∀ t : Finset σ.asModule, (∀ x ∈ t, ∃ S ∈ c, x ∈ S) →
          ∃ S₀ ∈ c, ∀ x ∈ t, x ∈ S₀ := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; obtain ⟨S₀, hS₀⟩ := hne
                   exact ⟨S₀, hS₀, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
        | @insert a t' _ ih =>
          intro ht
          obtain ⟨S₁, hS₁, hS₁t⟩ := ih fun x hx ↦ ht x (Finset.mem_insert_of_mem hx)
          obtain ⟨S₂, hS₂, haS₂⟩ := ht a (Finset.mem_insert_self a t')
          obtain ⟨S₀, hS₀, h1, h2⟩ := hdir S₁ hS₁ S₂ hS₂
          refine ⟨S₀, hS₀, fun x hx ↦ ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h2 haS₂
          · exact h1 (hS₁t x hx')
      obtain ⟨S₀, hS₀, hS₀_s⟩ := hex s hmem
      exact hc hS₀ (eq_top_iff.mpr (hs ▸ Submodule.span_le.mpr hS₀_s))
    · refine ⟨⊥, ?_, fun S hS ↦ (hne ⟨S, hS⟩).elim⟩
      have _ : Nontrivial σ.asModule := (asModuleEquiv σ).symm.injective.nontrivial
      exact bot_ne_top
  obtain ⟨S_max, hS_max_mem, hS_max⟩ := zorn_le₀ proper hchain
  let S_rep : Subrepresentation σ :=
    { toSubmodule :=
        { carrier := (asModuleEquiv σ) '' (S_max : Set σ.asModule)
          add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
                         exact ⟨x + y, S_max.add_mem hx hy, map_add _ _ _⟩
          zero_mem' := ⟨0, S_max.zero_mem, map_zero _⟩
          smul_mem' c := by
            rintro _ ⟨x, hx, rfl⟩
            refine ⟨MonoidAlgebra.single (1 : M) c • x, S_max.smul_mem _ hx, ?_⟩
            change σ.asAlgebraHom (MonoidAlgebra.single 1 c) (asModuleEquiv σ x) = _
            simp [asAlgebraHom_single] }
      apply_mem_toSubmodule g _ := by
        rintro ⟨x, hx, rfl⟩
        refine ⟨MonoidAlgebra.single g (1 : k) • x, S_max.smul_mem _ hx, ?_⟩
        change σ.asAlgebraHom (MonoidAlgebra.single g 1) (asModuleEquiv σ x) = _
        simp [asAlgebraHom_single] }
  have hS_rep_coatom : IsCoatom S_rep := by
    refine ⟨fun htop ↦ hS_max_mem (Submodule.eq_top_iff'.mpr fun x ↦ ?_), fun T hT ↦ ?_⟩
    · have hx : asModuleEquiv σ x ∈ S_rep.toSubmodule := by
        rw [htop, Subrepresentation.toSubmodule_top]; exact Submodule.mem_top
      obtain ⟨y, hy, hyx⟩ := hx
      exact (asModuleEquiv σ).injective hyx ▸ hy
    · by_contra hT_ne
      let T_mod : Submodule (MonoidAlgebra k M) σ.asModule :=
        { carrier := (asModuleEquiv σ) ⁻¹' (T.toSubmodule : Set W)
          add_mem' := fun {a b} hx hy ↦ by
            change asModuleEquiv σ (a + b) ∈ T.toSubmodule
            rw [map_add]; exact T.toSubmodule.add_mem hx hy
          zero_mem' := by
            change asModuleEquiv σ 0 ∈ T.toSubmodule
            rw [map_zero]; exact T.toSubmodule.zero_mem
          smul_mem' a x hx := by
            change σ.asAlgebraHom a (asModuleEquiv σ x) ∈ T.toSubmodule
            induction a using MonoidAlgebra.induction_linear with
            | zero => simp [T.toSubmodule.zero_mem]
            | add a₁ a₂ ih₁ ih₂ =>
              simp only [map_add, LinearMap.add_apply]
              exact T.toSubmodule.add_mem ih₁ ih₂
            | single g c =>
              simp only [asAlgebraHom_single, LinearMap.smul_apply]
              exact T.toSubmodule.smul_mem c (T.apply_mem_toSubmodule g hx) }
      have hT_mod_ne : T_mod ≠ ⊤ := fun htop ↦ hT_ne <| Subrepresentation.toSubmodule_injective <|
        Submodule.eq_top_iff'.mpr fun v ↦ by
          have hv : (asModuleEquiv σ).symm v ∈ T_mod := htop.symm ▸ Submodule.mem_top
          change asModuleEquiv σ ((asModuleEquiv σ).symm v) ∈ T.toSubmodule at hv
          rwa [LinearEquiv.apply_symm_apply] at hv
      have hle : S_max ≤ T_mod := fun x hx ↦ hT.le ⟨x, hx, rfl⟩
      have heq : S_max = T_mod := le_antisymm hle (hS_max hT_mod_ne hle)
      exact hT.ne <| Subrepresentation.toSubmodule_injective <| Submodule.ext fun v ↦
        ⟨fun hv ↦ hT.le hv, fun hv ↦ by
          have hv' : (asModuleEquiv σ).symm v ∈ T_mod := by
            change asModuleEquiv σ ((asModuleEquiv σ).symm v) ∈ T.toSubmodule
            rwa [LinearEquiv.apply_symm_apply]
          exact ⟨(asModuleEquiv σ).symm v, heq.symm ▸ hv', (asModuleEquiv σ).apply_symm_apply v⟩⟩
  let ψ : IntertwiningMap σ S_rep.quotient :=
    { toLinearMap := S_rep.toSubmodule.mkQ
      isIntertwining' _ := by ext; rfl }
  have hIrr_quot : S_rep.quotient.IsIrreducible := by
    have _ : Nontrivial (Subrepresentation S_rep.quotient) :=
      ⟨⟨⊥, ⊤, fun hbot ↦ hS_rep_coatom.1 <| Subrepresentation.toSubmodule_injective <|
        Submodule.eq_top_iff'.mpr fun v ↦ by
          have hv : (Submodule.Quotient.mk v : W ⧸ S_rep.toSubmodule) ∈
              (⊥ : Subrepresentation S_rep.quotient).toSubmodule := by
            rw [hbot, Subrepresentation.toSubmodule_top]; exact Submodule.mem_top
          exact (Submodule.Quotient.mk_eq_zero _).mp ((Submodule.mem_bot k).mp hv)⟩⟩
    refine ⟨fun Q ↦ ?_⟩
    let P_pre : Subrepresentation σ :=
      { toSubmodule := Q.toSubmodule.comap S_rep.toSubmodule.mkQ
        apply_mem_toSubmodule g _ hv := Q.apply_mem_toSubmodule g hv }
    have hle : S_rep ≤ P_pre := fun v hv ↦ by
      change S_rep.toSubmodule.mkQ v ∈ Q.toSubmodule
      rw [Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).mpr hv]; exact Q.toSubmodule.zero_mem
    rcases eq_or_lt_of_le hle with heq | hlt
    · left
      refine Subrepresentation.toSubmodule_injective ((Submodule.eq_bot_iff _).mpr fun q hq ↦ ?_)
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact heq.symm ▸ (hq : v ∈ P_pre.toSubmodule)
    · right
      refine Subrepresentation.toSubmodule_injective (Submodule.eq_top_iff'.mpr fun q ↦ ?_)
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
      have hv : v ∈ P_pre.toSubmodule := by
        rw [hS_rep_coatom.2 P_pre hlt, Subrepresentation.toSubmodule_top]
        exact Submodule.mem_top
      exact hv
  exact ⟨W ⧸ S_rep.toSubmodule, inferInstance, inferInstance, S_rep.quotient, hIrr_quot, ψ,
    Submodule.mkQ_surjective _⟩

end IrreducibleQuotient

section AdmissibilityDescent

universe u v w uV

variable {k : Type u} {G : Type v} {M : Type w} {V : Type uV}
  [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
  [AddCommGroup V] [Module k V]

/-- **Iwasawa Parabolic Admissibility Descent**: under an Iwasawa decomposition `G = P * K₀` with
`K₀` compact open, `P` closed, `π : P →* M` continuous, open, and surjective, and `δ.ker` open,
if an irreducible smooth representation `ρ` is not supercuspidal along `(P, π)` and every
irreducible smooth representation of `M` is admissible, then `ρ` is admissible. -/
theorem isAdmissible_of_not_isSupercuspidalAlong_iwasawa
    {P : Subgroup G} (hP_closed : IsClosed (P : Set G))
    {π : P →* M} (hπ : Function.Surjective π) (hπ_cont : Continuous π) (hπ_open : IsOpenMap π)
    {δ : M →* kˣ} (hδ_open : IsOpen (δ.ker : Set M))
    {K₀ : OpenSubgroup G} (hK₀ : IsCompact (K₀ : Set G))
    (hIwasawa : (P : Set G) * (K₀ : Set G) = Set.univ)
    {ρ : Representation k G V} (hρ : ρ.IsSmooth) [hIrr : ρ.IsIrreducible]
    (hnsc : ¬ ρ.IsSupercuspidalAlong P π)
    (hM_adm : ∀ (W : Type uV) [AddCommGroup W] [Module k W] (σ : Representation k M W),
      σ.IsSmooth → σ.IsIrreducible → σ.IsAdmissible) :
    ρ.IsAdmissible := by
  have _ : Nontrivial (Coinvariants (ρ.comp (unipotentRad P π).subtype)) :=
    not_subsingleton_iff_nontrivial.mp (by rwa [← isSupercuspidalAlong_iff])
  obtain ⟨W, _, _, σ, hσ_irr, ψ, hψ_surj⟩ := exists_irreducible_quotient_of_fg_nontrivial
    (IsSmooth.jacquet_fg_of_isIrreducible_iwasawa hπ δ hK₀ hIwasawa hρ)
  have hσ_adm : σ.IsAdmissible :=
    hM_adm W σ ((hρ.jacquet hπ hπ_open hδ_open).of_surjective ψ hψ_surj) hσ_irr
  have hIwasawa' : ∃ K : OpenSubgroup G, IsCompact (K : Set G) ∧
      ∀ g : G, ∃ p ∈ P, ∃ x ∈ K, g = p * x :=
    ⟨K₀, hK₀, fun g ↦
      let ⟨p, hp, x, hx, hpx⟩ := Set.mem_mul.mp (hIwasawa.symm ▸ Set.mem_univ g)
      ⟨p, hp, x, hx, hpx.symm⟩⟩
  have hind_adm : (smoothParabolicInd P π δ σ).IsAdmissible :=
    hσ_adm.smoothParabolicInd hP_closed hπ_cont hπ_open hδ_open hIwasawa'
  let Φ : IntertwiningMap ρ (smoothParabolicInd P π δ σ) :=
    (smoothParabolicFrobeniusEquiv P π hπ δ hρ σ).symm ψ
  have hψ_ne : ψ ≠ 0 := fun h0 ↦ by
    have _ : Nontrivial W := hσ_irr.nontrivial
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    obtain ⟨q, rfl⟩ := hψ_surj w
    exact hw (by simp [h0])
  have hΦ_ne : Φ ≠ 0 := fun h0 ↦ hψ_ne
    ((smoothParabolicFrobeniusEquiv P π hπ δ hρ σ).symm.injective (h0.trans (map_zero _).symm))
  have hΦ_inj : Function.Injective Φ := by
    have hker_ne : Φ.ker ≠ ⊤ := fun htop ↦ hΦ_ne <| IntertwiningMap.ext <| LinearMap.ext fun v ↦ by
      have hv : v ∈ Φ.ker.toSubmodule := by
        rw [htop, Subrepresentation.toSubmodule_top]; exact Submodule.mem_top
      exact hv
    change Function.Injective Φ.toLinearMap
    rw [← LinearMap.ker_eq_bot]
    exact congrArg Subrepresentation.toSubmodule
      ((IsSimpleOrder.eq_bot_or_eq_top Φ.ker).resolve_right hker_ne)
  rw [isAdmissible_iff]
  refine ⟨hρ, fun K hK ↦ ?_⟩
  have _ := hind_adm.finite_invariants K hK
  have hinj : Function.Injective (Φ.res K.toSubgroup.subtype).invariantsMap :=
    fun _ _ h ↦ Subtype.ext <| hΦ_inj <| by
      have hval := congrArg
        (Subtype.val : invariants ((smoothParabolicInd P π δ σ).comp K.toSubgroup.subtype) → _) h
      rwa [Representation.IntertwiningMap.coe_invariantsMap_apply,
        Representation.IntertwiningMap.coe_invariantsMap_apply,
        Representation.IntertwiningMap.coe_res] at hval
  exact FiniteDimensional.of_injective (Φ.res K.toSubgroup.subtype).invariantsMap hinj

end AdmissibilityDescent

section CommGroupAdmissibility

universe u v w

/-- Over any uncountable algebraically closed field `k`, every irreducible smooth representation of
a second-countable commutative topological group `M` is 1-dimensional and admissible. -/
theorem finrank_eq_one_and_isAdmissible_of_isIrreducible_commGroup
    {k : Type u} {M : Type v} {V : Type w}
    [Field k] [IsAlgClosed k] [Uncountable k]
    [CommGroup M] [TopologicalSpace M] [SeparatelyContinuousMul M] [SecondCountableTopology M]
    [AddCommGroup V] [Module k V]
    {σ : Representation k M V} (hσ : σ.IsSmooth) [hIrr : σ.IsIrreducible] :
    Module.finrank k V = 1 ∧ σ.IsAdmissible := by
  have hbij := IsIrreducible.algebraMap_intertwiningMap_bijective_of_uncountable hσ
  have hscalar : ∀ m : M, ∃ c : k, ∀ v : V, σ m v = c • v := fun m ↦ by
    obtain ⟨c, hc⟩ := hbij.2
      { toLinearMap := σ m
        isIntertwining' x := by
          ext v; simp only [LinearMap.comp_apply, ← mul_apply_eq_comp, ← map_mul, mul_comm m x] }
    exact ⟨c, fun v ↦ (congrArg (fun f : IntertwiningMap σ σ ↦ f v) hc).symm⟩
  have _ : Nontrivial V := hIrr.nontrivial
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hspan : Submodule.span k {v₀} = ⊤ := by
    let S₀ : Subrepresentation σ :=
      { toSubmodule := Submodule.span k {v₀}
        apply_mem_toSubmodule m v hv := by
          obtain ⟨c, hc⟩ := hscalar m; rw [hc v]; exact Submodule.smul_mem _ c hv }
    rcases IsSimpleOrder.eq_bot_or_eq_top S₀ with hbot | htop
    · exfalso
      have hmem : v₀ ∈ S₀.toSubmodule := Submodule.subset_span (Set.mem_singleton v₀)
      rw [congrArg Subrepresentation.toSubmodule hbot] at hmem
      exact hv₀ ((Submodule.mem_bot k).mp hmem)
    · exact congrArg Subrepresentation.toSubmodule htop
  have hfin1 : Module.finrank k V = 1 := by
    rw [← finrank_top k V, ← hspan, finrank_span_singleton hv₀]
  have _ : FiniteDimensional k V := FiniteDimensional.of_finrank_eq_succ hfin1
  exact ⟨hfin1, isAdmissible_of_finite hσ⟩

end CommGroupAdmissibility

end PaperLib.Representation

/-! ### Concrete Unconditional Borel Non-Supercuspidal Admissibility for `GL_n(F)` and `SL_n(F)` -/

namespace PaperLib.PadicReductive

open PaperLib

section TopologicalHelpers

private lemma isOpenMap_of_continuous_section {P M : Type*}
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [Group M] [TopologicalSpace M]
    (π : P →* M) (s : M →* P) (hs_cont : Continuous s) (hπs : ∀ m, π (s m) = m) :
    IsOpenMap π := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro m ⟨p, hpU, rfl⟩
  let n : P := p * (s (π p))⁻¹
  have hn_ker : π n = 1 := by simp only [n, map_mul, map_inv, hπs, mul_inv_cancel]
  have hpre : IsOpen ((fun y : M ↦ n * s y) ⁻¹' U) := hU.preimage (continuous_const.mul hs_cont)
  have hmem : π p ∈ (fun y : M ↦ n * s y) ⁻¹' U := by
    change n * s (π p) ∈ U; simpa only [n, inv_mul_cancel_right] using hpU
  exact Filter.mem_of_superset (hpre.mem_nhds hmem) fun y hy ↦
    ⟨n * s y, hy, by simp only [map_mul, hn_ker, hπs, one_mul]⟩

private lemma secondCountableTopology_units {R : Type*} [Monoid R] [TopologicalSpace R]
    [SecondCountableTopology R] : SecondCountableTopology Rˣ := by
  have _ : SecondCountableTopology Rᵐᵒᵖ :=
    Topology.IsInducing.secondCountableTopology (f := MulOpposite.unop) ⟨rfl⟩
  exact Units.isEmbedding_embedProduct.secondCountableTopology

private lemma secondCountableTopology_gl (F : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (n : ℕ) :
    SecondCountableTopology (GL (Fin n) F) := by
  have _ : SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))
  exact secondCountableTopology_units

private lemma isClosed_upperTriangularGroup (F : Type*) [Field F] [TopologicalSpace F]
    [T2Space F] (n : ℕ) :
    IsClosed (TauCeti.upperTriangularGroup (Fin n) F : Set (GL (Fin n) F)) := by
  have heq : (TauCeti.upperTriangularGroup (Fin n) F : Set (GL (Fin n) F)) =
      ⋂ (i : Fin n) (j : Fin n) (_ : j < i),
        {g : GL (Fin n) F | (g : Matrix (Fin n) (Fin n) F) i j = 0} := by
    ext g
    simp only [SetLike.mem_coe, TauCeti.UpperTriangularGroup.mem_iff, Matrix.IsUpperTriangular,
      Matrix.BlockTriangular, id_eq, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_eq (Units.continuous_val.matrix_elem i j) continuous_const

private lemma continuous_diag (F : Type*) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    (n : ℕ) :
    Continuous (TauCeti.UpperTriangularGroup.diag (m := Fin n) (R := F)) := by
  refine continuous_pi fun i ↦ ?_
  rw [Units.isEmbedding_embedProduct.continuous_iff]
  refine Continuous.prodMk ?_ (MulOpposite.continuous_op.comp ?_)
  · have hfun : (fun g : TauCeti.upperTriangularGroup (Fin n) F ↦
        ((TauCeti.UpperTriangularGroup.diag g i : Fˣ) : F)) =
        fun g ↦ ((g.1 : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i i :=
      funext fun g ↦ TauCeti.UpperTriangularGroup.diag_apply_val g i
    change Continuous (fun g : TauCeti.upperTriangularGroup (Fin n) F ↦
      ((TauCeti.UpperTriangularGroup.diag g i : Fˣ) : F))
    rw [hfun]
    exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem i i
  · have hfun : (fun g : TauCeti.upperTriangularGroup (Fin n) F ↦
        ((↑(TauCeti.UpperTriangularGroup.diag g i)⁻¹ : Fˣ) : F)) =
        fun g ↦ ((↑(g.1 : GL (Fin n) F)⁻¹ : Matrix (Fin n) (Fin n) F) i i) := funext fun g ↦ by
      have hinv : (TauCeti.UpperTriangularGroup.diag g i)⁻¹ =
          TauCeti.UpperTriangularGroup.diag g⁻¹ i := by rw [map_inv]; rfl
      rw [hinv, TauCeti.UpperTriangularGroup.diag_apply_val]; rfl
    change Continuous (fun g : TauCeti.upperTriangularGroup (Fin n) F ↦
      ((↑(TauCeti.UpperTriangularGroup.diag g i)⁻¹ : Fˣ) : F))
    rw [hfun]
    exact (Units.continuous_val.comp (continuous_inv.comp continuous_subtype_val)).matrix_elem i i

private lemma continuous_diagonalHom (F : Type*) [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] (n : ℕ) :
    Continuous (TauCeti.UpperTriangularGroup.diagonalHom (m := Fin n) (R := F)) := by
  refine Continuous.subtype_mk ?_ _
  rw [Units.isEmbedding_embedProduct.continuous_iff]
  refine Continuous.prodMk ?_ (MulOpposite.continuous_op.comp ?_)
  · refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    change Continuous (fun t : Fin n → Fˣ ↦
      (((TauCeti.UpperTriangularGroup.diagonalHom t : TauCeti.upperTriangularGroup (Fin n) F) :
        GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j)
    have hfun : (fun t : Fin n → Fˣ ↦
        (((TauCeti.UpperTriangularGroup.diagonalHom t : TauCeti.upperTriangularGroup (Fin n) F) :
          GL (Fin n) F) : Matrix (Fin n) (Fin n) F) i j) =
        fun t ↦ if i = j then (t i : F) else 0 := funext fun t ↦ by
      rw [TauCeti.UpperTriangularGroup.coe_diagonalHom, TauCeti.diagGL_coe, Matrix.diagonal_apply]
    rw [hfun]
    split_ifs <;> [exact Units.continuous_val.comp (continuous_apply i); exact continuous_const]
  · refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    change Continuous (fun t : Fin n → Fˣ ↦
      ((↑((TauCeti.UpperTriangularGroup.diagonalHom t : TauCeti.upperTriangularGroup (Fin n) F) :
        GL (Fin n) F)⁻¹ : Matrix (Fin n) (Fin n) F) i j))
    have hfun : (fun t : Fin n → Fˣ ↦
        ((↑((TauCeti.UpperTriangularGroup.diagonalHom t : TauCeti.upperTriangularGroup (Fin n) F) :
          GL (Fin n) F)⁻¹ : Matrix (Fin n) (Fin n) F) i j)) =
        fun t ↦ if i = j then (((t i)⁻¹ : Fˣ) : F) else 0 := funext fun t ↦ by
      rw [TauCeti.UpperTriangularGroup.coe_diagonalHom, ← map_inv, TauCeti.diagGL_coe,
        Matrix.diagonal_apply]; rfl
    rw [hfun]
    split_ifs <;> [exact (Units.continuous_val.comp continuous_inv).comp (continuous_apply i);
      exact continuous_const]

end TopologicalHelpers

section SLBorelDefs

variable {F : Type*} [Field F]

variable (F) in
/-- The upper-triangular Borel subgroup of `SL_n(F)`, defined as the preimage of
`TauCeti.upperTriangularGroup (Fin n) F` along `Matrix.SpecialLinearGroup.toGL`. -/
@[expose] def slUpperTriangularGroup (n : ℕ) : Subgroup (Matrix.SpecialLinearGroup (Fin n) F) :=
  (TauCeti.upperTriangularGroup (Fin n) F).comap Matrix.SpecialLinearGroup.toGL

/-- Definitional unfolding of `PadicReductive.slUpperTriangularGroup`. -/
theorem slUpperTriangularGroup_def (n : ℕ) :
    slUpperTriangularGroup F n =
      (TauCeti.upperTriangularGroup (Fin n) F).comap Matrix.SpecialLinearGroup.toGL :=
  rfl

/-- Membership characterization for `PadicReductive.slUpperTriangularGroup`. -/
@[simp, grind =]
theorem mem_slUpperTriangularGroup_iff {n : ℕ} {g : Matrix.SpecialLinearGroup (Fin n) F} :
    g ∈ slUpperTriangularGroup F n ↔ (g : Matrix (Fin n) (Fin n) F).IsUpperTriangular :=
  TauCeti.UpperTriangularGroup.mem_comap_toGL_iff

variable (F) in
/-- The diagonal torus of `SL_n(F)`, consisting of diagonal tuples `d : Fin n → Fˣ` with product
`∏ i, d i = 1`. -/
@[expose] def slDiagonalTorus (n : ℕ) : Subgroup (Fin n → Fˣ) where
  carrier := {d : Fin n → Fˣ | ∏ i : Fin n, d i = 1}
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Finset.prod_congr rfl fun i _ ↦ Pi.mul_apply a b i, Finset.prod_mul_distrib, ha, hb,
      mul_one]
  one_mem' := by simp
  inv_mem' {a} ha := by
    rw [Set.mem_ofPred_eq] at ha ⊢
    rw [Finset.prod_congr rfl fun i _ ↦ Pi.inv_apply a i, Finset.prod_inv_distrib, ha, inv_one]

/-- Definitional unfolding of `PadicReductive.slDiagonalTorus`. -/
theorem slDiagonalTorus_def (n : ℕ) :
    (slDiagonalTorus F n : Set (Fin n → Fˣ)) = {d : Fin n → Fˣ | ∏ i : Fin n, d i = 1} :=
  rfl

/-- Membership characterization for `PadicReductive.slDiagonalTorus`. -/
@[simp, grind =]
theorem mem_slDiagonalTorus_iff {n : ℕ} {d : Fin n → Fˣ} :
    d ∈ slDiagonalTorus F n ↔ ∏ i : Fin n, d i = 1 :=
  Iff.rfl

variable (F) in
/-- The diagonal projection homomorphism from the upper-triangular Borel subgroup of `SL_n(F)`
onto its diagonal torus `slDiagonalTorus F n`. -/
def slDiagHom (n : ℕ) : slUpperTriangularGroup F n →* slDiagonalTorus F n where
  toFun b :=
    ⟨TauCeti.UpperTriangularGroup.diag ⟨Matrix.SpecialLinearGroup.toGL b.1, b.2⟩, by
      rw [mem_slDiagonalTorus_iff]
      apply Units.ext
      change Units.coeHom F (∏ i : Fin n, _) = 1
      rw [map_prod]
      have hdiag : ∀ i : Fin n,
          Units.coeHom F (TauCeti.UpperTriangularGroup.diag
            ⟨Matrix.SpecialLinearGroup.toGL b.1, b.2⟩ i) =
            (b.1 : Matrix (Fin n) (Fin n) F) i i := fun i ↦
        TauCeti.UpperTriangularGroup.diag_apply_val _ i
      simp_rw [hdiag]
      rw [← Matrix.det_of_isUpperTriangular (mem_slUpperTriangularGroup_iff.mp b.2), b.1.2]⟩
  map_one' := Subtype.ext <| by
    have hone : (⟨Matrix.SpecialLinearGroup.toGL (1 : slUpperTriangularGroup F n).1,
        (1 : slUpperTriangularGroup F n).2⟩ : TauCeti.upperTriangularGroup (Fin n) F) = 1 :=
      Subtype.ext (map_one Matrix.SpecialLinearGroup.toGL)
    change TauCeti.UpperTriangularGroup.diag _ = 1
    rw [hone, map_one]
  map_mul' b₁ b₂ := Subtype.ext <| by
    have hmul : (⟨Matrix.SpecialLinearGroup.toGL (b₁ * b₂).1, (b₁ * b₂).2⟩ :
        TauCeti.upperTriangularGroup (Fin n) F) =
        ⟨Matrix.SpecialLinearGroup.toGL b₁.1, b₁.2⟩ *
          ⟨Matrix.SpecialLinearGroup.toGL b₂.1, b₂.2⟩ :=
      Subtype.ext (map_mul Matrix.SpecialLinearGroup.toGL b₁.1 b₂.1)
    change TauCeti.UpperTriangularGroup.diag _ = _
    rw [hmul, map_mul]; rfl

/-- Pointwise evaluation of `PadicReductive.slDiagHom`. -/
@[simp, grind =]
theorem coe_slDiagHom_apply {n : ℕ} (b : slUpperTriangularGroup F n) (i : Fin n) :
    (((slDiagHom F n b : slDiagonalTorus F n) : Fin n → Fˣ) i : F) =
      (b.1 : Matrix (Fin n) (Fin n) F) i i := by
  dsimp only [slDiagHom]
  exact TauCeti.UpperTriangularGroup.diag_apply_val ⟨Matrix.SpecialLinearGroup.toGL b.1, b.2⟩ i

end SLBorelDefs

section GLAndSLBorelAdmissibility

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma isCompact_integralOpenSubgroup (n : ℕ) :
    IsCompact (Matrix.GeneralLinearGroup.integralOpenSubgroup F n : Set (GL (Fin n) F)) := by
  have heq : (Matrix.GeneralLinearGroup.integralOpenSubgroup F n : Set (GL (Fin n) F)) =
      (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F] : Set (GL (Fin n) F)) :=
    Set.ext fun g ↦ Matrix.GeneralLinearGroup.mem_integralOpenSubgroup_iff n g
  rw [heq]
  exact Matrix.GeneralLinearGroup.isCompact_integralSubgroup n

/-- **Unconditional Borel Non-Supercuspidal Admissibility for `GL_n(F)`**: for any non-archimedean
local field `F`, any `n : ℕ`, and any irreducible smooth `ℂ`-representation `ρ` of `GL (Fin n) F`
whose Borel Jacquet module is nonzero (`¬ ρ.IsSupercuspidalAlong B diag`), `ρ` is admissible
under standard Lean axioms. -/
theorem isAdmissible_gl_of_not_isSupercuspidal_borel (n : ℕ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GL (Fin n) F) V} (hρ : ρ.IsSmooth) [ρ.IsIrreducible]
    (hnsc : ¬ ρ.IsSupercuspidalAlong (TauCeti.upperTriangularGroup (Fin n) F)
      TauCeti.UpperTriangularGroup.diag) :
    ρ.IsAdmissible := by
  have _ : SecondCountableTopology Fˣ := secondCountableTopology_units
  have hIwasawa : (TauCeti.upperTriangularGroup (Fin n) F : Set (GL (Fin n) F)) *
      (Matrix.GeneralLinearGroup.integralOpenSubgroup F n : Set (GL (Fin n) F)) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun g ↦ by
      obtain ⟨b, hb, k, hk, rfl⟩ := Matrix.GeneralLinearGroup.exists_iwasawa_upper F n g
      exact Set.mem_mul.mpr ⟨b, hb, k,
        (Matrix.GeneralLinearGroup.mem_integralOpenSubgroup_iff n k).mpr hk, rfl⟩
  refine Representation.isAdmissible_of_not_isSupercuspidalAlong_iwasawa
    (δ := (1 : (Fin n → Fˣ) →* ℂˣ))
    (isClosed_upperTriangularGroup F n)
    TauCeti.UpperTriangularGroup.diag_surjective
    (continuous_diag F n)
    (isOpenMap_of_continuous_section _ _ (continuous_diagonalHom F n)
      TauCeti.UpperTriangularGroup.diag_diagonalHom)
    (by simp [MonoidHom.ker_one])
    (isCompact_integralOpenSubgroup n)
    hIwasawa hρ hnsc fun W _ _ σ hσ hσ_irr ↦
      (Representation.finrank_eq_one_and_isAdmissible_of_isIrreducible_commGroup hσ).2

/-- **Unconditional Borel Non-Supercuspidal Admissibility for `SL_n(F)`**: for any non-archimedean
local field `F`, any `n : ℕ`, and any irreducible smooth `ℂ`-representation `ρ` of
`Matrix.SpecialLinearGroup (Fin n) F` with nonzero Borel Jacquet module, `ρ` is admissible under
standard Lean axioms. -/
theorem isAdmissible_sl_of_not_isSupercuspidal_borel (n : ℕ)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (Matrix.SpecialLinearGroup (Fin n) F) V}
    (hρ : ρ.IsSmooth) [ρ.IsIrreducible]
    (hnsc : ¬ ρ.IsSupercuspidalAlong (slUpperTriangularGroup F n) (slDiagHom F n)) :
    ρ.IsAdmissible := by
  have _ : SecondCountableTopology Fˣ := secondCountableTopology_units
  have _ : SecondCountableTopology (slDiagonalTorus F n) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  let sDiag : slDiagonalTorus F n →* slUpperTriangularGroup F n :=
    { toFun d :=
        ⟨⟨(TauCeti.diagGL d.1 : Matrix (Fin n) (Fin n) F), by
            rw [TauCeti.diagGL_coe, Matrix.det_diagonal]
            have h1 : Units.coeHom F (∏ i : Fin n, d.1 i) = 1 := by
              rw [mem_slDiagonalTorus_iff.mp d.2, map_one]
            simpa only [map_prod, Units.coeHom_apply] using h1⟩,
          mem_slUpperTriangularGroup_iff.mpr fun i j hij ↦ by
            change (TauCeti.diagGL d.1 : Matrix (Fin n) (Fin n) F) i j = 0
            rw [TauCeti.diagGL_coe,
              Matrix.diagonal_apply_ne _ (ne_of_gt (show j < i from hij))]⟩
      map_one' := Subtype.ext <| Subtype.ext <| by
        change (TauCeti.diagGL (1 : Fin n → Fˣ) : Matrix (Fin n) (Fin n) F) = 1
        rw [map_one, Units.val_one]
      map_mul' d₁ d₂ := Subtype.ext <| Subtype.ext <| by
        change (TauCeti.diagGL (d₁.1 * d₂.1) : Matrix (Fin n) (Fin n) F) =
          (TauCeti.diagGL d₁.1 : Matrix (Fin n) (Fin n) F) *
            (TauCeti.diagGL d₂.1 : Matrix (Fin n) (Fin n) F)
        rw [map_mul, Units.val_mul] }
  have hsect : ∀ d : slDiagonalTorus F n, slDiagHom F n (sDiag d) = d := fun d ↦
    Subtype.ext <| funext fun i ↦ Units.ext <| by
      rw [coe_slDiagHom_apply]
      change (TauCeti.diagGL d.1 : Matrix (Fin n) (Fin n) F) i i = (d.1 i : F)
      rw [TauCeti.diagGL_coe, Matrix.diagonal_apply_eq]
  have hsDiag_cont : Continuous sDiag := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    have hfun : (fun d : slDiagonalTorus F n ↦ ((sDiag d).1 : Matrix (Fin n) (Fin n) F)) =
        fun d ↦ (((TauCeti.UpperTriangularGroup.diagonalHom d.1 :
          TauCeti.upperTriangularGroup (Fin n) F) : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) :=
      funext fun d ↦ (congrArg Units.val (TauCeti.UpperTriangularGroup.coe_diagonalHom d.1)).symm
    exact hfun ▸ Units.continuous_val.comp (continuous_subtype_val.comp
      ((continuous_diagonalHom F n).comp continuous_subtype_val))
  have hπ_cont : Continuous (slDiagHom F n) := Continuous.subtype_mk
    ((continuous_diag F n).comp
      (((Matrix.SpecialLinearGroup.continuous_toGL (n := Fin n) (R := F)).comp
        continuous_subtype_val).subtype_mk _)) _
  let K₀ : OpenSubgroup (Matrix.SpecialLinearGroup (Fin n) F) :=
    (Matrix.GeneralLinearGroup.integralOpenSubgroup F n).comap
      Matrix.SpecialLinearGroup.toGL Matrix.SpecialLinearGroup.continuous_toGL
  have hK₀_comp : IsCompact (K₀ : Set (Matrix.SpecialLinearGroup (Fin n) F)) :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_toGL (n := Fin n) (R :=
      F)).isProperMap.isCompact_preimage
      (isCompact_integralOpenSubgroup n)
  have hIwasawa : (slUpperTriangularGroup F n : Set (Matrix.SpecialLinearGroup (Fin n) F)) *
      (K₀ : Set (Matrix.SpecialLinearGroup (Fin n) F)) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun g ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · refine Set.mem_mul.mpr ⟨1, (slUpperTriangularGroup F 0).one_mem, 1, K₀.one_mem, ?_⟩
        ext i; exact Fin.elim0 i
      · obtain ⟨b, hb, k, hk, hbk⟩ := Matrix.GeneralLinearGroup.exists_iwasawa_upper F n g.toGL
        have hdet_mul : (b : Matrix (Fin n) (Fin n) F).det *
            (k : Matrix (Fin n) (Fin n) F).det = 1 := by
          have h1 := congrArg (fun x : GL (Fin n) F ↦ (x : Matrix (Fin n) (Fin n) F).det) hbk
          simpa [Matrix.det_mul, g.prop] using h1.symm
        let udet : Fˣ := Units.mk0 (k : Matrix (Fin n) (Fin n) F).det
          (right_ne_zero_of_mul_eq_one hdet_mul)
        have hdet_mem : (udet : F) ∈ 𝒪[F] := by
          have hkO := (Matrix.GeneralLinearGroup.mem_integralSubgroup_iff.mp hk).1
          rw [show (udet : F) = (k : Matrix (Fin n) (Fin n) F).det from rfl, Matrix.det_apply]
          exact sum_mem fun σ _ ↦ zsmul_mem (prod_mem fun i _ ↦ hkO (σ i) i) _
        have hdet_inv_mem : ((udet⁻¹ : Fˣ) : F) ∈ 𝒪[F] := by
          have hkO := (Matrix.GeneralLinearGroup.mem_integralSubgroup_iff.mp hk).2
          have hinv_det : (((k⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)).det =
              ((udet⁻¹ : Fˣ) : F) := by
            have hmul : (k : Matrix (Fin n) (Fin n) F).det *
                (((k⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)).det = 1 := by
              rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
            exact mul_left_cancel₀ udet.ne_zero (hmul.trans (Units.mul_inv udet).symm)
          rw [← hinv_det, Matrix.det_apply]
          exact sum_mem fun σ _ ↦ zsmul_mem (prod_mem fun i _ ↦ hkO (σ i) i) _
        let d : Fin n → Fˣ := fun i ↦ if i = ⟨0, hn⟩ then udet else 1
        let D : GL (Fin n) F := TauCeti.diagGL d
        have hD_det : (D : Matrix (Fin n) (Fin n) F).det = (udet : F) := by
          rw [TauCeti.diagGL_coe, Matrix.det_diagonal, Finset.prod_eq_single ⟨0, hn⟩]
          · simp [d]
          · intro i _ hi; simp [d, hi]
          · intro h0; exact absurd (Finset.mem_univ _) h0
        have hD_int : D ∈ Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F] := by
          rw [Matrix.GeneralLinearGroup.mem_integralSubgroup_iff]
          refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
          · rw [TauCeti.diagGL_coe, Matrix.diagonal_apply]
            split_ifs with hij
            · subst hij; dsimp [d]; split_ifs
              · exact hdet_mem
              · exact one_mem _
            · exact zero_mem _
          · have hDinv : ((D⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) =
                Matrix.diagonal fun i ↦ (((d i)⁻¹ : Fˣ) : F) := by
              change (((TauCeti.diagGL d)⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) = _
              rw [← map_inv, TauCeti.diagGL_coe]; rfl
            rw [hDinv, Matrix.diagonal_apply]
            split_ifs with hij
            · subst hij; dsimp [d]; split_ifs
              · exact hdet_inv_mem
              · exact one_mem _
            · exact zero_mem _
        let b' : Matrix.SpecialLinearGroup (Fin n) F :=
          ⟨((b * D : GL (Fin n) F) : Matrix (Fin n) (Fin n) F), by
            rw [Units.val_mul, Matrix.det_mul, hD_det]; exact hdet_mul⟩
        let k' : Matrix.SpecialLinearGroup (Fin n) F :=
          ⟨((D⁻¹ * k : GL (Fin n) F) : Matrix (Fin n) (Fin n) F), by
            rw [Units.val_mul, Matrix.det_mul]
            have hDinv_det : (((D⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)).det =
                ((udet⁻¹ : Fˣ) : F) := by
              have hmul : (D : Matrix (Fin n) (Fin n) F).det *
                  (((D⁻¹ : GL (Fin n) F) : Matrix (Fin n) (Fin n) F)).det = 1 := by
                rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
                  Matrix.det_one]
              rw [hD_det] at hmul
              exact mul_left_cancel₀ udet.ne_zero (hmul.trans (Units.mul_inv udet).symm)
            rw [hDinv_det]; exact Units.inv_mul udet⟩
        have hb'_mem : b' ∈ slUpperTriangularGroup F n := by
          rw [mem_slUpperTriangularGroup_iff]
          have hD_ut : D ∈ TauCeti.upperTriangularGroup (Fin n) F := by
            rw [TauCeti.UpperTriangularGroup.mem_iff]
            intro i j hij
            rw [TauCeti.diagGL_coe, Matrix.diagonal_apply_ne _ (ne_of_gt (show j < i from hij))]
          exact TauCeti.UpperTriangularGroup.mem_iff.mp
            ((TauCeti.upperTriangularGroup (Fin n) F).mul_mem hb hD_ut)
        have hk'_mem : k' ∈ K₀ := by
          change k'.toGL ∈ Matrix.GeneralLinearGroup.integralOpenSubgroup F n
          rw [Matrix.GeneralLinearGroup.mem_integralOpenSubgroup_iff]
          have hEq : k'.toGL = D⁻¹ * k := Units.ext rfl
          rw [hEq]
          exact (Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]).mul_mem
            ((Matrix.GeneralLinearGroup.integralSubgroup (Fin n) 𝒪[F]).inv_mem hD_int) hk
        refine Set.mem_mul.mpr ⟨b', hb'_mem, k', hk'_mem, ?_⟩
        apply Matrix.SpecialLinearGroup.toGL_injective
        have hEq : (b' * k').toGL = (b * D) * (D⁻¹ * k) := Units.ext rfl
        rw [hEq, mul_assoc, ← mul_assoc D D⁻¹ k, mul_inv_cancel, one_mul, ← hbk]
  refine Representation.isAdmissible_of_not_isSupercuspidalAlong_iwasawa
    (δ := (1 : slDiagonalTorus F n →* ℂˣ))
    ((isClosed_upperTriangularGroup F n).preimage Matrix.SpecialLinearGroup.continuous_toGL)
    (fun d ↦ ⟨sDiag d, hsect d⟩) hπ_cont
    (isOpenMap_of_continuous_section _ sDiag hsDiag_cont hsect)
    (by simp [MonoidHom.ker_one]) hK₀_comp hIwasawa hρ hnsc fun W _ _ σ hσ hσ_irr ↦
      (Representation.finrank_eq_one_and_isAdmissible_of_isIrreducible_commGroup hσ).2

end GLAndSLBorelAdmissibility


/-! ### Non-Degenerate Witness -/

section Witnesses

/-- Non-degenerate witness for Borel non-supercuspidal admissibility on `GL_2(ℚ_[3])`: the trivial
1-dimensional `ℂ`-representation of `GL_2(ℚ_[3])` is smooth, irreducible, not supercuspidal along
the upper-triangular Borel subgroup, and admissible. -/
private theorem gl_padicThree_borel_admissible_witness :
    let ρ := Representation.trivial ℂ (GL (Fin 2) ℚ_[3]) ℂ
    ρ.IsSmooth ∧ ρ.IsIrreducible ∧
    ¬ ρ.IsSupercuspidalAlong (TauCeti.upperTriangularGroup (Fin 2) ℚ_[3])
      TauCeti.UpperTriangularGroup.diag ∧
    ρ.IsAdmissible := by
  intro ρ
  have hsm : ρ.IsSmooth := Representation.isSmooth_trivial
  have hIrr : ρ.IsIrreducible := by
    have _ : Nontrivial (Subrepresentation ρ) :=
      ⟨⟨⊥, ⊤, fun h ↦ bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩⟩
    refine ⟨fun S ↦ ?_⟩
    by_cases h0 : S.toSubmodule = ⊥
    · left; exact Subrepresentation.toSubmodule_injective h0
    · right
      refine Subrepresentation.toSubmodule_injective (Submodule.eq_top_iff'.mpr fun x ↦ ?_)
      obtain ⟨c, hcS, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
      rw [show x = (x * c⁻¹) • c by rw [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]]
      exact S.toSubmodule.smul_mem _ hcS
  have hnsc : ¬ ρ.IsSupercuspidalAlong (TauCeti.upperTriangularGroup (Fin 2) ℚ_[3])
      TauCeti.UpperTriangularGroup.diag := by
    rw [Representation.isSupercuspidalAlong_iff_jacquetSubmodule_eq_top]
    intro htop
    have hbot : Representation.jacquetSubmodule (TauCeti.upperTriangularGroup (Fin 2) ℚ_[3])
        TauCeti.UpperTriangularGroup.diag ρ = ⊥ := by
      rw [Representation.jacquetSubmodule_def, Representation.Coinvariants.ker,
        Submodule.span_eq_bot]
      rintro _ ⟨⟨_, v⟩, rfl⟩; exact sub_self v
    exact bot_ne_top (hbot.symm.trans htop)
  exact ⟨hsm, hIrr, hnsc, isAdmissible_gl_of_not_isSupercuspidal_borel 2 hsm hnsc⟩


end Witnesses

end PaperLib.PadicReductive

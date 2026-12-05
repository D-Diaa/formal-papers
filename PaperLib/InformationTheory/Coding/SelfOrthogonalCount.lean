/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.BilinearForm.CotangentLagrangian
public import PaperLib.LinearAlgebra.BilinearForm.WittExtension
public import TauCeti.InformationTheory.Coding.EuclideanDual

import PaperLib.FieldTheory.QuadraticForm.FiniteWitt.UInvariant

/-!
# Isotropic Subspaces and Euclidean Self-Orthogonal Linear Codes

Exact enumeration of nonzero isotropic vectors and `k`-dimensional isotropic subspaces of a
finite-dimensional nondegenerate symmetric bilinear space `(V, B)` over a finite field `F` with
`(2 : F) ≠ 0`, specialized to Euclidean self-orthogonal linear codes `C ≤ F^ι`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `LinearMap.BilinForm.HasMaxWittIndex`: a bilinear space `(V, B)` admits a `B`-isotropic
  subspace `U` with `2 * Module.finrank F U = Module.finrank F V`.

## Main results

* `LinearMap.BilinForm.HasMaxWittIndex.even_finrank`,
  `LinearMap.BilinForm.IsometryEquiv.hasMaxWittIndex_iff`,
  `LinearMap.BilinForm.hasMaxWittIndex_prod_iff_right`,
  `LinearMap.BilinForm.ker_restrict_orthogonal_eq_comap`,
  `LinearMap.BilinForm.hasMaxWittIndex_quotientKer_orthogonal_iff`: parity of dimension,
  isometry invariance, orthogonal direct-sum cancellation, radical pullback, and preservation of
  maximal Witt index under isotropic-line quotient reduction.
* `LinearMap.BilinForm.natCard_isotropic_vec_odd`,
  `LinearMap.BilinForm.natCard_isotropic_vec_even_of_hasMaxWittIndex`,
  `LinearMap.BilinForm.natCard_isotropic_vec_even_of_not_hasMaxWittIndex`: exact counts of
  nonzero isotropic vectors in odd- and even-dimensional nondegenerate symmetric bilinear spaces.
* `LinearMap.BilinForm.natCard_isIsotropic_finrank_zero`,
  `LinearMap.BilinForm.natCard_isIsotropic_of_two_mul_gt`,
  `LinearMap.BilinForm.natCard_isIsotropic_mul_odd`,
  `LinearMap.BilinForm.natCard_isIsotropic_mul_even_of_hasMaxWittIndex`,
  `LinearMap.BilinForm.natCard_isIsotropic_mul_even_of_not_hasMaxWittIndex`: product mass
  formulas for `k`-dimensional isotropic subspaces.
* `Submodule.isIsotropic_dotProductBilin_iff`,
  `Submodule.hasMaxWittIndex_dotProductBilin_iff_isSquare`,
  `Submodule.exists_isSelfDual_iff_isSquare`,
  `Submodule.natCard_isSelfOrthogonal_and_finrank_eq_*`,
  `Submodule.cast_natCard_isSelfOrthogonal_and_finrank_eq_*`: specialization to Euclidean
  self-orthogonal and self-dual linear codes over finite fields of odd characteristic, including
  rational-quotient mass formulas and concrete ternary and quinary evaluations.

## References

* V. Pless, *The number of isotropic subspaces in a finite geometry*, Atti della Accademia
  Nazionale dei Lincei. Rendiconti (1965), Zbl 0136.42002.
* K. H. Kim and Y. H. Park, *The mass formula of self-orthogonal codes over `GF(q)`*, Korean
  Journal of Mathematics **25** (2017), no. 2, 201–215, doi:10.11568/kjm.2017.25.2.201,
  Zbl 1437.94100.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library, North-Holland, Amsterdam, 1977, ISBN 0-444-85193-3,
  doi:10.1016/s0924-6509(08)x7030-8, Zbl 0369.94008.
* G. Nebe, E. M. Rains, and N. J. A. Sloane, *Self-Dual Codes and Invariant Theory*, Algorithms
  and Computation in Mathematics, Springer, Berlin, 2006, doi:10.1007/3-540-30731-1.

## Tags

isotropic subspace, Witt index, bilinear form, self-orthogonal code, self-dual code, mass formula
-/

public section

namespace LinearMap.BilinForm

open PaperLib.LinearMap.BilinForm (IsIsotropic isIsotropic_iff_le isIsotropic_iff_forall
  isIsotropic_span_iff isIsotropic_bot orthogonal_prod)

section MaxWittIndex

variable {F V V₁ V₂ : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]

/-- A bilinear form $B$ on $V$ has maximal Witt index if $V$ admits a $B$-isotropic subspace $U$
satisfying $2 \dim_F U = \dim_F V$. -/
def HasMaxWittIndex (B : LinearMap.BilinForm F V) : Prop :=
  ∃ U : Submodule F V, IsIsotropic B U ∧ 2 * Module.finrank F U = Module.finrank F V

/-- Unapplied definitional equality for `LinearMap.BilinForm.HasMaxWittIndex`. -/
theorem hasMaxWittIndex_def (B : LinearMap.BilinForm F V) :
    B.HasMaxWittIndex =
      (∃ U : Submodule F V, IsIsotropic B U ∧ 2 * Module.finrank F U = Module.finrank F V) :=
  HasMaxWittIndex.eq_def B

/-- Equivalence characterization of `LinearMap.BilinForm.HasMaxWittIndex`. -/
@[simp, grind =]
theorem hasMaxWittIndex_iff {B : LinearMap.BilinForm F V} :
    B.HasMaxWittIndex ↔
      ∃ U : Submodule F V, IsIsotropic B U ∧ 2 * Module.finrank F U = Module.finrank F V := by
  rw [hasMaxWittIndex_def]

/-- Any bilinear space admitting a half-dimensional isotropic subspace has even dimension. -/
theorem HasMaxWittIndex.even_finrank {B : LinearMap.BilinForm F V} (h : B.HasMaxWittIndex) :
    Even (Module.finrank F V) := by
  rcases h with ⟨U, -, hdim⟩; exact ⟨Module.finrank F U, by omega⟩

/-- `HasMaxWittIndex` is invariant under isometric isomorphism of bilinear spaces. -/
theorem IsometryEquiv.hasMaxWittIndex_iff {B₁ : LinearMap.BilinForm F V₁}
    {B₂ : LinearMap.BilinForm F V₂} (e : B₁.IsometryEquiv B₂) :
    B₁.HasMaxWittIndex ↔ B₂.HasMaxWittIndex := by
  simp only [LinearMap.BilinForm.hasMaxWittIndex_iff]
  refine ⟨fun ⟨U, hU, _⟩ ↦ ⟨U.map e.toLinearEquiv.toLinearMap,
      PaperLib.LinearMap.BilinForm.IsometryEquiv.isIsotropic_map_iff e |>.mpr hU, ?_⟩,
    fun ⟨U, hU, _⟩ ↦ ⟨U.map e.symm.toLinearEquiv.toLinearMap,
      PaperLib.LinearMap.BilinForm.IsometryEquiv.isIsotropic_map_iff e.symm |>.mpr hU, ?_⟩⟩
  · have := (Submodule.equivMapOfInjective e.toLinearEquiv.toLinearMap e.injective U).finrank_eq
    have := e.toLinearEquiv.finrank_eq; omega
  · have := (Submodule.equivMapOfInjective e.symm.toLinearEquiv.toLinearMap
      e.symm.injective U).finrank_eq
    have := e.symm.toLinearEquiv.finrank_eq; omega

private lemma orthogonal_sup_eq_inf (B : LinearMap.BilinForm F V) (S T : Submodule F V) :
    B.orthogonal (S ⊔ T) = B.orthogonal S ⊓ B.orthogonal T := by
  refine le_antisymm (le_inf (B.orthogonal_le le_sup_left) (B.orthogonal_le le_sup_right)) ?_
  intro x hx y hy; rcases Submodule.mem_sup.mp hy with ⟨u, hu, v, hv, rfl⟩
  rw [map_add, LinearMap.add_apply, hx.1 u hu, hx.2 v hv, add_zero]

end MaxWittIndex

section QuotientReduction

variable {F V V₁ V₂ : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
  [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]

/-- If $(V_1, B_1)$ and $(V_2, B_2)$ are nondegenerate and $B_1$ has maximal Witt index, then
$B_1 \perp B_2$ has maximal Witt index iff $B_2$ has maximal Witt index. -/
theorem hasMaxWittIndex_prod_iff_right {B₁ : LinearMap.BilinForm F V₁}
    {B₂ : LinearMap.BilinForm F V₂} (hnd₁ : B₁.Nondegenerate) (hnd₂ : B₂.Nondegenerate)
    (hmax₁ : B₁.HasMaxWittIndex) : (B₁.prod B₂).HasMaxWittIndex ↔ B₂.HasMaxWittIndex := by
  rcases hmax₁ with ⟨L₁, hL₁_iso, hL₁_dim⟩
  refine ⟨fun ⟨U, hU_iso, hU_dim⟩ ↦ ?_, fun ⟨U₂, hU₂_iso, hU₂_dim⟩ ↦ ?_⟩
  · have hnd : (B₁.prod B₂).Nondegenerate := nondegenerate_prod_iff.mpr ⟨hnd₁, hnd₂⟩
    have hL₁_orth := (hL₁_iso.isLagrangian_of_two_mul_finrank_eq hnd₁ hL₁_dim).orthogonal_eq
    have hU_orth := (hU_iso.isLagrangian_of_two_mul_finrank_eq hnd hU_dim).orthogonal_eq
    let f := (LinearMap.snd F V₁ V₂).domRestrict (U ⊓ (L₁.prod ⊤))
    refine ⟨LinearMap.range f, ?_, ?_⟩
    · rw [isIsotropic_iff_forall]
      rintro _ ⟨⟨⟨x₁, x₂⟩, hxU, hxL, -⟩, rfl⟩ _ ⟨⟨⟨y₁, y₂⟩, hyU, hyL, -⟩, rfl⟩
      have h0 := isIsotropic_iff_forall.mp hU_iso _ hxU _ hyU
      rwa [prod_apply, isIsotropic_iff_forall.mp hL₁_iso x₁ hxL y₁ hyL, zero_add] at h0
    · have hker_eq : LinearMap.ker f = (U ⊓ (L₁.prod ⊥)).comap (U ⊓ (L₁.prod ⊤)).subtype := by
        ext ⟨⟨x₁, x₂⟩, hxU, hxL, -⟩; exact ⟨fun h ↦ ⟨hxU, hxL, h⟩, fun h ↦ h.2.2⟩
      have hker_dim : Module.finrank F (LinearMap.ker f) =
          Module.finrank F ↥(U ⊓ (L₁.prod (⊥ : Submodule F V₂))) := by
        rw [hker_eq, (Submodule.comapSubtypeEquivOfLe
          (inf_le_inf_left U (Submodule.prod_mono le_rfl bot_le))).finrank_eq]
      have hdim_M : Module.finrank F ↥(U ⊓ (L₁.prod (⊤ : Submodule F V₂))) =
          Module.finrank F (V₁ × V₂) -
            Module.finrank F ↥(U ⊔ (L₁.prod (⊥ : Submodule F V₂))) := by
        rw [← show (B₁.prod B₂).orthogonal (U ⊔ (L₁.prod ⊥)) = U ⊓ (L₁.prod ⊤) by
            rw [orthogonal_sup_eq_inf, hU_orth, orthogonal_prod, hL₁_orth, orthogonal_bot],
          (B₁.prod B₂).finrank_orthogonal hnd]
      have := Submodule.finrank_le (U ⊔ (L₁.prod (⊥ : Submodule F V₂)))
      have := Submodule.finrank_sup_add_finrank_inf_eq U (L₁.prod (⊥ : Submodule F V₂))
      have hdim_L : Module.finrank F ↥(L₁.prod (⊥ : Submodule F V₂)) = Module.finrank F L₁ := by
        rw [(Submodule.prodEquiv L₁ (⊥ : Submodule F V₂)).finrank_eq, Module.finrank_prod,
          _root_.finrank_bot, add_zero]
      have := LinearMap.finrank_range_add_finrank_ker f
      have := Module.finrank_prod (R := F) (M := V₁) (M' := V₂); omega
  · refine ⟨L₁.prod U₂, hL₁_iso.prod hU₂_iso, ?_⟩
    rw [(Submodule.prodEquiv L₁ U₂).finrank_eq, Module.finrank_prod, Module.finrank_prod]; omega

/-- In a finite-dimensional reflexive nondegenerate bilinear space $(V, B)$, the radical of
$B.\mathrm{restrict}\,(B.\mathrm{orthogonal}\, L)$ is the pullback of $L$. -/
theorem ker_restrict_orthogonal_eq_comap {B : LinearMap.BilinForm F V} (hB : B.IsRefl)
    (hnd : B.Nondegenerate) (L : Submodule F V) :
    LinearMap.ker (B.restrict (B.orthogonal L)) = L.comap (B.orthogonal L).subtype := by
  ext x; have h1 : x ∈ LinearMap.ker (B.restrict (B.orthogonal L)) ↔
      (x : V) ∈ B.orthogonal (B.orthogonal L) := by
    rw [LinearMap.mem_ker, LinearMap.ext_iff, mem_orthogonal_iff]
    exact ⟨fun hx y hy ↦ hB _ _ (hx ⟨y, hy⟩), fun hx ⟨y, hy⟩ ↦ hB _ _ (hx y hy)⟩
  rw [h1, B.orthogonal_orthogonal hnd hB L, Submodule.mem_comap, Submodule.coe_subtype]

private lemma finrank_map_mkQ_of_le {W : Type*} [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {K M : Submodule F W} (hKM : K ≤ M) :
    Module.finrank F ↥(M.map K.mkQ) + Module.finrank F K = Module.finrank F M := by
  let g := K.mkQ.domRestrict M
  have hrng : LinearMap.range g = M.map K.mkQ := by ext; simp [g]
  have hker : LinearMap.ker g = K.comap M.subtype := by ext ⟨_, _⟩; simp [g]
  have hrn := LinearMap.finrank_range_add_finrank_ker g
  rwa [hrng, hker, (Submodule.comapSubtypeEquivOfLe hKM).finrank_eq] at hrn

private def isoSubspaceQuotientEquiv {B : LinearMap.BilinForm F V} (hB : B.IsRefl)
    (hnd : B.Nondegenerate) {L : Submodule F V} (hL : IsIsotropic B L)
    (hL_dim : Module.finrank F L = 1) (k : ℕ) :
    {C : Submodule F V // L ≤ C ∧ IsIsotropic B C ∧ Module.finrank F C = k + 1} ≃
      {D : Submodule F (B.orthogonal L ⧸ LinearMap.ker (B.restrict (B.orthogonal L))) //
        IsIsotropic (IsRefl.quotientKer (B := B.restrict (B.orthogonal L))
          (fun x y h ↦ hB x y h)) D ∧ Module.finrank F D = k} := by
  have hK₀ := ker_restrict_orthogonal_eq_comap hB hnd L
  have hLW : L ≤ B.orthogonal L := isIsotropic_iff_le.mp hL
  have hK₀_dim : Module.finrank F ↥(LinearMap.ker (B.restrict (B.orthogonal L))) = 1 := by
    rw [hK₀, (Submodule.comapSubtypeEquivOfLe hLW).finrank_eq, hL_dim]
  have hK₀_le : ∀ D : Submodule F (↥(B.orthogonal L) ⧸
      LinearMap.ker (B.restrict (B.orthogonal L))),
      LinearMap.ker (B.restrict (B.orthogonal L)) ≤
        D.comap (LinearMap.ker (B.restrict (B.orthogonal L))).mkQ :=
    fun D x hx ↦ by simp [(Submodule.Quotient.mk_eq_zero _).mpr hx, zero_mem]
  refine
    { toFun := fun ⟨C, hLC, hC_iso, hC_dim⟩ ↦ ⟨(C.comap (B.orthogonal L).subtype).map
        (LinearMap.ker (B.restrict (B.orthogonal L))).mkQ,
        by rw [isIsotropic_iff_forall]; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
           exact isIsotropic_iff_forall.mp hC_iso x hx y hy,
        by have hCW : C ≤ B.orthogonal L :=
             (isIsotropic_iff_le.mp hC_iso).trans (B.orthogonal_le hLC)
           have := finrank_map_mkQ_of_le (F := F) (hK₀ ▸ Submodule.comap_mono hLC)
           rw [hK₀_dim, (Submodule.comapSubtypeEquivOfLe hCW).finrank_eq, hC_dim] at this; omega⟩
      invFun := fun ⟨D, hD_iso, hD_dim⟩ ↦ ⟨(D.comap (LinearMap.ker
        (B.restrict (B.orthogonal L))).mkQ).map (B.orthogonal L).subtype,
        by have hmap : (LinearMap.ker (B.restrict (B.orthogonal L))).map
               (B.orthogonal L).subtype = L := by
             rw [hK₀, Submodule.map_comap_subtype, inf_eq_right.mpr hLW]
           exact hmap.symm.trans_le (Submodule.map_mono (hK₀_le D)),
        by rw [isIsotropic_iff_forall]; rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
           exact isIsotropic_iff_forall.mp hD_iso _ hx _ hy,
        by have := finrank_map_mkQ_of_le (F := F) (hK₀_le D)
           rw [Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _), hD_dim, hK₀_dim,
             (Submodule.equivMapOfInjective (B.orthogonal L).subtype
               (B.orthogonal L).injective_subtype _).finrank_eq] at this; omega⟩
      left_inv := fun ⟨C, hLC, hC_iso, _⟩ ↦ Subtype.ext <| by
        have hCW : C ≤ B.orthogonal L :=
          (isIsotropic_iff_le.mp hC_iso).trans (B.orthogonal_le hLC)
        dsimp only; rw [Submodule.comap_map_eq, Submodule.ker_mkQ,
          sup_eq_left.mpr (hK₀ ▸ Submodule.comap_mono hLC), Submodule.map_comap_subtype,
          inf_eq_right.mpr hCW]
      right_inv := fun ⟨D, _, _⟩ ↦ Subtype.ext <| by
        dsimp only; rw [Submodule.comap_map_eq_of_injective (B.orthogonal L).injective_subtype,
          Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _)] }

/-- In an even-dimensional reflexive nondegenerate bilinear space $(V, B)$, passing to the radical
quotient of an isotropic line preserves `HasMaxWittIndex`. -/
theorem hasMaxWittIndex_quotientKer_orthogonal_iff {B : LinearMap.BilinForm F V} (hB : B.IsRefl)
    (hnd : B.Nondegenerate) {L : Submodule F V} (hL : IsIsotropic B L)
    (hL_dim : Module.finrank F L = 1) (heven : Even (Module.finrank F V)) :
    (IsRefl.quotientKer (B := B.restrict (B.orthogonal L))
      (fun x y h ↦ hB x y h)).HasMaxWittIndex ↔ B.HasMaxWittIndex := by
  rcases heven with ⟨m, hm⟩
  have hLW : L ≤ B.orthogonal L := isIsotropic_iff_le.mp hL
  have h2le : 2 ≤ Module.finrank F V := by
    have := B.two_mul_finrank_le_finrank_of_le_orthogonal hnd hLW; omega
  have hW_dim : Module.finrank F ↥(B.orthogonal L) = 2 * m - 1 := by
    rw [B.finrank_orthogonal hnd L, hL_dim]; omega
  have hK₀_dim : Module.finrank F ↥(LinearMap.ker (B.restrict (B.orthogonal L))) = 1 := by
    rw [ker_restrict_orthogonal_eq_comap hB hnd L,
      (Submodule.comapSubtypeEquivOfLe hLW).finrank_eq, hL_dim]
  have hQ_dim : Module.finrank F (↥(B.orthogonal L) ⧸
      LinearMap.ker (B.restrict (B.orthogonal L))) = 2 * (m - 1) := by
    have := Submodule.finrank_quotient_add_finrank (LinearMap.ker (B.restrict (B.orthogonal L)))
    omega
  let e := isoSubspaceQuotientEquiv hB hnd hL hL_dim (m - 1)
  refine ⟨fun ⟨D, hD_iso, hD_dim⟩ ↦ ?_, fun ⟨U, hU_iso, hU_dim⟩ ↦ ?_⟩
  · obtain ⟨C, -, hC_iso, hC_dim⟩ := e.symm ⟨D, hD_iso, by omega⟩; exact ⟨C, hC_iso, by omega⟩
  · have hU_orth := (hU_iso.isLagrangian_of_two_mul_finrank_eq hnd hU_dim).orthogonal_eq
    have hU₁_iso : IsIsotropic B ((U ⊓ B.orthogonal L) ⊔ L) := by
      rw [isIsotropic_iff_forall]; intro x hx y hy
      rcases Submodule.mem_sup.mp hx with ⟨u, ⟨huU, huW⟩, l, hlL, rfl⟩
      rcases Submodule.mem_sup.mp hy with ⟨u', ⟨hu'U, hu'W⟩, l', hl'L, rfl⟩
      simp [isIsotropic_iff_forall.mp hU_iso u huU u' hu'U,
        isIsotropic_iff_forall.mp hL l hlL l' hl'L, hu'W l hlL, hB l' u (huW l' hl'L)]
    have hU₁_dim : Module.finrank F ↥((U ⊓ B.orthogonal L) ⊔ L) = (m - 1) + 1 := by
      have hg1 := Submodule.finrank_sup_add_finrank_inf_eq (U ⊓ B.orthogonal L) L
      rw [inf_assoc, inf_eq_right.mpr hLW, hL_dim] at hg1
      have hdim_UW : Module.finrank F ↥(U ⊓ B.orthogonal L) =
          Module.finrank F V - Module.finrank F ↥(U ⊔ L) := by
        rw [← show B.orthogonal (U ⊔ L) = U ⊓ B.orthogonal L by
            rw [orthogonal_sup_eq_inf, hU_orth], B.finrank_orthogonal hnd]
      have := Submodule.finrank_le (U ⊔ L)
      have hg2 := Submodule.finrank_sup_add_finrank_inf_eq U L; rw [hL_dim] at hg2; omega
    obtain ⟨D, hD_iso, hD_dim⟩ := e ⟨(U ⊓ B.orthogonal L) ⊔ L, le_sup_right, hU₁_iso, hU₁_dim⟩
    exact ⟨D, hD_iso, by omega⟩

end QuotientReduction

section IsotropicVectorCount

private def hyperbolicForm {F : Type*} [Field F] : LinearMap.BilinForm F (F × F) :=
  LinearMap.mk₂ F (fun p q ↦ p.1 * q.2 + p.2 * q.1)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

private lemma hyperbolicForm_apply {F : Type*} [Field F] (p q : F × F) :
    hyperbolicForm p q = p.1 * q.2 + p.2 * q.1 := rfl

private lemma hyperbolicForm_nondegenerate {F : Type*} [Field F] :
    (hyperbolicForm (F := F)).Nondegenerate := by
  have hL : (hyperbolicForm (F := F)).SeparatingLeft := fun ⟨_, _⟩ h ↦
    Prod.ext (by simpa [hyperbolicForm_apply] using h (0, 1))
      (by simpa [hyperbolicForm_apply] using h (1, 0))
  refine ⟨hL, fun ⟨x, y⟩ h ↦ hL ⟨x, y⟩ fun ⟨u, v⟩ ↦ ?_⟩
  have huv := h (u, v); rw [hyperbolicForm_apply] at huv ⊢; linear_combination huv

private lemma hyperbolicForm_hasMaxWittIndex {F : Type*} [Field F] :
    (hyperbolicForm (F := F)).HasMaxWittIndex :=
  ⟨F ∙ ((1 : F), (0 : F)),
    by rw [isIsotropic_span_iff]; rintro _ rfl _ rfl; rw [hyperbolicForm_apply]; ring,
    by rw [finrank_span_singleton (fun h ↦ one_ne_zero (congrArg Prod.fst h)),
      Module.finrank_prod, Module.finrank_self]⟩

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma one_lt_natCard_field : 1 < Nat.card F := by
  cases nonempty_fintype F; rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card

private lemma natCard_ne_zero {α : Type*} [Finite α] [Zero α] :
    Nat.card {x : α // x ≠ 0} = Nat.card α - 1 := by
  classical
  have heq := Nat.card_congr (Equiv.sumCompl (fun x : α ↦ x = 0))
  have : Subsingleton {x : α // x = 0} := ⟨fun ⟨_, h1⟩ ⟨_, h2⟩ ↦ Subtype.ext (h1.trans h2.symm)⟩
  have : Nonempty {x : α // x = 0} := ⟨⟨0, rfl⟩⟩
  rw [Nat.card_sum, Nat.card_unique] at heq; exact eq_tsub_of_add_eq (add_comm _ _ |>.trans heq)

private lemma natCard_hyperbolic_prod_isotropic_vec {U₀ : Type*} [AddCommGroup U₀] [Module F U₀]
    [FiniteDimensional F U₀] (h2 : (2 : F) ≠ 0) (B₀ : LinearMap.BilinForm F U₀) :
    Nat.card {p : (F × F) × U₀ // p ≠ 0 ∧ 2 * p.1.1 * p.1.2 + B₀ p.2 p.2 = 0} =
      (Nat.card F - 1) * Nat.card F ^ Module.finrank F U₀ + (Nat.card F - 1) +
        Nat.card F * Nat.card {u : U₀ // u ≠ 0 ∧ B₀ u u = 0} := by
  classical
  have hcard : Nat.card {p : (F × F) × U₀ // p ≠ 0 ∧ 2 * p.1.1 * p.1.2 + B₀ p.2 p.2 = 0} =
      Nat.card (({y : F // y ≠ 0} × U₀) ⊕
        ({x : F // x ≠ 0} ⊕ (F × {u : U₀ // u ≠ 0 ∧ B₀ u u = 0}))) := by
    refine (Nat.card_congr
      { toFun := Sum.elim
          (fun ⟨⟨y, hy⟩, u⟩ ↦ ⟨((-B₀ u u / (2 * y), y), u),
            fun h ↦ hy (congrArg (fun q : (F × F) × U₀ ↦ q.1.2) h),
            by field_simp [h2, hy]; ring⟩)
          (Sum.elim
            (fun ⟨x, hx⟩ ↦ ⟨((x, 0), 0),
              fun h ↦ hx (congrArg (fun q : (F × F) × U₀ ↦ q.1.1) h), by simp⟩)
            (fun ⟨x, ⟨u, hu0, huu⟩⟩ ↦ ⟨((x, 0), u),
              fun h ↦ hu0 (congrArg Prod.snd h), by simpa using huu⟩))
        invFun := fun ⟨⟨⟨x, y⟩, u⟩, hp0, hpp⟩ ↦
          if hy : y = 0 then
            if hu : u = 0 then Sum.inr (Sum.inl ⟨x, fun hx ↦ hp0 (by subst hx hy hu; rfl)⟩)
            else Sum.inr (Sum.inr (x, ⟨u, hu, by simpa [hy] using hpp⟩))
          else Sum.inl (⟨y, hy⟩, u)
        left_inv := ?_, right_inv := ?_ }).symm
    · rintro (⟨⟨y, hy⟩, u⟩ | ⟨x, _⟩ | ⟨x, ⟨u, hu0, _⟩⟩) <;> simp [*]
    · rintro ⟨⟨⟨x, y⟩, u⟩, hp0, hpp⟩; dsimp only at hpp ⊢; split_ifs with hy hu
      · subst hy hu; rfl
      · subst hy; rfl
      · have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
        simp only [Sum.elim_inl]
        exact Subtype.ext (Prod.ext (Prod.ext
          (mul_right_cancel₀ h2y (by field_simp [h2y]; linear_combination -hpp)) rfl) rfl)
  have : Finite U₀ := Module.finite_of_finite F
  rw [hcard, Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_prod,
    natCard_ne_zero, Module.natCard_eq_pow_finrank (K := F) (V := U₀)]; omega

private lemma exists_hyperbolic_split {B : LinearMap.BilinForm F V} (h2 : (2 : F) ≠ 0)
    (hB : B.IsSymm) (hnd : B.Nondegenerate) {e₁ : V} (he₁ : e₁ ≠ 0) (hiso₁ : B e₁ e₁ = 0) :
    ∃ U₀ : Submodule F V, (B.restrict U₀).IsSymm ∧ (B.restrict U₀).Nondegenerate ∧
      Module.finrank F U₀ + 2 = Module.finrank F V ∧
      ((B.restrict U₀).HasMaxWittIndex ↔ B.HasMaxWittIndex) ∧
      Nat.card {v : V // v ≠ 0 ∧ B v v = 0} =
        (Nat.card F - 1) * Nat.card F ^ Module.finrank F U₀ + (Nat.card F - 1) +
          Nat.card F * Nat.card {u : U₀ // u ≠ 0 ∧ (B.restrict U₀) u u = 0} := by
  -- Step 1: Complete `e₁` to a hyperbolic pair `(e₁, e₂)` and split `V ≃ (F × F) × H⊥`.
  have hnot0 : ¬ ∀ u : V, B e₁ u = 0 := fun h ↦ he₁ (hnd.1 e₁ h)
  push Not at hnot0; rcases hnot0 with ⟨u₀, hu₀⟩
  let w : V := (B e₁ u₀)⁻¹ • u₀; have he₁w : B e₁ w = 1 := by simp [w, inv_mul_cancel₀ hu₀]
  let e₂ : V := w - (B w w / 2) • e₁
  have he₁e₂ : B e₁ e₂ = 1 := by simp [e₂, he₁w, hiso₁]
  have he₂e₁ : B e₂ e₁ = 1 := (hB.eq e₂ e₁).trans he₁e₂
  have he₂e₂ : B e₂ e₂ = 0 := by
    have hwe₁ : B w e₁ = 1 := (hB.eq w e₁).trans he₁w
    simp only [e₂, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hiso₁, he₁w, hwe₁, mul_zero, mul_one]; field_simp [h2]; ring
  let H : Submodule F V := (F ∙ e₁) ⊔ (F ∙ e₂); let U₀ : Submodule F V := B.orthogonal H
  have he₁H : e₁ ∈ H := Submodule.mem_sup_left (Submodule.mem_span_singleton_self e₁)
  have he₂H : e₂ ∈ H := Submodule.mem_sup_right (Submodule.mem_span_singleton_self e₂)
  let eΦ : ((F × F) × U₀) ≃ₗ[F] V :=
    { toFun := fun p ↦ p.1.1 • e₁ + p.1.2 • e₂ + (p.2 : V)
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]; abel
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_eq_mul, mul_smul,
          smul_add, RingHom.id_apply]
      invFun := fun v ↦ ((B e₂ v, B e₁ v), ⟨v - (B e₂ v • e₁ + B e₁ v • e₂), fun z hz ↦ by
        rcases Submodule.mem_sup.mp hz with ⟨_, hz₁, _, hz₂, rfl⟩
        rcases Submodule.mem_span_singleton.mp hz₁ with ⟨_, rfl⟩
        rcases Submodule.mem_span_singleton.mp hz₂ with ⟨_, rfl⟩
        simp [hiso₁, he₁e₂, he₂e₁, he₂e₂]⟩)
      left_inv := fun ⟨⟨x, y⟩, u, hu⟩ ↦ by
        have hx : B e₂ (x • e₁ + y • e₂ + u) = x := by simp [he₂e₁, he₂e₂, hu e₂ he₂H]
        have hy : B e₁ (x • e₁ + y • e₂ + u) = y := by simp [hiso₁, he₁e₂, hu e₁ he₁H]
        exact Prod.ext (Prod.ext hx hy) (Subtype.ext (by dsimp only; rw [hx, hy]; abel))
      right_inv := fun _ ↦ by dsimp only; abel }
  let eIso : ((hyperbolicForm (F := F)).prod (B.restrict U₀)).IsometryEquiv B :=
    { toLinearEquiv := eΦ
      map_app' := fun ⟨⟨x₁, y₁⟩, u₁, hu₁⟩ ⟨⟨x₂, y₂⟩, u₂, hu₂⟩ ↦ by
        have h1u := hu₂ _ (add_mem (Submodule.smul_mem H x₁ he₁H) (Submodule.smul_mem H y₁ he₂H))
        have hu2 := hB.isRefl _ _ (hu₁ _ (add_mem (Submodule.smul_mem H x₂ he₁H)
          (Submodule.smul_mem H y₂ he₂H)))
        rw [prod_apply, hyperbolicForm_apply, restrict_apply]
        change B (x₁ • e₁ + y₁ • e₂ + u₁) (x₂ • e₁ + y₂ • e₂ + u₂) = (x₁ * y₂ + y₁ * x₂) + B u₁ u₂
        rw [show B (x₁ • e₁ + y₁ • e₂ + u₁) (x₂ • e₁ + y₂ • e₂ + u₂) =
            B (x₁ • e₁ + y₁ • e₂) (x₂ • e₁ + y₂ • e₂) + B (x₁ • e₁ + y₁ • e₂) u₂ +
              (B u₁ (x₂ • e₁ + y₂ • e₂) + B u₁ u₂) by
          simp only [map_add, LinearMap.add_apply]; abel, h1u, hu2, add_zero, zero_add]
        simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
          hiso₁, he₁e₂, he₂e₁, he₂e₂]; ring }
  -- Step 2: Transfer symmetry, nondegeneracy, dimension, and maximal Witt index to `U₀`.
  have hsymm_U₀ : (B.restrict U₀).IsSymm := ⟨fun x y ↦ hB.eq x y⟩
  have hnd_prod : ((hyperbolicForm (F := F)).prod (B.restrict U₀)).Nondegenerate := by
    have hsepL : ((hyperbolicForm (F := F)).prod (B.restrict U₀)).SeparatingLeft :=
      fun p hp ↦ eIso.injective <| by
        rw [map_zero]; refine hnd.1 (eIso p) fun v ↦ ?_
        have h := eIso.map_app' p (eIso.symm v); rw [hp (eIso.symm v)] at h
        simpa [eIso.apply_symm_apply] using h
    have hsymm_p : ((hyperbolicForm (F := F)).prod (B.restrict U₀)).IsSymm :=
      isSymm_prod_iff.mpr ⟨⟨fun _ _ ↦ by rw [hyperbolicForm_apply, hyperbolicForm_apply]; ring⟩,
        hsymm_U₀⟩
    exact ⟨hsepL, fun p hp ↦ hsepL p fun q ↦ hsymm_p.isRefl q p (hp q)⟩
  have hnd_U₀ : (B.restrict U₀).Nondegenerate := (nondegenerate_prod_iff.mp hnd_prod).2
  have hdim_U₀ : Module.finrank F U₀ + 2 = Module.finrank F V := by
    have h := eΦ.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self] at h
    omega
  refine ⟨U₀, hsymm_U₀, hnd_U₀, hdim_U₀,
    (hasMaxWittIndex_prod_iff_right hyperbolicForm_nondegenerate hnd_U₀
      hyperbolicForm_hasMaxWittIndex).symm.trans eIso.hasMaxWittIndex_iff, ?_⟩
  -- Step 3: Transport isotropic vectors to `(F × F) × U₀` and apply the hyperbolic count.
  have hcard1 : Nat.card {v : V // v ≠ 0 ∧ B v v = 0} =
      Nat.card {p : (F × F) × U₀ // p ≠ 0 ∧ 2 * p.1.1 * p.1.2 + (B.restrict U₀) p.2 p.2 = 0} :=
    Nat.card_congr
      { toFun := fun ⟨v, hv0, hvv⟩ ↦ ⟨eIso.symm v,
          fun h ↦ hv0 (by rw [← eIso.apply_symm_apply v, h, map_zero]), by
            have h := eIso.symm.map_app v v
            rw [hvv, prod_apply, hyperbolicForm_apply] at h; linear_combination h⟩
        invFun := fun ⟨p, hp0, hpp⟩ ↦ ⟨eIso p,
          fun h ↦ hp0 (eIso.injective (h.trans (map_zero eIso).symm)), by
            rw [eIso.map_app, prod_apply, hyperbolicForm_apply]; linear_combination hpp⟩
        left_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (eIso.apply_symm_apply _)
        right_inv := fun ⟨_, _, _⟩ ↦ Subtype.ext (eIso.symm_apply_apply _) }
  exact hcard1.trans (natCard_hyperbolic_prod_isotropic_vec h2 (B.restrict U₀))

/-- Over a finite field $F$ of odd characteristic, an odd-dimensional nondegenerate symmetric
bilinear space $(V, B)$ of dimension $n$ has $|F|^{n - 1} - 1$ nonzero isotropic vectors. -/
theorem natCard_isotropic_vec_odd {B : LinearMap.BilinForm F V} (h2 : (2 : F) ≠ 0)
    (hB : B.IsSymm) (hnd : B.Nondegenerate) (hodd : Odd (Module.finrank F V)) :
    Nat.card {v : V // v ≠ 0 ∧ B v v = 0} = Nat.card F ^ (Module.finrank F V - 1) - 1 := by
  rcases hodd with ⟨m, hm⟩
  induction m generalizing V with
  | zero =>
    have : IsEmpty {v : V // v ≠ 0 ∧ B v v = 0} := ⟨fun ⟨v, hv0, hvv⟩ ↦ by
      have hspan : (F ∙ v) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton hv0, hm]; omega)
      refine hv0 (hnd.1 v fun u ↦ ?_)
      rcases Submodule.mem_span_singleton.mp (hspan.symm ▸ Submodule.mem_top : u ∈ F ∙ v) with
        ⟨_, rfl⟩; simp [hvv]⟩
    rw [Nat.card_of_isEmpty, hm]; simp
  | succ m ih =>
    obtain ⟨e₁, he₁, hiso₁⟩ := QuadraticForm.exists_ne_zero_eq_zero_of_finite_of_finrank_ge_three
      B.toQuadraticMap (by omega)
    rw [LinearMap.BilinMap.toQuadraticMap_apply] at hiso₁
    obtain ⟨U₀, hsymm₀, hnd₀, hdim₀, -, hrec⟩ := exists_hyperbolic_split h2 hB hnd he₁ hiso₁
    have hm₀ : Module.finrank F U₀ = 2 * m + 1 := by omega
    rw [hrec, ih hsymm₀ hnd₀ hm₀, hm₀, hm]
    have hq := le_of_lt (one_lt_natCard_field (F := F))
    have hp1 := Nat.one_le_pow (2 * m) _ hq; have hp2 := Nat.one_le_pow (2 * (m + 1)) _ hq
    simp only [Nat.add_sub_cancel]; zify [hq, hp1, hp2]; ring

private lemma natCard_isotropic_vec_even_bool (b : Bool) {B : LinearMap.BilinForm F V}
    (h2 : (2 : F) ≠ 0) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (heven : Even (Module.finrank F V)) (h2le : 2 ≤ Module.finrank F V)
    (hb : B.HasMaxWittIndex ↔ b = true) :
    Nat.card {v : V // v ≠ 0 ∧ B v v = 0} =
      if b then (Nat.card F ^ (Module.finrank F V / 2) - 1) *
          (Nat.card F ^ (Module.finrank F V / 2 - 1) + 1)
      else (Nat.card F ^ (Module.finrank F V / 2) + 1) *
          (Nat.card F ^ (Module.finrank F V / 2 - 1) - 1) := by
  rcases heven with ⟨m, hm⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ m)
  induction d generalizing V with
  | zero =>
    have hdimV : Module.finrank F V = 2 := by omega
    cases b with
    | true =>
      rcases hb.mpr rfl with ⟨U, hU_iso, hU_dim⟩
      obtain ⟨e₁, he₁U, he₁0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U)
        (fun h ↦ by rw [h, _root_.finrank_bot] at hU_dim; omega)
      obtain ⟨U₀, -, -, hdim₀, -, hrec⟩ := exists_hyperbolic_split h2 hB hnd he₁0
        (isIsotropic_iff_forall.mp hU_iso e₁ he₁U e₁ he₁U)
      have hU₀_0 : Module.finrank F U₀ = 0 := by omega
      have : Subsingleton U₀ := Module.finrank_zero_iff.mp hU₀_0
      have : IsEmpty {u : U₀ // u ≠ 0 ∧ (B.restrict U₀) u u = 0} :=
        ⟨fun ⟨u, hu, _⟩ ↦ hu (Subsingleton.elim u 0)⟩
      rw [hrec, hU₀_0, @Nat.card_of_isEmpty {u : U₀ // u ≠ 0 ∧ (B.restrict U₀) u u = 0}, hdimV]
      simp only [↓reduceIte, pow_zero, pow_one, mul_one, mul_zero, Nat.reduceDiv, Nat.sub_self]
      omega
    | false =>
      have : IsEmpty {v : V // v ≠ 0 ∧ B v v = 0} := ⟨fun ⟨v, hv0, hvv⟩ ↦
        Bool.noConfusion <| hb.mp ⟨F ∙ v,
          by rw [isIsotropic_span_iff]; rintro _ rfl _ rfl; exact hvv,
          by rw [finrank_span_singleton hv0, hdimV]⟩⟩
      rw [@Nat.card_of_isEmpty {v : V // v ≠ 0 ∧ B v v = 0}, hdimV]; simp
  | succ d ih =>
    obtain ⟨e₁, he₁, hiso₁⟩ := QuadraticForm.exists_ne_zero_eq_zero_of_finite_of_finrank_ge_three
      B.toQuadraticMap (by omega)
    rw [LinearMap.BilinMap.toQuadraticMap_apply] at hiso₁
    obtain ⟨U₀, hsymm₀, hnd₀, hdim₀, hmax_iff, hrec⟩ :=
      exists_hyperbolic_split h2 hB hnd he₁ hiso₁
    have hm₀ : Module.finrank F U₀ = (1 + d) + (1 + d) := by omega
    rw [hrec, ih hsymm₀ hnd₀ (by omega) (hmax_iff.trans hb) hm₀,
      show Module.finrank F U₀ / 2 = d + 1 by omega, show Module.finrank F V / 2 = d + 2 by omega,
      show Module.finrank F U₀ = (d + 1) + (d + 1) by omega, show d + 1 - 1 = d by omega,
      show d + 2 - 1 = d + 1 by omega]
    have hq := le_of_lt (one_lt_natCard_field (F := F))
    have hp0 := Nat.one_le_pow d _ hq; have hp1 := Nat.one_le_pow (d + 1) _ hq
    have hp2 := Nat.one_le_pow (d + 2) _ hq
    cases b <;> { simp only [Bool.false_eq_true, ↓reduceIte]; zify [hq, hp0, hp1, hp2]; ring }

/-- Over a finite field $F$ of odd characteristic, an even-dimensional nondegenerate symmetric
bilinear space $(V, B)$ ($n = \dim_F V \ge 2$) with `B.HasMaxWittIndex` contains
$(|F|^{n/2} - 1)(|F|^{n/2 - 1} + 1)$ nonzero isotropic vectors. -/
theorem natCard_isotropic_vec_even_of_hasMaxWittIndex {B : LinearMap.BilinForm F V}
    (h2 : (2 : F) ≠ 0) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (heven : Even (Module.finrank F V)) (h2le : 2 ≤ Module.finrank F V)
    (hmax : B.HasMaxWittIndex) :
    Nat.card {v : V // v ≠ 0 ∧ B v v = 0} =
      (Nat.card F ^ (Module.finrank F V / 2) - 1) *
        (Nat.card F ^ (Module.finrank F V / 2 - 1) + 1) :=
  natCard_isotropic_vec_even_bool true h2 hB hnd heven h2le ⟨fun _ ↦ rfl, fun _ ↦ hmax⟩

/-- Over a finite field $F$ of odd characteristic, an even-dimensional nondegenerate symmetric
bilinear space $(V, B)$ ($n = \dim_F V \ge 2$) without `B.HasMaxWittIndex` contains
$(|F|^{n/2} + 1)(|F|^{n/2 - 1} - 1)$ nonzero isotropic vectors. -/
theorem natCard_isotropic_vec_even_of_not_hasMaxWittIndex {B : LinearMap.BilinForm F V}
    (h2 : (2 : F) ≠ 0) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (heven : Even (Module.finrank F V)) (h2le : 2 ≤ Module.finrank F V)
    (hmax : ¬ B.HasMaxWittIndex) :
    Nat.card {v : V // v ≠ 0 ∧ B v v = 0} =
      (Nat.card F ^ (Module.finrank F V / 2) + 1) *
        (Nat.card F ^ (Module.finrank F V / 2 - 1) - 1) :=
  natCard_isotropic_vec_even_bool false h2 hB hnd heven h2le
    ⟨fun h ↦ absurd h hmax, fun h ↦ Bool.noConfusion h⟩

end IsotropicVectorCount

section IsotropicSubspaceCount

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Every finite-dimensional bilinear space $(V, B)$ has a unique $0$-dimensional isotropic
subspace, namely $\bot$. -/
theorem natCard_isIsotropic_finrank_zero (B : LinearMap.BilinForm F V) :
    Nat.card {C : Submodule F V // IsIsotropic B C ∧ Module.finrank F C = 0} = 1 := by
  have : Subsingleton {C : Submodule F V // IsIsotropic B C ∧ Module.finrank F C = 0} :=
    ⟨fun ⟨C₁, _, h₁⟩ ⟨C₂, _, h₂⟩ ↦ Subtype.ext <| by
      have hs₁ := Module.finrank_zero_iff.mp h₁; have hs₂ := Module.finrank_zero_iff.mp h₂
      exact (eq_bot_iff.mpr fun x hx ↦ congrArg Subtype.val (hs₁.elim ⟨x, hx⟩ 0)).trans
        (eq_bot_iff.mpr fun x hx ↦ congrArg Subtype.val (hs₂.elim ⟨x, hx⟩ 0)).symm⟩
  have : Nonempty {C : Submodule F V // IsIsotropic B C ∧ Module.finrank F C = 0} :=
    ⟨⟨⊥, isIsotropic_bot B, _root_.finrank_bot F V⟩⟩
  exact Nat.card_unique

/-- In a finite-dimensional nondegenerate bilinear space $(V, B)$, no isotropic subspace has
dimension exceeding $\dim_F V / 2$. -/
theorem natCard_isIsotropic_of_two_mul_gt {B : LinearMap.BilinForm F V} (hnd : B.Nondegenerate)
    {k : ℕ} (hgt : Module.finrank F V < 2 * k) :
    Nat.card {C : Submodule F V // IsIsotropic B C ∧ Module.finrank F C = k} = 0 := by
  have : IsEmpty {C : Submodule F V // IsIsotropic B C ∧ Module.finrank F C = k} :=
    ⟨fun ⟨_, hC, _⟩ ↦ by
      have := B.two_mul_finrank_le_finrank_of_le_orthogonal hnd (isIsotropic_iff_le.mp hC); omega⟩
  exact Nat.card_of_isEmpty

private lemma quotientKer_span_props {B : LinearMap.BilinForm F V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) {v : V} (hv0 : v ≠ 0) (hvv : B v v = 0) :
    (IsRefl.quotientKer (B := B.restrict (B.orthogonal (F ∙ v)))
      (fun x y h ↦ hB.isRefl x y h)).IsSymm ∧
    (IsRefl.quotientKer (B := B.restrict (B.orthogonal (F ∙ v)))
      (fun x y h ↦ hB.isRefl x y h)).Nondegenerate ∧
    Module.finrank F
      (B.orthogonal (F ∙ v) ⧸ LinearMap.ker (B.restrict (B.orthogonal (F ∙ v)))) + 2 =
      Module.finrank F V := by
  have hLv : IsIsotropic B (F ∙ v) := by rw [isIsotropic_span_iff]; rintro _ rfl _ rfl; exact hvv
  have hLv_dim : Module.finrank F (F ∙ v) = 1 := finrank_span_singleton hv0
  have := B.two_mul_finrank_le_finrank_of_le_orthogonal hnd (isIsotropic_iff_le.mp hLv)
  have := B.finrank_orthogonal hnd (F ∙ v)
  have hK : Module.finrank F ↥(LinearMap.ker (B.restrict (B.orthogonal (F ∙ v)))) = 1 := by
    rw [ker_restrict_orthogonal_eq_comap hB.isRefl hnd,
      (Submodule.comapSubtypeEquivOfLe (isIsotropic_iff_le.mp hLv)).finrank_eq, hLv_dim]
  have := Submodule.finrank_quotient_add_finrank
    (LinearMap.ker (B.restrict (B.orthogonal (F ∙ v))))
  exact ⟨IsRefl.isSymm_quotientKer_iff _ |>.mpr ⟨fun x y ↦ hB.eq x y⟩,
    IsRefl.nondegenerate_quotientKer _, by omega⟩

section FiniteSubspaceCount

variable [Finite F]

private lemma isoSubspace_step_mul {B : LinearMap.BilinForm F V} (hB : B.IsSymm)
    (hnd : B.Nondegenerate) (k P R : ℕ)
    (hR : ∀ v : V, v ≠ 0 → B v v = 0 →
      Nat.card {D : Submodule F
          (B.orthogonal (F ∙ v) ⧸ LinearMap.ker (B.restrict (B.orthogonal (F ∙ v)))) //
        IsIsotropic (IsRefl.quotientKer (B := B.restrict (B.orthogonal (F ∙ v)))
          (fun x y h ↦ hB.isRefl x y h)) D ∧ Module.finrank F D = k} * P = R) :
    Nat.card {C : Submodule F V // IsIsotropic B C ∧ Module.finrank F C = k + 1} *
      (Nat.card F ^ (k + 1) - 1) * P = Nat.card {v : V // v ≠ 0 ∧ B v v = 0} * R := by
  have : Finite V := Module.finite_of_finite F
  classical
  cases nonempty_fintype V; cases nonempty_fintype (Submodule F V)
  let Fl := {p : V × Submodule F V //
    p.1 ≠ 0 ∧ p.1 ∈ p.2 ∧ IsIsotropic B p.2 ∧ Module.finrank F p.2 = k + 1}
  -- Step 1: Count flags `(v, C)` by projecting onto the `(k + 1)`-dimensional subspace `C`.
  have he1 : Nat.card Fl =
      Nat.card {C : Submodule F V // IsIsotropic B C ∧ Module.finrank F C = k + 1} *
        (Nat.card F ^ (k + 1) - 1) := by
    rw [Nat.card_congr
      ({ toFun := fun ⟨⟨v, C⟩, hv0, hvC, hC_iso, hC_dim⟩ ↦
           ⟨⟨C, hC_iso, hC_dim⟩, ⟨⟨v, hvC⟩, fun h ↦ hv0 (congrArg Subtype.val h)⟩⟩
         invFun := fun ⟨⟨C, hC_iso, hC_dim⟩, ⟨⟨v, hvC⟩, hv0⟩⟩ ↦
           ⟨⟨v, C⟩, fun h ↦ hv0 (Subtype.ext h), hvC, hC_iso, hC_dim⟩
         left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
        Fl ≃ Σ C : {C : Submodule F V // IsIsotropic B C ∧ Module.finrank F C = k + 1},
          {x : C.1 // x ≠ 0}), Nat.card_sigma]
    have hfib : ∀ C : {C : Submodule F V // IsIsotropic B C ∧ Module.finrank F C = k + 1},
        Nat.card {x : C.1 // x ≠ 0} = Nat.card F ^ (k + 1) - 1 := fun C ↦ by
      rw [natCard_ne_zero, Module.natCard_eq_pow_finrank (K := F) (V := C.1), C.2.2]
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  -- Step 2: Count flags `(v, C)` by projecting onto `v` and passing to the radical quotient.
  have he2 : Nat.card Fl * P = Nat.card {v : V // v ≠ 0 ∧ B v v = 0} * R := by
    rw [Nat.card_congr
      ({ toFun := fun ⟨⟨v, C⟩, hv0, hvC, hC_iso, hC_dim⟩ ↦
           ⟨⟨v, hv0, isIsotropic_iff_forall.mp hC_iso v hvC v hvC⟩,
             ⟨C, (Submodule.span_singleton_le_iff_mem v C).mpr hvC, hC_iso, hC_dim⟩⟩
         invFun := fun ⟨⟨v, hv0, _⟩, ⟨C, hvC, hC_iso, hC_dim⟩⟩ ↦
           ⟨⟨v, C⟩, hv0, (Submodule.span_singleton_le_iff_mem v C).mp hvC, hC_iso, hC_dim⟩
         left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
        Fl ≃ Σ v : {v : V // v ≠ 0 ∧ B v v = 0},
          {C : Submodule F V // (F ∙ v.1) ≤ C ∧ IsIsotropic B C ∧ Module.finrank F C = k + 1}),
      Nat.card_sigma, Finset.sum_mul]
    have hfib : ∀ v : {v : V // v ≠ 0 ∧ B v v = 0},
        Nat.card {C : Submodule F V //
          (F ∙ v.1) ≤ C ∧ IsIsotropic B C ∧ Module.finrank F C = k + 1} * P = R := by
      rintro ⟨v, hv0, hvv⟩
      rw [Nat.card_congr (isoSubspaceQuotientEquiv hB.isRefl hnd
        (by rw [isIsotropic_span_iff]; rintro _ rfl _ rfl; exact hvv)
        (finrank_span_singleton hv0) k)]
      exact hR v hv0 hvv
    simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  rw [← he1, he2]

/-- Product enumeration of $k$-dimensional isotropic subspaces in an odd-dimensional
nondegenerate symmetric bilinear space $(V, B)$ over a finite field $F$ of odd characteristic. -/
theorem natCard_isIsotropic_mul_odd {B : LinearMap.BilinForm F V} (h2 : (2 : F) ≠ 0)
    (hB : B.IsSymm) (hnd : B.Nondegenerate) (hodd : Odd (Module.finrank F V)) {k : ℕ}
    (hk : 2 * k ≤ Module.finrank F V) :
    Nat.card {C : Submodule F V // IsIsotropic B C ∧ Module.finrank F C = k} *
      ∏ i ∈ Finset.Icc 1 k, (Nat.card F ^ i - 1) =
      ∏ i ∈ Finset.range k, (Nat.card F ^ (Module.finrank F V - 1 - 2 * i) - 1) := by
  induction k generalizing V with
  | zero => rw [natCard_isIsotropic_finrank_zero]; simp
  | succ k ih =>
    have hstep := isoSubspace_step_mul hB hnd k (∏ i ∈ Finset.Icc 1 k, (Nat.card F ^ i - 1))
      (∏ i ∈ Finset.range k, (Nat.card F ^ (Module.finrank F V - 3 - 2 * i) - 1))
      fun v hv0 hvv ↦ by
        obtain ⟨hsymm', hnd', hdim'⟩ := quotientKer_span_props hB hnd hv0 hvv
        rcases hodd with ⟨m, hm⟩
        have hsub : Module.finrank F
            (B.orthogonal (F ∙ v) ⧸ LinearMap.ker (B.restrict (B.orthogonal (F ∙ v)))) - 1 =
            Module.finrank F V - 3 := by omega
        simpa [hsub] using ih hsymm' hnd' ⟨m - 1, by omega⟩ (by omega)
    rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, mul_right_comm _ _ (Nat.card F ^ _ - 1),
      hstep, natCard_isotropic_vec_odd h2 hB hnd hodd, Finset.prod_range_succ', mul_zero,
      Nat.sub_zero, mul_comm (Nat.card F ^ (Module.finrank F V - 1) - 1)]
    exact congrArg (· * (Nat.card F ^ (Module.finrank F V - 1) - 1))
      (Finset.prod_congr rfl fun i _ ↦ congrArg (fun e ↦ Nat.card F ^ e - 1) (by omega))

private lemma natCard_isIsotropic_mul_even_bool (b : Bool) {B : LinearMap.BilinForm F V}
    (h2 : (2 : F) ≠ 0) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (heven : Even (Module.finrank F V)) (hb : B.HasMaxWittIndex ↔ b = true)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : 2 * k ≤ Module.finrank F V) :
    Nat.card {C : Submodule F V // IsIsotropic B C ∧ Module.finrank F C = k} *
      ∏ i ∈ Finset.Icc 1 k, (Nat.card F ^ i - 1) =
      (if b then Nat.card F ^ (Module.finrank F V - k) -
          Nat.card F ^ (Module.finrank F V / 2 - k) + Nat.card F ^ (Module.finrank F V / 2) - 1
        else Nat.card F ^ (Module.finrank F V - k) +
          Nat.card F ^ (Module.finrank F V / 2 - k) - Nat.card F ^ (Module.finrank F V / 2) - 1) *
      ∏ i ∈ Finset.Ico 1 k, (Nat.card F ^ (Module.finrank F V - 2 * i) - 1) := by
  -- Step 1: Reduce to the factored form `(q^(n/2) ∓ 1) * (q^(n/2 - k) ± 1)`.
  suffices hfac : Nat.card {C : Submodule F V // IsIsotropic B C ∧ Module.finrank F C = k} *
      ∏ i ∈ Finset.Icc 1 k, (Nat.card F ^ i - 1) =
      (if b then (Nat.card F ^ (Module.finrank F V / 2) - 1) *
          (Nat.card F ^ (Module.finrank F V / 2 - k) + 1)
        else (Nat.card F ^ (Module.finrank F V / 2) + 1) *
          (Nat.card F ^ (Module.finrank F V / 2 - k) - 1)) *
      ∏ i ∈ Finset.Ico 1 k, (Nat.card F ^ (Module.finrank F V - 2 * i) - 1) by
    rw [hfac]; refine congrArg (· * _) ?_; rcases heven with ⟨m, hm⟩
    rw [show Module.finrank F V / 2 = m by omega,
      show Module.finrank F V - k = m + (m - k) by omega, pow_add]
    have hq := le_of_lt (one_lt_natCard_field (F := F))
    have hp_m := Nat.one_le_pow m _ hq; have hp_mk := Nat.one_le_pow (m - k) _ hq
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hm_le := Nat.le_mul_of_pos_right (Nat.card F ^ m) hp_mk
      have h1 : Nat.card F ^ m ≤ Nat.card F ^ m * Nat.card F ^ (m - k) + Nat.card F ^ (m - k) :=
        by omega
      have h3 : 1 ≤ Nat.card F ^ m * Nat.card F ^ (m - k) + Nat.card F ^ (m - k) -
          Nat.card F ^ m := by omega
      zify [hp_mk, h1, h3]; ring
    · simp only [↓reduceIte]
      have h1 : Nat.card F ^ (m - k) ≤ Nat.card F ^ m * Nat.card F ^ (m - k) :=
        Nat.le_mul_of_pos_left _ hp_m
      have h3 : 1 ≤ Nat.card F ^ m * Nat.card F ^ (m - k) - Nat.card F ^ (m - k) +
          Nat.card F ^ m := by omega
      zify [hp_m, h1, h3]; ring
  -- Step 2: Induct on `k ≥ 1` via double-counting and quotient reduction.
  induction k, hk1 using Nat.le_induction generalizing V with
  | base =>
    have hstep := isoSubspace_step_mul hB hnd 0 1 1 fun _ _ _ ↦ by
      rw [natCard_isIsotropic_finrank_zero, mul_one]
    simp only [zero_add, pow_one, mul_one, Finset.Icc_self, Finset.prod_singleton,
      Finset.Ico_self, Finset.prod_empty] at hstep ⊢
    rw [hstep, natCard_isotropic_vec_even_bool b h2 hB hnd heven (by omega) hb]
  | succ k hk1 ih =>
    rcases heven with ⟨m, hm⟩
    let R := (if b then (Nat.card F ^ (m - 1) - 1) * (Nat.card F ^ (m - 1 - k) + 1)
      else (Nat.card F ^ (m - 1) + 1) * (Nat.card F ^ (m - 1 - k) - 1)) *
      ∏ i ∈ Finset.Ico 1 k, (Nat.card F ^ (Module.finrank F V - 2 - 2 * i) - 1)
    have hstep := isoSubspace_step_mul hB hnd k (∏ i ∈ Finset.Icc 1 k, (Nat.card F ^ i - 1)) R
      fun v hv0 hvv ↦ by
        obtain ⟨hsymm', hnd', hdim'⟩ := quotientKer_span_props hB hnd hv0 hvv
        have hmax_iff := hasMaxWittIndex_quotientKer_orthogonal_iff hB.isRefl hnd
          (by rw [isIsotropic_span_iff]; rintro _ rfl _ rfl; exact hvv)
          (finrank_span_singleton hv0) ⟨m, hm⟩
        have hih := ih hsymm' hnd' ⟨m - 1, by omega⟩ (hmax_iff.trans hb) (by omega)
        rwa [show Module.finrank F (B.orthogonal (F ∙ v) ⧸
            LinearMap.ker (B.restrict (B.orthogonal (F ∙ v)))) / 2 = m - 1 by omega,
          show Module.finrank F (B.orthogonal (F ∙ v) ⧸
            LinearMap.ker (B.restrict (B.orthogonal (F ∙ v)))) =
            Module.finrank F V - 2 by omega] at hih
    rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, mul_right_comm _ _ (Nat.card F ^ _ - 1),
      hstep]
    have hprod_shift : (Nat.card F ^ (Module.finrank F V - 2 * 1) - 1) *
        ∏ i ∈ Finset.Ico 1 k, (Nat.card F ^ (Module.finrank F V - 2 - 2 * i) - 1) =
        ∏ i ∈ Finset.Ico 1 (k + 1), (Nat.card F ^ (Module.finrank F V - 2 * i) - 1) := by
      rw [Finset.prod_eq_prod_Ico_succ_bot (by omega : 1 < k + 1)]
      refine congrArg ((Nat.card F ^ (Module.finrank F V - 2 * 1) - 1) * ·) ?_
      rw [Finset.prod_Ico_eq_prod_range, Finset.prod_Ico_eq_prod_range]
      exact Finset.prod_congr (congrArg Finset.range (by omega)) fun _ _ ↦
        congrArg (fun e ↦ Nat.card F ^ e - 1) (by omega)
    have hpair : (Nat.card F ^ (m - 1) + 1) * (Nat.card F ^ (m - 1) - 1) =
        Nat.card F ^ (Module.finrank F V - 2 * 1) - 1 := by
      have hp1 := Nat.one_le_pow (m - 1) _ (le_of_lt (one_lt_natCard_field (F := F)))
      rw [show Module.finrank F V - 2 * 1 = (m - 1) + (m - 1) by omega, pow_add]
      have hp3 : 1 ≤ Nat.card F ^ (m - 1) * Nat.card F ^ (m - 1) := Nat.mul_pos hp1 hp1
      zify [hp1, hp3]; ring
    rw [natCard_isotropic_vec_even_bool b h2 hB hnd ⟨m, hm⟩ (by omega) hb,
      show Module.finrank F V / 2 = m by omega]
    cases b <;> {
      simp only [R, Bool.false_eq_true, ↓reduceIte]
      rw [show m - 1 - k = m - (k + 1) by omega, ← hprod_shift, ← hpair]
      ring }

/-- Product enumeration of $k$-dimensional isotropic subspaces ($1 \le k$, $2k \le \dim_F V$) in
an even-dimensional nondegenerate symmetric bilinear space $(V, B)$ with `B.HasMaxWittIndex`. -/
theorem natCard_isIsotropic_mul_even_of_hasMaxWittIndex {B : LinearMap.BilinForm F V}
    (h2 : (2 : F) ≠ 0) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (heven : Even (Module.finrank F V)) (hmax : B.HasMaxWittIndex) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : 2 * k ≤ Module.finrank F V) :
    Nat.card {C : Submodule F V // IsIsotropic B C ∧ Module.finrank F C = k} *
      ∏ i ∈ Finset.Icc 1 k, (Nat.card F ^ i - 1) =
      (Nat.card F ^ (Module.finrank F V - k) - Nat.card F ^ (Module.finrank F V / 2 - k) +
        Nat.card F ^ (Module.finrank F V / 2) - 1) *
      ∏ i ∈ Finset.Ico 1 k, (Nat.card F ^ (Module.finrank F V - 2 * i) - 1) :=
  natCard_isIsotropic_mul_even_bool true h2 hB hnd heven ⟨fun _ ↦ rfl, fun _ ↦ hmax⟩ hk1 hk

/-- Product enumeration of $k$-dimensional isotropic subspaces ($1 \le k$, $2k \le \dim_F V$) in
an even-dimensional nondegenerate symmetric bilinear space without `B.HasMaxWittIndex`. -/
theorem natCard_isIsotropic_mul_even_of_not_hasMaxWittIndex {B : LinearMap.BilinForm F V}
    (h2 : (2 : F) ≠ 0) (hB : B.IsSymm) (hnd : B.Nondegenerate)
    (heven : Even (Module.finrank F V)) (hmax : ¬ B.HasMaxWittIndex) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : 2 * k ≤ Module.finrank F V) :
    Nat.card {C : Submodule F V // IsIsotropic B C ∧ Module.finrank F C = k} *
      ∏ i ∈ Finset.Icc 1 k, (Nat.card F ^ i - 1) =
      (Nat.card F ^ (Module.finrank F V - k) + Nat.card F ^ (Module.finrank F V / 2 - k) -
        Nat.card F ^ (Module.finrank F V / 2) - 1) *
      ∏ i ∈ Finset.Ico 1 k, (Nat.card F ^ (Module.finrank F V - 2 * i) - 1) :=
  natCard_isIsotropic_mul_even_bool false h2 hB hnd heven
    ⟨fun h ↦ absurd h hmax, fun h ↦ Bool.noConfusion h⟩ hk1 hk

end FiniteSubspaceCount
end IsotropicSubspaceCount
end LinearMap.BilinForm

namespace Submodule

section EuclideanCodes

/-- A submodule $C \le R^\iota$ satisfies $C \le B^\perp C$ for `dotProductBilin` iff it is
Euclidean self-orthogonal. -/
theorem isIsotropic_dotProductBilin_iff {R ι : Type*} [CommSemiring R] [Fintype ι]
    {C : Submodule R (ι → R)} :
    C ≤ LinearMap.BilinForm.orthogonal (dotProductBilin R R) C ↔ C.IsSelfOrthogonal := by
  rw [← PaperLib.LinearMap.BilinForm.isIsotropic_iff_le,
    PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall, Submodule.isSelfOrthogonal_iff]; rfl

private lemma nondegenerate_dotProductBilin {F ι : Type*} [Field F] [Fintype ι] :
    LinearMap.BilinForm.Nondegenerate (dotProductBilin F F : LinearMap.BilinForm F (ι → F)) := by
  classical
  have hL : LinearMap.SeparatingLeft (dotProductBilin F F : LinearMap.BilinForm F (ι → F)) :=
    fun x hx ↦ funext fun i ↦ by simpa [dotProductBilin_apply_apply] using hx (Pi.single i 1)
  exact ⟨hL, fun y hy ↦ hL y fun x ↦ TauCeti.isSymm_dotProductBilin.isRefl x y (hy x)⟩

private def dotProductEquivCongr {F ι₁ ι₂ : Type*} [Field F] [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) :
    LinearMap.BilinForm.IsometryEquiv (dotProductBilin F F : LinearMap.BilinForm F (ι₁ → F))
      (dotProductBilin F F : LinearMap.BilinForm F (ι₂ → F)) where
  toLinearEquiv :=
    { toFun := fun x i ↦ x (e.symm i), invFun := fun y j ↦ y (e j)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun x ↦ funext fun j ↦ congrArg x (e.symm_apply_apply j)
      right_inv := fun y ↦ funext fun i ↦ congrArg y (e.apply_symm_apply i) }
  map_app' x y := by
    simp only [dotProductBilin_apply_apply, dotProduct]
    exact Equiv.sum_comp e.symm fun i ↦ x i * y i

private def dotProductFinAddEquiv {F : Type*} [Field F] (a b : ℕ) :
    LinearMap.BilinForm.IsometryEquiv
      (dotProductBilin F F : LinearMap.BilinForm F (Fin (a + b) → F))
      (LinearMap.BilinForm.prod (dotProductBilin F F : LinearMap.BilinForm F (Fin a → F))
        (dotProductBilin F F : LinearMap.BilinForm F (Fin b → F))) :=
  (dotProductEquivCongr (F := F) finSumFinEquiv.symm).trans
    { toLinearEquiv :=
        { toFun := fun x ↦ (fun i ↦ x (Sum.inl i), fun j ↦ x (Sum.inr j))
          invFun := fun p s ↦ Sum.elim p.1 p.2 s
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
          left_inv := fun x ↦ funext fun s ↦ by cases s <;> rfl, right_inv := fun _ ↦ rfl }
      map_app' := fun x y ↦ by
        simp [LinearMap.BilinForm.prod_apply, dotProductBilin_apply_apply, dotProduct,
          Fintype.sum_sum_type] }

private lemma hasMaxWittIndex_fin_two_of_isSquare {F : Type*} [Field F] (h : IsSquare (-1 : F)) :
    LinearMap.BilinForm.HasMaxWittIndex
      (dotProductBilin F F : LinearMap.BilinForm F (Fin 2 → F)) := by
  rcases h with ⟨r, hr⟩; refine ⟨F ∙ (![1, r] : Fin 2 → F), ?_, ?_⟩
  · rw [PaperLib.LinearMap.BilinForm.isIsotropic_span_iff]; rintro _ rfl _ rfl
    simp only [dotProductBilin_apply_apply, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; linear_combination -hr
  · rw [finrank_span_singleton (fun hv ↦ one_ne_zero (congrFun hv 0)), Module.finrank_fin_fun]

private lemma not_hasMaxWittIndex_fin_two_of_not_isSquare {F : Type*} [Field F]
    (h : ¬ IsSquare (-1 : F)) :
    ¬ LinearMap.BilinForm.HasMaxWittIndex
        (dotProductBilin F F : LinearMap.BilinForm F (Fin 2 → F)) := by
  rintro ⟨U, hU_iso, hU_dim⟩; rw [Module.finrank_fin_fun] at hU_dim
  obtain ⟨v, hvU, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U)
    (fun h0 ↦ by rw [h0, _root_.finrank_bot] at hU_dim; omega)
  have hvv : v 0 * v 0 + v 1 * v 1 = 0 := by
    simpa [dotProductBilin_apply_apply, dotProduct, Fin.sum_univ_two] using
      PaperLib.LinearMap.BilinForm.isIsotropic_iff_forall.mp hU_iso v hvU v hvU
  by_cases hv1 : v 1 = 0
  · rw [hv1, mul_zero, add_zero, mul_self_eq_zero] at hvv
    exact hv0 (funext fun i ↦ by fin_cases i <;> assumption)
  · exact h ⟨v 0 / v 1, by field_simp [hv1]; linear_combination -hvv⟩

private lemma hasMaxWittIndex_fin_four {F : Type*} [Field F] [Finite F] (h2 : (2 : F) ≠ 0) :
    LinearMap.BilinForm.HasMaxWittIndex
      (dotProductBilin F F : LinearMap.BilinForm F (Fin 4 → F)) := by
  let _ : Invertible (2 : F) := invertibleOfNonzero h2
  obtain ⟨a, b, hab⟩ := FiniteField.exists_sq_add_sq_eq (-1 : F)
  let v₁ : Fin 4 → F := ![1, 0, a, b]; let v₂ : Fin 4 → F := ![0, 1, -b, a]
  have hv₂_not : v₂ ∉ F ∙ v₁ := by
    rw [Submodule.mem_span_singleton]; rintro ⟨_, hc⟩; simpa [v₁, v₂] using congrFun hc 1
  refine ⟨(F ∙ v₁) ⊔ (F ∙ v₂), ?_, ?_⟩
  · rw [← Submodule.span_insert v₁ {v₂}, PaperLib.LinearMap.BilinForm.isIsotropic_span_iff]
    rintro x (rfl | rfl) y (rfl | rfl) <;>
      · dsimp only [v₁, v₂]
        simp only [dotProductBilin_apply_apply, dotProduct, Fin.sum_univ_four, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        first | linear_combination hab | ring
  · rw [Submodule.finrank_sup_span_singleton hv₂_not,
      finrank_span_singleton (fun h ↦ one_ne_zero (congrFun h 0)), Module.finrank_fin_fun]

private lemma hasMaxWittIndex_fin_two_mul {F : Type*} [Field F] [Finite F] (h2 : (2 : F) ≠ 0)
    (m : ℕ) :
    LinearMap.BilinForm.HasMaxWittIndex
      (dotProductBilin F F : LinearMap.BilinForm F (Fin (2 * m) → F)) ↔
      IsSquare ((-1 : F) ^ m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 =>
      exact ⟨fun _ ↦ by simp,
        fun _ ↦ ⟨⊥, PaperLib.LinearMap.BilinForm.isIsotropic_bot _, by simp⟩⟩
    | 1 => simp only [pow_one]
           exact ⟨fun h ↦ by_contra fun hn ↦ not_hasMaxWittIndex_fin_two_of_not_isSquare hn h,
             hasMaxWittIndex_fin_two_of_isSquare⟩
    | d + 2 =>
      have h1 := (dotProductEquivCongr (F := F) (finCongr (by omega : 2 * (d + 2) = 4 + 2 * d)))
        |>.hasMaxWittIndex_iff.trans
          (dotProductFinAddEquiv (F := F) 4 (2 * d)).hasMaxWittIndex_iff
      have h2' := LinearMap.BilinForm.hasMaxWittIndex_prod_iff_right
        (nondegenerate_dotProductBilin (ι := Fin 4))
        (nondegenerate_dotProductBilin (ι := Fin (2 * d))) (hasMaxWittIndex_fin_four h2)
      rw [h1, h2', show (-1 : F) ^ (d + 2) = (-1 : F) ^ d by rw [pow_add]; ring, ih d (by omega)]

/-- Over a finite field $F$ of odd characteristic, the Euclidean dot-product form on $F^\iota$ of
even length $|\iota|$ has maximal Witt index iff $(-1)^{|\iota|/2}$ is a square in $F$. -/
theorem hasMaxWittIndex_dotProductBilin_iff_isSquare {F ι : Type*} [Field F] [Finite F]
    [Fintype ι] (h2 : (2 : F) ≠ 0) (heven : Even (Fintype.card ι)) :
    LinearMap.BilinForm.HasMaxWittIndex (dotProductBilin F F : LinearMap.BilinForm F (ι → F)) ↔
      IsSquare ((-1 : F) ^ (Fintype.card ι / 2)) := by
  rcases heven with ⟨m, hm⟩
  rw [show Fintype.card ι / 2 = m by omega, ← hasMaxWittIndex_fin_two_mul h2 m]
  exact (dotProductEquivCongr (F := F) (Fintype.equivFinOfCardEq (by omega))).hasMaxWittIndex_iff

/-- Over a finite field $F$ of odd characteristic, a Euclidean self-dual linear code of even
length $|\iota|$ exists if and only if $(-1)^{|\iota|/2}$ is a square in $F$. -/
theorem exists_isSelfDual_iff_isSquare {F ι : Type*} [Field F] [Finite F] [Fintype ι]
    (h2 : (2 : F) ≠ 0) (heven : Even (Fintype.card ι)) :
    (∃ C : Submodule F (ι → F), C.IsSelfDual) ↔ IsSquare ((-1 : F) ^ (Fintype.card ι / 2)) := by
  rw [← hasMaxWittIndex_dotProductBilin_iff_isSquare h2 heven,
    LinearMap.BilinForm.hasMaxWittIndex_iff, Module.finrank_fintype_fun_eq_card]
  exact exists_congr fun C ↦ by
    rw [PaperLib.LinearMap.BilinForm.isIsotropic_iff_le, isIsotropic_dotProductBilin_iff,
      Submodule.isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq]

private lemma natCard_selfOrthogonal_eq_isIsotropic {F ι : Type*} [Field F] [Fintype ι] (k : ℕ) :
    Nat.card {C : Submodule F (ι → F) // C.IsSelfOrthogonal ∧ Module.finrank F C = k} =
      Nat.card {C : Submodule F (ι → F) //
        PaperLib.LinearMap.BilinForm.IsIsotropic (dotProductBilin F F) C ∧
          Module.finrank F C = k} :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by
    rw [PaperLib.LinearMap.BilinForm.isIsotropic_iff_le, isIsotropic_dotProductBilin_iff])

/-- Over any field $F$ and finite index type $\iota$, there is a unique $0$-dimensional Euclidean
self-orthogonal code in $F^\iota$. -/
theorem natCard_isSelfOrthogonal_and_finrank_eq_zero {F ι : Type*} [Field F] [Fintype ι] :
    Nat.card {C : Submodule F (ι → F) // C.IsSelfOrthogonal ∧ Module.finrank F C = 0} = 1 := by
  rw [natCard_selfOrthogonal_eq_isIsotropic]
  exact LinearMap.BilinForm.natCard_isIsotropic_finrank_zero
    (dotProductBilin F F : LinearMap.BilinForm F (ι → F))

/-- Over any field $F$ and finite index type $\iota$, there are no $k$-dimensional Euclidean
self-orthogonal codes in $F^\iota$ when $|\iota| < 2k$. -/
theorem natCard_isSelfOrthogonal_and_finrank_eq_of_two_mul_gt {F ι : Type*} [Field F] [Fintype ι]
    {k : ℕ} (hgt : Fintype.card ι < 2 * k) :
    Nat.card {C : Submodule F (ι → F) // C.IsSelfOrthogonal ∧ Module.finrank F C = k} = 0 := by
  rw [natCard_selfOrthogonal_eq_isIsotropic]
  exact LinearMap.BilinForm.natCard_isIsotropic_of_two_mul_gt
    (B := (dotProductBilin F F : LinearMap.BilinForm F (ι → F))) nondegenerate_dotProductBilin
    (by rwa [Module.finrank_fintype_fun_eq_card])

/-- Product mass formula for $k$-dimensional Euclidean self-orthogonal codes of odd length
$|\iota|$ ($2k \le |\iota|$) over a finite field $F$ of odd characteristic. -/
theorem natCard_isSelfOrthogonal_and_finrank_eq_mul_odd {F ι : Type*} [Field F] [Finite F]
    [Fintype ι] (h2 : (2 : F) ≠ 0) (hodd : Odd (Fintype.card ι)) {k : ℕ}
    (hk : 2 * k ≤ Fintype.card ι) :
    Nat.card {C : Submodule F (ι → F) // C.IsSelfOrthogonal ∧ Module.finrank F C = k} *
      ∏ i ∈ Finset.Icc 1 k, (Nat.card F ^ i - 1) =
      ∏ i ∈ Finset.range k, (Nat.card F ^ (Fintype.card ι - 1 - 2 * i) - 1) := by
  rw [natCard_selfOrthogonal_eq_isIsotropic]
  simpa [Module.finrank_fintype_fun_eq_card] using LinearMap.BilinForm.natCard_isIsotropic_mul_odd
    (B := (dotProductBilin F F : LinearMap.BilinForm F (ι → F)))
    h2 TauCeti.isSymm_dotProductBilin nondegenerate_dotProductBilin
    (by rwa [Module.finrank_fintype_fun_eq_card]) (by rwa [Module.finrank_fintype_fun_eq_card])

private lemma cast_prod_pow_sub_one (q : ℕ) (hq : 1 ≤ q) (s : Finset ℕ) (f : ℕ → ℕ) :
    ((∏ i ∈ s, (q ^ f i - 1) : ℕ) : ℚ) = ∏ i ∈ s, ((q : ℚ) ^ f i - 1) := by
  rw [Nat.cast_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ hq), Nat.cast_pow, Nat.cast_one]

private lemma cast_eq_div_of_mul_prod {F : Type*} [Field F] [Finite F] {N k A : ℕ}
    (h : N * ∏ i ∈ Finset.Icc 1 k, (Nat.card F ^ i - 1) = A) :
    (N : ℚ) = (A : ℚ) / ∏ i ∈ Finset.Icc 1 k, ((Nat.card F : ℚ) ^ i - 1) := by
  have hq1 : 1 < Nat.card F := LinearMap.BilinForm.one_lt_natCard_field
  have hq : 1 ≤ Nat.card F := le_of_lt hq1
  have hden : (∏ i ∈ Finset.Icc 1 k, ((Nat.card F : ℚ) ^ i - 1)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; intro i hi; rw [Finset.mem_Icc] at hi
    have : (1 : ℚ) < (Nat.card F : ℚ) ^ i := by exact_mod_cast Nat.one_lt_pow (by omega) hq1
    linarith
  rw [eq_div_iff hden, ← cast_prod_pow_sub_one (Nat.card F) hq (Finset.Icc 1 k) (fun i ↦ i),
    ← Nat.cast_mul, h]

/-- Rational-quotient mass formula (Kim and Park, 2017) for $k$-dimensional Euclidean
self-orthogonal codes of odd length $|\iota|$ ($2k \le |\iota|$) over a finite field $F$ of odd
characteristic. -/
theorem cast_natCard_isSelfOrthogonal_and_finrank_eq_odd {F ι : Type*} [Field F] [Finite F]
    [Fintype ι] (h2 : (2 : F) ≠ 0) (hodd : Odd (Fintype.card ι)) {k : ℕ}
    (hk : 2 * k ≤ Fintype.card ι) :
    (Nat.card {C : Submodule F (ι → F) // C.IsSelfOrthogonal ∧ Module.finrank F C = k} : ℚ) =
      (∏ i ∈ Finset.range k, ((Nat.card F : ℚ) ^ (Fintype.card ι - 1 - 2 * i) - 1)) /
        (∏ i ∈ Finset.Icc 1 k, ((Nat.card F : ℚ) ^ i - 1)) := by
  have hq : 1 ≤ Nat.card F := le_of_lt LinearMap.BilinForm.one_lt_natCard_field
  rw [cast_eq_div_of_mul_prod (F := F)
    (natCard_isSelfOrthogonal_and_finrank_eq_mul_odd h2 hodd hk),
    cast_prod_pow_sub_one (Nat.card F) hq (Finset.range k) (fun i ↦ Fintype.card ι - 1 - 2 * i)]

/-- Product mass formula for $k$-dimensional Euclidean self-orthogonal codes ($1 \le k$,
$2k \le |\iota|$) of even length $|\iota|$ when $(-1)^{|\iota|/2}$ is a square in $F$. -/
theorem natCard_isSelfOrthogonal_and_finrank_eq_mul_even_of_isSquare {F ι : Type*} [Field F]
    [Finite F] [Fintype ι] (h2 : (2 : F) ≠ 0) (heven : Even (Fintype.card ι))
    (hsq : IsSquare ((-1 : F) ^ (Fintype.card ι / 2))) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : 2 * k ≤ Fintype.card ι) :
    Nat.card {C : Submodule F (ι → F) // C.IsSelfOrthogonal ∧ Module.finrank F C = k} *
      ∏ i ∈ Finset.Icc 1 k, (Nat.card F ^ i - 1) =
      (Nat.card F ^ (Fintype.card ι - k) - Nat.card F ^ (Fintype.card ι / 2 - k) +
        Nat.card F ^ (Fintype.card ι / 2) - 1) *
      ∏ i ∈ Finset.Ico 1 k, (Nat.card F ^ (Fintype.card ι - 2 * i) - 1) := by
  rw [natCard_selfOrthogonal_eq_isIsotropic]
  simpa [Module.finrank_fintype_fun_eq_card] using
    LinearMap.BilinForm.natCard_isIsotropic_mul_even_of_hasMaxWittIndex
      (B := (dotProductBilin F F : LinearMap.BilinForm F (ι → F)))
      h2 TauCeti.isSymm_dotProductBilin nondegenerate_dotProductBilin
      (by rwa [Module.finrank_fintype_fun_eq_card])
      ((hasMaxWittIndex_dotProductBilin_iff_isSquare h2 heven).mpr hsq) hk1
      (by rwa [Module.finrank_fintype_fun_eq_card])

/-- Rational-quotient mass formula (Kim and Park, 2017) for $k$-dimensional Euclidean
self-orthogonal codes ($1 \le k$, $2k \le |\iota|$) of even length $|\iota|$ when
$(-1)^{|\iota|/2}$ is a square in $F$. -/
theorem cast_natCard_isSelfOrthogonal_and_finrank_eq_even_of_isSquare {F ι : Type*} [Field F]
    [Finite F] [Fintype ι] (h2 : (2 : F) ≠ 0) (heven : Even (Fintype.card ι))
    (hsq : IsSquare ((-1 : F) ^ (Fintype.card ι / 2))) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : 2 * k ≤ Fintype.card ι) :
    (Nat.card {C : Submodule F (ι → F) // C.IsSelfOrthogonal ∧ Module.finrank F C = k} : ℚ) =
      (((Nat.card F : ℚ) ^ (Fintype.card ι - k) - (Nat.card F : ℚ) ^ (Fintype.card ι / 2 - k) +
          (Nat.card F : ℚ) ^ (Fintype.card ι / 2) - 1) *
        ∏ i ∈ Finset.Ico 1 k, ((Nat.card F : ℚ) ^ (Fintype.card ι - 2 * i) - 1)) /
      (∏ i ∈ Finset.Icc 1 k, ((Nat.card F : ℚ) ^ i - 1)) := by
  have hq : 1 ≤ Nat.card F := le_of_lt LinearMap.BilinForm.one_lt_natCard_field
  rw [cast_eq_div_of_mul_prod (F := F)
    (natCard_isSelfOrthogonal_and_finrank_eq_mul_even_of_isSquare h2 heven hsq hk1 hk),
    Nat.cast_mul,
    cast_prod_pow_sub_one (Nat.card F) hq (Finset.Ico 1 k) (fun i ↦ Fintype.card ι - 2 * i)]
  refine congrArg (· * _ / _) ?_
  rcases heven with ⟨m, hm⟩
  have hle1 := Nat.pow_le_pow_right hq (by omega : Fintype.card ι / 2 - k ≤ Fintype.card ι - k)
  have hp_m := Nat.one_le_pow (Fintype.card ι / 2) _ hq
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hle1]
  simp only [Nat.cast_pow, Nat.cast_one]

/-- Product mass formula for $k$-dimensional Euclidean self-orthogonal codes ($1 \le k$,
$2k \le |\iota|$) of even length $|\iota|$ when $(-1)^{|\iota|/2}$ is not a square in $F$. -/
theorem natCard_isSelfOrthogonal_and_finrank_eq_mul_even_of_not_isSquare {F ι : Type*} [Field F]
    [Finite F] [Fintype ι] (h2 : (2 : F) ≠ 0) (heven : Even (Fintype.card ι))
    (hsq : ¬ IsSquare ((-1 : F) ^ (Fintype.card ι / 2))) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : 2 * k ≤ Fintype.card ι) :
    Nat.card {C : Submodule F (ι → F) // C.IsSelfOrthogonal ∧ Module.finrank F C = k} *
      ∏ i ∈ Finset.Icc 1 k, (Nat.card F ^ i - 1) =
      (Nat.card F ^ (Fintype.card ι - k) + Nat.card F ^ (Fintype.card ι / 2 - k) -
        Nat.card F ^ (Fintype.card ι / 2) - 1) *
      ∏ i ∈ Finset.Ico 1 k, (Nat.card F ^ (Fintype.card ι - 2 * i) - 1) := by
  rw [natCard_selfOrthogonal_eq_isIsotropic]
  simpa [Module.finrank_fintype_fun_eq_card] using
    LinearMap.BilinForm.natCard_isIsotropic_mul_even_of_not_hasMaxWittIndex
      (B := (dotProductBilin F F : LinearMap.BilinForm F (ι → F)))
      h2 TauCeti.isSymm_dotProductBilin nondegenerate_dotProductBilin
      (by rwa [Module.finrank_fintype_fun_eq_card])
      (mt (hasMaxWittIndex_dotProductBilin_iff_isSquare h2 heven).mp hsq) hk1
      (by rwa [Module.finrank_fintype_fun_eq_card])

/-- Rational-quotient mass formula (Kim and Park, 2017) for $k$-dimensional Euclidean
self-orthogonal codes ($1 \le k$, $2k \le |\iota|$) of even length $|\iota|$ when
$(-1)^{|\iota|/2}$ is not a square in $F$. -/
theorem cast_natCard_isSelfOrthogonal_and_finrank_eq_even_of_not_isSquare {F ι : Type*} [Field F]
    [Finite F] [Fintype ι] (h2 : (2 : F) ≠ 0) (heven : Even (Fintype.card ι))
    (hsq : ¬ IsSquare ((-1 : F) ^ (Fintype.card ι / 2))) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : 2 * k ≤ Fintype.card ι) :
    (Nat.card {C : Submodule F (ι → F) // C.IsSelfOrthogonal ∧ Module.finrank F C = k} : ℚ) =
      (((Nat.card F : ℚ) ^ (Fintype.card ι - k) + (Nat.card F : ℚ) ^ (Fintype.card ι / 2 - k) -
          (Nat.card F : ℚ) ^ (Fintype.card ι / 2) - 1) *
        ∏ i ∈ Finset.Ico 1 k, ((Nat.card F : ℚ) ^ (Fintype.card ι - 2 * i) - 1)) /
      (∏ i ∈ Finset.Icc 1 k, ((Nat.card F : ℚ) ^ i - 1)) := by
  have hq : 1 ≤ Nat.card F := le_of_lt LinearMap.BilinForm.one_lt_natCard_field
  rw [cast_eq_div_of_mul_prod (F := F)
    (natCard_isSelfOrthogonal_and_finrank_eq_mul_even_of_not_isSquare h2 heven hsq hk1 hk),
    Nat.cast_mul,
    cast_prod_pow_sub_one (Nat.card F) hq (Finset.Ico 1 k) (fun i ↦ Fintype.card ι - 2 * i)]
  refine congrArg (· * _ / _) ?_
  rcases heven with ⟨m, hm⟩
  have hle0 := Nat.pow_le_pow_right hq (by omega : Fintype.card ι / 2 ≤ Fintype.card ι - k)
  have hp_mk := Nat.one_le_pow (Fintype.card ι / 2 - k) _ hq
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_add]
  simp only [Nat.cast_pow, Nat.cast_one]

end EuclideanCodes

section ConcreteWitnesses

local instance instSelfOrthogonalCountFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

local instance instSelfOrthogonalCountFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Over $\mathbb{F}_3$, there are $8$ Euclidean self-dual codes of length $4$. -/
theorem natCard_isSelfOrthogonal_zmod_three_fin_four_two :
    Nat.card {C : Submodule (ZMod 3) (Fin 4 → ZMod 3) //
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 3) C = 2} = 8 := by
  have h := natCard_isSelfOrthogonal_and_finrank_eq_mul_even_of_isSquare
    (F := ZMod 3) (ι := Fin 4) (by decide) ⟨2, rfl⟩ ⟨1, by decide⟩ (k := 2) (by omega) (by decide)
  rw [Nat.card_zmod, Fintype.card_fin] at h; norm_num [Finset.prod_Icc_succ_top] at h; omega

/-- Over $\mathbb{F}_3$, there are $112$ Euclidean self-orthogonal $1$-dimensional codes of length
$6$. -/
theorem natCard_isSelfOrthogonal_zmod_three_fin_six_one :
    Nat.card {C : Submodule (ZMod 3) (Fin 6 → ZMod 3) //
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 3) C = 1} = 112 := by
  have hnsq : ¬ IsSquare ((-1 : ZMod 3) ^ (Fintype.card (Fin 6) / 2)) := by
    rw [Fintype.card_fin]; rintro ⟨r, hr⟩; fin_cases r <;> revert hr <;> decide
  have h := natCard_isSelfOrthogonal_and_finrank_eq_mul_even_of_not_isSquare
    (F := ZMod 3) (ι := Fin 6) (by decide) ⟨3, rfl⟩ hnsq (k := 1) (by omega) (by decide)
  rw [Nat.card_zmod, Fintype.card_fin] at h; norm_num at h; omega

/-- Over $\mathbb{F}_5$, there are $2$ Euclidean self-dual codes of length $2$. -/
theorem natCard_isSelfOrthogonal_zmod_five_fin_two_one :
    Nat.card {C : Submodule (ZMod 5) (Fin 2 → ZMod 5) //
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 5) C = 1} = 2 := by
  have h := natCard_isSelfOrthogonal_and_finrank_eq_mul_even_of_isSquare
    (F := ZMod 5) (ι := Fin 2) (by decide) ⟨1, rfl⟩ ⟨2, by decide⟩ (k := 1) (by omega) (by decide)
  rw [Nat.card_zmod, Fintype.card_fin] at h; norm_num at h; omega

/-- Over $\mathbb{F}_5$, there are $6$ Euclidean self-orthogonal $1$-dimensional codes of length
$3$. -/
theorem natCard_isSelfOrthogonal_zmod_five_fin_three_one :
    Nat.card {C : Submodule (ZMod 5) (Fin 3 → ZMod 5) //
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 5) C = 1} = 6 := by
  have h := natCard_isSelfOrthogonal_and_finrank_eq_mul_odd
    (F := ZMod 5) (ι := Fin 3) (by decide) ⟨1, rfl⟩ (k := 1) (by decide)
  rw [Nat.card_zmod, Fintype.card_fin] at h; norm_num at h; omega

/-- Over $\mathbb{F}_5$, there are $12$ Euclidean self-dual codes of length $4$. -/
theorem natCard_isSelfOrthogonal_zmod_five_fin_four_two :
    Nat.card {C : Submodule (ZMod 5) (Fin 4 → ZMod 5) //
      C.IsSelfOrthogonal ∧ Module.finrank (ZMod 5) C = 2} = 12 := by
  have h := natCard_isSelfOrthogonal_and_finrank_eq_mul_even_of_isSquare
    (F := ZMod 5) (ι := Fin 4) (by decide) ⟨2, rfl⟩ ⟨1, by decide⟩ (k := 2) (by omega) (by decide)
  rw [Nat.card_zmod, Fintype.card_fin] at h; norm_num [Finset.prod_Icc_succ_top] at h; omega

end ConcreteWitnesses
end Submodule

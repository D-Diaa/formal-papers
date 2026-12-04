/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Stability.CurveVectorBundle

/-!
# Subspace Codimension, Valuation-Ring Semicontinuity, and Elementary Modifications

This module develops intrinsic subspace codimension and Grassmann triangle inequalities over a
division ring, valuation-ring rank lower semicontinuity and subspace intersection upper
semicontinuity across generic and special fibers, elementary modifications of constant-rank
vector bundles on proper integral curves, and induced subbundle slope-gap dichotomies. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.Submodule.codim`: ambient codimension `Module.finrank K (E ⧸ U)` of a subspace
  `U ≤ E`.
* `PaperLib.Submodule.relInterCodim`: intrinsic relative intersection codimension
  `Module.finrank K (U ⧸ V.comap U.subtype)` of `U ⊓ V` inside `U`.
* `PaperLib.Submodule.quotComapSubtypeEquivRange`: first isomorphism equivalence
  `(U ⧸ V.comap U.subtype) ≃ₗ[K] LinearMap.range ((Submodule.mkQ V).comp U.subtype)`.

## Main results

* `PaperLib.Submodule.relInterCodim_eq_finrank_range`,
  `PaperLib.Submodule.relInterCodim_le_codim`, `PaperLib.Submodule.codim_finset_inf_le`,
  `PaperLib.Submodule.finrank_inf_add_relInterCodim`, `PaperLib.Submodule.relInterCodim_triangle`,
  `PaperLib.Submodule.relInterCodim_four_chain`,
  `PaperLib.Submodule.injective_prod_mkQ_of_finrank_one_of_ne`: division-ring codimension
  calculus and Grassmann triangle inequalities.
* `PaperLib.ValuationRing.linearIndependent_tmul_fractionRing_of_residueField`,
  `PaperLib.ValuationRing.finrank_range_baseChange_residueField_le_fractionRing`,
  `PaperLib.ValuationRing.relInterCodim_baseChange_residueField_le_fractionRing`,
  `PaperLib.ValuationRing.finrank_inf_baseChange_fractionRing_le_residueField`,
  `PaperLib.ValuationRing.inf_baseChange_fractionRing_eq_bot_of_residueField_eq_bot`,
  `PaperLib.ValuationRing.codim_inf_baseChange_residueField_le_fractionRing`: valuation-ring
  linear independence lifting and rank/intersection semicontinuity.
* `PaperLib.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank`
  (`mumfordSlope_eq_sub_eulerCharBelow_div`, `mumfordSlope_elementaryModification_of_isCurveOver`,
  `mumfordSlope_elementaryModification_of_section`, `inducedSubbundle_degree_and_slope_gap_of_eq`,
  `inducedSubbundle_degree_and_slope_gap_of_ne`, `doublePointModification_slope_and_gap`), and
  `PaperLib.AlgebraicGeometry.projectiveLine.exists_rank_two_point_modification_on_projectiveLine`:
  curve elementary modification slope shifts, rank-`2` subbundle dichotomies, and `ℙ¹_ℚ` witness.

## References

* M. Maruyama, *Elementary transformations in the theory of algebraic vector bundles*, in
  *Algebraic Geometry (La Rábida, 1981)*, Lecture Notes in Mathematics **961**, Springer, 1982,
  doi:10.1007/bfb0071286.
* G. Harder and M. S. Narasimhan, *On the cohomology groups of moduli spaces of vector bundles on
  curves*, Math. Ann. **208** (1975), 245–254, doi:10.1007/bf01357141.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**, Springer, 1977,
  doi:10.1007/978-1-4757-3849-0.
* D. Huybrechts and M. Lehn, *The Geometry of Moduli Spaces of Sheaves*, 2nd ed., Cambridge
  University Press, 2010, doi:10.1017/cbo9780511711985.
* R. Friedman, *Algebraic Surfaces and Holomorphic Vector Bundles*, Universitext, Springer, 1998,
  doi:10.1007/978-1-4612-1688-9.

## Tags

vector bundle, elementary modification, Mumford slope, Grassmann inequality, valuation ring,
semicontinuity, algebraic curve
-/

/-! ### Section 1: Ambient Codimension, Relative Intersection Codimension, and Grassmann Calculus -/

namespace PaperLib.Submodule
section DivisionRing
variable {K E : Type*} [DivisionRing K] [AddCommGroup E] [Module K E]

/-- Ambient codimension `dim_K(E / U)` of `U ≤ E` (`0` when `E / U` is infinite-dimensional). -/
@[expose] public noncomputable def codim (U : _root_.Submodule K E) : ℕ :=
  Module.finrank K (E ⧸ U)

/-- Intrinsic relative intersection codimension `dim_K(U / ι_U⁻¹(V))` of `U ⊓ V` inside `U`. -/
@[expose] public noncomputable def relInterCodim (U V : _root_.Submodule K E) : ℕ :=
  Module.finrank K (U ⧸ V.comap U.subtype)

/-- First isomorphism `U / ι_U⁻¹(V) ≃ₗ[K] range(π_V ∘ ι_U)` for `U → E → E / V`. -/
@[expose] public noncomputable def quotComapSubtypeEquivRange (U V : _root_.Submodule K E) :
    (U ⧸ V.comap U.subtype) ≃ₗ[K] LinearMap.range ((_root_.Submodule.mkQ V).comp U.subtype) :=
  (_root_.Submodule.quotEquivOfEq (V.comap U.subtype)
    (LinearMap.ker ((_root_.Submodule.mkQ V).comp U.subtype))
    (by rw [LinearMap.ker_comp, _root_.Submodule.ker_mkQ])).trans
    (((_root_.Submodule.mkQ V).comp U.subtype).quotKerEquivRange)

/-- Evaluation of `quotComapSubtypeEquivRange` on a coset representative `u : U`. -/
@[simp, grind =] public lemma quotComapSubtypeEquivRange_mk
    (U V : _root_.Submodule K E) (u : U) :
    ((quotComapSubtypeEquivRange U V (_root_.Submodule.Quotient.mk u) :
      LinearMap.range ((_root_.Submodule.mkQ V).comp U.subtype)) : E ⧸ V) =
      _root_.Submodule.Quotient.mk (u : E) := by
  simp [quotComapSubtypeEquivRange]

/-- Evaluation of `(quotComapSubtypeEquivRange U V).symm` on the image of `u : U`. -/
@[simp, grind =] public lemma quotComapSubtypeEquivRange_symm_apply_mk
    (U V : _root_.Submodule K E) (u : U) :
    (quotComapSubtypeEquivRange U V).symm ⟨_root_.Submodule.Quotient.mk (u : E), ⟨u, rfl⟩⟩ =
      _root_.Submodule.Quotient.mk u := by
  apply (quotComapSubtypeEquivRange U V).injective; ext; simp [quotComapSubtypeEquivRange]

/-- Unconditional identification of `relInterCodim U V` with `dim_K range(π_V ∘ ι_U)`. -/
public theorem relInterCodim_eq_finrank_range (U V : _root_.Submodule K E) :
    relInterCodim U V =
      Module.finrank K (LinearMap.range ((_root_.Submodule.mkQ V).comp U.subtype)) :=
  (quotComapSubtypeEquivRange U V).finrank_eq

/-- Unconditional vanishing of `relInterCodim U U`. -/
@[simp, grind =] public theorem relInterCodim_self (U : _root_.Submodule K E) :
    relInterCodim U U = 0 := by
  have htop : U.comap U.subtype = ⊤ := by ext x; simp
  have : Subsingleton (U ⧸ U.comap U.subtype) := by rw [htop]; infer_instance
  rw [relInterCodim]; exact Module.finrank_zero_of_subsingleton

/-- For coinciding subspaces `U = V`, `codim_U(U ⊓ V) = 0`. -/
public lemma relInterCodim_rank_one_of_eq {U V : _root_.Submodule K E} (h : U = V) :
    relInterCodim U V = 0 := by
  subst h; exact relInterCodim_self U

/-- Unconditional vanishing of `codim_E(⊤)`. -/
@[simp, grind =] public theorem codim_top : codim (⊤ : _root_.Submodule K E) = 0 := by
  rw [codim]; exact Module.finrank_zero_of_subsingleton

/-- Unconditional ambient codimension `codim_E(⊥) = dim_K E`. -/
@[simp, grind =] public theorem codim_bot :
    codim (⊥ : _root_.Submodule K E) = Module.finrank K E :=
  (_root_.Submodule.quotEquivOfEqBot ⊥ rfl).finrank_eq

/-- Whenever `E / V` is finite-dimensional over `K`, `codim_U(U ⊓ V) ≤ codim_E(V)`. -/
public theorem relInterCodim_le_codim (U V : _root_.Submodule K E)
    [FiniteDimensional K (E ⧸ V)] : relInterCodim U V ≤ codim V := by
  rw [relInterCodim_eq_finrank_range, codim]; exact _root_.Submodule.finrank_le _

private lemma ker_prod_mkQ (K₁ K₂ : _root_.Submodule K E) :
    LinearMap.ker (K₁.mkQ.prod K₂.mkQ) = K₁ ⊓ K₂ := by
  rw [LinearMap.ker_prod, _root_.Submodule.ker_mkQ, _root_.Submodule.ker_mkQ]

section FiniteDimensionalAmbient
variable [FiniteDimensional K E]

/-- Rank-nullity identity `dim_K U + codim_E(U) = dim_K E` in finite-dimensional `E`. -/
public theorem finrank_add_codim (U : _root_.Submodule K E) :
    Module.finrank K U + codim U = Module.finrank K E := by
  rw [codim, add_comm]; exact _root_.Submodule.finrank_quotient_add_finrank U

/-- Difference formula `codim_E(U) = dim_K E - dim_K U` in finite-dimensional `E`. -/
public theorem codim_eq_sub (U : _root_.Submodule K E) :
    codim U = Module.finrank K E - Module.finrank K U :=
  Nat.eq_sub_of_add_eq' (finrank_add_codim U)

/-- Modular identity `codim_E(U ⊓ V) + codim_E(U ⊔ V) = codim_E(U) + codim_E(V)`. -/
public theorem codim_inf_add_codim_sup (U V : _root_.Submodule K E) :
    codim (U ⊓ V) + codim (U ⊔ V) = codim U + codim V := by
  have hU := finrank_add_codim U; have hV := finrank_add_codim V
  have hinf := finrank_add_codim (U ⊓ V); have hsup := finrank_add_codim (U ⊔ V)
  have hmod := _root_.Submodule.finrank_sup_add_finrank_inf_eq U V; omega

/-- Subadditivity of ambient codimension under binary intersection. -/
public theorem codim_inf_le (U V : _root_.Submodule K E) :
    codim (U ⊓ V) ≤ codim U + codim V := by
  rw [← codim_inf_add_codim_sup U V]; exact Nat.le_add_right _ _

/-- Finite-family intersection subadditivity `codim_E(⨅_{i ∈ s} U_i) ≤ ∑_{i ∈ s} codim_E(U_i)`. -/
public theorem codim_finset_inf_le {ι : Type*} (s : Finset ι) (U : ι → _root_.Submodule K E) :
    codim (s.inf U) ≤ ∑ i ∈ s, codim (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, Finset.sum_empty, codim_top]
  | insert a s ha ih =>
    rw [Finset.inf_insert, Finset.sum_insert ha]
    exact (codim_inf_le (U a) (s.inf U)).trans (Nat.add_le_add_left ih _)

/-- Relative rank-nullity `dim_K(U ⊓ V) + codim_U(U ⊓ V) = dim_K U` in finite-dimensional `E`. -/
public theorem finrank_inf_add_relInterCodim (U V : _root_.Submodule K E) :
    Module.finrank K ↥(U ⊓ V) + relInterCodim U V = Module.finrank K U := by
  have hcomap : Module.finrank K ↥(V.comap U.subtype) = Module.finrank K ↥(U ⊓ V) := by
    rw [(_root_.Submodule.equivMapOfInjective U.subtype U.injective_subtype
      (V.comap U.subtype)).finrank_eq, _root_.Submodule.map_comap_subtype]
  rw [relInterCodim, ← hcomap, add_comm]
  exact _root_.Submodule.finrank_quotient_add_finrank (V.comap U.subtype)

/-- Difference formula `codim_U(U ⊓ V) = dim_K U - dim_K(U ⊓ V)` in finite-dimensional `E`. -/
public theorem relInterCodim_eq_sub (U V : _root_.Submodule K E) :
    relInterCodim U V = Module.finrank K U - Module.finrank K ↥(U ⊓ V) :=
  Nat.eq_sub_of_add_eq' (finrank_inf_add_relInterCodim U V)

/-- Characterization of vanishing relative intersection codimension (`= 0 ↔ U ≤ V`). -/
@[simp, grind =] public theorem relInterCodim_eq_zero_iff (U V : _root_.Submodule K E) :
    relInterCodim U V = 0 ↔ U ≤ V := by
  rw [relInterCodim_eq_sub, Nat.sub_eq_zero_iff_le]
  exact ⟨fun hle ↦ le_of_inf_eq (_root_.Submodule.eq_of_le_of_finrank_le inf_le_left hle),
    fun hUV ↦ by rw [inf_eq_left.mpr hUV]⟩

/-- Symmetry of relative intersection codimension for subspaces of equal dimension. -/
public theorem relInterCodim_comm_of_finrank_eq {U V : _root_.Submodule K E}
    (h : Module.finrank K U = Module.finrank K V) : relInterCodim U V = relInterCodim V U := by
  rw [relInterCodim_eq_sub, relInterCodim_eq_sub, h, inf_comm]

/-- For subspaces of equal finite dimension, `codim_U(U ⊓ V) = 0 ↔ U = V`. -/
public theorem relInterCodim_eq_zero_iff_eq_of_finrank_eq {U V : _root_.Submodule K E}
    (h : Module.finrank K U = Module.finrank K V) : relInterCodim U V = 0 ↔ U = V := by
  rw [relInterCodim_eq_zero_iff]
  exact ⟨fun hle ↦ _root_.Submodule.eq_of_le_of_finrank_eq hle h, fun heq ↦ heq.le⟩

/-- For distinct `1`-dimensional subspaces `U, V ≤ E`, `codim_U(U ⊓ V) = 1`. -/
public theorem relInterCodim_rank_one_of_ne {U V : _root_.Submodule K E}
    (hU : Module.finrank K U = 1) (hV : Module.finrank K V = 1) (hne : U ≠ V) :
    relInterCodim U V = 1 := by
  have hle : relInterCodim U V ≤ 1 := by rw [relInterCodim_eq_sub, hU]; exact Nat.sub_le _ _
  have hne0 : relInterCodim U V ≠ 0 := by
    rwa [Ne, relInterCodim_eq_zero_iff_eq_of_finrank_eq (hU.trans hV.symm)]
  omega

/-- Zero-or-one dichotomy for the relative intersection codimension of `1`-dimensional lines. -/
public theorem relInterCodim_rank_one_eq_ite {U V : _root_.Submodule K E}
    (hU : Module.finrank K U = 1) (hV : Module.finrank K V = 1) [Decidable (U = V)] :
    relInterCodim U V = if U = V then 0 else 1 := by
  split_ifs with h
  · exact relInterCodim_rank_one_of_eq h
  · exact relInterCodim_rank_one_of_ne hU hV h

/-- Grassmann triangle inequality `codim_X(X ⊓ Z) ≤ codim_X(X ⊓ Y) + codim_Y(Y ⊓ Z)`. -/
public theorem relInterCodim_triangle (X Y Z : _root_.Submodule K E) :
    relInterCodim X Z ≤ relInterCodim X Y + relInterCodim Y Z := by
  have h1 := _root_.Submodule.finrank_mono
    (inf_le_inf (inf_le_left : X ⊓ Y ≤ X) (inf_le_right : Y ⊓ Z ≤ Z))
  have h2 := _root_.Submodule.finrank_mono
    (sup_le (inf_le_right : X ⊓ Y ≤ Y) (inf_le_left : Y ⊓ Z ≤ Y))
  have h3 := _root_.Submodule.finrank_sup_add_finrank_inf_eq (X ⊓ Y) (Y ⊓ Z)
  have h4 := _root_.Submodule.finrank_mono (inf_le_left : X ⊓ Y ≤ X)
  have h5 := _root_.Submodule.finrank_mono (inf_le_left : Y ⊓ Z ≤ Y)
  rw [relInterCodim_eq_sub, relInterCodim_eq_sub, relInterCodim_eq_sub]; omega

/-- Four-subspace Grassmann chain inequality for relative intersection codimension. -/
public theorem relInterCodim_four_chain (X Y Z W : _root_.Submodule K E) :
    relInterCodim X W ≤ relInterCodim X Y + relInterCodim Y Z + relInterCodim Z W :=
  (relInterCodim_triangle X Z W).trans (Nat.add_le_add_right (relInterCodim_triangle X Y Z) _)

/-- Distinct `1`-dimensional subspaces `K₁, K₂ ≤ E` satisfy `K₁ ⊓ K₂ = ⊥`. -/
public theorem inf_eq_bot_of_finrank_one_of_ne {K₁ K₂ : _root_.Submodule K E}
    (h₁ : Module.finrank K K₁ = 1) (h₂ : Module.finrank K K₂ = 1) (hne : K₁ ≠ K₂) :
    K₁ ⊓ K₂ = ⊥ := by
  have hcod := relInterCodim_rank_one_of_ne h₁ h₂ hne
  have hsum := finrank_inf_add_relInterCodim K₁ K₂
  exact _root_.Submodule.finrank_eq_zero.mp (by omega)

/-- For distinct `1`-dimensional subspaces `K₁, K₂ ≤ E`, `E → (E / K₁) × (E / K₂)` is injective. -/
public theorem injective_prod_mkQ_of_finrank_one_of_ne {K₁ K₂ : _root_.Submodule K E}
    (h₁ : Module.finrank K K₁ = 1) (h₂ : Module.finrank K K₂ = 1) (hne : K₁ ≠ K₂) :
    Function.Injective (K₁.mkQ.prod K₂.mkQ) := by
  rw [← LinearMap.ker_eq_bot, ker_prod_mkQ]; exact inf_eq_bot_of_finrank_one_of_ne h₁ h₂ hne

end FiniteDimensionalAmbient
end DivisionRing
end PaperLib.Submodule

/-! ### Section 2: Valuation-Ring Rank Semicontinuity and Subspace Specialization -/

namespace PaperLib.ValuationRing
open scoped TensorProduct

private lemma baseChange_injective_of_leftInverse {R F U M : Type*} [CommRing R] [CommRing F]
    [Algebra R F] [AddCommGroup U] [Module R U] [AddCommGroup M] [Module R M]
    {f : U →ₗ[R] M} (hf : ∃ f' : M →ₗ[R] U, f'.comp f = LinearMap.id) :
    Function.Injective (f.baseChange F) := by
  obtain ⟨f', hf'⟩ := hf; refine Function.LeftInverse.injective (g := f'.baseChange F) fun x ↦ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hf', LinearMap.baseChange_id,
    LinearMap.id_apply]

private lemma baseChange_surjective_of_rightInverse {R F M Q : Type*} [CommRing R] [CommRing F]
    [Algebra R F] [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]
    {g : M →ₗ[R] Q} (hg : ∃ g' : Q →ₗ[R] M, g.comp g' = LinearMap.id) :
    Function.Surjective (g.baseChange F) := by
  obtain ⟨g', hg'⟩ := hg; refine Function.RightInverse.surjective (g := g'.baseChange F) fun y ↦ ?_
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hg', LinearMap.baseChange_id,
    LinearMap.id_apply]

private lemma relInterCodim_range_ker_baseChange_eq {R : Type*} [CommRing R] (F : Type*) [Field F]
    [Algebra R F] {U M Q : Type*} [AddCommGroup U] [Module R U] [AddCommGroup M] [Module R M]
    [AddCommGroup Q] [Module R Q] (f : U →ₗ[R] M) {g : M →ₗ[R] Q}
    (hg : ∃ g' : Q →ₗ[R] M, g.comp g' = LinearMap.id) :
    PaperLib.Submodule.relInterCodim (LinearMap.range (f.baseChange F))
        (LinearMap.ker (g.baseChange F)) =
      Module.finrank F (LinearMap.range ((g.comp f).baseChange F)) := by
  let fF := f.baseChange F; let gF := g.baseChange F
  let eQ : ((F ⊗[R] M) ⧸ LinearMap.ker gF) ≃ₗ[F] (F ⊗[R] Q) :=
    gF.quotKerEquivOfSurjective (baseChange_surjective_of_rightInverse hg)
  rw [PaperLib.Submodule.relInterCodim_eq_finrank_range]
  have hmap : _root_.Submodule.map (eQ : ((F ⊗[R] M) ⧸ LinearMap.ker gF) →ₗ[F] (F ⊗[R] Q))
      (LinearMap.range ((_root_.Submodule.mkQ (LinearMap.ker gF)).comp
        (LinearMap.range fF).subtype)) =
      LinearMap.range ((g.comp f).baseChange F) := by
    rw [LinearMap.baseChange_comp]; ext z; constructor
    · rintro ⟨_, ⟨⟨_, ⟨u, rfl⟩⟩, rfl⟩, rfl⟩; exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩; exact ⟨_root_.Submodule.Quotient.mk (fF u), ⟨⟨fF u, ⟨u, rfl⟩⟩, rfl⟩, rfl⟩
  exact (eQ.ofSubmodules _ _ hmap).finrank_eq

private lemma finrank_baseChange_eq_finrank (R F P : Type*) [CommRing R] [Nontrivial R]
    [Field F] [Algebra R F] [AddCommGroup P] [Module R P] [Module.Free R P] [Module.Finite R P] :
    Module.finrank F (F ⊗[R] P) = Module.finrank R P := by
  let b := Module.Free.chooseBasis R P
  have : Fintype (Module.Free.ChooseBasisIndex R P) := Module.Free.ChooseBasisIndex.fintype R P
  rw [Module.finrank_eq_card_basis (b.baseChange F), Module.finrank_eq_card_basis b]

section Semicontinuity
variable {R : Type*} [CommRing R] [IsDomain R] [_root_.ValuationRing R]

private lemma exists_min_dvd_finset {I : Type*} {s : Finset I} (hs : s.Nonempty) (f : I → R) :
    ∃ j ∈ s, ∀ i ∈ s, f j ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a s _ ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨a, Finset.mem_singleton_self a, fun i hi ↦ by rw [Finset.mem_singleton.mp hi]⟩
    · obtain ⟨j, hj, hdiv⟩ := ih hne
      rcases _root_.ValuationRing.dvd_total (f a) (f j) with haj | hja
      · exact ⟨a, Finset.mem_insert_self a s, fun i hi ↦ (Finset.mem_insert.mp hi).elim
          (fun h ↦ h ▸ dvd_rfl) (fun his ↦ haj.trans (hdiv i his))⟩
      · exact ⟨j, Finset.mem_insert_of_mem hj, fun i hi ↦ (Finset.mem_insert.mp hi).elim
          (fun h ↦ h ▸ hja) (hdiv i)⟩

private lemma range_baseChange_residueField_eq_span {A B : Type*}
    [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module R B] (φ : A →ₗ[R] B) :
    LinearMap.range (φ.baseChange (IsLocalRing.ResidueField R)) =
      _root_.Submodule.span (IsLocalRing.ResidueField R)
        (Set.range fun a : A ↦ (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] φ a) := by
  have htop : _root_.Submodule.span (IsLocalRing.ResidueField R)
      (Set.range fun a : A ↦ (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] a) = ⊤ := by
    rw [eq_top_iff]; rintro x -
    induction x using TensorProduct.inductionOn with
    | tmul c a =>
      obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
      rw [← IsLocalRing.ResidueField.algebraMap_eq, show algebraMap R (IsLocalRing.ResidueField R)
        r = r • (1 : IsLocalRing.ResidueField R) by rw [Algebra.smul_def, mul_one],
        TensorProduct.smul_tmul]
      exact _root_.Submodule.subset_span ⟨r • a, rfl⟩
    | add x y hx hy => exact add_mem hx hy
  rw [← _root_.Submodule.map_top, ← htop, _root_.Submodule.map_span, ← Set.range_comp]; rfl

/-- **Valuation-ring linear independence lifting**: over a valuation domain `R`, if `B` is
torsion-free and `1_κ ⊗ₜ w i` are `κ`-linearly independent, so are `1_K ⊗ₜ w i` over `Frac(R)`. -/
public theorem linearIndependent_tmul_fractionRing_of_residueField
    {B I : Type*} [AddCommGroup B] [Module R B] [Module.IsTorsionFree R B] {w : I → B}
    (hκ : LinearIndependent (IsLocalRing.ResidueField R)
      (fun i ↦ (1 : IsLocalRing.ResidueField R) ⊗ₜ[R] w i)) :
    LinearIndependent (FractionRing R) (fun i ↦ (1 : FractionRing R) ⊗ₜ[R] w i) := by
  classical
  rw [linearIndependent_iff'] at hκ ⊢; intro s c hc i₀ hi₀; by_contra hc₀
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) (s.image c)
  choose r hr using fun i (hi : i ∈ s) ↦ hD (c i) (Finset.mem_image_of_mem c hi)
  let rTot : I → R := fun i ↦ if hi : i ∈ s then r i hi else 0
  have hrTot_eq : ∀ {i : I} (hi : i ∈ s), rTot i = r i hi := fun hi ↦ by simp [rTot, hi]
  have hri₀ : rTot i₀ ≠ 0 := fun h0 ↦ hc₀ <| by
    have hmul : algebraMap R (FractionRing R) (D : R) * c i₀ = 0 := by
      rw [← Algebra.smul_def, ← hr i₀ hi₀, ← hrTot_eq hi₀, h0, map_zero]
    exact (mul_eq_zero.mp hmul).resolve_left
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors D.2)
  have hsumK : (1 : FractionRing R) ⊗ₜ[R] (∑ i ∈ s, rTot i • w i) = 0 := by
    rw [TensorProduct.tmul_sum, show ∑ i ∈ s, (1 : FractionRing R) ⊗ₜ[R] (rTot i • w i) =
        (D : R) • ∑ i ∈ s, c i • ((1 : FractionRing R) ⊗ₜ[R] w i) by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hrTot_eq hi, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, hr i hi,
        ← smul_assoc, TensorProduct.smul_tmul', smul_eq_mul, mul_one], hc, smul_zero]
  obtain ⟨d, hd⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors R)
    (TensorProduct.mk R (FractionRing R) B 1)).mp hsumK
  have hsumB : ∑ i ∈ s, rTot i • w i = 0 :=
    (smul_eq_zero.mp hd).resolve_left (mem_nonZeroDivisors_iff_ne_zero.mp d.2)
  obtain ⟨j, hj', hdiv⟩ := exists_min_dvd_finset
    (s := s.filter (fun i ↦ rTot i ≠ 0)) ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hri₀⟩⟩ rTot
  have hjs : j ∈ s := (Finset.mem_filter.mp hj').1
  have hrj_ne : rTot j ≠ 0 := (Finset.mem_filter.mp hj').2
  choose u hu using fun i (hi : i ∈ s) ↦ (if hri : rTot i = 0 then ⟨0, by simp [hri]⟩ else
    hdiv i (Finset.mem_filter.mpr ⟨hi, hri⟩) : ∃ u : R, rTot i = rTot j * u)
  let uTot : I → R := fun i ↦ if hi : i ∈ s then u i hi else 0
  have huTot_eq : ∀ {i : I} (hi : i ∈ s), uTot i = u i hi := fun hi ↦ by simp [uTot, hi]
  have huj : uTot j = 1 := (mul_right_inj' hrj_ne).mp (by rw [mul_one, huTot_eq hjs, ← hu j hjs])
  have hsmul_u : rTot j • ∑ i ∈ s, uTot i • w i = 0 := by
    rw [Finset.smul_sum, show ∑ i ∈ s, rTot j • (uTot i • w i) = ∑ i ∈ s, rTot i • w i from
      Finset.sum_congr rfl fun i hi ↦ by rw [huTot_eq hi, ← mul_smul, ← hu i hi], hsumB]
  have hsum_u : ∑ i ∈ s, uTot i • w i = 0 := (smul_eq_zero.mp hsmul_u).resolve_left hrj_ne
  let redB : B →ₗ[R] IsLocalRing.ResidueField R ⊗[R] B := TensorProduct.mk R _ B 1
  have hred : ∑ i ∈ s, IsLocalRing.residue R (uTot i) •
      ((1 : IsLocalRing.ResidueField R) ⊗ₜ[R] w i) = 0 := by
    have h1 := congrArg redB hsum_u; rw [map_zero, map_sum] at h1
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h1
    simp only [redB, TensorProduct.mk_apply]
    rw [← TensorProduct.smul_tmul, ← IsLocalRing.ResidueField.algebraMap_eq,
      Algebra.smul_def, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have huj0 : IsLocalRing.residue R (uTot j) = 0 := hκ s _ hred j hjs
  rw [huj, map_one] at huj0; exact one_ne_zero huj0

/-- **Valuation-ring rank lower semicontinuity**: for `φ : A →ₗ[R] B` into finite free `B`,
`dim_κ range(φ.baseChange κ) ≤ dim_K range(φ.baseChange K)`. -/
public theorem finrank_range_baseChange_residueField_le_fractionRing
    {A B : Type*} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [Module.Free R B] [Module.Finite R B] (φ : A →ₗ[R] B) :
    Module.finrank (IsLocalRing.ResidueField R)
        (LinearMap.range (φ.baseChange (IsLocalRing.ResidueField R))) ≤
      Module.finrank (FractionRing R) (LinearMap.range (φ.baseChange (FractionRing R))) := by
  set κ := IsLocalRing.ResidueField R; set K := FractionRing R
  let Rκ := LinearMap.range (φ.baseChange κ)
  let Sκ' : Set ↥Rκ := Set.range fun a : A ↦ ⟨(1 : κ) ⊗ₜ[R] φ a, ⟨(1 : κ) ⊗ₜ[R] a, by simp⟩⟩
  have hs : ∀ z : ↥Rκ, z ∈ _root_.Submodule.span κ Sκ' := by
    rintro ⟨x, hx⟩
    have hx' : x ∈ _root_.Submodule.span κ (Set.range fun a : A ↦ (1 : κ) ⊗ₜ[R] φ a) := by
      rw [← range_baseChange_residueField_eq_span φ]; exact hx
    have hmap : ((_root_.Submodule.span κ Sκ').map Rκ.subtype) =
        _root_.Submodule.span κ (Set.range fun a : A ↦ (1 : κ) ⊗ₜ[R] φ a) := by
      rw [_root_.Submodule.map_span, ← Set.range_comp]; rfl
    rw [← hmap, _root_.Submodule.mem_map] at hx'
    obtain ⟨y, hy, rfl⟩ := hx'
    exact hy
  let b := Module.Basis.ofSpan (K := κ) (V := ↥Rκ) (s := Sκ') (fun z _ ↦ hs z)
  have hfin := Module.Finite.finite_basis b
  let := @Fintype.ofFinite _ hfin
  have hsubset := Module.Basis.ofSpan_subset (K := κ) (V := ↥Rκ) (s := Sκ') (fun z _ ↦ hs z)
  have ha : ∀ i, ∃ a : A, (⟨(1 : κ) ⊗ₜ[R] φ a, ⟨(1 : κ) ⊗ₜ[R] a, by simp⟩⟩ : Rκ) = b i := by
    intro i; obtain ⟨a, ha⟩ := hsubset (Set.mem_range_self i); exact ⟨a, ha⟩
  choose aFn haFn using ha
  have hlinκ : LinearIndependent κ (fun i ↦ (1 : κ) ⊗ₜ[R] φ (aFn i)) := by
    have hcomp := b.linearIndependent.map' Rκ.subtype (_root_.Submodule.ker_subtype Rκ)
    convert hcomp using 1; ext i; exact congrArg Subtype.val (haFn i)
  have hlinK_sub : LinearIndependent K
      (fun i ↦ (⟨(1 : K) ⊗ₜ[R] φ (aFn i), ⟨(1 : K) ⊗ₜ[R] aFn i, by simp⟩⟩ :
        LinearMap.range (φ.baseChange K))) :=
    LinearIndependent.of_comp (LinearMap.range (φ.baseChange K)).subtype
      (linearIndependent_tmul_fractionRing_of_residueField hlinκ)
  rw [Module.finrank_eq_card_basis b]
  exact hlinK_sub.fintype_card_le_finrank

section FiberSpecialization
variable {U M Q : Type*} [AddCommGroup U] [Module R U] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q] [Module.Free R Q] [Module.Finite R Q]

/-- **Lower semicontinuity of relative intersection codimension** across `κ` and `K` fibers. -/
public theorem relInterCodim_baseChange_residueField_le_fractionRing
    (f : U →ₗ[R] M) {g : M →ₗ[R] Q} (hg : ∃ g' : Q →ₗ[R] M, g.comp g' = LinearMap.id) :
    PaperLib.Submodule.relInterCodim
        (LinearMap.range (f.baseChange (IsLocalRing.ResidueField R)))
        (LinearMap.ker (g.baseChange (IsLocalRing.ResidueField R))) ≤
      PaperLib.Submodule.relInterCodim
        (LinearMap.range (f.baseChange (FractionRing R)))
        (LinearMap.ker (g.baseChange (FractionRing R))) := by
  rw [relInterCodim_range_ker_baseChange_eq (IsLocalRing.ResidueField R) f hg,
    relInterCodim_range_ker_baseChange_eq (FractionRing R) f hg]
  exact finrank_range_baseChange_residueField_le_fractionRing (g.comp f)

section SplitSubbundle
variable [Module.Free R U] [Module.Finite R U] [Module.Finite R M]

/-- **Upper semicontinuity of subspace intersection dimension** across `K` and `κ` fibers. -/
public theorem finrank_inf_baseChange_fractionRing_le_residueField
    {f : U →ₗ[R] M} (hf : ∃ f' : M →ₗ[R] U, f'.comp f = LinearMap.id)
    {g : M →ₗ[R] Q} (hg : ∃ g' : Q →ₗ[R] M, g.comp g' = LinearMap.id) :
    Module.finrank (FractionRing R) ↥(LinearMap.range (f.baseChange (FractionRing R)) ⊓
        LinearMap.ker (g.baseChange (FractionRing R))) ≤
      Module.finrank (IsLocalRing.ResidueField R)
        ↥(LinearMap.range (f.baseChange (IsLocalRing.ResidueField R)) ⊓
          LinearMap.ker (g.baseChange (IsLocalRing.ResidueField R))) := by
  have hcod := relInterCodim_baseChange_residueField_le_fractionRing f hg
  have hUκ := (LinearMap.finrank_range_of_inj (baseChange_injective_of_leftInverse hf)).trans
    (finrank_baseChange_eq_finrank R (IsLocalRing.ResidueField R) U)
  have hUK := (LinearMap.finrank_range_of_inj (baseChange_injective_of_leftInverse hf)).trans
    (finrank_baseChange_eq_finrank R (FractionRing R) U)
  have hsumκ := PaperLib.Submodule.finrank_inf_add_relInterCodim
    (LinearMap.range (f.baseChange (IsLocalRing.ResidueField R)))
    (LinearMap.ker (g.baseChange (IsLocalRing.ResidueField R)))
  have hsumK := PaperLib.Submodule.finrank_inf_add_relInterCodim
    (LinearMap.range (f.baseChange (FractionRing R)))
    (LinearMap.ker (g.baseChange (FractionRing R)))
  omega

/-- **Openness of transversality under specialization**: `U_0 ⊓ V_0 = ⊥ → U_η ⊓ V_η = ⊥`. -/
public theorem inf_baseChange_fractionRing_eq_bot_of_residueField_eq_bot
    {f : U →ₗ[R] M} (hf : ∃ f' : M →ₗ[R] U, f'.comp f = LinearMap.id)
    {g : M →ₗ[R] Q} (hg : ∃ g' : Q →ₗ[R] M, g.comp g' = LinearMap.id)
    (hbot : LinearMap.range (f.baseChange (IsLocalRing.ResidueField R)) ⊓
      LinearMap.ker (g.baseChange (IsLocalRing.ResidueField R)) = ⊥) :
    LinearMap.range (f.baseChange (FractionRing R)) ⊓
      LinearMap.ker (g.baseChange (FractionRing R)) = ⊥ := by
  have hle := finrank_inf_baseChange_fractionRing_le_residueField hf hg
  rw [hbot, finrank_bot, Nat.le_zero] at hle; exact _root_.Submodule.finrank_eq_zero.mp hle

/-- **Lower semicontinuity of ambient intersection codimension** across `κ` and `K` fibers. -/
public theorem codim_inf_baseChange_residueField_le_fractionRing [Module.Free R M]
    {f : U →ₗ[R] M} (hf : ∃ f' : M →ₗ[R] U, f'.comp f = LinearMap.id)
    {g : M →ₗ[R] Q} (hg : ∃ g' : Q →ₗ[R] M, g.comp g' = LinearMap.id) :
    PaperLib.Submodule.codim
        (LinearMap.range (f.baseChange (IsLocalRing.ResidueField R)) ⊓
          LinearMap.ker (g.baseChange (IsLocalRing.ResidueField R))) ≤
      PaperLib.Submodule.codim
        (LinearMap.range (f.baseChange (FractionRing R)) ⊓
          LinearMap.ker (g.baseChange (FractionRing R))) := by
  have hinf := finrank_inf_baseChange_fractionRing_le_residueField hf hg
  have hMκ := finrank_baseChange_eq_finrank R (IsLocalRing.ResidueField R) M
  have hMK := finrank_baseChange_eq_finrank R (FractionRing R) M
  have hcκ := PaperLib.Submodule.finrank_add_codim
    (LinearMap.range (f.baseChange (IsLocalRing.ResidueField R)) ⊓
      LinearMap.ker (g.baseChange (IsLocalRing.ResidueField R)))
  have hcK := PaperLib.Submodule.finrank_add_codim
    (LinearMap.range (f.baseChange (FractionRing R)) ⊓
      LinearMap.ker (g.baseChange (FractionRing R)))
  omega

end SplitSubbundle
end FiberSpecialization
end Semicontinuity
end PaperLib.ValuationRing

/-! ### Section 3: Curve Elementary Modifications and Induced Subbundle Slope Gaps -/

open CategoryTheory CategoryTheory.Limits
open _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

namespace PaperLib.AlgebraicGeometry
universe u

noncomputable section
namespace FiniteLocallyFreeSheaf.FixedRank

section SlopeRankHelpers
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

private lemma mumfordSlope_mul_rank {r : ℕ} (hr : 0 < r) (E : FixedRank X r) :
    mumfordSlope k E * (r : ℚ) = (vectorBundleDegree k E : ℚ) := by
  rw [mumfordSlope_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hr.ne')]

/-- On a rank-one bundle `L`, the rational Mumford slope equals `(vectorBundleDegree k L : ℚ)`. -/
@[simp, grind =] public lemma mumfordSlope_rank_one (L : FixedRank X 1) :
    mumfordSlope k L = (vectorBundleDegree k L : ℚ) := by
  rw [mumfordSlope_def, Nat.cast_one, div_one]

private lemma mumfordSlope_rank_two (E : FixedRank X 2) :
    mumfordSlope k E = (vectorBundleDegree k E : ℚ) / 2 := by
  rw [mumfordSlope_def, Nat.cast_ofNat]

end SlopeRankHelpers

section CurveModifications
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsCurveOver k]
  [∀ y : CodimensionOnePoint X, IsDiscreteValuationRing (X.presheaf.stalk (y : X))]

/-- **Modification slope shift on a curve**: for short exact `0 → E' → E → T → 0` with `0 < r`,
`μ_k(E') = μ_k(E) - χ(X, T) / r`. -/
public theorem mumfordSlope_eq_sub_eulerCharBelow_div {r : ℕ} (hr : 0 < r) {E' E : FixedRank X r}
    {T : X.Modules} {f : E'.obj.obj ⟶ E.obj.obj} {g : E.obj.obj ⟶ T} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) : mumfordSlope k E' =
      mumfordSlope k E - (Scheme.Modules.eulerCharBelow k X T 2 : ℚ) / (r : ℚ) := by
  have hdeg := vectorBundleDegree_eq_add_eulerCharBelow_of_shortExact_of_isCurveOver k hS
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  apply mul_right_cancel₀ hr0
  rw [mumfordSlope_mul_rank k hr, sub_mul, mumfordSlope_mul_rank k hr, div_mul_cancel₀ _ hr0, hdeg]
  push_cast; ring

/-- Expanded `H⁰ - H¹` form of the modification slope shift on a curve. -/
public theorem mumfordSlope_eq_sub_cohomology_div {r : ℕ} (hr : 0 < r) {E' E : FixedRank X r}
    {T : X.Modules} {f : E'.obj.obj ⟶ E.obj.obj} {g : E.obj.obj ⟶ T} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) : mumfordSlope k E' = mumfordSlope k E -
      ((Module.finrank k (Cohomology T 0) : ℚ) - (Module.finrank k (Cohomology T 1) : ℚ)) /
        (r : ℚ) := by
  rw [mumfordSlope_eq_sub_eulerCharBelow_div k hr hS, Scheme.Modules.eulerCharBelow_two]
  push_cast; rfl

/-- **Elementary modification slope shift at a point `x ∈ X`**:
`μ_k(E') = μ_k(E) - [κ(x) : k] / r`. -/
public theorem mumfordSlope_elementaryModification_of_isCurveOver {r : ℕ} (hr : 0 < r)
    {E' E : FixedRank X r} {x : X} {f : E'.obj.obj ⟶ E.obj.obj}
    {g : E.obj.obj ⟶ Scheme.skyscraperResidueField x} {w : f ≫ g = 0}
    (hS : (ShortComplex.mk f g w).ShortExact) : mumfordSlope k E' =
      mumfordSlope k E - ((X ↘ Spec (.of k)).residueDegree x : ℚ) / (r : ℚ) := by
  rw [mumfordSlope_eq_sub_eulerCharBelow_div k hr hS,
    Scheme.eulerCharBelow_skyscraperResidueField]; rfl

/-- At a `k`-rational point `x = s y`, an elementary modification shifts slope by `-1 / r`. -/
public theorem mumfordSlope_elementaryModification_of_section {r : ℕ} (hr : 0 < r)
    {E' E : FixedRank X r} {s : Spec (.of k) ⟶ X}
    (hs : s ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) {y : Spec (.of k)}
    {f : E'.obj.obj ⟶ E.obj.obj} {g : E.obj.obj ⟶ Scheme.skyscraperResidueField (s y)}
    {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact) :
    mumfordSlope k E' = mumfordSlope k E - 1 / (r : ℚ) := by
  rw [mumfordSlope_elementaryModification_of_isCurveOver k hr hS,
    residueDegree_eq_one_of_section hs, Nat.cast_one]

/-- At a `k`-rational point `x = s y`, a rank-`2` modification shifts slope by `-1 / 2`. -/
public theorem mumfordSlope_elementaryModification_rank_two_of_section {E' E : FixedRank X 2}
    {s : Spec (.of k) ⟶ X} (hs : s ≫ (X ↘ Spec (.of k)) = 𝟙 (Spec (.of k))) {y : Spec (.of k)}
    {f : E'.obj.obj ⟶ E.obj.obj} {g : E.obj.obj ⟶ Scheme.skyscraperResidueField (s y)}
    {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact) :
    mumfordSlope k E' = mumfordSlope k E - 1 / 2 := by
  simpa using mumfordSlope_elementaryModification_of_section k Nat.zero_lt_two hs hS

end CurveModifications

section InducedSubbundleDichotomy
variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- **Induced subbundle slope gap when `L_p = K_p`**: `deg_k(L') = deg_k(L)` and gap `- 1 / 2`. -/
public theorem inducedSubbundle_degree_and_slope_gap_of_eq
    {κ E_p : Type*} [DivisionRing κ] [AddCommGroup E_p] [Module κ E_p]
    {E' E : FixedRank X 2} {L' L : FixedRank X 1} {L_p K_p : _root_.Submodule κ E_p}
    (hdegE : vectorBundleDegree k E' = vectorBundleDegree k E - 1)
    (hdegL : vectorBundleDegree k L' =
      vectorBundleDegree k L - (PaperLib.Submodule.relInterCodim L_p K_p : ℤ))
    (heq : L_p = K_p) :
    vectorBundleDegree k L' = vectorBundleDegree k L ∧
      mumfordSlope k E' - mumfordSlope k L' = (mumfordSlope k E - mumfordSlope k L) - 1 / 2 := by
  subst heq
  rw [PaperLib.Submodule.relInterCodim_self, Nat.cast_zero, sub_zero] at hdegL
  refine ⟨hdegL, ?_⟩
  rw [mumfordSlope_rank_two, mumfordSlope_rank_two, mumfordSlope_rank_one, mumfordSlope_rank_one,
    hdegE, hdegL]
  push_cast; ring

/-- **Induced subbundle slope gap when `L_p ≠ K_p`**: `deg_k(L') = deg_k(L) - 1`, gap `+ 1 / 2`. -/
public theorem inducedSubbundle_degree_and_slope_gap_of_ne
    {κ E_p : Type*} [DivisionRing κ] [AddCommGroup E_p] [Module κ E_p] [FiniteDimensional κ E_p]
    {E' E : FixedRank X 2} {L' L : FixedRank X 1} {L_p K_p : _root_.Submodule κ E_p}
    (hL_p : Module.finrank κ L_p = 1) (hK_p : Module.finrank κ K_p = 1)
    (hdegE : vectorBundleDegree k E' = vectorBundleDegree k E - 1)
    (hdegL : vectorBundleDegree k L' =
      vectorBundleDegree k L - (PaperLib.Submodule.relInterCodim L_p K_p : ℤ))
    (hne : L_p ≠ K_p) :
    vectorBundleDegree k L' = vectorBundleDegree k L - 1 ∧
      mumfordSlope k E' - mumfordSlope k L' = (mumfordSlope k E - mumfordSlope k L) + 1 / 2 := by
  rw [PaperLib.Submodule.relInterCodim_rank_one_of_ne hL_p hK_p hne, Nat.cast_one] at hdegL
  refine ⟨hdegL, ?_⟩
  rw [mumfordSlope_rank_two, mumfordSlope_rank_two, mumfordSlope_rank_one, mumfordSlope_rank_one,
    hdegE, hdegL]
  push_cast; ring

/-- **Curvilinear double-point jet modification slope and gap** for `d ≤ 2`. -/
public theorem doublePointModification_slope_and_gap
    {E'' E : FixedRank X 2} {L'' L : FixedRank X 1} {d : ℕ} (hd : d ≤ 2)
    (hdegE : vectorBundleDegree k E'' = vectorBundleDegree k E - 2)
    (hdegL : vectorBundleDegree k L'' = vectorBundleDegree k L - (2 - (min d 2 : ℕ))) :
    mumfordSlope k E'' = mumfordSlope k E - 1 ∧ mumfordSlope k E'' - mumfordSlope k L'' =
        (mumfordSlope k E - mumfordSlope k L) + 1 - (d : ℚ) := by
  rw [Nat.min_eq_left hd] at hdegL
  have hmuE : mumfordSlope k E'' = mumfordSlope k E - 1 := by
    rw [mumfordSlope_rank_two, mumfordSlope_rank_two, hdegE]; push_cast; ring
  refine ⟨hmuE, ?_⟩
  rw [hmuE, mumfordSlope_rank_one, mumfordSlope_rank_one, hdegL]; push_cast; ring

end InducedSubbundleDichotomy
end FiniteLocallyFreeSheaf.FixedRank

/-! ### Section 4: Authentic Rank-2 Point Modification Witness on `ℙ¹_ℚ` -/

namespace projectiveLine

open TauCeti.AlgebraicGeometry (projectiveLine)
open TauCeti.AlgebraicGeometry.projectiveLine

private lemma shortExact_biprod_snd_zero {C : Type*} [Category C] [Abelian C]
    {S : ShortComplex C} (hS : S.ShortExact) (U : C) :
    (ShortComplex.mk (Limits.biprod.map S.f (𝟙 U)) (Limits.biprod.fst ≫ S.g)
      (by rw [Limits.biprod.map_fst_assoc, S.zero, Limits.comp_zero])).ShortExact := by
  have hSf : Mono S.f := hS.mono_f; have hSg : Epi S.g := hS.epi_g
  have hmono : Mono (Limits.biprod.map S.f (𝟙 U)) :=
    ⟨fun h₁ h₂ heq ↦ Limits.biprod.hom_ext _ _
      ((cancel_mono S.f).mp (by simpa [Category.assoc] using heq =≫ Limits.biprod.fst))
      (by simpa [Category.assoc] using heq =≫ Limits.biprod.snd)⟩
  refine ShortComplex.ShortExact.mk' (ShortComplex.exact_of_f_is_kernel _ ?_) hmono (epi_comp _ _)
  refine KernelFork.IsLimit.ofι _ _
    (fun x hx ↦ Limits.biprod.lift (Fork.IsLimit.lift hS.fIsKernel
      (x ≫ Limits.biprod.fst) (by simpa [Category.assoc] using hx)) (x ≫ Limits.biprod.snd))
    (fun x hx ↦ Limits.biprod.hom_ext _ _
      (by rw [Category.assoc, Limits.biprod.map_fst, Limits.biprod.lift_fst_assoc];
          exact Fork.IsLimit.lift_ι hS.fIsKernel)
      (by rw [Category.assoc, Limits.biprod.map_snd, Category.comp_id, Limits.biprod.lift_snd]))
    (fun x hx m hm ↦ Limits.biprod.hom_ext _ _ ?_ ?_)
  · apply (cancel_mono S.f).mp; have hm1 := hm =≫ Limits.biprod.fst
    rw [Category.assoc, Limits.biprod.map_fst] at hm1
    rw [Category.assoc, hm1, Limits.biprod.lift_fst]
    exact (Fork.IsLimit.lift_ι' hS.fIsKernel (x ≫ Limits.biprod.fst) _).symm
  · have hm2 := hm =≫ Limits.biprod.snd
    rw [Category.assoc, Limits.biprod.map_snd, Category.comp_id] at hm2
    rw [Limits.biprod.lift_snd, hm2]

private lemma shortExact_of_iso {C : Type*} [Category C] [Abelian C] {S : ShortComplex C}
    (hS : S.ShortExact) {A₁ A₂ A₃ : C} (e₁ : A₁ ≅ S.X₁) (e₂ : A₂ ≅ S.X₂) (e₃ : S.X₃ ≅ A₃) :
    (ShortComplex.mk (e₁.hom ≫ S.f ≫ e₂.inv) (e₂.hom ≫ S.g ≫ e₃.hom)
      (by rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, S.zero_assoc,
        Limits.zero_comp, Limits.comp_zero])).ShortExact :=
  ShortComplex.shortExact_of_iso (ShortComplex.isoMk e₁.symm e₂.symm e₃ (by simp) (by simp)) hS

/-- Authentic `[Nontrivial]` witness of a rank-`2` elementary point modification at `∞ ∈ ℙ¹_ℚ`,
exhibiting `0 → 𝒪 ⊕ 𝒪 → 𝒪(∞) ⊕ 𝒪 → κ(∞)_∞ → 0` with slopes `1 / 2` and `0`. -/
public theorem exists_rank_two_point_modification_on_projectiveLine :
    ∃ (s : Spec (.of ℚ) ⟶ projectiveLine ℚ) (y : Spec (.of ℚ))
      (E' E : FixedRank (projectiveLine ℚ) 2)
      (f : E'.obj.obj ⟶ E.obj.obj) (g : E.obj.obj ⟶ Scheme.skyscraperResidueField (s y))
      (w : f ≫ g = 0),
      Nontrivial (projectiveLine ℚ) ∧
      s ≫ (projectiveLine ℚ ↘ Spec (.of ℚ)) = 𝟙 (Spec (.of ℚ)) ∧
      (ShortComplex.mk f g w).ShortExact ∧
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.mumfordSlope ℚ E = 1 / 2 ∧
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.mumfordSlope ℚ E' = 0 := by
  have := Scheme.IsCurveOver.isNoetherian ℚ (projectiveLine ℚ)
  have hX : ∀ z : projectiveLine ℚ, Order.coheight z ≤ 1 :=
    Scheme.IsCurveOver.coheight_le_one (k := ℚ)
  have := fun x : CodimensionOnePoint (projectiveLine ℚ) ↦
    CodimensionOnePoint.isDiscreteValuationRing_stalk x
  let s : Spec (.of ℚ) ⟶ projectiveLine ℚ := infinitySection ℚ
  have hs : s ≫ (projectiveLine ℚ ↘ Spec (.of ℚ)) = 𝟙 (Spec (.of ℚ)) := infinitySection_over ℚ
  let y : Spec (.of ℚ) := IsLocalRing.closedPoint ℚ
  have hcl : IsClosed ({s y} : Set (projectiveLine ℚ)) := isClosed_singleton_of_section hs
  have hdim : topologicalKrullDim (projectiveLine ℚ) ≤ 1 :=
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := projectiveLine ℚ) ℚ).le
  have hq0_ne : polynomialChartι ℚ 0 ⟨⊥, Ideal.isPrime_bot⟩ ≠ s y := fun heq ↦
    infinitySection_notMem_range_polynomialChartι ℚ y ⟨⟨⊥, Ideal.isPrime_bot⟩, heq⟩
  have hne_gen : s y ≠ genericPoint (projectiveLine ℚ) := fun hgen ↦ hq0_ne <|
    Set.mem_singleton_iff.mp <| by
      rw [← hcl.closure_eq, hgen, (genericPoint_spec (projectiveLine ℚ)).def]; trivial
  let p : CodimensionOnePoint (projectiveLine ℚ) :=
    ⟨s y, (TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint hdim).mpr hne_gen⟩
  obtain ⟨u, hu⟩ := SchemeWeilDivisor.exists_orderAt_eq p
    (WeilDivisor.coeff (0 : SchemeWeilDivisor (projectiveLine ℚ)) p + 1)
  rw [SchemeWeilDivisor.orderAt_apply] at hu
  let S := SchemeWeilDivisor.residueShortComplex (Additive.toMul u) hu
  let L0 := SchemeWeilDivisor.toInvertibleSheaf hX (0 : SchemeWeilDivisor (projectiveLine ℚ))
  let L1 := SchemeWeilDivisor.toInvertibleSheaf hX (WeilDivisor.ofPoint p)
  have htriv : ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine ℚ)).obj
      (InvertibleSheaf.trivial (projectiveLine ℚ))).obj =
      (InvertibleSheaf.trivial (projectiveLine ℚ)).obj := ObjectProperty.ιOfLE_obj_obj _ _
  have : RelativeDimensionLE 1 (projectiveLine ℚ ↘ Spec (.of ℚ)) :=
    (relativeDimensionLE_iff_of_field _).mpr (by exact_mod_cast hdim)
  have : FiniteDimensional ℚ (Cohomology (InvertibleSheaf.trivial (projectiveLine ℚ)).obj 0) :=
    htriv ▸ Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver ℚ _ 0
  have : FiniteDimensional ℚ (Cohomology (InvertibleSheaf.trivial (projectiveLine ℚ)).obj 1) :=
    htriv ▸ Scheme.Modules.finiteDimensional_cohomology_of_isCurveOver ℚ _ 1
  have hdegL0 : L0.eulerDegree ℚ = 0 := by
    rw [InvertibleSheaf.eulerDegree_eq_relativeDegree ℚ hX
      (eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hX 0)), map_zero]
  have hdegL1 : L1.eulerDegree ℚ = 1 := by
    rw [InvertibleSheaf.eulerDegree_eq_relativeDegree ℚ hX
      (eqToIso (SchemeWeilDivisor.toInvertibleSheaf_obj hX (WeilDivisor.ofPoint p))),
      SchemeWeilDivisor.relativeDegree_ofPoint, show (p : projectiveLine ℚ) = s y from rfl,
      residueDegree_eq_one_of_section hs, Nat.cast_one]
  let E' := biprodLine L0 L0
  let E := biprodLine L1 L0
  have h1 : L0.obj = S.X₁ := (SchemeWeilDivisor.toInvertibleSheaf_obj hX 0).trans
    (SchemeWeilDivisor.residueShortComplex_X₁ (g := Additive.toMul u) hu).symm
  have h2 : L1.obj = S.X₂ := (SchemeWeilDivisor.toInvertibleSheaf_obj hX _).trans
    (zero_add (WeilDivisor.ofPoint p) ▸
      SchemeWeilDivisor.residueShortComplex_X₂ (g := Additive.toMul u) hu).symm
  let e' : E'.obj.obj ≅ S.X₁ ⊞ L0.obj := biprodLineObjIso L0 L0 ≪≫
    Limits.biprod.mapIso (eqToIso h1) (Iso.refl L0.obj)
  let e : E.obj.obj ≅ S.X₂ ⊞ L0.obj := biprodLineObjIso L1 L0 ≪≫
    Limits.biprod.mapIso (eqToIso h2) (Iso.refl L0.obj)
  have hSE := shortExact_of_iso
    (shortExact_biprod_snd_zero (SchemeWeilDivisor.residueShortComplex_shortExact hcl hu) L0.obj)
    e' e (eqToIso (SchemeWeilDivisor.residueShortComplex_X₃ (g := Additive.toMul u) hu))
  have hmuE :
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.mumfordSlope ℚ E = 1 / 2 := by
    rw [mumfordSlope_def, vectorBundleDegree_biprodLine, hdegL1, hdegL0]; norm_num
  have hmuE' :
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank.mumfordSlope ℚ E' = 0 := by
    rw [mumfordSlope_def, vectorBundleDegree_biprodLine, hdegL0]; norm_num
  exact ⟨s, y, E', E, _, _, _,
    TauCeti.AlgebraicGeometry.projectiveLine.exists_mumfordStability_witnesses.1,
    hs, hSE, hmuE, hmuE'⟩

end projectiveLine
end
end PaperLib.AlgebraicGeometry

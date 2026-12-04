module

public import PaperLib.NumberTheory.KTheory.SolomonTitsBuilding.ApartmentChamber
public import PaperLib.NumberTheory.KTheory.SolomonTitsBuilding.ConicalPoset
public import PaperLib.NumberTheory.KTheory.SolomonTitsBuilding.Defs
public import PaperLib.NumberTheory.KTheory.SolomonTitsBuilding.OppositeBruhat
public import PaperLib.NumberTheory.KTheory.SolomonTitsBuilding.PosetHomology
public import PaperLib.NumberTheory.KTheory.SolomonTitsBuilding.QuillenConical
public import PaperLib.NumberTheory.KTheory.SolomonTitsBuilding.SteinbergPresentation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Spherical Tits Buildings, Solomon–Tits Homotopy Theory, and Steinberg Modules

Developed under standard Lean axioms following D. Quillen (1973, §1–2, Theorem 2), A. Borel and
J.-P. Serre (1973, §8), and C. A. Weibel (*The K-Book*, Ch. IV.8–9), this headline synthesis module
unites all seven `SolomonTitsBuilding.*` submodules into a unified topological, combinatorial, and
representation-theoretic framework:

1. **Unitriangular Bruhat Basis & Functoriality of Steinberg Modules (`§1`)**:
   * `strictlyLowerSteinbergBasis`, `strictlyLowerSteinbergBasis_apply`, and
     `strictlyLowerSteinbergEquivFinsupp`: explicit `ℤ`-basis of `SteinbergModuleStd F n` (`n ≥ 2`)
     indexed by strictly lower-triangular matrices `StrictlyLowerTriangularMatrix F n`.
   * `steinbergLinearEquiv`, `steinbergLinearEquiv_refl`, `steinbergLinearEquiv_trans`, and
     `steinbergLinearEquiv_apartmentClass`: functorial `ℤ`-linear isomorphisms
     `St_n(V) ≃ₗ[ℤ] St_n(W)` associated with `F`-linear equivalences `e : V ≃ₗ[F] W`.

2. **Steinberg's Prime-Power Rank Formula over Finite Division Rings (`§2`)**:
   * `moduleFinite_steinbergModuleStd`, `finrank_int_steinbergModuleStd`,
     `finrank_int_steinbergModuleStd_one`, and `finrank_int_steinbergModuleStd_zero`: for any finite
     division ring `F` of cardinality `q = Fintype.card F` and `n ≥ 2`, `St_n(F)` is a finitely
     generated free `ℤ`-module of exact rank `q ^ (n * (n - 1) / 2)`.
   * Classical evaluations `finrank_int_steinbergModuleStd_zmod2_two` (`= 2`),
     `finrank_int_steinbergModuleStd_zmod2_three` (`= 8`),
     `finrank_int_steinbergModuleStd_zmod3_two` (`= 3`), and
     `finrank_int_steinbergModuleStd_zmod3_three` (`= 27`).

3. **Quillen's Inductive Opposite-Hyperplane Decomposition & Coordinate-Free Freeness (`§3–§4`)**:
   * `solomon_tits_topological_package`: rank-2 sphere-wedge homotopy equivalence together with
     contractibility and the homotopy extension property of the non-complementary subpolyhedron.
   * `inductiveHyperplaneSteinbergBasis` and `inductiveHyperplaneSteinbergEquiv`: canonical direct
     sum decomposition `St_{m+1}(F) ≃ₗ[ℤ] (OppositeHyperplane ... →₀ St_m(F))` (`m ≥ 2`).
   * `subsingleton_reducedPosetHomology_of_finrank`, `moduleFree_steinbergModule_of_finrank`, and
     `nontrivial_steinbergModule_of_finrank`: coordinate-free reduced homology concentration and
     `ℤ`-freeness on arbitrary `n`-dimensional `F`-vector spaces `V`.

4. **Master `GL_n(F)`-Equivariant Apartment Presentation & Sharpness Suite (`§5–§6`)**:
   * `gl_smul_apartmentClass`, `span_range_apartmentClass_eq_top`,
     `span_range_apartmentClass_of_linearEquiv`, and `solomon_tits_steinberg_master_theorem`.
   * Concrete unitriangular generators over `ℚ` and `ZMod 2` and `solomon_tits_sharpness_suite`.
-/

@[expose] public section

namespace NumberTheory.KTheory.SolomonTitsBuilding

open scoped BigOperators ContinuousMap

universe u v w z

/-! ### 1. Unitriangular Bruhat Basis and Coordinate-Free Functoriality of Steinberg Modules -/

/-- The **unitriangular Bruhat `ℤ`-basis** of `SteinbergModuleStd F n` (`2 ≤ n`), obtained by
reindexing `oppositeChamberBasis hn` along `oppositeChamberEquivStrictlyLower F n`
(`\label{def:stb-unitriangular-steinberg-basis}`). -/
noncomputable def strictlyLowerSteinbergBasis {F : Type u} [DivisionRing F] {n : ℕ} (hn : 2 ≤ n) :
    Module.Basis (StrictlyLowerTriangularMatrix F n) ℤ (SteinbergModuleStd F n) :=
  (oppositeChamberBasis (F := F) hn).reindex (oppositeChamberEquivStrictlyLower F n)

@[simp]
theorem strictlyLowerSteinbergBasis_apply {F : Type u} [DivisionRing F] {n : ℕ} (hn : 2 ≤ n)
    (M : StrictlyLowerTriangularMatrix F n) :
    strictlyLowerSteinbergBasis hn M =
      apartmentClass hn (oppositeAdaptedBasis hn (strictlyLowerToOppositeChamber M)) := by
  rw [strictlyLowerSteinbergBasis, Module.Basis.reindex_apply,
    oppositeChamberEquivStrictlyLower_symm_apply, oppositeChamberBasis_apply]

/-- Coordinate `ℤ`-linear equivalence
`SteinbergModuleStd F n ≃ₗ[ℤ] (StrictlyLowerTriangularMatrix F n →₀ ℤ)` induced by
`strictlyLowerSteinbergBasis` (`\label{def:stb-unitriangular-steinberg-basis}`). -/
noncomputable def strictlyLowerSteinbergEquivFinsupp {F : Type u} [DivisionRing F] {n : ℕ}
    (hn : 2 ≤ n) :
    SteinbergModuleStd F n ≃ₗ[ℤ] (StrictlyLowerTriangularMatrix F n →₀ ℤ) :=
  (strictlyLowerSteinbergBasis (F := F) hn).repr

/-- Functorial `ℤ`-linear Steinberg isomorphism `SteinbergModule F V n ≃ₗ[ℤ] SteinbergModule F W n`
induced by an `F`-linear isomorphism `e : V ≃ₗ[F] W`
(`\label{def:stb-unitriangular-steinberg-basis}`). -/
noncomputable def steinbergLinearEquiv {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V]
    {W : Type w} [AddCommGroup W] [Module F W]
    (e : V ≃ₗ[F] W) :
    (n : ℕ) → SteinbergModule F V n ≃ₗ[ℤ] SteinbergModule F W n
  | 0 => reducedHomologyOrderIso (properSubspaceOrderIso e) 0
  | 1 =>
    { toFun := fun x ↦ ⟨x.down⟩
      invFun := fun y ↦ ⟨y.down⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  | d + 2 => reducedHomologyOrderIso (properSubspaceOrderIso e) d

@[simp]
theorem steinbergLinearEquiv_refl {F : Type u} [DivisionRing F]
    (V : Type v) [AddCommGroup V] [Module F V] (n : ℕ) :
    steinbergLinearEquiv (LinearEquiv.refl F V) n = LinearEquiv.refl ℤ (SteinbergModule F V n) := by
  have hid : ∀ q : ℕ,
      reducedHomologyOrderIso (properSubspaceOrderIso (LinearEquiv.refl F V)) q =
        LinearEquiv.refl ℤ (ReducedPosetHomology (ProperSubspace F V) q) := fun q ↦ by
    apply LinearEquiv.toLinearMap_injective
    change reducedHomologyMapStrictMono
      (properSubspaceOrderIso (LinearEquiv.refl F V)).strictMono q = LinearMap.id
    have hfun : (properSubspaceOrderIso (LinearEquiv.refl F V) :
        ProperSubspace F V → ProperSubspace F V) = id :=
      funext fun W ↦ ProperSubspace.ext (Submodule.map_id W.1)
    convert reducedHomologyMapStrictMono_id (P := ProperSubspace F V) q
  match n with
  | 0 => exact hid 0
  | 1 => rfl
  | d + 2 => exact hid d

theorem steinbergLinearEquiv_trans {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V]
    {W : Type w} [AddCommGroup W] [Module F W]
    {U : Type z} [AddCommGroup U] [Module F U]
    (e₁ : V ≃ₗ[F] W) (e₂ : W ≃ₗ[F] U) (n : ℕ) :
    steinbergLinearEquiv (e₁.trans e₂) n =
      (steinbergLinearEquiv e₁ n).trans (steinbergLinearEquiv e₂ n) := by
  have hcomp : ∀ q : ℕ,
      reducedHomologyOrderIso (properSubspaceOrderIso (e₁.trans e₂)) q =
        (reducedHomologyOrderIso (properSubspaceOrderIso e₁) q).trans
          (reducedHomologyOrderIso (properSubspaceOrderIso e₂) q) := fun q ↦ by
    apply LinearEquiv.toLinearMap_injective
    change reducedHomologyMapStrictMono (properSubspaceOrderIso (e₁.trans e₂)).strictMono q =
      (reducedHomologyMapStrictMono (properSubspaceOrderIso e₂).strictMono q).comp
        (reducedHomologyMapStrictMono (properSubspaceOrderIso e₁).strictMono q)
    rw [← reducedHomologyMapStrictMono_comp]
    have hfun : (properSubspaceOrderIso (e₁.trans e₂) : ProperSubspace F V → ProperSubspace F U) =
        properSubspaceOrderIso e₂ ∘ properSubspaceOrderIso e₁ :=
      funext fun S ↦ ProperSubspace.ext (Submodule.map_comp (e₁ : V →ₗ[F] W) (e₂ : W →ₗ[F] U) S.1)
    congr 1
  match n with
  | 0 => exact hcomp 0
  | 1 => rfl
  | d + 2 => exact hcomp d

/-- Compatibility of `steinbergLinearEquiv` with apartment fundamental classes:
`St_n(e)([b]) = [b.map e]` (`\label{def:stb-unitriangular-steinberg-basis}`). -/
theorem steinbergLinearEquiv_apartmentClass {F : Type u} [DivisionRing F]
    {V : Type v} [AddCommGroup V] [Module F V]
    {W : Type w} [AddCommGroup W] [Module F W]
    {n : ℕ} (hn : 2 ≤ n) (e : V ≃ₗ[F] W) (b : Module.Basis (Fin n) F V) :
    steinbergLinearEquiv e n (apartmentClass hn b) = apartmentClass hn (b.map e) := by
  have hchain : posetChainMapStrictMono (properSubspaceOrderIso e).strictMono (n - 2)
      (apartmentCycle hn b) = apartmentCycle hn (b.map e) := by
    rw [apartmentCycle_eq_sum, apartmentCycle_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [map_smul, posetChainMapStrictMono_single]
    refine congrArg (fun c ↦ (Equiv.Perm.sign σ : ℤ) • Finsupp.single c (1 : ℤ))
      (ChainSimplex.ext (funext fun k ↦ ProperSubspace.ext ?_))
    rw [← ProperSubspace.toSubmodule_eq, ← ProperSubspace.toSubmodule_eq,
      ChainSimplex.mapStrictMono_apply, properSubspaceOrderIso_toSubmodule,
      basisFlagSimplex_toSubmodule, basisFlagSimplex_toSubmodule, basisSpanSubspace_eq_span,
      basisSpanSubspace_eq_span, Submodule.map_span, ← Set.image_comp]
    rfl
  match n, hn with
  | d + 2, hn =>
    change reducedHomologyMapStrictMono (properSubspaceOrderIso e).strictMono d
      (ReducedPosetHomology.mk (apartmentCycle hn b) (apartmentCycle_mem_posetCycles hn b)) =
        ReducedPosetHomology.mk (apartmentCycle hn (b.map e))
          (apartmentCycle_mem_posetCycles hn (b.map e))
    exact ReducedPosetHomology.mk_congr _ _ hchain

/-! ### 2. Steinberg's Prime-Power Rank Formula over Finite Division Rings -/

/-- Over any finite division ring `F` and `2 ≤ n`, `SteinbergModuleStd F n` is a finitely generated
`ℤ`-module (`\label{thm:stb-steinberg-prime-power-rank}`). -/
theorem moduleFinite_steinbergModuleStd (F : Type u) [DivisionRing F] [Finite F]
    {n : ℕ} (hn : 2 ≤ n) :
    Module.Finite ℤ (SteinbergModuleStd F n) := by
  let _ : Fintype F := Fintype.ofFinite F
  exact Module.Finite.of_basis (strictlyLowerSteinbergBasis (F := F) hn)

/-- **Steinberg's Prime-Power Rank Theorem**: for every finite division ring `F` of cardinality
`q = Fintype.card F` and every `2 ≤ n`, `SteinbergModuleStd F n` has `ℤ`-rank
`q ^ (n * (n - 1) / 2)` (`\label{thm:stb-steinberg-prime-power-rank}`). -/
theorem finrank_int_steinbergModuleStd (F : Type u) [DivisionRing F] [Fintype F]
    {n : ℕ} (hn : 2 ≤ n) :
    Module.finrank ℤ (SteinbergModuleStd F n) = (Fintype.card F) ^ (n * (n - 1) / 2) := by
  rw [Module.finrank_eq_card_basis (strictlyLowerSteinbergBasis (F := F) hn),
    card_strictlyLowerTriangularMatrix]

/-- In rank `n = 1`, `SteinbergModuleStd F 1 ≃ₗ[ℤ] ULift ℤ` has `ℤ`-rank `1`
(`\label{thm:stb-steinberg-prime-power-rank}`). -/
theorem finrank_int_steinbergModuleStd_one (F : Type u) [DivisionRing F] :
    Module.finrank ℤ (SteinbergModuleStd F 1) = 1 := by
  have hb : Module.Basis Unit ℤ (ULift.{u} ℤ) :=
    Module.Basis.ofEquivFun
      { toFun := fun x _ ↦ x.down
        invFun := fun f ↦ ⟨f ()⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun f ↦ funext fun u ↦ PUnit.casesOn u rfl }
  rw [LinearEquiv.finrank_eq (SteinbergModule.equivULiftOne (F := F) (V := Fin 1 → F)),
    Module.finrank_eq_card_basis hb, Fintype.card_unit]

/-- In rank `n = 0`, `ProperSubspacePoset F 0` is empty
(`\label{prop:stb-capstone-witnesses-sharpness}`). -/
theorem isEmpty_properSubspacePoset_zero (F : Type u) [DivisionRing F] :
    IsEmpty (ProperSubspacePoset F 0) :=
  ⟨fun W ↦ W.ne_top (Subsingleton.elim W.1 ⊤)⟩

/-- In rank `n = 0`, `SteinbergModuleStd F 0` is trivial of `ℤ`-rank `0`
(`\label{thm:stb-steinberg-prime-power-rank}`). -/
theorem finrank_int_steinbergModuleStd_zero (F : Type u) [DivisionRing F] :
    Module.finrank ℤ (SteinbergModuleStd F 0) = 0 := by
  have _ : IsEmpty (ProperSubspacePoset F 0) := isEmpty_properSubspacePoset_zero F
  have _ : IsEmpty (ChainSimplex (ProperSubspacePoset F 0) 0) := ⟨fun c ↦ isEmptyElim (c 0)⟩
  have _ : Subsingleton (SteinbergModuleStd F 0) := by
    change Subsingleton (ReducedPosetHomology (ProperSubspacePoset F 0) 0)
    infer_instance
  exact Module.finrank_zero_of_subsingleton

/-- Classical Steinberg rank evaluation: `rk_ℤ St_2(𝔽_2) = 2`
(`\label{thm:stb-steinberg-prime-power-rank}`). -/
theorem finrank_int_steinbergModuleStd_zmod2_two :
    Module.finrank ℤ (SteinbergModuleStd (ZMod 2) 2) = 2 := by
  rw [finrank_int_steinbergModuleStd (ZMod 2) (by decide : 2 ≤ 2), ZMod.card 2]
  rfl

/-- Classical Steinberg rank evaluation: `rk_ℤ St_3(𝔽_2) = 8`
(`\label{thm:stb-steinberg-prime-power-rank}`). -/
theorem finrank_int_steinbergModuleStd_zmod2_three :
    Module.finrank ℤ (SteinbergModuleStd (ZMod 2) 3) = 8 := by
  rw [finrank_int_steinbergModuleStd (ZMod 2) (by decide : 2 ≤ 3), ZMod.card 2]
  rfl

/-- Classical Steinberg rank evaluation: `rk_ℤ St_2(𝔽_3) = 3`
(`\label{thm:stb-steinberg-prime-power-rank}`). -/
theorem finrank_int_steinbergModuleStd_zmod3_two :
    Module.finrank ℤ (SteinbergModuleStd (ZMod 3) 2) = 3 := by
  rw [finrank_int_steinbergModuleStd (ZMod 3) (by decide : 2 ≤ 2), ZMod.card 3]
  rfl

/-- Classical Steinberg rank evaluation: `rk_ℤ St_3(𝔽_3) = 27`
(`\label{thm:stb-steinberg-prime-power-rank}`). -/
theorem finrank_int_steinbergModuleStd_zmod3_three :
    Module.finrank ℤ (SteinbergModuleStd (ZMod 3) 3) = 27 := by
  rw [finrank_int_steinbergModuleStd (ZMod 3) (by decide : 2 ≤ 3), ZMod.card 3]
  rfl

/-! ### 3. Quillen's Inductive Opposite-Hyperplane Decomposition of Steinberg Modules -/

/-- **Topological Solomon–Tits Synthesis Package**
(`\label{thm:stb-inductive-hyperplane-steinberg}`):
1. `|T_2(F)|` is homotopy equivalent to the wedge sum of `0`-spheres over `OppositeChamber F 2`;
2. for every rank-`1` subspace `L₀` in a finite-dimensional space `V`, the non-complementary
   subpolyhedron `|X_{L₀}(V)| ⊆ |T(V)|` is contractible; and
3. `|X_{L₀}(V)| ⊆ |T(V)|` satisfies the homotopy extension property. -/
theorem solomon_tits_topological_package (F : Type u) [DivisionRing F]
    (V : Type v) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (L₀ : ProperSubspace F V) (hL₀ : L₀.subspaceRank = 1) :
    Nonempty ((titsBuildingStd F 2).Realization ≃ₕ
        TauCeti.WedgeSum (fun _ : OppositeChamber F 2 ↦ quillenSphereBasepoint.{u} 0)) ∧
      ContractibleSpace (nonComplementaryRealizationSet F V L₀) ∧
      TauCeti.HasHomotopyExtensionProperty (nonComplementaryRealizationSet F V L₀) :=
  ⟨⟨titsBuildingStdTwoHomotopyEquivSphereWedge F⟩,
    contractibleSpace_nonComplementaryRealizationSet L₀ hL₀,
    hasHomotopyExtensionProperty_nonComplementaryRealizationSet L₀⟩

/-- Inductive product `ℤ`-basis of `SteinbergModuleStd F (m + 1)` (`2 ≤ m`) indexed by pairs
`(H, C') ∈ OppositeHyperplane F (Fin (m + 1) → F) (stdLine F (m + 1) _) × OppositeChamber F m`,
obtained by reindexing `oppositeChamberBasis` along `oppositeChamberSuccEquiv`
(`\label{thm:stb-inductive-hyperplane-steinberg}`). -/
noncomputable def inductiveHyperplaneSteinbergBasis (F : Type u) [DivisionRing F]
    {m : ℕ} (hm : 2 ≤ m) :
    Module.Basis
      (OppositeHyperplane F (Fin (m + 1) → F) (stdLine F (m + 1) (by omega)) ×
        OppositeChamber F m)
      ℤ (SteinbergModuleStd F (m + 1)) :=
  (oppositeChamberBasis (F := F) (by omega : 2 ≤ m + 1)).reindex (oppositeChamberSuccEquiv F hm)

@[simp]
theorem inductiveHyperplaneSteinbergBasis_apply (F : Type u) [DivisionRing F]
    {m : ℕ} (hm : 2 ≤ m)
    (p : OppositeHyperplane F (Fin (m + 1) → F) (stdLine F (m + 1) (by omega)) ×
      OppositeChamber F m) :
    inductiveHyperplaneSteinbergBasis F hm p =
      oppositeChamberBasis (by omega : 2 ≤ m + 1) ((oppositeChamberSuccEquiv F hm).symm p) := by
  rw [inductiveHyperplaneSteinbergBasis, Module.Basis.reindex_apply]

/-- **Quillen's Inductive Hyperplane Decomposition of Steinberg Modules**: for every `2 ≤ m`,
`St_{m+1}(F)` decomposes canonically as a `ℤ`-linear direct sum (finitely supported function module)
of copies of `St_m(F)` indexed by hyperplanes `H` opposite to the standard coordinate line
(`\label{thm:stb-inductive-hyperplane-steinberg}`). -/
noncomputable def inductiveHyperplaneSteinbergEquiv (F : Type u) [DivisionRing F]
    {m : ℕ} (hm : 2 ≤ m) :
    SteinbergModuleStd F (m + 1) ≃ₗ[ℤ]
      (OppositeHyperplane F (Fin (m + 1) → F) (stdLine F (m + 1) (by omega)) →₀
        SteinbergModuleStd F m) :=
  match m, hm with
  | _ + 2, hm =>
    (((oppositeChamberBasis (F := F) (by omega)).repr.trans
          (Finsupp.domLCongr (oppositeChamberSuccEquiv F hm))).trans
        (Finsupp.curryLinearEquiv (R := ℤ))).toAddEquiv.trans
      (Finsupp.mapRange.addEquiv (oppositeChamberBasis (F := F) hm).repr.symm.toAddEquiv)
      |>.toIntLinearEquiv

/-! ### 4. Coordinate-Free Homology Concentration and Freeness for Finite-Dimensional Spaces -/

/-- **Coordinate-Free Homology Concentration**: for any finite-dimensional `F`-vector space `V` of
dimension `Module.finrank F V = n` with `2 ≤ n`, the reduced poset homology
`ReducedPosetHomology (ProperSubspace F V) q` vanishes whenever `q ≠ n - 2`
(`\label{thm:stb-coordinate-free-concentration-freeness}`). -/
theorem subsingleton_reducedPosetHomology_of_finrank
    {F : Type u} [DivisionRing F] {V : Type v} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {n : ℕ} (hdim : Module.finrank F V = n) (hn : 2 ≤ n)
    {q : ℕ} (hq : q ≠ n - 2) :
    Subsingleton (ReducedPosetHomology (ProperSubspace F V) q) := by
  have hb : Nonempty (Module.Basis (Fin n) F V) :=
    ⟨(Module.finBasis F V).reindex (finCongr hdim)⟩
  rcases hb with ⟨b⟩
  have he : ReducedPosetHomology (ProperSubspace F V) q ≃ₗ[ℤ]
      ReducedPosetHomology (ProperSubspacePoset F n) q :=
    reducedHomologyOrderIso (properSubspaceOrderIso b.equivFun) q
  have _ : Subsingleton (ReducedPosetHomology (ProperSubspacePoset F n) q) :=
    subsingleton_reducedPosetHomology_properSubspacePoset hn hq
  exact he.toEquiv.subsingleton

/-- **Coordinate-Free Steinberg Freeness**: for any finite-dimensional `F`-vector space `V` of
dimension `Module.finrank F V = n`, `SteinbergModule F V n` is a free `ℤ`-module
(`\label{thm:stb-coordinate-free-concentration-freeness}`). -/
theorem moduleFree_steinbergModule_of_finrank
    {F : Type u} [DivisionRing F] {V : Type v} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {n : ℕ} (hdim : Module.finrank F V = n) :
    Module.Free ℤ (SteinbergModule F V n) := by
  have b : Module.Basis (Fin n) F V := (Module.finBasis F V).reindex (finCongr hdim)
  exact Module.Free.of_equiv (steinbergLinearEquiv b.equivFun n).symm

/-- For every `2 ≤ n`, `SteinbergModuleStd F n` is nontrivial
(`\label{thm:stb-master-solomon-tits-presentation}`). -/
theorem nontrivial_steinbergModuleStd (F : Type u) [DivisionRing F] {n : ℕ} (hn : 2 ≤ n) :
    Nontrivial (SteinbergModuleStd F n) :=
  ⟨⟨apartmentClass hn (Pi.basisFun F (Fin n)), 0, stdApartmentClass_ne_zero hn⟩⟩

/-- For any `F`-vector space `V` of dimension `Module.finrank F V = n` with `1 ≤ n`,
`SteinbergModule F V n` is nontrivial (`\label{thm:stb-coordinate-free-concentration-freeness}`). -/
theorem nontrivial_steinbergModule_of_finrank
    {F : Type u} [DivisionRing F] {V : Type v} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {n : ℕ} (hdim : Module.finrank F V = n) (hn : 1 ≤ n) :
    Nontrivial (SteinbergModule F V n) := by
  have b : Module.Basis (Fin n) F V := (Module.finBasis F V).reindex (finCongr hdim)
  have he : SteinbergModule F V n ≃ SteinbergModuleStd F n :=
    (steinbergLinearEquiv b.equivFun n).toEquiv
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have _ : Nontrivial (SteinbergModuleStd F 1) :=
      ⟨⟨⟨1⟩, ⟨0⟩, fun h ↦ by cases h⟩⟩
    exact he.nontrivial
  · have _ : Nontrivial (SteinbergModuleStd F n) := nontrivial_steinbergModuleStd F hn2
    exact he.nontrivial

/-! ### 5. Master `GL_n(F)`-Equivariant Apartment Presentation -/

/-- **`GL_n(F)`-Equivariance on Apartment Classes**: `g • [b] = [b.map (glStdLinearEquiv g)]`
(`\label{thm:stb-master-solomon-tits-presentation}`). -/
theorem gl_smul_apartmentClass {F : Type u} [DivisionRing F] {n : ℕ} (hn : 2 ≤ n)
    (g : Matrix.GeneralLinearGroup (Fin n) F) (b : Module.Basis (Fin n) F (Fin n → F)) :
    g • apartmentClass hn b = apartmentClass hn (b.map (glStdLinearEquiv g)) :=
  smul_apartmentClass hn (glStdLinearEquiv g) b

/-- **Apartment Generation of `St_n(F)`**: for every `2 ≤ n`, the `ℤ`-span of all apartment
fundamental classes `[b]` as `b` ranges over ordered `F`-bases of `Fin n → F` is the entire
Steinberg module `SteinbergModuleStd F n` (`\label{thm:stb-master-solomon-tits-presentation}`). -/
theorem span_range_apartmentClass_eq_top (F : Type u) [DivisionRing F] {n : ℕ} (hn : 2 ≤ n) :
    Submodule.span ℤ (Set.range (apartmentClass (F := F) (V := Fin n → F) hn)) = ⊤ := by
  rw [eq_top_iff, ← (oppositeChamberBasis (F := F) hn).span_eq]
  refine Submodule.span_mono ?_
  rintro _ ⟨C, rfl⟩
  rw [oppositeChamberBasis_apply]
  exact ⟨oppositeAdaptedBasis hn C, rfl⟩

/-- **Coordinate-Free Apartment Generation**: for any `F`-linear isomorphism
`e : V ≃ₗ[F] (Fin n → F)`
with `2 ≤ n`, the apartment classes `[b]` span `SteinbergModule F V n` over `ℤ`
(`\label{thm:stb-master-solomon-tits-presentation}`). -/
theorem span_range_apartmentClass_of_linearEquiv
    {F : Type u} [DivisionRing F] {V : Type v} [AddCommGroup V] [Module F V]
    {n : ℕ} (hn : 2 ≤ n) (e : V ≃ₗ[F] (Fin n → F)) :
    Submodule.span ℤ (Set.range (apartmentClass (F := F) (V := V) hn)) = ⊤ := by
  match n, hn with
  | d + 2, hn =>
    rw [eq_top_iff]
    intro x _
    have htop : steinbergLinearEquiv e (d + 2) x ∈
        Submodule.span ℤ (Set.range (apartmentClass (F := F) (V := Fin (d + 2) → F) hn)) := by
      rw [span_range_apartmentClass_eq_top F hn]
      exact Submodule.mem_top
    have himg : x = (steinbergLinearEquiv e (d + 2)).symm (steinbergLinearEquiv e (d + 2) x) :=
      ((steinbergLinearEquiv e (d + 2)).symm_apply_apply x).symm
    rw [himg]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ htop
    · rintro _ ⟨b, rfl⟩
      have hbmap : (b.map e.symm).map e = b := by
        ext i
        simp
      have hsymm : (steinbergLinearEquiv e (d + 2)).symm (apartmentClass hn b) =
          apartmentClass hn (b.map e.symm) := by
        apply (steinbergLinearEquiv e (d + 2)).injective
        rw [(steinbergLinearEquiv e (d + 2)).apply_symm_apply,
          steinbergLinearEquiv_apartmentClass, hbmap]
      rw [hsymm]
      exact Submodule.subset_span ⟨b.map e.symm, rfl⟩
    · rw [map_zero]
      exact Submodule.zero_mem _
    · intro y₁ y₂ _ _ hy₁ hy₂
      rw [map_add]
      exact Submodule.add_mem _ hy₁ hy₂
    · intro c y _ hy
      rw [map_smul]
      exact Submodule.smul_mem _ c hy

/-- **Master Solomon–Tits and `GL_n(F)`-Equivariant Apartment Presentation Theorem**
(`\label{thm:stb-master-solomon-tits-presentation}`): for any division ring `F` and `2 ≤ n`:
1. `H̃_q(P(F^n); ℤ) = 0` for all `q ≠ n - 2`;
2. `St_n(F)` is a nontrivial free `ℤ`-module;
3. apartment classes `[b]` generate `St_n(F)` over `ℤ`;
4. `GL_n(F)` acts equivariantly via `g • [b] = [b.map (glStdLinearEquiv g)]`;
5. Weyl permutations act by sign `[b.reindex σ] = sign(σ) • [b]`; and
6. diagonal unit scalings act trivially `[b.unitsSMul u] = [b]`. -/
theorem solomon_tits_steinberg_master_theorem (F : Type u) [DivisionRing F] {n : ℕ} (hn : 2 ≤ n) :
    (∀ q : ℕ, q ≠ n - 2 → Subsingleton (ReducedPosetHomology (ProperSubspacePoset F n) q)) ∧
      Nontrivial (SteinbergModuleStd F n) ∧
      Submodule.span ℤ (Set.range (apartmentClass (F := F) (V := Fin n → F) hn)) = ⊤ ∧
      (∀ (g : Matrix.GeneralLinearGroup (Fin n) F) (b : Module.Basis (Fin n) F (Fin n → F)),
        g • apartmentClass hn b = apartmentClass hn (b.map (glStdLinearEquiv g))) ∧
      (∀ (b : Module.Basis (Fin n) F (Fin n → F)) (σ : Equiv.Perm (Fin n)),
        apartmentClass hn (b.reindex σ) = (Equiv.Perm.sign σ : ℤ) • apartmentClass hn b) ∧
      (∀ (b : Module.Basis (Fin n) F (Fin n → F)) (u : Fin n → Fˣ),
        apartmentClass hn (b.unitsSMul u) = apartmentClass hn b) :=
  ⟨fun _ hq ↦ subsingleton_reducedPosetHomology_properSubspacePoset hn hq,
    nontrivial_steinbergModuleStd F hn,
    span_range_apartmentClass_eq_top F hn,
    gl_smul_apartmentClass hn,
    apartmentClass_reindex hn,
    apartmentClass_unitsSMul hn⟩

/-! ### 6. Concrete Unitriangular Generators and Combined Sharpness Suite -/

/-- Concrete unitriangular Bruhat basis of `St_3(ℚ)`
(`\label{prop:stb-capstone-witnesses-sharpness}`). -/
noncomputable def ratBruhatSteinbergBasis3 :
    Module.Basis (StrictlyLowerTriangularMatrix ℚ 3) ℤ (SteinbergModuleStd ℚ 3) :=
  strictlyLowerSteinbergBasis (F := ℚ) (by decide : 2 ≤ 3)

/-- Concrete unitriangular Bruhat basis of `St_3(ZMod 2)`
(`\label{prop:stb-capstone-witnesses-sharpness}`). -/
noncomputable def zmod2BruhatSteinbergBasis3 :
    Module.Basis (StrictlyLowerTriangularMatrix (ZMod 2) 3) ℤ (SteinbergModuleStd (ZMod 2) 3) :=
  strictlyLowerSteinbergBasis (F := ZMod 2) (by decide : 2 ≤ 3)

/-- Concrete Bruhat coordinate equivalence for `St_3(ℚ)`
(`\label{prop:stb-capstone-witnesses-sharpness}`). -/
noncomputable def ratBruhatSteinbergFinsuppEquiv3 :
    SteinbergModuleStd ℚ 3 ≃ₗ[ℤ] (StrictlyLowerTriangularMatrix ℚ 3 →₀ ℤ) :=
  strictlyLowerSteinbergEquivFinsupp (F := ℚ) (by decide : 2 ≤ 3)

/-- Concrete Bruhat coordinate equivalence for `St_3(ZMod 2)`
(`\label{prop:stb-capstone-witnesses-sharpness}`). -/
noncomputable def zmod2BruhatSteinbergFinsuppEquiv3 :
    SteinbergModuleStd (ZMod 2) 3 ≃ₗ[ℤ] (StrictlyLowerTriangularMatrix (ZMod 2) 3 →₀ ℤ) :=
  strictlyLowerSteinbergEquivFinsupp (F := ZMod 2) (by decide : 2 ≤ 3)

/-- Concrete Steinberg `ℤ`-linear automorphism of `St_2(ℚ)` induced by coordinate swap
(`\label{prop:stb-capstone-witnesses-sharpness}`). -/
noncomputable def ratSwapSteinbergLinearEquiv2 :
    SteinbergModuleStd ℚ 2 ≃ₗ[ℤ] SteinbergModuleStd ℚ 2 :=
  steinbergLinearEquiv ratSwapLinearEquiv2 2

/-- Concrete Steinberg `ℤ`-linear automorphism of `St_2(ZMod 2)` induced by an elementary shear
(`\label{prop:stb-capstone-witnesses-sharpness}`). -/
noncomputable def zmod2ShearSteinbergLinearEquiv2 :
    SteinbergModuleStd (ZMod 2) 2 ≃ₗ[ℤ] SteinbergModuleStd (ZMod 2) 2 :=
  steinbergLinearEquiv zmod2ShearLinearEquiv2 2

/-- Concrete inductive hyperplane basis of `St_3(ℚ)`
(`\label{prop:stb-capstone-witnesses-sharpness}`). -/
noncomputable def ratInductiveHyperplaneBasis3 :
    Module.Basis
      (OppositeHyperplane ℚ (Fin 3 → ℚ) (stdLine ℚ 3 (by omega)) × OppositeChamber ℚ 2)
      ℤ (SteinbergModuleStd ℚ 3) :=
  inductiveHyperplaneSteinbergBasis ℚ (by decide : 2 ≤ 2)

/-- Concrete inductive hyperplane basis of `St_3(ZMod 2)`
(`\label{prop:stb-capstone-witnesses-sharpness}`). -/
noncomputable def zmod2InductiveHyperplaneBasis3 :
    Module.Basis
      (OppositeHyperplane (ZMod 2) (Fin 3 → ZMod 2) (stdLine (ZMod 2) 3 (by omega)) ×
        OppositeChamber (ZMod 2) 2)
      ℤ (SteinbergModuleStd (ZMod 2) 3) :=
  inductiveHyperplaneSteinbergBasis (ZMod 2) (by decide : 2 ≤ 2)

/-- Concrete inductive hyperplane decomposition of `St_3(ℚ)`
(`\label{prop:stb-capstone-witnesses-sharpness}`). -/
noncomputable def ratInductiveHyperplaneEquiv3 :
    SteinbergModuleStd ℚ 3 ≃ₗ[ℤ]
      (OppositeHyperplane ℚ (Fin 3 → ℚ) (stdLine ℚ 3 (by omega)) →₀ SteinbergModuleStd ℚ 2) :=
  inductiveHyperplaneSteinbergEquiv ℚ (by decide : 2 ≤ 2)

/-- Concrete inductive hyperplane decomposition of `St_3(ZMod 2)`
(`\label{prop:stb-capstone-witnesses-sharpness}`). -/
noncomputable def zmod2InductiveHyperplaneEquiv3 :
    SteinbergModuleStd (ZMod 2) 3 ≃ₗ[ℤ]
      (OppositeHyperplane (ZMod 2) (Fin 3 → ZMod 2) (stdLine (ZMod 2) 3 (by omega)) →₀
        SteinbergModuleStd (ZMod 2) 2) :=
  inductiveHyperplaneSteinbergEquiv (ZMod 2) (by decide : 2 ≤ 2)

/-- Zero-matrix Bruhat basis generator in `St_3(ℚ)`
(`\label{prop:stb-capstone-witnesses-sharpness}`). -/
noncomputable def ratCoordSteinbergGen3 : SteinbergModuleStd ℚ 3 :=
  ratBruhatSteinbergBasis3 (StrictlyLowerTriangularMatrix.zero ℚ 3)

/-- Subdiagonal Bruhat basis generator in `St_3(ℚ)`
(`\label{prop:stb-capstone-witnesses-sharpness}`). -/
noncomputable def ratSubdiagSteinbergGen3 : SteinbergModuleStd ℚ 3 :=
  ratBruhatSteinbergBasis3 ratStrictlyLowerSubdiag3

/-- Zero-matrix Bruhat basis generator in `St_3(ZMod 2)`
(`\label{prop:stb-capstone-witnesses-sharpness}`). -/
noncomputable def zmod2CoordSteinbergGen3 : SteinbergModuleStd (ZMod 2) 3 :=
  zmod2BruhatSteinbergBasis3 (StrictlyLowerTriangularMatrix.zero (ZMod 2) 3)

/-- Subdiagonal Bruhat basis generator in `St_3(ZMod 2)`
(`\label{prop:stb-capstone-witnesses-sharpness}`). -/
noncomputable def zmod2SubdiagSteinbergGen3 : SteinbergModuleStd (ZMod 2) 3 :=
  zmod2BruhatSteinbergBasis3 zmod2StrictlyLowerSubdiag3

/-- Distinctness and non-vanishing of the coordinate and subdiagonal Bruhat generators in `St_3(ℚ)`
(`\label{prop:stb-capstone-witnesses-sharpness}`). -/
theorem ratCoordSteinbergGen3_ne_subdiag :
    ratCoordSteinbergGen3 ≠ 0 ∧ ratCoordSteinbergGen3 ≠ ratSubdiagSteinbergGen3 := by
  refine ⟨ratBruhatSteinbergBasis3.ne_zero _, fun h ↦ ?_⟩
  have heq : StrictlyLowerTriangularMatrix.zero ℚ 3 = ratStrictlyLowerSubdiag3 :=
    ratBruhatSteinbergBasis3.injective h
  have h10 : (StrictlyLowerTriangularMatrix.zero ℚ 3).1 1 0 = ratStrictlyLowerSubdiag3.1 1 0 :=
    congrFun (congrFun (congrArg Subtype.val heq) 1) 0
  have h01 : (0 : ℚ) = 1 := h10
  exact zero_ne_one h01

/-- Distinctness and non-vanishing of the coordinate and subdiagonal Bruhat generators in
`St_3(ZMod 2)` (`\label{prop:stb-capstone-witnesses-sharpness}`). -/
theorem zmod2CoordSteinbergGen3_ne_subdiag :
    zmod2CoordSteinbergGen3 ≠ 0 ∧ zmod2CoordSteinbergGen3 ≠ zmod2SubdiagSteinbergGen3 := by
  refine ⟨zmod2BruhatSteinbergBasis3.ne_zero _, fun h ↦ ?_⟩
  have heq : StrictlyLowerTriangularMatrix.zero (ZMod 2) 3 = zmod2StrictlyLowerSubdiag3 :=
    zmod2BruhatSteinbergBasis3.injective h
  have h10 :
      (StrictlyLowerTriangularMatrix.zero (ZMod 2) 3).1 1 0 =
        zmod2StrictlyLowerSubdiag3.1 1 0 :=
    congrFun (congrFun (congrArg Subtype.val heq) 1) 0
  have h01 : (0 : ZMod 2) = 1 := h10
  exact zero_ne_one h01

/-- Sharpness of `2 ≤ n`: in rank `n = 1`, `ProperSubspacePoset F 1` is empty because every
subspace of `F^1` has dimension `0` or `1` (`\label{prop:stb-capstone-witnesses-sharpness}`). -/
theorem isEmpty_properSubspacePoset_one (F : Type u) [DivisionRing F] :
    IsEmpty (ProperSubspacePoset F 1) :=
  ProperSubspace.isEmpty_properSubspace_of_finrank_le_one
    (by rw [Module.finrank_fin_fun])

/-- **Combined Sharpness Suite for Spherical Tits Buildings and Steinberg Modules**
(`\label{prop:stb-capstone-witnesses-sharpness}`):
1. A single chamber simplex `ratStdChamberSimplex3` fails the cycle condition in `Z_1(P(ℚ^3); ℤ)`;
2. outside the top degree `q = n - 2 = 1`, `H̃_0(P(ℚ^3); ℤ)` vanishes;
3. in ranks `n = 0` and `n = 1`, `ProperSubspacePoset ℚ n` is empty; and
4. neither the standard chamber in `ℚ^2` nor the parabolic permutation flag in `ℚ^3` lies in
   `OppositeChamber ℚ n`. -/
theorem solomon_tits_sharpness_suite :
    Finsupp.single ratStdChamberSimplex3 (1 : ℤ) ∉ posetCycles (ProperSubspacePoset ℚ 3) 1 ∧
      Subsingleton (ReducedPosetHomology (ProperSubspacePoset ℚ 3) 0) ∧
      IsEmpty (ProperSubspacePoset ℚ 0) ∧
      IsEmpty (ProperSubspacePoset ℚ 1) ∧
      ¬ IsOppositeToStandard ℚ 2 ratStdChamber2 ∧
      ¬ IsOppositeToStandard ℚ 3 ratParabolicFlag3 :=
  ⟨single_chamber_not_mem_posetCycles (by decide : 2 ≤ 3) ratStdChamberSimplex3,
    subsingleton_reducedPosetHomology_properSubspacePoset (by decide : 2 ≤ 3) (by decide : 0 ≠ 1),
    isEmpty_properSubspacePoset_zero ℚ,
    isEmpty_properSubspacePoset_one ℚ,
    not_isOppositeToStandard_ratStdChamber2,
    not_isOppositeToStandard_ratParabolicFlag3⟩

end NumberTheory.KTheory.SolomonTitsBuilding

module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.Algebra.Homology.SpectralSequence.Degeneration
public import PaperLib.AlgebraicTopology.SpectralSequence.ExactCouple

import TauCeti.LinearAlgebra.Submodule.Independent

/-!
# Weight-Graded Spectral Sequences and Cohomology Surjectivity

General theory of weight-graded homological complexes and spectral sequences in `ModuleCat R`,
pure-weight and weight-interval degeneration criteria (both integral `ℤ`-weighted and modular
`ZMod (p - 1)`-weighted), weighted spectral sequence comparison and surjectivity on later pages
and compatibly filtered cohomology abutments, characteristic-`p` `(ZMod p)ˣ`-eigenspace
decompositions, and `[Nontrivial]` positive and sharpness witnesses.

## Main declarations

* `CategoryTheory.HasWeightsIn`, `CategoryTheory.IsPureWeight`,
  `CategoryTheory.linearMap_eq_zero_of_disjoint_weights`.
* `CategoryTheory.HomologicalComplex.IsWeightGraded`, `cyclesWeight`, `homologyWeight`,
  `isInternal_cyclesWeight`, `isInternal_homologyWeight`, `homologyWeightEquiv`.
* `CategoryTheory.SpectralSequence.IsWeightGraded`, `IsWeightPreserving`,
  `hasWeightsIn_page_of_le`, `isPureWeight_page_of_le`.
* `CategoryTheory.CohomologicalSpectralSequence.isCollapsedFrom_three_of_intWeight`,
  `isCollapsedFrom_three_of_zmodWeight`.
* `CategoryTheory.CohomologicalSpectralSequence.weightIntervalMod`,
  `lt_and_sub_lt_of_weightInterval`, `notMem_weightIntervalMod_of_le`,
  `d_eq_zero_on_topWeight`, `bijective_on_topWeight_of_le`, `epi_hom_f_of_weightComparison`,
  `epi_stabilized_of_weightComparison`, `ModuleCat.epi_of_graded_epi`,
  `epi_abutment_of_weightComparison`.
* `CategoryTheory.ModuleCat.unitWeightSubmodule`, `isInternal_unitWeightSubmodule`.
* `CategoryTheory.CohomologicalSpectralSequence.twoTermSpike`, `intWeightedWitness`,
  `modTwoSharpnessWitness`, `modThreeSharpnessWitness`, `weightComparisonWitness`.
-/

@[expose] public section

universe v u

open CategoryTheory Category Limits
open scoped ZeroObject

namespace CategoryTheory

/-! ### 1. Weight decompositions and vanishing of weight-preserving linear maps -/

section WeightSubmodules

variable {R M N Λ : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- A weight family `W : Λ → Submodule R M` is supported in a weight set `S : Set Λ` if every
summand outside `S` is trivial. -/
def HasWeightsIn (W : Λ → Submodule R M) (S : Set Λ) : Prop :=
  ∀ w : Λ, w ∉ S → W w = ⊥

/-- Definitional unfolding of `HasWeightsIn`. -/
theorem hasWeightsIn_def (W : Λ → Submodule R M) (S : Set Λ) :
    HasWeightsIn W S = ∀ w : Λ, w ∉ S → W w = ⊥ := rfl

/-- Characterization of `HasWeightsIn` by vanishing outside `S`. -/
@[simp, grind =]
theorem hasWeightsIn_iff {W : Λ → Submodule R M} {S : Set Λ} :
    HasWeightsIn W S ↔ ∀ w : Λ, w ∉ S → W w = ⊥ := Iff.rfl

/-- Monotonicity of `HasWeightsIn` under set inclusion. -/
theorem HasWeightsIn.mono {W : Λ → Submodule R M} {S T : Set Λ} (h : HasWeightsIn W S)
    (hST : S ⊆ T) : HasWeightsIn W T :=
  fun w hw ↦ h w fun hwS ↦ hw (hST hwS)

/-- A weight family `W : Λ → Submodule R M` has pure weight `w₀` if every summand of weight
`w ≠ w₀` vanishes. -/
def IsPureWeight (W : Λ → Submodule R M) (w₀ : Λ) : Prop :=
  HasWeightsIn W {w₀}

/-- Definitional unfolding of `IsPureWeight`. -/
theorem isPureWeight_def (W : Λ → Submodule R M) (w₀ : Λ) :
    IsPureWeight W w₀ = HasWeightsIn W {w₀} := rfl

/-- Characterization of `IsPureWeight` by vanishing at weights different from `w₀`. -/
@[simp, grind =]
theorem isPureWeight_iff {W : Λ → Submodule R M} {w₀ : Λ} :
    IsPureWeight W w₀ ↔ ∀ w : Λ, w ≠ w₀ → W w = ⊥ := Iff.rfl

/-- Under an internal direct sum decomposition, `W w₀ = ⊤` implies pure weight `w₀`. -/
theorem isPureWeight_of_eq_top [DecidableEq Λ] {W : Λ → Submodule R M}
    (hW : DirectSum.IsInternal W) {w₀ : Λ} (htop : W w₀ = ⊤) : IsPureWeight W w₀ := fun _w hw ↦
  disjoint_top.mp <| htop ▸ hW.submodule_iSupIndep.pairwiseDisjoint hw

/-- Under an internal direct sum decomposition, pure weight `w₀` implies `W w₀ = ⊤`. -/
theorem IsPureWeight.eq_top [DecidableEq Λ] {W : Λ → Submodule R M}
    (hW : DirectSum.IsInternal W) {w₀ : Λ} (hpure : IsPureWeight W w₀) : W w₀ = ⊤ := by
  rw [← hW.submodule_iSup_eq_top]
  refine le_antisymm (le_iSup W w₀) (iSup_le fun w ↦ ?_)
  by_cases hw : w = w₀
  · subst hw; exact le_rfl
  · rw [hpure w hw]; exact bot_le

/-- Under an internal direct sum decomposition, `IsPureWeight W w₀` holds if and only if
`W w₀ = ⊤`. -/
theorem isPureWeight_iff_eq_top [DecidableEq Λ] {W : Λ → Submodule R M}
    (hW : DirectSum.IsInternal W) {w₀ : Λ} : IsPureWeight W w₀ ↔ W w₀ = ⊤ :=
  ⟨fun h ↦ h.eq_top hW, fun h ↦ isPureWeight_of_eq_top hW h⟩

/-- Any weight-preserving linear map between modules with disjoint weight supports vanishes. -/
theorem linearMap_eq_zero_of_disjoint_weights {W₁ : Λ → Submodule R M}
    {W₂ : Λ → Submodule R N} (hspan : ⨆ w, W₁ w = ⊤) (f : M →ₗ[R] N)
    (hf : ∀ w, (W₁ w).map f ≤ W₂ w) (hdisj : ∀ w, W₁ w = ⊥ ∨ W₂ w = ⊥) : f = 0 := by
  refine LinearMap.ker_eq_top.mp <| top_unique <| hspan ▸ iSup_le fun w x hx ↦ ?_
  rcases hdisj w with h1 | h2
  · rw [h1, Submodule.mem_bot] at hx; simp [hx]
  · have hfx : f x ∈ W₂ w := hf w ⟨x, hx, rfl⟩; rwa [h2, Submodule.mem_bot] at hfx

/-- Any weight-preserving linear map from a module with weights in `S₁` to a module with weights
in `S₂` vanishes whenever `Disjoint S₁ S₂`. -/
theorem linearMap_eq_zero_of_hasWeightsIn {W₁ : Λ → Submodule R M}
    {W₂ : Λ → Submodule R N} (hspan : ⨆ w, W₁ w = ⊤) (f : M →ₗ[R] N)
    (hf : ∀ w, (W₁ w).map f ≤ W₂ w) {S₁ S₂ : Set Λ} (h₁ : HasWeightsIn W₁ S₁)
    (h₂ : HasWeightsIn W₂ S₂) (hS : Disjoint S₁ S₂) : f = 0 :=
  linearMap_eq_zero_of_disjoint_weights hspan f hf fun w ↦ by
    by_cases hw₁ : w ∈ S₁
    · exact Or.inr (h₂ w fun hw₂ ↦ hS.notMem_of_mem_left hw₁ hw₂)
    · exact Or.inl (h₁ w hw₁)

/-- Any weight-preserving linear map between modules of distinct pure weights vanishes. -/
theorem linearMap_eq_zero_of_isPureWeight {W₁ : Λ → Submodule R M}
    {W₂ : Λ → Submodule R N} (hspan : ⨆ w, W₁ w = ⊤) (f : M →ₗ[R] N)
    (hf : ∀ w, (W₁ w).map f ≤ W₂ w) {w₁ w₂ : Λ} (h₁ : IsPureWeight W₁ w₁)
    (h₂ : IsPureWeight W₂ w₂) (hne : w₁ ≠ w₂) : f = 0 :=
  linearMap_eq_zero_of_hasWeightsIn hspan f hf h₁ h₂ (Set.disjoint_singleton.mpr hne)

end WeightSubmodules

/-! ### 2. Weight-graded homological complexes and induced weight decompositions on homology -/

namespace HomologicalComplex

variable {R : Type u} [Ring R] {κ Λ : Type*} {c : ComplexShape κ}

/-- A homological complex `K` in `ModuleCat R` is **weight-graded** by `W` if each term `K.X pq`
is the internal direct sum of its weight submodules `W pq w` and the differentials preserve
weights. -/
class IsWeightGraded [DecidableEq Λ] (K : HomologicalComplex (ModuleCat.{v} R) c)
    (W : ∀ pq : κ, Λ → Submodule R (K.X pq)) : Prop where
  /-- Each term decomposes as an internal direct sum of its weight pieces. -/
  isInternal (pq : κ) : DirectSum.IsInternal (W pq)
  /-- Each differential preserves every weight submodule. -/
  d_mem (pq pq' : κ) (w : Λ) : (W pq w).map (K.d pq pq').hom ≤ W pq' w

/-- Characterization of `HomologicalComplex.IsWeightGraded`. -/
@[simp, grind =]
theorem isWeightGraded_iff [DecidableEq Λ] (K : HomologicalComplex (ModuleCat.{v} R) c)
    (W : ∀ pq : κ, Λ → Submodule R (K.X pq)) :
    IsWeightGraded K W ↔
      (∀ pq, DirectSum.IsInternal (W pq)) ∧
        ∀ pq pq' w, (W pq w).map (K.d pq pq').hom ≤ W pq' w :=
  ⟨fun h ↦ ⟨h.isInternal, h.d_mem⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩

variable (K : HomologicalComplex (ModuleCat.{v} R) c) (W : ∀ pq : κ, Λ → Submodule R (K.X pq))

/-- The weight-`w` submodule of `K.cycles pq`, obtained by pulling back `W pq w` along
`K.iCycles pq`. -/
noncomputable def cyclesWeight (pq : κ) (w : Λ) : Submodule R (K.cycles pq) :=
  (W pq w).comap (K.iCycles pq).hom

/-- Membership in `cyclesWeight K W pq w`. -/
@[simp, grind =]
theorem mem_cyclesWeight_iff (pq : κ) (w : Λ) (z : K.cycles pq) :
    z ∈ cyclesWeight K W pq w ↔ (K.iCycles pq).hom z ∈ W pq w := Iff.rfl

/-- The weight-`w` submodule of `K.homology pq`, obtained as the image of `cyclesWeight K W pq w`
under `K.homologyπ pq`. -/
noncomputable def homologyWeight (pq : κ) (w : Λ) : Submodule R (K.homology pq) :=
  (cyclesWeight K W pq w).map (K.homologyπ pq).hom

/-- Membership in `homologyWeight K W pq w`. -/
@[simp, grind =]
theorem mem_homologyWeight_iff (pq : κ) (w : Λ) (x : K.homology pq) :
    x ∈ homologyWeight K W pq w ↔
      ∃ z : K.cycles pq, (K.iCycles pq).hom z ∈ W pq w ∧ (K.homologyπ pq).hom z = x :=
  Submodule.mem_map

/-- Vanishing of a weight piece on `K.X pq` propagates to `cyclesWeight`. -/
theorem cyclesWeight_eq_bot {pq : κ} {w : Λ} (h : W pq w = ⊥) :
    cyclesWeight K W pq w = ⊥ := by
  rw [cyclesWeight, h, Submodule.comap_bot]
  exact LinearMap.ker_eq_bot.mpr (K.moduleCat_iCycles_injective pq)

/-- Vanishing of a weight piece on `K.X pq` propagates to `homologyWeight`. -/
theorem homologyWeight_eq_bot {pq : κ} {w : Λ} (h : W pq w = ⊥) :
    homologyWeight K W pq w = ⊥ := by
  rw [homologyWeight, cyclesWeight_eq_bot K W h, Submodule.map_bot]

/-- Weight support `HasWeightsIn` propagates from `K.X pq` to `K.homology pq`. -/
theorem hasWeightsIn_homologyWeight {pq : κ} {S : Set Λ} (h : HasWeightsIn (W pq) S) :
    HasWeightsIn (homologyWeight K W pq) S :=
  fun _ hw ↦ homologyWeight_eq_bot K W (h _ hw)

section InternalHomology

variable [DecidableEq Λ] [IsWeightGraded K W]

/-- The cycle submodules `cyclesWeight K W pq` form an internal direct sum decomposition of
`K.cycles pq`. -/
theorem isInternal_cyclesWeight (pq : κ) : DirectSum.IsInternal (cyclesWeight K W pq) := by
  classical
  let _ : DirectSum.Decomposition (W pq) :=
    (IsWeightGraded.isInternal (K := K) (W := W) pq).chooseDecomposition
  refine TauCeti.DirectSum.isInternal_comap (W pq) (cyclesWeight K W pq) (K.iCycles pq).hom
    (K.moduleCat_iCycles_injective pq) (fun _ _ ↦ Iff.rfl) fun w z ↦ ?_
  let x := (K.iCycles pq).hom z
  let dec := DirectSum.decompose (W pq) x
  have hsum : ∑ u ∈ dec.support, (K.d pq (c.next pq)).hom (dec u : K.X pq) = 0 := by
    rw [← map_sum, DirectSum.sum_support_decompose]
    exact K.moduleCat_d_iCycles_apply pq (c.next pq) z
  have hindep : iSupIndep (W (c.next pq)) :=
    (IsWeightGraded.isInternal (K := K) (W := W) (c.next pq)).submodule_iSupIndep
  have hzero : (K.d pq (c.next pq)).hom (dec w : K.X pq) = 0 := by
    by_cases hw : w ∈ dec.support
    · exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hindep dec.support
        (fun u ↦ (K.d pq (c.next pq)).hom (dec u : K.X pq))
        (fun u _ ↦ IsWeightGraded.d_mem (K := K) (W := W) pq (c.next pq) u ⟨_, (dec u).2, rfl⟩)
        hsum w hw
    · have h0 : dec w = 0 := DFinsupp.notMem_support_iff.mp hw
      rw [h0]; simp
  exact ⟨K.moduleCatCyclesMk (dec w : K.X pq) (c.next pq) rfl hzero,
    by rw [K.iCycles_moduleCatCyclesMk]⟩

/-- The homology submodules `homologyWeight K W pq` form an internal direct sum decomposition of
`K.homology pq`. -/
theorem isInternal_homologyWeight (pq : κ) : DirectSum.IsInternal (homologyWeight K W pq) := by
  classical
  have hcyc : DirectSum.IsInternal (cyclesWeight K W pq) := isInternal_cyclesWeight K W pq
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · refine hcyc.submodule_iSupIndep.map_of_ker_inf_iSup_le (K.homologyπ pq).hom ?_
    rw [hcyc.submodule_iSup_eq_top, inf_top_eq]
    intro z hz
    rw [LinearMap.mem_ker] at hz
    obtain ⟨y, rfl⟩ := (K.moduleCat_homologyπ_eq_zero_iff rfl z).mp hz
    let _ : DirectSum.Decomposition (W (c.prev pq)) :=
      (IsWeightGraded.isInternal (K := K) (W := W) (c.prev pq)).chooseDecomposition
    let dec := DirectSum.decompose (W (c.prev pq)) y
    rw [(DirectSum.sum_support_decompose (W (c.prev pq)) y).symm, map_sum]
    refine Submodule.sum_mem _ fun w _ ↦ Submodule.mem_iSup_of_mem w ⟨?_, ?_⟩
    · change (K.homologyπ pq).hom ((K.toCycles (c.prev pq) pq).hom (dec w : K.X (c.prev pq))) = 0
      rw [← ModuleCat.comp_apply, HomologicalComplex.toCycles_comp_homologyπ]; rfl
    · change (K.iCycles pq).hom ((K.toCycles (c.prev pq) pq).hom (dec w : K.X (c.prev pq))) ∈
        W pq w
      rw [K.moduleCat_iCycles_toCycles_apply]
      exact IsWeightGraded.d_mem (K := K) (W := W) (c.prev pq) pq w ⟨_, (dec w).2, rfl⟩
  · change ⨆ w, (cyclesWeight K W pq w).map (K.homologyπ pq).hom = ⊤
    rw [← Submodule.map_iSup, hcyc.submodule_iSup_eq_top, Submodule.map_top,
      LinearMap.range_eq_top]
    exact K.moduleCat_homologyπ_surjective pq

omit [DecidableEq Λ] [IsWeightGraded K W] in
/-- Compatibility of `HomologicalComplex.homologyMap` with `homologyWeight` when a chain map
preserves weight submodules. -/
theorem homologyWeight_map_le {L : HomologicalComplex (ModuleCat.{v} R) c}
    (W' : ∀ pq : κ, Λ → Submodule R (L.X pq)) (φ : K ⟶ L)
    (hφ : ∀ pq w, (W pq w).map (φ.f pq).hom ≤ W' pq w) (pq : κ) (w : Λ) :
    (homologyWeight K W pq w).map (HomologicalComplex.homologyMap φ pq).hom ≤
      homologyWeight L W' pq w := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨HomologicalComplex.cyclesMap φ pq z, ?_,
    (K.moduleCat_homologyMap_homologyπ φ pq z).symm⟩
  change (L.iCycles pq).hom ((HomologicalComplex.cyclesMap φ pq).hom z) ∈ W' pq w
  rw [K.moduleCat_iCycles_cyclesMap_apply pq φ z]
  exact hφ pq w ⟨_, hz, rfl⟩

/-- If incoming and outgoing differentials at `pq` vanish on weight `w`, then `W pq w` maps
linearly and bijectively onto `homologyWeight K W pq w`. -/
noncomputable def homologyWeightEquiv {pq : κ} {w : Λ}
    (h_out : ∀ x ∈ W pq w, (K.d pq (c.next pq)).hom x = 0)
    (h_in : ∀ y ∈ W (c.prev pq) w, (K.d (c.prev pq) pq).hom y = 0) :
    W pq w ≃ₗ[R] homologyWeight K W pq w := by
  classical
  let toCyc : W pq w →ₗ[R] cyclesWeight K W pq w :=
    { toFun := fun x ↦ ⟨K.moduleCatCyclesMk x.1 (c.next pq) rfl (h_out x.1 x.2), by
        change (K.iCycles pq).hom (K.moduleCatCyclesMk x.1 (c.next pq) rfl (h_out x.1 x.2)) ∈
          W pq w
        rw [K.iCycles_moduleCatCyclesMk]; exact x.2⟩
      map_add' := fun x y ↦ Subtype.ext (K.moduleCat_iCycles_injective pq (by simp))
      map_smul' := fun a x ↦ Subtype.ext (K.moduleCat_iCycles_injective pq (by simp)) }
  let toHom : W pq w →ₗ[R] homologyWeight K W pq w :=
    ((K.homologyπ pq).hom.restrict
      (fun (_ : K.cycles pq) hz ↦ Submodule.mem_map_of_mem hz)).comp toCyc
  refine LinearEquiv.ofBijective toHom ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
  · have hpi : (K.homologyπ pq).hom (toCyc (x - y)).1 = 0 := by
      have hsub := congrArg (fun t : homologyWeight K W pq w ↦ (t : K.homology pq)) hxy
      rw [← sub_eq_zero] at hsub
      have heq : (K.homologyπ pq).hom (toCyc (x - y)).1 = (toHom x : K.homology pq) -
          (toHom y : K.homology pq) := by
        rw [map_sub, AddSubgroupClass.coe_sub, map_sub]; rfl
      exact heq.trans hsub
    obtain ⟨b, hb⟩ := (K.moduleCat_homologyπ_eq_zero_iff rfl (toCyc (x - y)).1).mp hpi
    have hb_eq : (K.d (c.prev pq) pq).hom b = x.1 - y.1 := by
      have := congrArg (K.iCycles pq).hom hb
      change (K.iCycles pq).hom ((K.toCycles (c.prev pq) pq).hom b) =
        (K.iCycles pq).hom (toCyc (x - y)).1 at this
      rw [K.moduleCat_iCycles_toCycles_apply] at this
      simpa [toCyc] using this
    let _ : DirectSum.Decomposition (W (c.prev pq)) :=
      (IsWeightGraded.isInternal (K := K) (W := W) (c.prev pq)).chooseDecomposition
    let decB := DirectSum.decompose (W (c.prev pq)) b
    have hsum : ∑ u ∈ decB.support, (K.d (c.prev pq) pq).hom (decB u : K.X (c.prev pq)) =
        x.1 - y.1 := by
      rw [← map_sum, DirectSum.sum_support_decompose]; exact hb_eq
    let _ : DirectSum.Decomposition (W pq) :=
      (IsWeightGraded.isInternal (K := K) (W := W) pq).chooseDecomposition
    have hcomp : (DirectSum.decompose (W pq) (x.1 - y.1) w : K.X pq) = x.1 - y.1 :=
      DirectSum.decompose_of_mem_same (W pq) (Submodule.sub_mem _ x.2 y.2)
    have hsum_eval : ∀ (s : Finset Λ) (g : Λ → DirectSum Λ fun i ↦ ↥(W pq i)),
        ((∑ u ∈ s, g u) w : K.X pq) = ∑ u ∈ s, ((g u) w : K.X pq) := fun s g ↦ by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha _ => simp [Finset.sum_insert ha]
    conv_lhs at hcomp => rw [← hsum, DirectSum.decompose_sum, hsum_eval]
    have hzero_term : ∀ u ∈ decB.support,
        (DirectSum.decompose (W pq) ((K.d (c.prev pq) pq).hom (decB u : K.X (c.prev pq))) w :
          K.X pq) = 0 := fun u _ ↦ by
      by_cases hu : u = w
      · subst hu
        rw [h_in _ (decB u).2, DirectSum.decompose_zero, DFinsupp.zero_apply,
          ZeroMemClass.coe_zero]
      · exact DirectSum.decompose_of_mem_ne (W pq)
          (IsWeightGraded.d_mem (K := K) (W := W) (c.prev pq) pq u ⟨_, (decB u).2, rfl⟩) hu
    exact Subtype.ext (sub_eq_zero.mp (hcomp.symm.trans (Finset.sum_eq_zero hzero_term)))
  · obtain ⟨z, hz, hy⟩ := y.2
    refine ⟨⟨(K.iCycles pq).hom z, hz⟩, Subtype.ext ?_⟩
    change (K.homologyπ pq).hom (toCyc ⟨(K.iCycles pq).hom z, hz⟩).1 = y.1
    refine (congrArg (K.homologyπ pq).hom ?_).trans hy
    exact K.moduleCat_iCycles_injective pq (by dsimp [toCyc]; rw [K.iCycles_moduleCatCyclesMk])

omit [DecidableEq Λ] [IsWeightGraded K W] in
@[simp]
theorem homologyWeightEquiv_apply {pq : κ} {w : Λ}
    [DecidableEq Λ] [IsWeightGraded K W]
    (h_out : ∀ x ∈ W pq w, (K.d pq (c.next pq)).hom x = 0)
    (h_in : ∀ y ∈ W (c.prev pq) w, (K.d (c.prev pq) pq).hom y = 0) (x : W pq w) :
    ((homologyWeightEquiv K W h_out h_in x : K.homology pq)) =
      (K.homologyπ pq).hom (K.moduleCatCyclesMk x.1 (c.next pq) rfl (h_out x.1 x.2)) :=
  rfl

end InternalHomology

end HomologicalComplex

/-! ### 3. Weight-graded spectral sequences and page propagation -/

namespace SpectralSequence

variable {R : Type u} [Ring R] {κ Λ : Type*} {c : ℤ → ComplexShape κ} {r₀ : ℤ}

/-- A spectral sequence `E` in `ModuleCat R` is **weight-graded** by `W` if each page is a
weight-graded homological complex and the transition isomorphisms `E.iso` identify the induced
homology weight submodules with the weight submodules on the next page. -/
class IsWeightGraded [DecidableEq Λ] (E : SpectralSequence (ModuleCat.{v} R) c r₀)
    (W : ∀ (r : ℤ) (hr : r₀ ≤ r) (pq : κ), Λ → Submodule R ((E.page r hr).X pq)) : Prop where
  /-- Each page term decomposes as an internal direct sum of its weight submodules. -/
  isInternal (r : ℤ) (hr : r₀ ≤ r) (pq : κ) : DirectSum.IsInternal (W r hr pq)
  /-- Differentials on every page preserve weight submodules. -/
  d_mem (r : ℤ) (hr : r₀ ≤ r) (pq pq' : κ) (w : Λ) :
    (W r hr pq w).map ((E.page r hr).d pq pq').hom ≤ W r hr pq' w
  /-- Page transitions carry `homologyWeight` onto the next page's weight submodules. -/
  iso_map (r r' : ℤ) (hrr' : r + 1 = r') (hr : r₀ ≤ r) (pq : κ) (w : Λ) :
    (HomologicalComplex.homologyWeight (E.page r hr) (W r hr) pq w).map
      (E.iso r r' pq hrr' hr).hom.hom = W r' (hr.trans (by lia)) pq w

/-- Each page of a weight-graded spectral sequence is a weight-graded homological complex. -/
instance instIsWeightGradedPage [DecidableEq Λ] (E : SpectralSequence (ModuleCat.{v} R) c r₀)
    (W : ∀ (r : ℤ) (hr : r₀ ≤ r) (pq : κ), Λ → Submodule R ((E.page r hr).X pq))
    [IsWeightGraded E W] (r : ℤ) (hr : r₀ ≤ r) :
    HomologicalComplex.IsWeightGraded (E.page r hr) (W r hr) where
  isInternal := IsWeightGraded.isInternal (E := E) (W := W) r hr
  d_mem := IsWeightGraded.d_mem (E := E) (W := W) r hr

/-- A morphism `φ : E₁ ⟶ E₂` of spectral sequences in `ModuleCat R` **preserves weights** with
respect to weight families `W₁` and `W₂` if each page component sends `W₁` into `W₂`. -/
class IsWeightPreserving {E₁ E₂ : SpectralSequence (ModuleCat.{v} R) c r₀} (φ : E₁ ⟶ E₂)
    (W₁ : ∀ (r : ℤ) (hr : r₀ ≤ r) (pq : κ), Λ → Submodule R ((E₁.page r hr).X pq))
    (W₂ : ∀ (r : ℤ) (hr : r₀ ≤ r) (pq : κ), Λ → Submodule R ((E₂.page r hr).X pq)) : Prop where
  /-- Each component morphism preserves every weight submodule. -/
  map_le (r : ℤ) (hr : r₀ ≤ r) (pq : κ) (w : Λ) :
    (W₁ r hr pq w).map ((φ.hom r hr).f pq).hom ≤ W₂ r hr pq w

/-- Characterization of `SpectralSequence.IsWeightPreserving`. -/
@[simp, grind =]
theorem isWeightPreserving_iff {E₁ E₂ : SpectralSequence (ModuleCat.{v} R) c r₀} (φ : E₁ ⟶ E₂)
    (W₁ : ∀ (r : ℤ) (hr : r₀ ≤ r) (pq : κ), Λ → Submodule R ((E₁.page r hr).X pq))
    (W₂ : ∀ (r : ℤ) (hr : r₀ ≤ r) (pq : κ), Λ → Submodule R ((E₂.page r hr).X pq)) :
    IsWeightPreserving φ W₁ W₂ ↔
      ∀ (r : ℤ) (hr : r₀ ≤ r) (pq : κ) (w : Λ),
        (W₁ r hr pq w).map ((φ.hom r hr).f pq).hom ≤ W₂ r hr pq w :=
  ⟨fun h ↦ h.map_le, fun h ↦ ⟨h⟩⟩

section Propagation

variable [DecidableEq Λ] (E : SpectralSequence (ModuleCat.{v} R) c r₀)
  (W : ∀ (r : ℤ) (hr : r₀ ≤ r) (pq : κ), Λ → Submodule R ((E.page r hr).X pq))
  [IsWeightGraded E W]

/-- If a weight submodule vanishes on page `r`, it vanishes on every later page `r' ≥ r`. -/
theorem weight_eq_bot_of_le {r : ℤ} (hr : r₀ ≤ r) {pq : κ} {w : Λ}
    (h : W r hr pq w = ⊥) (r' : ℤ) (hrr' : r ≤ r') :
    W r' (hr.trans hrr') pq w = ⊥ := by
  induction r', hrr' using Int.leInduction with
  | base => exact h
  | succ s hrs ih =>
    rw [← IsWeightGraded.iso_map (E := E) (W := W) s (s + 1) rfl (hr.trans hrs) pq w,
      HomologicalComplex.homologyWeight_eq_bot _ _ ih, Submodule.map_bot]

/-- Weight support `HasWeightsIn` propagates to all later pages `r' ≥ r`. -/
theorem hasWeightsIn_page_of_le {r : ℤ} (hr : r₀ ≤ r) {pq : κ} {S : Set Λ}
    (h : HasWeightsIn (W r hr pq) S) (r' : ℤ) (hrr' : r ≤ r') :
    HasWeightsIn (W r' (hr.trans hrr') pq) S :=
  fun _ hw ↦ weight_eq_bot_of_le E W hr (h _ hw) r' hrr'

/-- Pure weight `IsPureWeight` propagates to all later pages `r' ≥ r`. -/
theorem isPureWeight_page_of_le {r : ℤ} (hr : r₀ ≤ r) {pq : κ} {w₀ : Λ}
    (h : IsPureWeight (W r hr pq) w₀) (r' : ℤ) (hrr' : r ≤ r') :
    IsPureWeight (W r' (hr.trans hrr') pq) w₀ :=
  hasWeightsIn_page_of_le E W hr h r' hrr'

/-- On any page `r`, a differential between positions of distinct pure weights vanishes. -/
theorem page_d_eq_zero_of_isPureWeight {r : ℤ} (hr : r₀ ≤ r) {pq pq' : κ} {w₁ w₂ : Λ}
    (h₁ : IsPureWeight (W r hr pq) w₁) (h₂ : IsPureWeight (W r hr pq') w₂) (hne : w₁ ≠ w₂) :
    (E.page r hr).d pq pq' = 0 :=
  ModuleCat.hom_ext <| linearMap_eq_zero_of_isPureWeight
    (IsWeightGraded.isInternal (E := E) (W := W) r hr pq).submodule_iSup_eq_top
    ((E.page r hr).d pq pq').hom (IsWeightGraded.d_mem (E := E) (W := W) r hr pq pq') h₁ h₂ hne

end Propagation

end SpectralSequence

/-! ### 4. Integral and modular weight-based E₃-degeneration -/

namespace CohomologicalSpectralSequence

variable {R : Type u} [Ring R]

/-- **Integral `ℤ`-weight `E₃`-degeneration**: if a weight-graded cohomological spectral sequence
has pure `ℤ`-weight `i + 2j` at `(i, j)` from page `r₁ ≤ 3` onwards, then every differential on
every page `r ≥ 3` vanishes (`IsCollapsedFrom 3`), because `(i, j) ↦ (i + r, j + 1 - r)` shifts
`i + 2j` by `2 - r ≠ 0`. -/
theorem isCollapsedFrom_three_of_intWeight {r₀ : ℤ}
    (E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀)
    (W : ∀ (r : ℤ) (hr : r₀ ≤ r) (pq : ℤ × ℤ), ℤ → Submodule R ((E.page r hr).X pq))
    [SpectralSequence.IsWeightGraded E W] {r₁ : ℤ} (hr₀ : r₀ ≤ r₁) (hr₁ : r₁ ≤ 3)
    (hpure : ∀ i j : ℤ, IsPureWeight (W r₁ hr₀ (i, j)) (i + 2 * j)) :
    E.IsCollapsedFrom 3 (hr₀.trans hr₁) := by
  intro r hr pq pq'
  by_cases hrel : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel pq pq'
  · dsimp [ComplexShape.up'] at hrel
    have h1 : pq.1 + r = pq'.1 := congrArg (·.1) hrel
    have h2 : pq.2 + (1 - r) = pq'.2 := congrArg (·.2) hrel
    have hne : pq.1 + 2 * pq.2 ≠ pq'.1 + 2 * pq'.2 := by omega
    exact SpectralSequence.page_d_eq_zero_of_isPureWeight E W (hr₀.trans (hr₁.trans hr))
      (SpectralSequence.isPureWeight_page_of_le E W hr₀ (hpure pq.1 pq.2) r (hr₁.trans hr))
      (SpectralSequence.isPureWeight_page_of_le E W hr₀ (hpure pq'.1 pq'.2) r (hr₁.trans hr))
      hne
  · exact (E.page r (hr₀.trans (hr₁.trans hr))).shape pq pq' hrel

/-- **Page survival under integral `ℤ`-weight `E₃`-degeneration**: every page `r ≥ 3` is
canonically isomorphic to page `3`. -/
noncomputable def pageXIsoThreeOfIntWeight {r₀ : ℤ}
    (E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀)
    (W : ∀ (r : ℤ) (hr : r₀ ≤ r) (pq : ℤ × ℤ), ℤ → Submodule R ((E.page r hr).X pq))
    [SpectralSequence.IsWeightGraded E W] {r₁ : ℤ} (hr₀ : r₀ ≤ r₁) (hr₁ : r₁ ≤ 3)
    (hpure : ∀ i j : ℤ, IsPureWeight (W r₁ hr₀ (i, j)) (i + 2 * j))
    (pq : ℤ × ℤ) (r : ℤ) (hr : 3 ≤ r) :
    (E.page r (hr₀.trans (hr₁.trans hr))).X pq ≅ (E.page 3 (hr₀.trans hr₁)).X pq :=
  (isCollapsedFrom_three_of_intWeight E W hr₀ hr₁ hpure).pageXIso pq r hr

/-- Two integers `a < b` with `b - a < p - 1` (`p > 2`) have distinct residues in
`ZMod (p - 1)`. -/
theorem zmod_cast_ne_of_lt_of_sub_lt {p : ℕ} (hp : 2 < p) {a b : ℤ} (hab : a < b)
    (hba : b - a < (p - 1 : ℤ)) :
    (a : ZMod (p - 1)) ≠ (b : ZMod (p - 1)) := by
  intro heq
  have hsub : ((b - a : ℤ) : ZMod (p - 1)) = 0 := by rw [Int.cast_sub, heq, sub_self]
  have hdvd : ((p - 1 : ℕ) : ℤ) ∣ b - a :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (b - a) (p - 1)).mp hsub
  have hle : ((p - 1 : ℕ) : ℤ) ≤ b - a := Int.le_of_dvd (by omega) hdvd
  omega

/-- **Modular `ZMod (p - 1)`-weight `E₃`-degeneration**: if `p > 2`, `E₂^{i,j}` vanishes outside
`0 ≤ i ≤ h`, `0 ≤ j ≤ n`, `E` has pure `ZMod (p - 1)`-weight `i + 2j` at `(i, j)` from page
`r₁ ≤ 3` onwards, and `min (n + 1) h ≤ p`, then `E` collapses at `E₃` (`IsCollapsedFrom 3`). -/
theorem isCollapsedFrom_three_of_zmodWeight {r₀ : ℤ} (p h n : ℕ) (hp : 2 < p)
    (hp_min : min (n + 1) h ≤ p)
    (E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀) (hr₀ : r₀ ≤ 2)
    (hBox : ∀ i j : ℤ, ¬ (0 ≤ i ∧ i ≤ h ∧ 0 ≤ j ∧ j ≤ n) →
      IsZero ((E.page 2 hr₀).X (i, j)))
    (W : ∀ (r : ℤ) (hr : r₀ ≤ r) (pq : ℤ × ℤ), ZMod (p - 1) → Submodule R ((E.page r hr).X pq))
    [SpectralSequence.IsWeightGraded E W] {r₁ : ℤ} (hr₀₁ : r₀ ≤ r₁) (hr₁ : r₁ ≤ 3)
    (hpure : ∀ i j : ℤ, IsPureWeight (W r₁ hr₀₁ (i, j)) ((i + 2 * j : ℤ) : ZMod (p - 1))) :
    E.IsCollapsedFrom 3 (hr₀₁.trans hr₁) := by
  intro r hr pq pq'
  by_cases hrel : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel pq pq'
  · dsimp [ComplexShape.up'] at hrel
    have h1 : pq.1 + r = pq'.1 := congrArg (·.1) hrel
    have h2 : pq.2 + (1 - r) = pq'.2 := congrArg (·.2) hrel
    by_cases hpq : 0 ≤ pq.1 ∧ pq.1 ≤ h ∧ 0 ≤ pq.2 ∧ pq.2 ≤ n
    · by_cases hrp : r ≤ p
      · have hne : ((pq'.1 + 2 * pq'.2 : ℤ) : ZMod (p - 1)) ≠
            ((pq.1 + 2 * pq.2 : ℤ) : ZMod (p - 1)) :=
          zmod_cast_ne_of_lt_of_sub_lt hp (by omega) (by omega)
        exact SpectralSequence.page_d_eq_zero_of_isPureWeight E W (hr₀₁.trans (hr₁.trans hr))
          (SpectralSequence.isPureWeight_page_of_le E W hr₀₁ (hpure pq.1 pq.2) r (hr₁.trans hr))
          (SpectralSequence.isPureWeight_page_of_le E W hr₀₁ (hpure pq'.1 pq'.2) r (hr₁.trans hr))
          hne.symm
      · have hout : ¬ (0 ≤ pq'.1 ∧ pq'.1 ≤ h ∧ 0 ≤ pq'.2 ∧ pq'.2 ≤ n) := by
          rcases min_le_iff.mp hp_min with hmin | hmin <;> omega
        exact E.page_d_eq_zero_of_le hr₀ (Or.inr (hBox pq'.1 pq'.2 hout)) r (by lia)
    · exact E.page_d_eq_zero_of_le hr₀ (Or.inl (hBox pq.1 pq.2 hpq)) r (by lia)
  · exact (E.page r (hr₀₁.trans (hr₁.trans hr))).shape pq pq' hrel

/-- **Page survival under modular `ZMod (p - 1)`-weight `E₃`-degeneration**: every page `r ≥ 3`
is canonically isomorphic to page `3`. -/
noncomputable def pageXIsoThreeOfZModWeight {r₀ : ℤ} (p h n : ℕ) (hp : 2 < p)
    (hp_min : min (n + 1) h ≤ p)
    (E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀) (hr₀ : r₀ ≤ 2)
    (hBox : ∀ i j : ℤ, ¬ (0 ≤ i ∧ i ≤ h ∧ 0 ≤ j ∧ j ≤ n) →
      IsZero ((E.page 2 hr₀).X (i, j)))
    (W : ∀ (r : ℤ) (hr : r₀ ≤ r) (pq : ℤ × ℤ), ZMod (p - 1) → Submodule R ((E.page r hr).X pq))
    [SpectralSequence.IsWeightGraded E W] {r₁ : ℤ} (hr₀₁ : r₀ ≤ r₁) (hr₁ : r₁ ≤ 3)
    (hpure : ∀ i j : ℤ, IsPureWeight (W r₁ hr₀₁ (i, j)) ((i + 2 * j : ℤ) : ZMod (p - 1)))
    (pq : ℤ × ℤ) (r : ℤ) (hr : 3 ≤ r) :
    (E.page r (hr₀₁.trans (hr₁.trans hr))).X pq ≅ (E.page 3 (hr₀₁.trans hr₁)).X pq :=
  (isCollapsedFrom_three_of_zmodWeight p h n hp hp_min E hr₀ hBox W hr₀₁ hr₁ hpure).pageXIso pq
    r hr

/-! ### 5. Weighted spectral sequence comparison, surjectivity, and filtered abutments -/

/-- The modular weight-interval set in `ZMod (p - 1)` at bidegree `(i, j)`, consisting of residues
of integers `k` satisfying `i + 2j ≤ 2k` and `k ≤ i + 2j`. -/
def weightIntervalMod (p : ℕ) (i j : ℤ) : Set (ZMod (p - 1)) :=
  { w | ∃ k : ℤ, i + 2 * j ≤ 2 * k ∧ k ≤ i + 2 * j ∧ (k : ZMod (p - 1)) = w }

/-- Characterization of membership in `weightIntervalMod`. -/
@[simp, grind =]
theorem mem_weightIntervalMod_iff {p : ℕ} {i j : ℤ} {w : ZMod (p - 1)} :
    w ∈ weightIntervalMod p i j ↔
      ∃ k : ℤ, i + 2 * j ≤ 2 * k ∧ k ≤ i + 2 * j ∧ (k : ZMod (p - 1)) = w := Iff.rfl

/-- **Arithmetic interval bound**: for `2 < p`, `i ≤ h`, `j ≤ n`, `3 ≤ r ≤ j + 1`,
`h + 3 * n + 1 < 2 * p`, and `k : ℤ` with `i + 2j - r + 2 ≤ 2k` and `k ≤ i + 2j - r + 2`, we have
`k < i + 2j`, `(i + 2j) - k < p - 1`, and `(k : ZMod (p - 1)) ≠ (i + 2j : ZMod (p - 1))`. -/
theorem lt_and_sub_lt_of_weightInterval {p h n : ℕ} (hp : 2 < p)
    (hp_bound : h + 3 * n + 1 < 2 * p) {i j r k : ℤ} (hih : i ≤ h)
    (hjn : j ≤ n) (hr3 : 3 ≤ r) (hrj : r ≤ j + 1)
    (hk_lo : i + 2 * j - r + 2 ≤ 2 * k) (hk_hi : k ≤ i + 2 * j - r + 2) :
    k < i + 2 * j ∧ (i + 2 * j) - k < (p - 1 : ℤ) ∧
      (k : ZMod (p - 1)) ≠ ((i + 2 * j : ℤ) : ZMod (p - 1)) := by
  have hlt : k < i + 2 * j := by omega
  have hsub : (i + 2 * j) - k < (p - 1 : ℤ) := by omega
  exact ⟨hlt, hsub, zmod_cast_ne_of_lt_of_sub_lt hp hlt hsub⟩

/-- Under the hypotheses of `lt_and_sub_lt_of_weightInterval`, the top weight `i + 2j` is disjoint
from the target weight interval at `(i + r, j + 1 - r)`. -/
theorem notMem_weightIntervalMod_of_le {p h n : ℕ} (hp : 2 < p)
    (hp_bound : h + 3 * n + 1 < 2 * p) {i j r : ℤ} (hih : i ≤ h)
    (hjn : j ≤ n) (hr3 : 3 ≤ r) (hrj : r ≤ j + 1) :
    ((i + 2 * j : ℤ) : ZMod (p - 1)) ∉ weightIntervalMod p (i + r) (j + 1 - r) := by
  rintro ⟨k, hk_lo, hk_hi, hkeq⟩
  exact (lt_and_sub_lt_of_weightInterval hp hp_bound hih hjn hr3 hrj
    (by omega) (by omega)).2.2 hkeq

/-- **Vanishing of differentials on the top weight `i + 2j`**: for `0 ≤ i ≤ h`, `0 ≤ j ≤ n`, and
every `r ≥ 3`, the page-`r` differential `d_r` of `EBar` vanishes on the weight-`(i + 2j)` summand
of `EBar_r^{i,j}`. -/
theorem d_eq_zero_on_topWeight {r₀ : ℤ} (p h n : ℕ) (hp : 2 < p)
    (hp_bound : h + 3 * n + 1 < 2 * p)
    (EBar : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀) (hr₀ : r₀ ≤ 2)
    (hFQBar : ∀ i j : ℤ, i < 0 ∨ j < 0 → IsZero ((EBar.page 2 hr₀).X (i, j)))
    (WBar : ∀ (r : ℤ) (hr : r₀ ≤ r) (pq : ℤ × ℤ), ZMod (p - 1) →
      Submodule R ((EBar.page r hr).X pq))
    [SpectralSequence.IsWeightGraded EBar WBar]
    (hWeights : ∀ i j : ℤ, 0 ≤ i → 0 ≤ j →
      HasWeightsIn (WBar 2 hr₀ (i, j)) (weightIntervalMod p i j))
    {i j r : ℤ} (hi0 : 0 ≤ i) (hih : i ≤ h) (hjn : j ≤ n) (hr3 : 3 ≤ r)
    (pq' : ℤ × ℤ) {x : (EBar.page r (hr₀.trans (by lia))).X (i, j)}
    (hx : x ∈ WBar r (hr₀.trans (by lia)) (i, j) ((i + 2 * j : ℤ) : ZMod (p - 1))) :
    ((EBar.page r (hr₀.trans (by lia))).d (i, j) pq').hom x = 0 := by
  by_cases hrel : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel (i, j) pq'
  · dsimp [ComplexShape.up'] at hrel
    have hpq' : pq' = (i + r, j + 1 - r) := by
      rw [← hrel]; exact _root_.Prod.ext rfl (by dsimp; ring)
    subst hpq'
    by_cases hrj : r ≤ j + 1
    · have hmem := SpectralSequence.IsWeightGraded.d_mem (E := EBar) (W := WBar)
        r (hr₀.trans (by lia)) (i, j) (i + r, j + 1 - r) ((i + 2 * j : ℤ) : ZMod (p - 1))
        ⟨x, hx, rfl⟩
      have hbot : WBar r (hr₀.trans (by lia)) (i + r, j + 1 - r)
          ((i + 2 * j : ℤ) : ZMod (p - 1)) = ⊥ :=
        SpectralSequence.hasWeightsIn_page_of_le EBar WBar hr₀
          (hWeights (i + r) (j + 1 - r) (by omega) (by omega)) r (by lia) _
          (notMem_weightIntervalMod_of_le hp hp_bound hih hjn hr3 hrj)
      rwa [hbot, Submodule.mem_bot] at hmem
    · have hzero : IsZero ((EBar.page r (hr₀.trans (by lia))).X (i + r, j + 1 - r)) :=
        EBar.isZero_page_X_of_le hr₀ (hFQBar (i + r) (j + 1 - r) (Or.inr (by omega))) r (by lia)
      have hd0 : (EBar.page r (hr₀.trans (by lia))).d (i, j) (i + r, j + 1 - r) = 0 :=
        hzero.eq_of_tgt _ _
      rw [hd0]; simp
  · rw [(EBar.page r (hr₀.trans (by lia))).shape (i, j) pq' hrel]; simp

section WeightComparison

variable {r₀ : ℤ} (p h n : ℕ) (hp : 2 < p) (hp_bound : h + 3 * n + 1 < 2 * p)
  (EBar E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀) (hr₀ : r₀ ≤ 2) (φ : EBar ⟶ E)
  (hFQBar : ∀ i j : ℤ, i < 0 ∨ j < 0 → IsZero ((EBar.page 2 hr₀).X (i, j)))
  (hBox : ∀ i j : ℤ, ¬ (0 ≤ i ∧ i ≤ h ∧ 0 ≤ j ∧ j ≤ n) → IsZero ((E.page 2 hr₀).X (i, j)))
  (WBar : ∀ (r : ℤ) (hr : r₀ ≤ r) (pq : ℤ × ℤ), ZMod (p - 1) →
    Submodule R ((EBar.page r hr).X pq))
  [SpectralSequence.IsWeightGraded EBar WBar]
  (hWeights : ∀ i j : ℤ, 0 ≤ i → 0 ≤ j →
    HasWeightsIn (WBar 2 hr₀ (i, j)) (weightIntervalMod p i j))
  (W : ∀ (r : ℤ) (hr : r₀ ≤ r) (pq : ℤ × ℤ), ZMod (p - 1) → Submodule R ((E.page r hr).X pq))
  [SpectralSequence.IsWeightPreserving φ WBar W]
  (hpureE : ∀ (r : ℤ) (hr : 3 ≤ r) (i j : ℤ),
    IsPureWeight (W r (hr₀.trans (by lia)) (i, j)) ((i + 2 * j : ℤ) : ZMod (p - 1)))
  (hφ3 : ∀ i j : ℤ, 0 ≤ i → i ≤ h → 0 ≤ j → j ≤ n →
    Function.Bijective (((φ.hom 3 (hr₀.trans (by lia))).f (i, j)).hom.comp
      (WBar 3 (hr₀.trans (by lia)) (i, j) ((i + 2 * j : ℤ) : ZMod (p - 1))).subtype))

include hp hp_bound hr₀ hFQBar hBox hWeights hpureE hφ3 in
/-- **Inductive top-weight comparison**: under the weighted comparison hypotheses, for every
`r ≥ 3` and every `(i, j)` in `[0, h] × [0, n]`, `φ_r` maps the weight-`(i + 2j)` summand of
`EBar_r^{i,j}` bijectively onto `E_r^{i,j}`. -/
theorem bijective_on_topWeight_of_le {r : ℤ} (hr3 : 3 ≤ r) :
    ∀ i j : ℤ, 0 ≤ i → i ≤ h → 0 ≤ j → j ≤ n →
      Function.Bijective (((φ.hom r (hr₀.trans (by lia))).f (i, j)).hom.comp
        (WBar r (hr₀.trans (by lia)) (i, j) ((i + 2 * j : ℤ) : ZMod (p - 1))).subtype) := by
  induction r, hr3 using Int.leInduction with
  | base => exact hφ3
  | succ r hr ih =>
    let hr_le : r₀ ≤ r := hr₀.trans (by lia)
    let hr_le1 : r₀ ≤ r + 1 := hr₀.trans (by lia)
    have hdE : ∀ pq pq' : ℤ × ℤ, (E.page r hr_le).d pq pq' = 0 := by
      intro pq pq'
      by_cases hpq : 0 ≤ pq.1 ∧ pq.1 ≤ h ∧ 0 ≤ pq.2 ∧ pq.2 ≤ n
      · refine ModuleCat.hom_ext <| LinearMap.ext fun y ↦ ?_
        obtain ⟨x, hx⟩ := (ih pq.1 pq.2 hpq.1 hpq.2.1 hpq.2.2.1 hpq.2.2.2).2 y
        have hdBar := d_eq_zero_on_topWeight p h n hp hp_bound EBar hr₀ hFQBar WBar hWeights
          hpq.1 hpq.2.1 hpq.2.2.2 hr pq' x.2
        change ((E.page r hr_le).d pq pq').hom y = 0
        have hx' : ((φ.hom r hr_le).f pq).hom x.1 = y := hx
        rw [← hx']
        have hcomm := HomologicalComplex.Hom.comm_apply (φ.hom r hr_le) pq pq' x.1
        change ((E.page r hr_le).d pq pq').hom (((φ.hom r hr_le).f pq).hom x.1) =
          ((φ.hom r hr_le).f pq').hom (((EBar.page r hr_le).d pq pq').hom x.1) at hcomm
        rw [hcomm, hdBar, map_zero]
      · exact (E.isZero_page_X_of_le hr₀ (hBox pq.1 pq.2 hpq) r (by lia)).eq_of_src _ _
    intro i j hi0 hih hj0 hjn
    let w₀ : ZMod (p - 1) := ((i + 2 * j : ℤ) : ZMod (p - 1))
    let KBar := EBar.page r hr_le
    let KE := E.page r hr_le
    have h_out : ∀ x : KBar.X (i, j), x ∈ WBar r hr_le (i, j) w₀ →
        (KBar.d (i, j) ((ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).next (i, j))).hom x = 0 :=
      fun _ hx ↦ d_eq_zero_on_topWeight p h n hp hp_bound EBar hr₀ hFQBar WBar hWeights
        hi0 hih hjn hr _ hx
    have h_in : ∀ y : KBar.X ((ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (i, j)),
        y ∈ WBar r hr_le ((ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (i, j)) w₀ →
        (KBar.d ((ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (i, j)) (i, j)).hom y = 0 := by
      have hprev : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (i, j) = (i - r, j + r - 1) :=
        (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev_eq'
          (_root_.Prod.ext (by dsimp; lia) (by dsimp; lia))
      rw [hprev]
      intro y hy
      let a := i - r
      let b := j + r - 1
      by_cases hab0 : a < 0
      · have hzero : IsZero (KBar.X (a, b)) :=
          EBar.isZero_page_X_of_le hr₀ (hFQBar a b (Or.inl hab0)) r (by lia)
        have hd0 : KBar.d (a, b) (i, j) = 0 := hzero.eq_of_src _ _
        rw [hd0]; simp
      · have hφ_ab : ((φ.hom r hr_le).f (a, b)).hom y = 0 := by
          by_cases habBox : 0 ≤ a ∧ a ≤ h ∧ 0 ≤ b ∧ b ≤ n
          · have hne : w₀ ≠ ((a + 2 * b : ℤ) : ZMod (p - 1)) :=
              zmod_cast_ne_of_lt_of_sub_lt hp (by omega) (by omega)
            have hmem := SpectralSequence.IsWeightPreserving.map_le (φ := φ) (W₁ := WBar)
              (W₂ := W) r hr_le (a, b) w₀ ⟨y, hy, rfl⟩
            rwa [hpureE r hr a b w₀ hne, Submodule.mem_bot] at hmem
          · have hzero : IsZero (KE.X (a, b)) :=
              E.isZero_page_X_of_le hr₀ (hBox a b habBox) r (by lia)
            have hzmap : (φ.hom r hr_le).f (a, b) = 0 := hzero.eq_of_tgt _ _
            change ((φ.hom r hr_le).f (a, b)).hom y = 0
            rw [hzmap]; simp
        have hcomm := HomologicalComplex.Hom.comm_apply (φ.hom r hr_le) (a, b) (i, j) y
        rw [hφ_ab, map_zero] at hcomm
        have hd_mem := SpectralSequence.IsWeightGraded.d_mem (E := EBar) (W := WBar)
          r hr_le (a, b) (i, j) w₀ ⟨y, hy, rfl⟩
        exact congrArg Subtype.val ((ih i j hi0 hih hj0 hjn).1
          (a₁ := ⟨(KBar.d (a, b) (i, j)).hom y, hd_mem⟩) (a₂ := 0)
          (by change ((φ.hom r hr_le).f (i, j)).hom ((KBar.d (a, b) (i, j)).hom y) =
                ((φ.hom r hr_le).f (i, j)).hom 0
              rw [map_zero]; exact hcomm.symm))
    let eHBar := HomologicalComplex.homologyWeightEquiv KBar (WBar r hr_le) h_out h_in
    let eIsoBar :
        HomologicalComplex.homologyWeight KBar (WBar r hr_le) (i, j) w₀ ≃ₗ[R]
          WBar (r + 1) hr_le1 (i, j) w₀ :=
      ((HomologicalComplex.homologyWeight KBar (WBar r hr_le) (i, j)
          w₀).equivMapOfInjective
        (EBar.iso r (r + 1) (i, j) rfl hr_le).hom.hom
        ((ModuleCat.mono_iff_injective _).mp inferInstance)).trans
      (LinearEquiv.ofEq _ _ (SpectralSequence.IsWeightGraded.iso_map (E := EBar) (W := WBar)
        r (r + 1) rfl hr_le (i, j) w₀))
    let eStepBar := eHBar.trans eIsoBar
    let eStepE : KE.X (i, j) ≅ (E.page (r + 1) hr_le1).X (i, j) :=
      (KE.iCyclesIso (i, j) _ rfl (hdE _ _)).symm ≪≫
        KE.isoHomologyπ _ (i, j) rfl (hdE _ _) ≪≫
        E.iso r (r + 1) (i, j) rfl hr_le
    let ePhiR : WBar r hr_le (i, j) w₀ ≃ₗ[R] KE.X (i, j) :=
      LinearEquiv.ofBijective _ (ih i j hi0 hih hj0 hjn)
    have hcomp : ∀ y : WBar (r + 1) hr_le1 (i, j) w₀,
        ((φ.hom (r + 1) hr_le1).f (i, j)).hom y.1 =
          eStepE.hom.hom (ePhiR (eStepBar.symm y)) := by
      intro y
      let x := eStepBar.symm y
      have hy : y = eStepBar x := (eStepBar.apply_symm_apply y).symm
      rw [hy]
      have hx_cyc : (KBar.d (i, j) ((ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).next (i, j))).hom x.1 =
          0 := h_out x.1 x.2
      let zBar := KBar.moduleCatCyclesMk x.1 _ rfl hx_cyc
      have hzBar_i : (KBar.iCycles (i, j)).hom zBar = x.1 := by
        dsimp [zBar]; rw [KBar.iCycles_moduleCatCyclesMk]
      have hx_bar : (eStepBar x).1 =
          (EBar.iso r (r + 1) (i, j) rfl hr_le).hom.hom
            ((KBar.homologyπ (i, j)).hom zBar) := rfl
      rw [hx_bar]
      have hcomm := congrArg (fun f : (EBar.page r hr_le).homology (i, j) ⟶
          (E.page (r + 1) hr_le1).X (i, j) ↦ f.hom ((KBar.homologyπ (i, j)).hom zBar))
        (φ.comm r (r + 1) (i, j) rfl hr_le)
      simp only [ModuleCat.comp_apply] at hcomm
      rw [← hcomm, KBar.moduleCat_homologyMap_homologyπ]
      have hcyc_map : (KE.iCyclesIso (i, j) _ rfl (hdE _ _)).inv.hom (ePhiR x) =
          (HomologicalComplex.cyclesMap (φ.hom r hr_le) (i, j)).hom zBar := by
        apply KE.moduleCat_iCycles_injective (i, j)
        have hi : (KE.iCycles (i, j)).hom ((KE.iCyclesIso (i, j) _ rfl (hdE _ _)).inv.hom
            (ePhiR x)) = ePhiR x := by
          change ((KE.iCyclesIso (i, j) _ rfl (hdE _ _)).inv ≫
            (KE.iCyclesIso (i, j) _ rfl (hdE _ _)).hom).hom (ePhiR x) = ePhiR x
          simp
        have hcm := KBar.moduleCat_iCycles_cyclesMap_apply (i, j) (φ.hom r hr_le) zBar
        exact hi.trans (by rw [hcm, hzBar_i]; rfl)
      have hrhs : eStepE.hom.hom (ePhiR (eStepBar.symm (eStepBar x))) =
          (E.iso r (r + 1) (i, j) rfl hr_le).hom.hom
            ((KE.homologyπ (i, j)).hom ((KE.iCyclesIso (i, j) _ rfl (hdE _ _)).inv.hom
              (ePhiR x))) := by
        dsimp [eStepE]
        rw [eStepBar.symm_apply_apply, HomologicalComplex.isoHomologyπ_hom]
      rw [hrhs, hcyc_map]
    rw [show ⇑(((φ.hom (r + 1) hr_le1).f (i, j)).hom.comp
        (WBar (r + 1) hr_le1 (i, j) w₀).subtype) =
        fun y ↦ eStepE.hom.hom (ePhiR (eStepBar.symm y)) from funext hcomp]
    have : IsIso eStepE.hom := inferInstance
    exact Function.Bijective.comp
      ⟨(ModuleCat.mono_iff_injective _).mp inferInstance,
        (ModuleCat.epi_iff_surjective _).mp inferInstance⟩
      (ePhiR.bijective.comp eStepBar.symm.bijective)

include hp hp_bound hr₀ hFQBar hBox hWeights hpureE hφ3 in
/-- **Weighted spectral sequence surjectivity**: under the hypotheses of
`bijective_on_topWeight_of_le`, `(φ.hom r _).f pq` is an epimorphism (surjective) for all
`r ≥ 3` and all `pq : ℤ × ℤ`. -/
theorem epi_hom_f_of_weightComparison {r : ℤ} (hr3 : 3 ≤ r) (pq : ℤ × ℤ) :
    Epi ((φ.hom r (hr₀.trans (by lia))).f pq) := by
  rw [ModuleCat.epi_iff_surjective]
  by_cases hpq : 0 ≤ pq.1 ∧ pq.1 ≤ h ∧ 0 ≤ pq.2 ∧ pq.2 ≤ n
  · intro y
    obtain ⟨x, hx⟩ := (bijective_on_topWeight_of_le p h n hp hp_bound EBar E hr₀ φ hFQBar hBox
      WBar hWeights W hpureE hφ3 hr3 pq.1 pq.2 hpq.1 hpq.2.1 hpq.2.2.1 hpq.2.2.2).2 y
    exact ⟨x.1, hx⟩
  · intro y
    have hzero : IsZero ((E.page r (hr₀.trans (by lia))).X pq) :=
      E.isZero_page_X_of_le hr₀ (hBox pq.1 pq.2 hpq) r (by lia)
    refine ⟨0, ?_⟩
    rw [map_zero]
    have hid : 𝟙 ((E.page r (hr₀.trans (by lia))).X pq) = 0 := hzero.eq_of_src _ _
    exact (congrArg (fun f : (E.page r (hr₀.trans (by lia))).X pq ⟶ _ ↦ f.hom y) hid).symm

include hp hp_bound hr₀ hFQBar hBox hWeights hpureE hφ3 in
/-- **Target `E₃`-collapse under weighted comparison**: under the hypotheses of
`bijective_on_topWeight_of_le`, the target spectral sequence `E` collapses from page `3`. -/
theorem isCollapsedFrom_three_of_weightComparison :
    E.IsCollapsedFrom 3 (hr₀.trans (by lia)) := by
  intro r hr pq pq'
  have hbij := bijective_on_topWeight_of_le p h n hp hp_bound EBar E hr₀ φ hFQBar hBox WBar
    hWeights W hpureE hφ3 hr
  by_cases hpq : 0 ≤ pq.1 ∧ pq.1 ≤ h ∧ 0 ≤ pq.2 ∧ pq.2 ≤ n
  · refine ModuleCat.hom_ext <| LinearMap.ext fun y ↦ ?_
    obtain ⟨x, hx⟩ := (hbij pq.1 pq.2 hpq.1 hpq.2.1 hpq.2.2.1 hpq.2.2.2).2 y
    have hdBar := d_eq_zero_on_topWeight p h n hp hp_bound EBar hr₀ hFQBar WBar hWeights
      hpq.1 hpq.2.1 hpq.2.2.2 hr pq' x.2
    change ((E.page r (hr₀.trans (by lia))).d pq pq').hom y = 0
    have hx' : ((φ.hom r (hr₀.trans (by lia))).f pq).hom x.1 = y := hx
    rw [← hx']
    have hcomm := HomologicalComplex.Hom.comm_apply (φ.hom r (hr₀.trans (by lia))) pq pq' x.1
    change ((E.page r (hr₀.trans (by lia))).d pq pq').hom
        (((φ.hom r (hr₀.trans (by lia))).f pq).hom x.1) =
      ((φ.hom r (hr₀.trans (by lia))).f pq').hom
        (((EBar.page r (hr₀.trans (by lia))).d pq pq').hom x.1) at hcomm
    rw [hcomm, hdBar, map_zero]
  · exact (E.isZero_page_X_of_le hr₀ (hBox pq.1 pq.2 hpq) r (by lia)).eq_of_src _ _

include hp hp_bound hr₀ hFQBar hBox hWeights hpureE hφ3 in
/-- **Stabilization (`E_∞`) surjectivity**: in a first-quadrant spectral sequence, `(p', q')`
stabilizes for `r ≥ max 3 (max (p' + 1) (q' + 2))`, and `φ_r` remains surjective on every
stabilized page. -/
theorem epi_stabilized_of_weightComparison {p' q' r : ℤ}
    (hr : max 3 (max (p' + 1) (q' + 2)) ≤ r) :
    Nonempty ((EBar.page r (hr₀.trans (by lia))).X (p', q') ≅
      (EBar.page (max 3 (max (p' + 1) (q' + 2))) (hr₀.trans (by lia))).X (p', q')) ∧
      Epi ((φ.hom r (hr₀.trans (by lia))).f (p', q')) := by
  have hr3 : 3 ≤ r := le_trans (le_max_left _ _) hr
  refine ⟨⟨?_⟩, epi_hom_f_of_weightComparison p h n hp hp_bound EBar E hr₀ φ hFQBar hBox
    WBar hWeights W hpureE hφ3 hr3 (p', q')⟩
  refine EBar.pageXIsoOfLEOfIsZero (r := max 3 (max (p' + 1) (q' + 2))) (hr₀.trans (by lia))
    (pq := (p', q')) ?_ r hr
  intro s hs pq'' hrel
  rcases hrel with hrel | hrel <;> dsimp [ComplexShape.up'] at hrel
  · have h2 : q' + (1 - s) = pq''.2 := congrArg (·.2) hrel
    exact EBar.isZero_page_X_of_le hr₀ (hFQBar pq''.1 pq''.2 (Or.inr (by omega))) _ (by lia)
  · have h1 : pq''.1 + s = p' := congrArg (·.1) hrel
    exact EBar.isZero_page_X_of_le hr₀ (hFQBar pq''.1 pq''.2 (Or.inl (by omega))) _ (by lia)

end WeightComparison

end CohomologicalSpectralSequence

namespace ModuleCat

variable {R : Type u} [Ring R]

/-- The `q`-th graded piece `F q / F (q + 1)` of a decreasing filtration `F`. -/
abbrev gradedPiece {M : Type*} [AddCommGroup M] [Module R M]
    (F : ℤ → Submodule R M) (q : ℤ) : Type _ :=
  F q ⧸ (F (q + 1)).comap (F q).subtype

/-- The linear map on `q`-th graded pieces induced by a filtration-preserving linear map. -/
def gradedMap {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (ψ : M →ₗ[R] N) (F : ℤ → Submodule R M) (G : ℤ → Submodule R N)
    (hψ : ∀ q : ℤ, (F q).map ψ ≤ G q) (q : ℤ) :
    gradedPiece F q →ₗ[R] gradedPiece G q :=
  Submodule.mapQ ((F (q + 1)).comap (F q).subtype) ((G (q + 1)).comap (G q).subtype)
    (ψ.restrict fun _ hx ↦ hψ q ⟨_, hx, rfl⟩)
    (fun ⟨x, hx⟩ hxq ↦ by rw [Submodule.mem_comap] at hxq ⊢; exact hψ (q + 1) ⟨x, hxq, rfl⟩)

@[simp]
theorem gradedMap_mk {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (ψ : M →ₗ[R] N) (F : ℤ → Submodule R M) (G : ℤ → Submodule R N)
    (hψ : ∀ q : ℤ, (F q).map ψ ≤ G q) (q : ℤ) (x : F q) :
    gradedMap ψ F G hψ q (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨ψ x.1, hψ q ⟨x.1, x.2, rfl⟩⟩ :=
  rfl

/-- **Graded surjectivity implies abutment surjectivity**: let `ψ : HBar ⟶ H` be a morphism in
`ModuleCat R` preserving finite decreasing filtrations `FBar` and `F` (`F a = ⊤`, `F b = ⊥` with
`a ≤ b`). If for every `a ≤ q < b` the induced map on the `q`-th graded piece
`gradedMap ψ.hom FBar F hψ q` is surjective, then `ψ` is an epimorphism (surjective). -/
theorem epi_of_graded_epi {HBar H : ModuleCat.{v} R} (ψ : HBar ⟶ H)
    (FBar : ℤ → Submodule R HBar) (F : ℤ → Submodule R H) (hFBar : Antitone FBar)
    {a b : ℤ} (hab : a ≤ b) (hFb : F b = ⊥) (hFa : F a = ⊤)
    (hψ : ∀ q : ℤ, (FBar q).map ψ.hom ≤ F q)
    (hgr : ∀ q : ℤ, a ≤ q → q < b → Function.Surjective (gradedMap ψ.hom FBar F hψ q)) :
    Epi ψ := by
  rw [ModuleCat.epi_iff_surjective]
  have hstage : ∀ q : ℤ, q ≤ b → a ≤ q → ∀ y ∈ F q, ∃ x ∈ FBar q, ψ.hom x = y := by
    intro q hqb
    induction q, hqb using Int.leInductionDown with
    | base =>
      intro _ y hy; rw [hFb, Submodule.mem_bot] at hy; subst hy
      exact ⟨0, Submodule.zero_mem _, map_zero _⟩
    | pred q hqb ih =>
      intro hqa y hy
      obtain ⟨qbar, hqbar⟩ := hgr (q - 1) (by lia) (by lia) (Submodule.Quotient.mk ⟨y, hy⟩)
      obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective _ qbar
      rw [gradedMap_mk, Submodule.Quotient.eq, Submodule.mem_comap] at hqbar
      have hdiff : ψ.hom x₁.1 - y ∈ F q := by
        simpa [sub_add_cancel] using hqbar
      obtain ⟨x₂, hx₂, hx₂eq⟩ := ih (by lia) (ψ.hom x₁.1 - y) hdiff
      refine ⟨x₁.1 - x₂, Submodule.sub_mem _ x₁.2 (hFBar (Int.sub_le_self q zero_le_one) hx₂), ?_⟩
      rw [map_sub, hx₂eq, sub_sub_cancel]
  intro y
  obtain ⟨x, _, hx⟩ := hstage a hab le_rfl y (hFa.symm ▸ Submodule.mem_top)
  exact ⟨x, hx⟩

end ModuleCat

namespace CohomologicalSpectralSequence

variable {R : Type u} [Ring R]

/-- **Abutment surjectivity from weighted spectral sequence comparison**: if `ψ : HBar ⟶ H`
preserves finite decreasing filtrations `FBar, F` whose graded pieces receive compatible
epimorphisms from a stabilized page `r ≥ 3` of `φ : EBar ⟶ E`, then `ψ` is an epimorphism. -/
theorem epi_abutment_of_weightComparison {r₀ : ℤ} (p h n : ℕ) (hp : 2 < p)
    (hp_bound : h + 3 * n + 1 < 2 * p)
    (EBar E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀) (hr₀ : r₀ ≤ 2) (φ : EBar ⟶ E)
    (hFQBar : ∀ i j : ℤ, i < 0 ∨ j < 0 → IsZero ((EBar.page 2 hr₀).X (i, j)))
    (hBox : ∀ i j : ℤ, ¬ (0 ≤ i ∧ i ≤ h ∧ 0 ≤ j ∧ j ≤ n) →
      IsZero ((E.page 2 hr₀).X (i, j)))
    (WBar : ∀ (r : ℤ) (hr : r₀ ≤ r) (pq : ℤ × ℤ), ZMod (p - 1) →
      Submodule R ((EBar.page r hr).X pq))
    [SpectralSequence.IsWeightGraded EBar WBar]
    (hWeights : ∀ i j : ℤ, 0 ≤ i → 0 ≤ j →
      HasWeightsIn (WBar 2 hr₀ (i, j)) (weightIntervalMod p i j))
    (W : ∀ (r : ℤ) (hr : r₀ ≤ r) (pq : ℤ × ℤ), ZMod (p - 1) → Submodule R ((E.page r hr).X pq))
    [SpectralSequence.IsWeightPreserving φ WBar W]
    (hpureE : ∀ (r : ℤ) (hr : 3 ≤ r) (i j : ℤ),
      IsPureWeight (W r (hr₀.trans (by lia)) (i, j)) ((i + 2 * j : ℤ) : ZMod (p - 1)))
    (hφ3 : ∀ i j : ℤ, 0 ≤ i → i ≤ h → 0 ≤ j → j ≤ n →
      Function.Bijective (((φ.hom 3 (hr₀.trans (by lia))).f (i, j)).hom.comp
        (WBar 3 (hr₀.trans (by lia)) (i, j) ((i + 2 * j : ℤ) : ZMod (p - 1))).subtype))
    {HBar H : ModuleCat.{v} R} (ψ : HBar ⟶ H)
    (FBar : ℤ → Submodule R HBar) (F : ℤ → Submodule R H) (hFBar : Antitone FBar)
    {a b : ℤ} (hab : a ≤ b) (hFb : F b = ⊥) (hFa : F a = ⊤)
    (hψ : ∀ q : ℤ, (FBar q).map ψ.hom ≤ F q) (m r : ℤ) (hr3 : 3 ≤ r)
    (eBar : ∀ q : ℤ, a ≤ q → q < b →
      ((EBar.page r (hr₀.trans (by lia))).X (q, m - q) ⟶
        ModuleCat.of R (ModuleCat.gradedPiece FBar q)))
    (e : ∀ q : ℤ, a ≤ q → q < b →
      ((E.page r (hr₀.trans (by lia))).X (q, m - q) ⟶
        ModuleCat.of R (ModuleCat.gradedPiece F q)))
    (he : ∀ q (hqa : a ≤ q) (hqb : q < b), Epi (e q hqa hqb))
    (hcomm : ∀ q (hqa : a ≤ q) (hqb : q < b),
      (φ.hom r (hr₀.trans (by lia))).f (q, m - q) ≫ e q hqa hqb =
        eBar q hqa hqb ≫ ModuleCat.ofHom (ModuleCat.gradedMap ψ.hom FBar F hψ q)) :
    Epi ψ := by
  refine ModuleCat.epi_of_graded_epi ψ FBar F hFBar hab hFb hFa hψ fun q hqa hqb ↦ ?_
  have : Epi ((φ.hom r (hr₀.trans (by lia))).f (q, m - q)) := epi_hom_f_of_weightComparison
    p h n hp hp_bound EBar E hr₀ φ hFQBar hBox WBar hWeights W hpureE hφ3 hr3 (q, m - q)
  have : Epi (e q hqa hqb) := he q hqa hqb
  have : Epi (eBar q hqa hqb ≫ ModuleCat.ofHom (ModuleCat.gradedMap ψ.hom FBar F hψ q)) := by
    rw [← hcomm q hqa hqb]; exact epi_comp _ _
  exact (ModuleCat.epi_iff_surjective _).mp
    (epi_of_epi (eBar q hqa hqb) (ModuleCat.ofHom (ModuleCat.gradedMap ψ.hom FBar F hψ q)))

end CohomologicalSpectralSequence

/-! ### 6. Characteristic-`p` `(ZMod p)ˣ`-eigenspace weight decomposition -/

namespace ModuleCat

section UnitWeight

variable (p : ℕ) [Fact p.Prime] (M : Type v) [AddCommGroup M] [Module (ZMod p) M]

/-- The weight-`w` eigenspace (`w : ZMod (p - 1)`) of a `(ZMod p)`-linear representation
`ρ : (ZMod p)ˣ →* Module.End (ZMod p) M`, consisting of vectors on which `u : (ZMod p)ˣ` acts as
scalar multiplication by `(u : ZMod p) ^ w.val`. -/
def unitWeightSubmodule (ρ : (ZMod p)ˣ →* Module.End (ZMod p) M)
    (w : ZMod (p - 1)) : Submodule (ZMod p) M where
  carrier := { m : M | ∀ u : (ZMod p)ˣ, ρ u m = ((u : ZMod p) ^ w.val) • m }
  zero_mem' u := by simp
  add_mem' ha hb u := by simp [map_add, smul_add, ha u, hb u]
  smul_mem' c x hx u := by rw [map_smul, hx u, smul_comm c ((u : ZMod p) ^ w.val) x]

/-- Characterization of membership in `unitWeightSubmodule`. -/
@[simp, grind =]
theorem mem_unitWeightSubmodule_iff (ρ : (ZMod p)ˣ →* Module.End (ZMod p) M)
    {w : ZMod (p - 1)} {m : M} :
    m ∈ unitWeightSubmodule p M ρ w ↔ ∀ u : (ZMod p)ˣ, ρ u m = ((u : ZMod p) ^ w.val) • m :=
  Iff.rfl

private theorem card_units_zmod_prime :
    ((Fintype.card (ZMod p)ˣ : ℕ) : ZMod p) = -1 := by
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
  rw [hcard, Nat.cast_sub (Nat.Prime.one_le Fact.out), ZMod.natCast_self, Nat.cast_one, zero_sub]

private theorem units_sum_pow_eq_zero_of_ne {w w' : ZMod (p - 1)} (hne : w ≠ w') :
    ∑ u : (ZMod p)ˣ, ((u : ZMod p)⁻¹ ^ w.val * (u : ZMod p) ^ w'.val) = 0 := by
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.Prime.one_lt Fact.out)⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hgne : g ^ w.val ≠ g ^ w'.val := by
    intro hpow
    have hdvd : (orderOf g : ℤ) ∣ (w.val : ℤ) - (w'.val : ℤ) := by
      have : g ^ ((w.val : ℤ) - (w'.val : ℤ)) = 1 := by
        rw [zpow_sub, zpow_natCast, zpow_natCast, hpow, mul_inv_cancel]
      exact orderOf_dvd_iff_zpow_eq_one.mpr this
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient, Nat.totient_prime Fact.out] at hdvd
    apply hne
    rw [← ZMod.natCast_zmod_val w, ← ZMod.natCast_zmod_val w']
    simpa using (ZMod.intCast_eq_intCast_iff_dvd_sub w.val w'.val (p - 1)).mpr
      (dvd_sub_comm.mp hdvd)
  have hcoeff : ((g : ZMod p)⁻¹ ^ w.val * (g : ZMod p) ^ w'.val) ≠ 1 := fun heq ↦ hgne <| by
    apply Units.ext; push_cast
    rw [inv_pow] at heq; exact (inv_mul_eq_one₀ (pow_ne_zero w.val (Units.ne_zero g))).mp heq
  set S : ZMod p := ∑ u : (ZMod p)ˣ, ((u : ZMod p)⁻¹ ^ w.val * (u : ZMod p) ^ w'.val)
  have hshift : ((g : ZMod p)⁻¹ ^ w.val * (g : ZMod p) ^ w'.val) * S = S := by
    rw [Finset.mul_sum]; refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun u ↦ ?_
    change _ * ((u : ZMod p)⁻¹ ^ w.val * (u : ZMod p) ^ w'.val) =
      ((g * u : (ZMod p)ˣ) : ZMod p)⁻¹ ^ w.val * ((g * u : (ZMod p)ˣ) : ZMod p) ^ w'.val
    simp only [Units.val_mul, mul_inv, mul_pow]; ring
  have hmul : (((g : ZMod p)⁻¹ ^ w.val * (g : ZMod p) ^ w'.val) - 1) * S = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hcoeff)

private theorem sum_fin_pow_eq_zero {u : (ZMod p)ˣ} (hu : u ≠ 1) :
    ∑ k : Fin (p - 1), (u : ZMod p)⁻¹ ^ (k : ℕ) = 0 := by
  let r : ZMod p := (u : ZMod p)⁻¹
  have hr1 : r ≠ 1 := fun h ↦ hu (Units.ext (by simpa [r] using inv_eq_one.mp h))
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ r ^ k) (p - 1)]
  have hpow : r ^ (p - 1) = 1 := by
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
    rw [← hcard]
    have h2 := congrArg (fun x : (ZMod p)ˣ ↦ (x : ZMod p))
      (pow_card_eq_one : (u⁻¹ ^ Fintype.card (ZMod p)ˣ : (ZMod p)ˣ) = 1)
    simpa only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_one] using h2
  have hgeom := geom_sum_mul r (p - 1); rw [hpow, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hr1)

/-- Every `(ZMod p)`-linear representation `ρ : (ZMod p)ˣ →* Module.End (ZMod p) M` decomposes as
an internal direct sum of its weight eigenspaces `unitWeightSubmodule p M ρ w`
(`w : ZMod (p - 1)`). -/
theorem isInternal_unitWeightSubmodule (ρ : (ZMod p)ˣ →* Module.End (ZMod p) M) :
    DirectSum.IsInternal (unitWeightSubmodule p M ρ) := by
  have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Nat.Prime.one_lt Fact.out)⟩
  let proj : ZMod (p - 1) → M →ₗ[ZMod p] M := fun w ↦
    { toFun := fun m ↦ - ∑ u : (ZMod p)ˣ, ((u : ZMod p)⁻¹ ^ w.val) • (ρ u m)
      map_add' := fun x y ↦ by simp only [map_add, smul_add, Finset.sum_add_distrib, neg_add]
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply]
        rw [smul_neg, Finset.smul_sum]; congr 1
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [map_smul, smul_comm ((u : ZMod p)⁻¹ ^ w.val) c (ρ u x), smul_smul, mul_comm c,
          ← smul_smul] }
  have hproj_mem : ∀ w m, proj w m ∈ unitWeightSubmodule p M ρ w := fun w m v ↦ by
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, map_neg, map_sum, map_smul, smul_neg,
      Finset.smul_sum, neg_inj]
    have hreindex : ∑ u : (ZMod p)ˣ, ((u : ZMod p)⁻¹ ^ w.val) • (ρ v (ρ u m)) =
        ∑ x : (ZMod p)ˣ, (((v⁻¹ * x : (ZMod p)ˣ) : ZMod p)⁻¹ ^ w.val) • (ρ x m) := by
      have hpush : ∀ u : (ZMod p)ˣ, ((u : ZMod p)⁻¹ ^ w.val) • (ρ v (ρ u m)) =
          ((u : ZMod p)⁻¹ ^ w.val) • (ρ (v * u) m) := fun u ↦ by
        rw [map_mul]; rfl
      simp_rw [hpush]
      exact Fintype.sum_equiv (Equiv.mulLeft v) _ _ fun u ↦ by
        change ((u : ZMod p)⁻¹ ^ w.val) • (ρ (v * u) m) =
          (((v⁻¹ * (v * u) : (ZMod p)ˣ) : ZMod p)⁻¹ ^ w.val) • (ρ (v * u) m)
        rw [inv_mul_cancel_left]
    rw [hreindex]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv_rev, inv_inv, mul_pow,
      mul_comm ((x : ZMod p)⁻¹ ^ w.val), smul_smul]
  have hproj_eig : ∀ w w' {x : M}, x ∈ unitWeightSubmodule p M ρ w' →
      proj w x = if w' = w then x else 0 := fun w w' x hx ↦ by
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk]
    have hterms : ∀ u : (ZMod p)ˣ, ((u : ZMod p)⁻¹ ^ w.val) • (ρ u x) =
        ((u : ZMod p)⁻¹ ^ w.val * (u : ZMod p) ^ w'.val) • x := fun u ↦ by rw [hx u, smul_smul]
    simp_rw [hterms, ← Finset.sum_smul]
    split_ifs with hww
    · rw [hww]
      have h1 : ∀ u : (ZMod p)ˣ, (u : ZMod p)⁻¹ ^ w.val * (u : ZMod p) ^ w.val = 1 := fun u ↦ by
        rw [← mul_pow, inv_mul_cancel₀ (Units.ne_zero u), one_pow]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [card_units_zmod_prime p, neg_smul, one_smul, neg_neg]
    · rw [units_sum_pow_eq_zero_of_ne p (Ne.symm hww), zero_smul, neg_zero]
  have hsum_proj : ∀ m : M, ∑ w : ZMod (p - 1), proj w m = m := fun m ↦ by
    simp only [proj, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_neg_distrib]; rw [Finset.sum_comm]
    have hsplit : ∀ u : (ZMod p)ˣ, ∑ w : ZMod (p - 1), ((u : ZMod p)⁻¹ ^ w.val) • (ρ u m) =
        if u = 1 then -(ρ u m) else 0 := fun u ↦ by
      rw [← Finset.sum_smul]; split_ifs with hu
      · subst hu
        simp only [Units.val_one, inv_one, one_pow, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, mul_one, ZMod.card, Nat.cast_sub (Nat.Prime.one_le Fact.out),
          ZMod.natCast_self, Nat.cast_one, zero_sub, neg_smul, one_smul]
      · have hsum : ∑ w : ZMod (p - 1), (u : ZMod p)⁻¹ ^ w.val =
            ∑ k : Fin (p - 1), (u : ZMod p)⁻¹ ^ (k : ℕ) :=
          Finset.sum_nbij (fun w ↦ ⟨w.val, ZMod.val_lt w⟩) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ ZMod.val_injective (p - 1) (congrArg Fin.val h))
            (fun k _ ↦ ⟨(k : ZMod (p - 1)), Finset.mem_univ _,
              Fin.ext (ZMod.val_natCast_of_lt k.isLt)⟩) (fun _ _ ↦ rfl)
        rw [hsum, sum_fin_pow_eq_zero p hu, zero_smul]
    simp_rw [hsplit]; simp
  refine DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _ |>.mpr ⟨?_, ?_⟩
  · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]; intro s x hx hsum w hw
    have h0 := congrArg (proj w) hsum; rw [map_sum, map_zero] at h0
    rw [Finset.sum_congr rfl fun w' hw' ↦ hproj_eig w w' (hx w' hw'), Finset.sum_ite_eq'] at h0
    simpa [hw] using h0
  · rw [eq_top_iff]; intro m _; rw [← hsum_proj m]
    exact Submodule.sum_mem _ fun w _ ↦ Submodule.mem_iSup_of_mem w (hproj_mem w m)

end UnitWeight

end ModuleCat

/-! ### 7. `[Nontrivial]` positive witnesses and sharpness counterexamples -/

namespace CohomologicalSpectralSequence

variable {R : Type u} [Ring R]

/-- Underlying objects for `twoTermSpike`. -/
noncomputable def spikeX (M : ModuleCat.{v} R) (r₁ : ℤ) (pq₁ : ℤ × ℤ) (r : ℤ) (pq : ℤ × ℤ) :
    ModuleCat.{v} R :=
  if r ≤ r₁ ∧ (pq = pq₁ ∨ pq = pq₁ + (r₁, 1 - r₁)) then M else 0

/-- Underlying differentials for `twoTermSpike`. -/
noncomputable def spikeD (M : ModuleCat.{v} R) (r₁ : ℤ) (pq₁ : ℤ × ℤ) (r : ℤ) (pq pq' : ℤ × ℤ) :
    spikeX M r₁ pq₁ r pq ⟶ spikeX M r₁ pq₁ r pq' :=
  if h : r = r₁ ∧ pq = pq₁ ∧ pq' = pq₁ + (r₁, 1 - r₁) then
    eqToHom (by simp [spikeX, h.1, h.2.1]) ≫ 𝟙 M ≫
      eqToHom (by simp [spikeX, h.1, h.2.2])
  else 0

/-- Page-`r` homological complex for `twoTermSpike`. -/
noncomputable def spikePage (M : ModuleCat.{v} R) (r₁ : ℤ) (pq₁ : ℤ × ℤ) (r : ℤ) :
    HomologicalComplex (ModuleCat.{v} R) (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) where
  X := spikeX M r₁ pq₁ r
  d := spikeD M r₁ pq₁ r
  shape pq pq' hrel := by
    dsimp [spikeD]; rw [dite_eq_right_of_eq_false (eq_false _)]
    rintro ⟨rfl, rfl, rfl⟩; exact hrel rfl
  d_comp_d' pq pq' pq'' _ _ := by
    by_cases h : r = r₁ ∧ pq = pq₁ ∧ pq' = pq₁ + (r₁, 1 - r₁)
    · have hne : pq' ≠ pq₁ := fun heq ↦ by
        have h1 : pq₁.1 + r₁ = pq₁.1 := congrArg (·.1) (h.2.2.symm.trans heq)
        have h2 : pq₁.2 + (1 - r₁) = pq₁.2 := congrArg (·.2) (h.2.2.symm.trans heq)
        omega
      rw [show spikeD M r₁ pq₁ r pq' pq'' = 0 from dite_eq_right fun ⟨_, hpq', _⟩ ↦ hne hpq',
        comp_zero]
    · rw [show spikeD M r₁ pq₁ r pq pq' = 0 from dite_eq_right h, zero_comp]

/-- Canonical two-term cohomological spectral sequence concentrated at `pq₁` and
`pq₁ + (r₁, 1 - r₁)` on pages `2 ≤ r ≤ r₁`, with differential `𝟙 M` on page `r₁` and zero
pages for `r > r₁`. -/
noncomputable def twoTermSpike (M : ModuleCat.{v} R) (r₁ : ℤ) (pq₁ : ℤ × ℤ) :
    CohomologicalSpectralSequence (ModuleCat.{v} R) 2 where
  page r _ := spikePage M r₁ pq₁ r
  iso r r' pq _ hr := by
    by_cases hr_lt : r < r₁
    · have hd0 : ∀ a b, (spikePage M r₁ pq₁ r).d a b = 0 := fun a b ↦
        dite_eq_right fun h ↦ hr_lt.ne h.1
      have heqX : (spikePage M r₁ pq₁ r).X pq = (spikePage M r₁ pq₁ r').X pq := by
        dsimp [spikePage, spikeX]; have hle : r ≤ r₁ ↔ r' ≤ r₁ := by omega;
        simp [hle]
      exact ((spikePage M r₁ pq₁ r).isoHomologyπ _ pq rfl (hd0 _ _)).symm ≪≫
        (spikePage M r₁ pq₁ r).iCyclesIso pq _ rfl (hd0 _ _) ≪≫ eqToIso heqX
    · by_cases hr_eq : r = r₁
      · subst r
        have hzero_next : IsZero ((spikePage M r₁ pq₁ r').X pq) := by
          dsimp [spikePage, spikeX]; rw [ite_eq_right (by omega)]; exact Limits.isZero_zero _
        have hzero_hom : IsZero ((spikePage M r₁ pq₁ r₁).homology pq) := by
          let K := spikePage M r₁ pq₁ r₁; let pq₂ := pq₁ + (r₁, 1 - r₁)
          have hiso : IsIso (K.d pq₁ pq₂) := by
            dsimp [K, spikePage, spikeD]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]; infer_instance
          by_cases h1 : pq = pq₁
          · subst pq
            have h0 : K.iCycles pq₁ = 0 := by
              rw [← cancel_mono (K.d pq₁ pq₂), K.iCycles_d, zero_comp]
            exact IsZero.of_epi (K.homologyπ pq₁) (IsZero.of_mono_eq_zero (K.iCycles pq₁) h0)
          · by_cases h2 : pq = pq₂
            · subst pq
              have h0 : K.pOpcycles pq₂ = 0 := by
                rw [← cancel_epi (K.d pq₁ pq₂), K.d_pOpcycles, comp_zero]
              exact IsZero.of_mono (K.homologyι pq₂) (IsZero.of_epi_eq_zero (K.pOpcycles pq₂) h0)
            · refine IsZero.of_epi (K.homologyπ pq) (IsZero.of_mono (K.iCycles pq) ?_)
              dsimp [K, spikePage, spikeX]; rw [ite_eq_right (by tauto)]; exact Limits.isZero_zero _
        exact hzero_hom.isoZero ≪≫ hzero_next.isoZero.symm
      · refine (IsZero.of_epi ((spikePage M r₁ pq₁ r).homologyπ pq)
            (IsZero.of_mono ((spikePage M r₁ pq₁ r).iCycles pq) ?_)).isoZero ≪≫
          (?_ : IsZero _).isoZero.symm
        · dsimp [spikePage, spikeX]; rw [ite_eq_right (by omega)]; exact Limits.isZero_zero _
        · dsimp [spikePage, spikeX]; rw [ite_eq_right (by omega)]; exact Limits.isZero_zero _

@[simp]
theorem twoTermSpike_page_X (M : ModuleCat.{v} R) (r₁ : ℤ) (pq₁ : ℤ × ℤ)
    (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ) :
    ((twoTermSpike M r₁ pq₁).page r hr).X pq =
      if r ≤ r₁ ∧ (pq = pq₁ ∨ pq = pq₁ + (r₁, 1 - r₁)) then M else 0 := rfl

theorem twoTermSpike_page_d_ne_zero (M : ModuleCat.{v} R) [Nontrivial M] (r₁ : ℤ)
    (hr₁ : 2 ≤ r₁) (pq₁ : ℤ × ℤ) :
    ((twoTermSpike M r₁ pq₁).page r₁ hr₁).d pq₁ (pq₁ + (r₁, 1 - r₁)) ≠ 0 := by
  intro h0; obtain ⟨m₁, m₂, hm⟩ := exists_pair_ne M
  have hcomp : eqToHom (by simp [spikeX] : M = spikeX M r₁ pq₁ r₁ pq₁) ≫
      spikeD M r₁ pq₁ r₁ pq₁ (pq₁ + (r₁, 1 - r₁)) ≫
      eqToHom (by simp [spikeX] : spikeX M r₁ pq₁ r₁ (pq₁ + (r₁, 1 - r₁)) = M) = 𝟙 M := by
    dsimp [spikeD]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]; simp
  have h0' : spikeD M r₁ pq₁ r₁ pq₁ (pq₁ + (r₁, 1 - r₁)) = 0 := h0
  have happ := congrArg (fun f : M ⟶ M ↦ f.hom (m₁ - m₂)) hcomp
  rw [h0'] at happ
  simp only [zero_comp, comp_zero, ModuleCat.hom_zero, LinearMap.zero_apply,
    ModuleCat.hom_id, LinearMap.id_apply] at happ
  exact hm (sub_eq_zero.mp happ.symm)

private noncomputable def pureWeightFamily {r₀ : ℤ} {Λ : Type*} [DecidableEq Λ]
    (E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀) (wfn : ℤ × ℤ → Λ)
    (r : ℤ) (hr : r₀ ≤ r) (pq : ℤ × ℤ) (w : Λ) : Submodule R ((E.page r hr).X pq) :=
  if w = wfn pq then ⊤ else ⊥

private lemma pureWeightFamily_isWeightGraded {r₀ : ℤ} {Λ : Type*} [DecidableEq Λ]
    (E : CohomologicalSpectralSequence (ModuleCat.{v} R) r₀) (wfn : ℤ × ℤ → Λ)
    (hd : ∀ r (hr : r₀ ≤ r) pq pq', (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel pq pq' →
      wfn pq = wfn pq' ∨ (E.page r hr).d pq pq' = 0) :
    SpectralSequence.IsWeightGraded E (pureWeightFamily E wfn) where
  isInternal r hr pq := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
    · rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
      intro s x hx hsum w hw
      have hterm : ∀ u ∈ s, u ≠ wfn pq → x u = 0 := fun u hu hne ↦ by
        have hmem := hx u hu; dsimp [pureWeightFamily] at hmem
        rwa [ite_eq_right hne, Submodule.mem_bot] at hmem
      by_cases hw0 : w = wfn pq
      · have hsum_single : ∑ u ∈ s, x u = x w := Finset.sum_eq_single w
          (fun u hu hne ↦ hterm u hu (fun h ↦ hne (h.trans hw0.symm)))
          (fun hnw ↦ absurd hw hnw)
        rw [← hsum_single, hsum]
      · exact hterm w hw hw0
    · exact le_antisymm le_top (le_iSup_of_le (wfn pq) (by simp [pureWeightFamily]))
  d_mem r hr pq pq' w := by
    by_cases hw : w = wfn pq
    · by_cases hrel : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).Rel pq pq'
      · rcases hd r hr pq pq' hrel with heq | hd0
        · simp [pureWeightFamily, hw, heq]
        · rw [hd0]; simp
      · rw [(E.page r hr).shape pq pq' hrel]; simp
    · simp [pureWeightFamily, hw]
  iso_map r r' hrr' hr pq w := by
    by_cases hw : w = wfn pq
    · have htop : HomologicalComplex.homologyWeight (E.page r hr)
          (pureWeightFamily E wfn r hr) pq w = ⊤ := eq_top_iff.mpr fun x _ ↦ by
        obtain ⟨z, rfl⟩ := ((ModuleCat.epi_iff_surjective _).mp
          (inferInstance : Epi ((E.page r hr).homologyπ pq))) x
        exact ⟨z, by simp [pureWeightFamily, hw], rfl⟩
      rw [htop, Submodule.map_top, LinearMap.range_eq_top.mpr
        ((ModuleCat.epi_iff_surjective _).mp inferInstance)]
      simp [pureWeightFamily, hw]
    · rw [HomologicalComplex.homologyWeight_eq_bot _ _ (by simp [pureWeightFamily, hw]),
        Submodule.map_bot]
      simp [pureWeightFamily, hw]

/-- **Positive `[Nontrivial]` `ℤ`-weighted `E₃`-collapse witness**: `intWeightedWitness` has
nontrivial `ℤ`-modules at `(0, 1)` and `(2, 0)` with nonzero `d₂` (so `¬ IsCollapsedFrom 2`), yet
carries pure `ℤ`-weight `i + 2j` and therefore collapses at `E₃`. -/
noncomputable def intWeightedWitness : CohomologicalSpectralSequence (ModuleCat.{0} ℤ) 2 :=
  twoTermSpike (ModuleCat.of ℤ ℤ) 2 (0, 1)

theorem intWeightedWitness_spec :
    Nontrivial ((intWeightedWitness.page 2 le_rfl).X (0, 1)) ∧
      ¬ intWeightedWitness.IsCollapsedFrom 2 le_rfl ∧
      intWeightedWitness.IsCollapsedFrom 3 (by lia) := by
  have hnt : Nontrivial ((intWeightedWitness.page 2 le_rfl).X (0, 1)) :=
    inferInstanceAs (Nontrivial ℤ)
  have hne : ¬ intWeightedWitness.IsCollapsedFrom 2 le_rfl := fun hcol ↦
    twoTermSpike_page_d_ne_zero (ModuleCat.of ℤ ℤ) 2 le_rfl (0, 1) (hcol 2 le_rfl (0, 1) (2, 0))
  let W := pureWeightFamily intWeightedWitness (fun pq ↦ pq.1 + 2 * pq.2)
  have : SpectralSequence.IsWeightGraded intWeightedWitness W :=
    pureWeightFamily_isWeightGraded intWeightedWitness _ fun r hr pq pq' hrel ↦ by
      by_cases hr2 : r = 2
      · subst r; dsimp [ComplexShape.up'] at hrel
        have h1 : pq.1 + 2 = pq'.1 := congrArg (·.1) hrel
        have h2 : pq.2 + (1 - 2) = pq'.2 := congrArg (·.2) hrel
        exact Or.inl (by omega)
      · exact Or.inr (dite_eq_right fun h ↦ hr2 h.1)
  exact ⟨hnt, hne, isCollapsedFrom_three_of_intWeight intWeightedWitness W le_rfl (by lia)
    fun i j w hw ↦ ite_eq_right (by simpa using hw)⟩

/-- **Sharpness counterexample at `p = 2`**: `modTwoSharpnessWitness` vanishes outside
`0 ≤ i ≤ 3`, `0 ≤ j ≤ 2`, carries pure `ZMod 1`-weight `i + 2j` preserved by all differentials
(since `2 - 3 ≡ 0 (mod 1)`), yet has a nonzero `d₃ : E₃^{0,2} ⟶ E₃^{3,0}`. -/
noncomputable def modTwoSharpnessWitness :
    CohomologicalSpectralSequence (ModuleCat.{0} (ZMod 2)) 2 :=
  twoTermSpike (ModuleCat.of (ZMod 2) (ZMod 2)) 3 (0, 2)

theorem modTwoSharpnessWitness_spec :
    Nontrivial ((modTwoSharpnessWitness.page 3 (by lia)).X (0, 2)) ∧
      (∀ i j : ℤ, ¬ (0 ≤ i ∧ i ≤ 3 ∧ 0 ≤ j ∧ j ≤ 2) →
        IsZero ((modTwoSharpnessWitness.page 2 le_rfl).X (i, j))) ∧
      (∃ W : ∀ (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ), ZMod 1 →
          Submodule (ZMod 2) ((modTwoSharpnessWitness.page r hr).X pq),
        SpectralSequence.IsWeightGraded modTwoSharpnessWitness W ∧
          ∀ i j : ℤ, IsPureWeight (W 2 le_rfl (i, j)) ((i + 2 * j : ℤ) : ZMod 1)) ∧
      ¬ modTwoSharpnessWitness.IsCollapsedFrom 3 (by lia) := by
  have hnt : Nontrivial ((modTwoSharpnessWitness.page 3 (by lia)).X (0, 2)) :=
    inferInstanceAs (Nontrivial (ZMod 2))
  have hbox : ∀ i j : ℤ, ¬ (0 ≤ i ∧ i ≤ 3 ∧ 0 ≤ j ∧ j ≤ 2) →
      IsZero ((modTwoSharpnessWitness.page 2 le_rfl).X (i, j)) := fun i j hij ↦ by
    dsimp [modTwoSharpnessWitness, twoTermSpike, spikePage, spikeX]
    have hnot : ¬ ((2 : ℤ) ≤ 3 ∧ ((i, j) = (0, 2) ∨ (i, j) = (3, 0))) := by
      rintro ⟨_, h1 | h2⟩ <;> [obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1;
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2] <;> omega
    rw [ite_eq_right hnot]; exact Limits.isZero_zero _
  let W := pureWeightFamily modTwoSharpnessWitness (fun pq ↦ ((pq.1 + 2 * pq.2 : ℤ) : ZMod 1))
  have hW : SpectralSequence.IsWeightGraded modTwoSharpnessWitness W :=
    pureWeightFamily_isWeightGraded modTwoSharpnessWitness _ fun _ _ _ _ _ ↦
      Or.inl (Subsingleton.elim _ _)
  have hpure : ∀ i j : ℤ, IsPureWeight (W 2 le_rfl (i, j)) ((i + 2 * j : ℤ) : ZMod 1) :=
    fun i j w hw ↦ ite_eq_right (by simpa using hw)
  exact ⟨hnt, hbox, ⟨W, hW, hpure⟩, fun hcol ↦ twoTermSpike_page_d_ne_zero
    (ModuleCat.of (ZMod 2) (ZMod 2)) 3 (by lia) (0, 2) (hcol 3 (by lia) (0, 2) (3, 0))⟩

/-- **Sharpness counterexample at `p = 3, h = 4, n = 3`**: `modThreeSharpnessWitness` has
`p = 3 > 2`, vanishes outside `0 ≤ i ≤ 4`, `0 ≤ j ≤ 3` (where `p < min (3 + 1) 4 = 4`),
carries a weight-graded `ZMod 2`-decomposition of pure weight `i + 2j` at `(i, j)`, yet has a
nonzero `d₄ : E₄^{0,3} ⟶ E₄^{4,0}`. -/
noncomputable def modThreeSharpnessWitness :
    CohomologicalSpectralSequence (ModuleCat.{0} (ZMod 3)) 2 :=
  twoTermSpike (ModuleCat.of (ZMod 3) (ZMod 3)) 4 (0, 3)

theorem modThreeSharpnessWitness_spec :
    Nontrivial ((modThreeSharpnessWitness.page 4 (by lia)).X (0, 3)) ∧
      (∀ i j : ℤ, ¬ (0 ≤ i ∧ i ≤ 4 ∧ 0 ≤ j ∧ j ≤ 3) →
        IsZero ((modThreeSharpnessWitness.page 2 le_rfl).X (i, j))) ∧
      (∃ W : ∀ (r : ℤ) (hr : 2 ≤ r) (pq : ℤ × ℤ), ZMod 2 →
          Submodule (ZMod 3) ((modThreeSharpnessWitness.page r hr).X pq),
        SpectralSequence.IsWeightGraded modThreeSharpnessWitness W ∧
          ∀ i j : ℤ, IsPureWeight (W 2 le_rfl (i, j)) ((i + 2 * j : ℤ) : ZMod 2)) ∧
      ¬ modThreeSharpnessWitness.IsCollapsedFrom 3 (by lia) := by
  have hnt : Nontrivial ((modThreeSharpnessWitness.page 4 (by lia)).X (0, 3)) :=
    inferInstanceAs (Nontrivial (ZMod 3))
  have hbox : ∀ i j : ℤ, ¬ (0 ≤ i ∧ i ≤ 4 ∧ 0 ≤ j ∧ j ≤ 3) →
      IsZero ((modThreeSharpnessWitness.page 2 le_rfl).X (i, j)) := fun i j hij ↦ by
    dsimp [modThreeSharpnessWitness, twoTermSpike, spikePage, spikeX]
    have hnot : ¬ ((2 : ℤ) ≤ 4 ∧ ((i, j) = (0, 3) ∨ (i, j) = (4, 0))) := by
      rintro ⟨_, h1 | h2⟩ <;> [obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1;
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2] <;> omega
    rw [ite_eq_right hnot]; exact Limits.isZero_zero _
  let W := pureWeightFamily modThreeSharpnessWitness (fun pq ↦ ((pq.1 + 2 * pq.2 : ℤ) : ZMod 2))
  have hW : SpectralSequence.IsWeightGraded modThreeSharpnessWitness W :=
    pureWeightFamily_isWeightGraded modThreeSharpnessWitness _ fun r hr pq pq' hrel ↦ by
      by_cases hr4 : r = 4
      · subst r; dsimp [ComplexShape.up'] at hrel
        have h1 : pq.1 + 4 = pq'.1 := congrArg (·.1) hrel
        have h2 : pq.2 + (1 - 4) = pq'.2 := congrArg (·.2) hrel
        left; show ((pq.1 + 2 * pq.2 : ℤ) : ZMod 2) = ((pq'.1 + 2 * pq'.2 : ℤ) : ZMod 2)
        rw [← sub_eq_zero, ← Int.cast_sub,
          show (pq.1 + 2 * pq.2) - (pq'.1 + 2 * pq'.2) = 2 by omega]; decide
      · exact Or.inr (dite_eq_right fun h ↦ hr4 h.1)
  have hpure : ∀ i j : ℤ, IsPureWeight (W 2 le_rfl (i, j)) ((i + 2 * j : ℤ) : ZMod 2) :=
    fun i j w hw ↦ ite_eq_right (by simpa using hw)
  exact ⟨hnt, hbox, ⟨W, hW, hpure⟩, fun hcol ↦ twoTermSpike_page_d_ne_zero
    (ModuleCat.of (ZMod 3) (ZMod 3)) 4 (by lia) (0, 3) (hcol 4 (by lia) (0, 3) (4, 0))⟩

/-- Page-`r` homological complex for `constantZeroDiffSS`. -/
noncomputable def zeroDiffPage (M : ModuleCat.{v} R) (pq₀ : ℤ × ℤ) (r : ℤ) :
    HomologicalComplex (ModuleCat.{v} R) (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) where
  X pq := if pq = pq₀ then M else 0; d _ _ := 0; shape _ _ _ := rfl

/-- All differentials on `zeroDiffPage` vanish. -/
@[simp] lemma zeroDiffPage_d (M : ModuleCat.{v} R) (pq₀ : ℤ × ℤ) (r : ℤ) (a b : ℤ × ℤ) :
    (zeroDiffPage M pq₀ r).d a b = 0 := rfl

/-- Underlying objects of `zeroDiffPage` are independent of the page index `r`. -/
lemma zeroDiffPage_X_eq (M : ModuleCat.{v} R) (pq₀ : ℤ × ℤ) (r r' : ℤ) (pq : ℤ × ℤ) :
    (zeroDiffPage M pq₀ r).X pq = (zeroDiffPage M pq₀ r').X pq := rfl

/-- Constant zero-differential spectral sequence concentrated at bidegree `pq₀`. -/
noncomputable def constantZeroDiffSS (M : ModuleCat.{v} R) (pq₀ : ℤ × ℤ) :
    CohomologicalSpectralSequence (ModuleCat.{v} R) 2 where
  page r _ := zeroDiffPage M pq₀ r
  iso r r' pq _ _ :=
    ((zeroDiffPage M pq₀ r).isoHomologyπ _ pq rfl (zeroDiffPage_d M pq₀ r _ _)).symm ≪≫
      (zeroDiffPage M pq₀ r).iCyclesIso pq _ rfl (zeroDiffPage_d M pq₀ r _ _) ≪≫
      eqToIso (zeroDiffPage_X_eq M pq₀ r r' pq)

/-- Page-`r` projection morphism for `weightComparisonWitness`. -/
noncomputable def witnessHom (r : ℤ) :
    zeroDiffPage (ModuleCat.of (ZMod 5) (ZMod 5 × ZMod 5)) (0, 2) r ⟶
      zeroDiffPage (ModuleCat.of (ZMod 5) (ZMod 5)) (0, 2) r where
  f pq := if h : pq = (0, 2) then eqToHom (by simp [zeroDiffPage, h]) ≫
      ModuleCat.ofHom (LinearMap.fst (ZMod 5) (ZMod 5) (ZMod 5)) ≫
      eqToHom (by simp [zeroDiffPage, h]) else 0
  comm' _ _ _ := by simp [zeroDiffPage]

private lemma witnessHom_comm (r : ℤ) :
    HomologicalComplex.homologyMap (witnessHom r) (0, 2) ≫
      (((zeroDiffPage (ModuleCat.of (ZMod 5) (ZMod 5)) (0, 2) r).isoHomologyπ _ (0, 2) rfl
          (zeroDiffPage_d _ _ _ _ _)).symm ≪≫
        (zeroDiffPage (ModuleCat.of (ZMod 5) (ZMod 5)) (0, 2) r).iCyclesIso (0, 2) _ rfl
          (zeroDiffPage_d _ _ _ _ _) ≪≫
        eqToIso (zeroDiffPage_X_eq _ (0, 2) r (r + 1) (0, 2))).hom =
    (((zeroDiffPage (ModuleCat.of (ZMod 5) (ZMod 5 × ZMod 5)) (0, 2) r).isoHomologyπ _ (0, 2) rfl
          (zeroDiffPage_d _ _ _ _ _)).symm ≪≫
        (zeroDiffPage (ModuleCat.of (ZMod 5) (ZMod 5 × ZMod 5)) (0, 2) r).iCyclesIso (0, 2) _ rfl
          (zeroDiffPage_d _ _ _ _ _) ≪≫
        eqToIso (zeroDiffPage_X_eq _ (0, 2) r (r + 1) (0, 2))).hom ≫
      (witnessHom (r + 1)).f (0, 2) := by
  let K₁ := zeroDiffPage (ModuleCat.of (ZMod 5) (ZMod 5 × ZMod 5)) (0, 2) r
  let K₂ := zeroDiffPage (ModuleCat.of (ZMod 5) (ZMod 5)) (0, 2) r
  rw [← cancel_epi (K₁.homologyπ (0, 2)), HomologicalComplex.homologyπ_naturality_assoc]
  refine ModuleCat.hom_ext <| LinearMap.ext fun z ↦ ?_
  simp only [ModuleCat.comp_apply, Iso.trans_hom, Iso.symm_hom]
  have hid₂ : (K₂.isoHomologyπ _ (0, 2) rfl (zeroDiffPage_d _ _ _ _ _)).inv.hom
      ((K₂.homologyπ (0, 2)).hom ((HomologicalComplex.cyclesMap (witnessHom r) (0, 2)).hom z)) =
      (HomologicalComplex.cyclesMap (witnessHom r) (0, 2)).hom z := by
    rw [← K₂.isoHomologyπ_hom (hi := rfl) (h := zeroDiffPage_d _ _ _ _ _),
      ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
  have hid₁ : (K₁.isoHomologyπ _ (0, 2) rfl (zeroDiffPage_d _ _ _ _ _)).inv.hom
      ((K₁.homologyπ (0, 2)).hom z) = z := by
    rw [← K₁.isoHomologyπ_hom (hi := rfl) (h := zeroDiffPage_d _ _ _ _ _),
      ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply]
  have hf : (witnessHom r).f (0, 2) ≫ eqToHom (zeroDiffPage_X_eq _ (0, 2) r (r + 1) (0, 2)) =
      eqToHom (zeroDiffPage_X_eq _ (0, 2) r (r + 1) (0, 2)) ≫ (witnessHom (r + 1)).f (0, 2) := by
    dsimp [witnessHom]; simp
  rw [hid₂, hid₁, K₂.iCyclesIso_hom (h := zeroDiffPage_d _ _ _ _ _),
    K₁.iCyclesIso_hom (h := zeroDiffPage_d _ _ _ _ _)]
  change (eqToIso (zeroDiffPage_X_eq _ (0, 2) r (r + 1) (0, 2))).hom.hom
      ((K₂.iCycles (0, 2)).hom ((HomologicalComplex.cyclesMap (witnessHom r) (0, 2)).hom z)) =
    ((witnessHom (r + 1)).f (0, 2)).hom ((eqToIso (zeroDiffPage_X_eq _ (0, 2) r (r + 1) (0, 2))
      ).hom.hom ((K₁.iCycles (0, 2)).hom z))
  rw [K₁.moduleCat_iCycles_cyclesMap_apply (0, 2) (witnessHom r) z]
  simpa [ModuleCat.comp_apply] using
    congrArg (fun f : K₁.X (0, 2) ⟶ _ ↦ f.hom ((K₁.iCycles (0, 2)).hom z)) hf

/-- **Active `[Nontrivial]` witness for weighted comparison**: at `p = 5`, `h = 2`, `n = 2`
(`h + 3 * n + 1 = 9 < 10 = 2 * p`), `weightComparisonWitness` exhibits a nontrivial morphism
`EBar ⟶ E` over `ZMod 5` where `EBar^{0,2}` carries both weights `4` and `2` in the interval
`[2, 4]`, `φ` kills weight `2`, and `φ_r` is surjective for all `r ≥ 3`. -/
noncomputable def weightComparisonWitness :
    constantZeroDiffSS (ModuleCat.of (ZMod 5) (ZMod 5 × ZMod 5)) (0, 2) ⟶
      constantZeroDiffSS (ModuleCat.of (ZMod 5) (ZMod 5)) (0, 2) where
  hom r _ := witnessHom r
  comm r r' pq hrr' hr := by
    by_cases hpq : pq = (0, 2)
    · subst r' pq; exact witnessHom_comm r
    · have hz : IsZero (((constantZeroDiffSS (ModuleCat.of (ZMod 5) (ZMod 5)) (0, 2)).page r'
          (by lia)).X pq) := by
        dsimp [constantZeroDiffSS, zeroDiffPage]; rw [ite_eq_right hpq]; exact Limits.isZero_zero _
      exact hz.eq_of_tgt _ _

theorem weightComparisonWitness_spec :
    Nontrivial (((constantZeroDiffSS (ModuleCat.of (ZMod 5) (ZMod 5)) (0, 2)).page 3 (by lia)).X
      (0, 2)) ∧ ∀ (r : ℤ) (hr : 3 ≤ r) (pq : ℤ × ℤ),
        Epi ((weightComparisonWitness.hom r (by lia)).f pq) := by
  refine ⟨by dsimp [constantZeroDiffSS, zeroDiffPage]; exact ⟨⟨0, 1, by decide⟩⟩, fun r hr pq ↦ ?_⟩
  by_cases hpq : pq = (0, 2)
  · subst pq; dsimp [weightComparisonWitness, constantZeroDiffSS]
    rw [ModuleCat.epi_iff_surjective]; intro y
    have h₁ : ModuleCat.of (ZMod 5) (ZMod 5 × ZMod 5) =
        (zeroDiffPage (ModuleCat.of (ZMod 5) (ZMod 5 × ZMod 5)) (0, 2) r).X (0, 2) := by
      simp [zeroDiffPage]
    have h₂ : (zeroDiffPage (ModuleCat.of (ZMod 5) (ZMod 5)) (0, 2) r).X (0, 2) =
        ModuleCat.of (ZMod 5) (ZMod 5) := by simp [zeroDiffPage]
    refine ⟨(eqToHom h₁).hom ((eqToHom h₂).hom y, (0 : ZMod 5)), ?_⟩
    have hcomp : eqToHom h₁ ≫ (witnessHom r).f (0, 2) ≫ eqToHom h₂ =
        ModuleCat.ofHom (LinearMap.fst (ZMod 5) (ZMod 5) (ZMod 5)) := by dsimp [witnessHom]; simp
    have happ := congrArg (fun f ↦ f.hom ((eqToHom h₂).hom y, (0 : ZMod 5))) hcomp
    simp only [ModuleCat.hom_ofHom, LinearMap.fst_apply] at happ
    have happ' : (eqToHom h₂).hom (((witnessHom r).f (0, 2)).hom
        ((eqToHom h₁).hom ((eqToHom h₂).hom y, (0 : ZMod 5)))) = (eqToHom h₂).hom y := happ
    have happ'' : (eqToHom h₂ ≫ eqToHom h₂.symm).hom (((witnessHom r).f (0, 2)).hom
        ((eqToHom h₁).hom ((eqToHom h₂).hom y, (0 : ZMod 5)))) =
        (eqToHom h₂ ≫ eqToHom h₂.symm).hom y := congrArg (eqToHom h₂.symm).hom happ'
    simpa using happ''
  · have hz : IsZero (((constantZeroDiffSS (ModuleCat.of (ZMod 5) (ZMod 5)) (0, 2)).page r
        (by lia)).X pq) := by
      dsimp [constantZeroDiffSS, zeroDiffPage]; rw [ite_eq_right hpq]; exact Limits.isZero_zero _
    exact hz.epi _
end CohomologicalSpectralSequence
end CategoryTheory

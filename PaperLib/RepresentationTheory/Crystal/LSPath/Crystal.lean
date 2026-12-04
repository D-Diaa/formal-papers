module

public import PaperLib.RepresentationTheory.Crystal.PathCrystal
public import PaperLib.RepresentationTheory.Crystal.LSPath.Raise.Dual
public import PaperLib.RepresentationTheory.Crystal.LSPath.Raise.Stability
public import PaperLib.RepresentationTheory.Crystal.LSPath.Similarity
public import TauCeti.RepresentationTheory.Crystal.Character
public import TauCeti.RepresentationTheory.Crystal.Component
public import TauCeti.RepresentationTheory.Crystal.WeightTwist
public import TauCeti.RepresentationTheory.Crystal.Word
public import TauCeti.RepresentationTheory.LSPath.Central.Transport
public import TauCeti.RepresentationTheory.LSPath.Weight

import TauCeti.RepresentationTheory.Crystal.Highest
import TauCeti.RepresentationTheory.LSPath.Highest
import TauCeti.RepresentationTheory.LSPath.Lower

/-!
# Normal Crystal Structure, Connectedness, and Structural Isomorphisms on Lakshmibai–Seshadri Paths

Let `P : RootPairing ι ℤ M N` be a finite reduced integral root pairing with base `b` and dominant
shape `λ ∈ dominantChamber P b`. Without assuming `Module.Finite ℤ M` or root spanning, this module
equips `TauCeti.LSPath P b lam` with its canonical `TauCeti.NormalCrystal` structure and proves its
highest-weight generation, graph connectedness, Weyl-invariant character properties, and crystal
intertwiners under central transport, path duality, and positive-integer stretching:

1. **Lattice weight, crystal operators, string lengths, and `NormalCrystal`**
   (`PaperLib.LSPath.wt`, `PaperLib.LSPath.crystalRaise`, `PaperLib.LSPath.crystalLower`,
   `PaperLib.LSPath.crystalEps`, `PaperLib.LSPath.crystalPhi`, `PaperLib.LSPath.normalCrystal`):
   using the injective canonical rational realization `PaperLib.LSPath.toRatPLPath` into
   `ℚ ⊗[ℤ] M`, every Lakshmibai–Seshadri path of dominant shape has a unique lattice weight in `M`,
   partial crystal operators lifting `TauCeti.PLPath.raise` and `TauCeti.PLPath.lower`, and natural
   string lengths satisfying all axioms of `TauCeti.NormalCrystal`, together with iterated and word
   bridges (`map_toRatPLPath_eIter`, `map_toRatPLPath_fIter`, `map_toRatPLPath_eWord`,
   `map_toRatPLPath_fWord`).
2. **Highest-weight generation, connectedness, weight cone, and Weyl-invariant character**
   (`PaperLib.LSPath.forall_normalCrystal_e_eq_none_iff`,
   `PaperLib.LSPath.exists_fWord_straight_eq_some`,
   `PaperLib.LSPath.exists_eWord_eq_some_straight`,
   `PaperLib.LSPath.connected_normalCrystal_graph`,
   `PaperLib.LSPath.sub_wt_mem_closure_simple_roots`, `PaperLib.LSPath.wt_eq_self_iff`,
   `PaperLib.LSPath.formalCharacter`, `PaperLib.LSPath.isWeylInvariant_formalCharacter`):
   `TauCeti.LSPath.straight lam` is the unique highest-weight element, every path is obtained from
   it by a lowering word (and raised back to it by a raising word), the crystal graph is connected,
   weights lie in `λ - ℕ Δ` with multiplicity `1` at `λ`, and the formal character in
   `AddMonoidAlgebra ℤ M` is Weyl-invariant.
3. **Central transport, dual crystal, and similarity crystal laws**
   (`PaperLib.LSPath.centralTransportCrystalIso`, `PaperLib.LSPath.dualCrystalIso`,
   `PaperLib.LSPath.wt_stretch`, `PaperLib.LSPath.crystalEps_stretch`,
   `PaperLib.LSPath.crystalPhi_stretch`, `PaperLib.LSPath.eIter_stretch`,
   `PaperLib.LSPath.fIter_stretch`): central transport gives a strict crystal isomorphism from the
   `χ`-weight twist `(normalCrystal hlam).weightTwist χ hχ` onto `normalCrystal (λ + χ)`;
   longest-element opposition `PaperLib.LSPath.dualEquiv` gives a strict crystal isomorphism from
   `(normalCrystal hlam).dual` onto `normalCrystal (-(w₀ • λ))`; and positive-integer stretching
   `TauCeti.LSPath.stretch n` scales weights and string lengths by `n` and intertwines `k`-fold
   crystal operators with `(k * n)`-fold crystal operators.
4. **Domain-authentic rank-one crystal witnesses**
   (`PaperLib.LSPath.normalCrystal_e_typeAOneSimplePath`,
   `PaperLib.LSPath.normalCrystal_e_straight_typeAOne`): on the simply connected `A₁` root datum at
   dominant weight `2 ω₁`, the crystal raising operator actively sends `typeAOneSimplePath` to
   `straight typeAOneTwoOmega` while annihilating `straight typeAOneTwoOmega`.

## Main definitions

- `PaperLib.LSPath.wt`, `PaperLib.LSPath.crystalRaise`, `PaperLib.LSPath.crystalLower`,
  `PaperLib.LSPath.crystalEps`, `PaperLib.LSPath.crystalPhi`, `PaperLib.LSPath.normalCrystal`.
- `PaperLib.LSPath.formalCharacter`, `PaperLib.LSPath.centralTransportCrystalIso`,
  `PaperLib.LSPath.dualCrystalIso`.

## Main results

- `PaperLib.RootPairing.add_mem_dominantChamber_of_forall_coroot_eq_zero`,
  `PaperLib.RootPairing.neg_smul_longestElement_mem_dominantChamber`.
- `PaperLib.LSPath.map_toRatPLPath_eIter`, `PaperLib.LSPath.map_toRatPLPath_fIter`,
  `PaperLib.LSPath.map_toRatPLPath_eWord`, `PaperLib.LSPath.map_toRatPLPath_fWord`.
- `PaperLib.LSPath.forall_normalCrystal_e_eq_none_iff`,
  `PaperLib.LSPath.exists_fWord_straight_eq_some`, `PaperLib.LSPath.exists_eWord_eq_some_straight`,
  `PaperLib.LSPath.connected_normalCrystal_graph`,
  `PaperLib.LSPath.sub_wt_mem_closure_simple_roots`, `PaperLib.LSPath.wt_eq_self_iff`.
- `PaperLib.LSPath.coeff_formalCharacter`, `PaperLib.LSPath.coeff_formalCharacter_self`,
  `PaperLib.LSPath.isWeylInvariant_formalCharacter`.
- `PaperLib.LSPath.wt_stretch`, `PaperLib.LSPath.crystalEps_stretch`,
  `PaperLib.LSPath.crystalPhi_stretch`, `PaperLib.LSPath.eIter_stretch`,
  `PaperLib.LSPath.fIter_stretch`.

## References

- P. Littelmann, *Paths and root operators in representation theory*, Ann. of Math. (2) 142 (1995),
  499–525, DOI: 10.2307/2118553.
- P. Littelmann, *A Littlewood–Richardson rule for symmetrizable Kac–Moody algebras*, Invent. Math.
  116 (1994), 329–346, DOI: 10.1007/BF01231564.
- S. Naito and D. Sagaki, *Crystal structure on the set of Lakshmibai–Seshadri paths of an
  arbitrary level-zero shape*, Proc. Lond. Math. Soc. (3) 96 (2008), 582–622 (published online
  2007), DOI: 10.1112/plms/pdm034.
- J. Hong and S.-J. Kang, *Introduction to Quantum Groups and Crystal Bases*, GSM 42, AMS, 2002,
  DOI: 10.1090/gsm/042.
-/

public section

namespace PaperLib.RootPairing

open _root_.RootPairing TauCeti

section DominantChamber

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} {lam : M}

/-- Adding a weight `χ` annihilated by every simple coroot preserves membership in the dominant
chamber. -/
theorem add_mem_dominantChamber_of_forall_coroot_eq_zero
    (hlam : lam ∈ P.dominantChamber b) {χ : M}
    (hχ : ∀ i : b.support, P.toLinearMap χ (P.coroot i) = 0) :
    lam + χ ∈ P.dominantChamber b := by
  rw [mem_dominantChamber] at hlam ⊢
  intro i hi
  have h0 : P.coroot' i χ = 0 := hχ ⟨i, hi⟩
  rw [map_add, h0, add_zero]
  exact hlam i hi

/-- The opposite shape `-(w₀ • λ)` of a dominant weight `λ` is dominant (without explicitly
requiring `[P.flip.IsReduced]` or `[P.IsRootSystem]` in the caller context). -/
theorem neg_smul_longestElement_mem_dominantChamber [Finite ι] [P.IsReduced]
    (hlam : lam ∈ P.dominantChamber b) :
    -(longestElement P b • lam) ∈ P.dominantChamber b := by
  have := P.flip_isReduced
  exact neg_smul_mem_dominantChamber_longestElement hlam

end DominantChamber

end PaperLib.RootPairing

namespace PaperLib.LSPath

open TensorProduct TauCeti TauCeti.LSPath _root_.RootPairing PaperLib.RootPairing

/-! ### 1. Lattice weight, crystal operators, string lengths, and `NormalCrystal` -/

section NormalCrystalDef

private theorem map_pmap_choose {α β : Type*} (f : α → β) {o : Option β}
    (h : ∀ b ∈ o, ∃ a, f a = b) :
    (o.pmap (fun _ hb ↦ hb.choose) h).map f = o := by
  cases o with
  | none => rfl
  | some b =>
    simp only [Option.pmap_some, Option.map_some, Option.some.injEq]
    exact (h b rfl).choose_spec

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Finite ι] [P.IsReduced] {lam : M}

/-- Existence of a Lakshmibai–Seshadri path realizing a raised canonical rational path. -/
theorem exists_toRatPLPath_eq_of_raise_eq_some (hlam : lam ∈ P.dominantChamber b)
    (i : b.support) (π : LSPath P b lam) {q : PLPath ℚ (ℚ ⊗[ℤ] M)}
    (hq : PLPath.raise (ratCorootForm P i) (ratWeightMap P (P.root i)) (toRatPLPath π) =
      some q) :
    ∃ π' : LSPath P b lam, toRatPLPath π' = q := by
  simp_rw [toRatPLPath_def] at hq ⊢
  exact exists_toPLPath_eq_of_raise_eq_some π hlam (ratWeightMap P) i (ratCorootForm P i)
    (ratCorootForm_apply_ratWeightMap P i) hq

/-- Existence of a Lakshmibai–Seshadri path realizing a lowered canonical rational path. -/
theorem exists_toRatPLPath_eq_of_lower_eq_some (hlam : lam ∈ P.dominantChamber b)
    (i : b.support) (π : LSPath P b lam) {q : PLPath ℚ (ℚ ⊗[ℤ] M)}
    (hq : PLPath.lower (ratCorootForm P i) (ratWeightMap P (P.root i)) (toRatPLPath π) =
      some q) :
    ∃ π' : LSPath P b lam, toRatPLPath π' = q := by
  have := P.flip_isReduced
  simp_rw [toRatPLPath_def] at hq ⊢
  exact π.exists_toPLPath_eq_of_lower_eq_some hlam (ratWeightMap P) i (ratCorootForm P i)
    (ratCorootForm_apply_ratWeightMap P i) hq

/-- The lattice weight `wt(π) ∈ M` of a Lakshmibai–Seshadri path of dominant shape `λ`, uniquely
characterized by `1 ⊗ₜ[ℤ] wt(π) = (toRatPLPath π).endpoint`. -/
noncomputable def wt (hlam : lam ∈ P.dominantChamber b) (π : LSPath P b lam) : M :=
  (π.existsUnique_endpoint_eq (𝕜 := ℚ) hlam (ratWeightMap P) (ratWeightMap_injective P)).choose

/-- Unfolding equation for `PaperLib.LSPath.wt`. -/
theorem wt_def (hlam : lam ∈ P.dominantChamber b) (π : LSPath P b lam) :
    wt hlam π =
      (π.existsUnique_endpoint_eq (𝕜 := ℚ) hlam (ratWeightMap P)
        (ratWeightMap_injective P)).choose :=
  (rfl)

/-- The canonical rational image of `wt hlam π` is the endpoint of `toRatPLPath π`. -/
theorem ratWeightMap_wt (hlam : lam ∈ P.dominantChamber b) (π : LSPath P b lam) :
    ratWeightMap P (wt hlam π) = (toRatPLPath π).endpoint := by
  rw [wt_def, toRatPLPath_def]
  exact (π.existsUnique_endpoint_eq (𝕜 := ℚ) hlam (ratWeightMap P)
    (ratWeightMap_injective P)).choose_spec.1.symm

/-- Embedding `wt hlam π` as `1 ⊗ₜ[ℤ] wt hlam π` recovers the endpoint of `toRatPLPath π`. -/
@[simp]
theorem one_tmul_wt (hlam : lam ∈ P.dominantChamber b) (π : LSPath P b lam) :
    (1 : ℚ) ⊗ₜ[ℤ] wt hlam π = (toRatPLPath π).endpoint := by
  rw [← ratWeightMap_apply P, ratWeightMap_wt]

/-- The straight Lakshmibai–Seshadri path of dominant shape `λ` has lattice weight `λ`. -/
@[simp]
theorem wt_straight (hlam : lam ∈ P.dominantChamber b) :
    wt hlam (straight lam : LSPath P b lam) = lam := by
  apply ratWeightMap_injective P
  rw [ratWeightMap_wt, toRatPLPath_straight, PLPath.endpoint_straight]

/-- Pairing `wt hlam π` with the `i`-th coroot functional agrees over `ℚ` with evaluating
`ratCorootForm P i` at the endpoint of `toRatPLPath π`. -/
theorem coroot'_wt (hlam : lam ∈ P.dominantChamber b) (i : ι) (π : LSPath P b lam) :
    (P.coroot' i (wt hlam π) : ℚ) = ratCorootForm P i (toRatPLPath π).endpoint := by
  rw [← ratCorootForm_apply_ratWeightMap P, ratWeightMap_wt]

/-- The crystal raising operator `eᵢ` on Lakshmibai–Seshadri paths of dominant shape `λ`,
returning the unique path realizing `PLPath.raise` on `toRatPLPath π` when defined. -/
noncomputable def crystalRaise (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (π : LSPath P b lam) : Option (LSPath P b lam) :=
  (PLPath.raise (ratCorootForm P i) (ratWeightMap P (P.root i)) (toRatPLPath π)).pmap
    (fun _ hq ↦ hq.choose)
    (fun _ hq ↦ exists_toRatPLPath_eq_of_raise_eq_some hlam i π hq)

/-- Unfolding equation for `PaperLib.LSPath.crystalRaise`. -/
theorem crystalRaise_def (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (π : LSPath P b lam) :
    crystalRaise hlam i π =
      (PLPath.raise (ratCorootForm P i) (ratWeightMap P (P.root i)) (toRatPLPath π)).pmap
        (fun _ hq ↦ hq.choose)
        (fun _ hq ↦ exists_toRatPLPath_eq_of_raise_eq_some hlam i π hq) :=
  (rfl)

/-- Mapping `toRatPLPath` over `crystalRaise hlam i π` computes `PLPath.raise` on
`toRatPLPath π`. -/
@[simp]
theorem map_toRatPLPath_crystalRaise (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (π : LSPath P b lam) :
    (crystalRaise hlam i π).map toRatPLPath =
      PLPath.raise (ratCorootForm P i) (ratWeightMap P (P.root i)) (toRatPLPath π) :=
  map_pmap_choose toRatPLPath _

/-- The crystal lowering operator `fᵢ` on Lakshmibai–Seshadri paths of dominant shape `λ`,
returning the unique path realizing `PLPath.lower` on `toRatPLPath π` when defined. -/
noncomputable def crystalLower (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (π : LSPath P b lam) : Option (LSPath P b lam) :=
  (PLPath.lower (ratCorootForm P i) (ratWeightMap P (P.root i)) (toRatPLPath π)).pmap
    (fun _ hq ↦ hq.choose)
    (fun _ hq ↦ exists_toRatPLPath_eq_of_lower_eq_some hlam i π hq)

/-- Unfolding equation for `PaperLib.LSPath.crystalLower`. -/
theorem crystalLower_def (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (π : LSPath P b lam) :
    crystalLower hlam i π =
      (PLPath.lower (ratCorootForm P i) (ratWeightMap P (P.root i)) (toRatPLPath π)).pmap
        (fun _ hq ↦ hq.choose)
        (fun _ hq ↦ exists_toRatPLPath_eq_of_lower_eq_some hlam i π hq) :=
  (rfl)

/-- Mapping `toRatPLPath` over `crystalLower hlam i π` computes `PLPath.lower` on
`toRatPLPath π`. -/
@[simp]
theorem map_toRatPLPath_crystalLower (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (π : LSPath P b lam) :
    (crystalLower hlam i π).map toRatPLPath =
      PLPath.lower (ratCorootForm P i) (ratWeightMap P (P.root i)) (toRatPLPath π) :=
  map_pmap_choose toRatPLPath _

/-- Characterization of `crystalRaise hlam i π = some π'` via `PLPath.raise` on
`toRatPLPath`. -/
theorem crystalRaise_eq_some_iff (hlam : lam ∈ P.dominantChamber b) {i : b.support}
    {π π' : LSPath P b lam} :
    crystalRaise hlam i π = some π' ↔
      PLPath.raise (ratCorootForm P i) (ratWeightMap P (P.root i)) (toRatPLPath π) =
        some (toRatPLPath π') := by
  rw [← (Option.map_injective (toRatPLPath_injective hlam)).eq_iff,
    map_toRatPLPath_crystalRaise, Option.map_some]

/-- Characterization of `crystalLower hlam i π = some π'` via `PLPath.lower` on
`toRatPLPath`. -/
theorem crystalLower_eq_some_iff (hlam : lam ∈ P.dominantChamber b) {i : b.support}
    {π π' : LSPath P b lam} :
    crystalLower hlam i π = some π' ↔
      PLPath.lower (ratCorootForm P i) (ratWeightMap P (P.root i)) (toRatPLPath π) =
        some (toRatPLPath π') := by
  rw [← (Option.map_injective (toRatPLPath_injective hlam)).eq_iff,
    map_toRatPLPath_crystalLower, Option.map_some]

/-- Characterization of `crystalRaise hlam i π = none` via `PLPath.raise` on `toRatPLPath`. -/
theorem crystalRaise_eq_none_iff (hlam : lam ∈ P.dominantChamber b) {i : b.support}
    {π : LSPath P b lam} :
    crystalRaise hlam i π = none ↔
      PLPath.raise (ratCorootForm P i) (ratWeightMap P (P.root i)) (toRatPLPath π) = none := by
  rw [← Option.map_eq_none_iff (f := toRatPLPath), map_toRatPLPath_crystalRaise]

/-- Characterization of `crystalLower hlam i π = none` via `PLPath.lower` on `toRatPLPath`. -/
theorem crystalLower_eq_none_iff (hlam : lam ∈ P.dominantChamber b) {i : b.support}
    {π : LSPath P b lam} :
    crystalLower hlam i π = none ↔
      PLPath.lower (ratCorootForm P i) (ratWeightMap P (P.root i)) (toRatPLPath π) = none := by
  rw [← Option.map_eq_none_iff (f := toRatPLPath), map_toRatPLPath_crystalLower]

/-- Integrality of the raising and lowering string heights on the canonical rational realization
of a Lakshmibai–Seshadri path of dominant shape. -/
theorem exists_neg_minHeight_toRatPLPath (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (π : LSPath P b lam) :
    ∃ ε φ : ℕ, -(toRatPLPath π).minHeight (ratCorootForm P i) = ε ∧
      ratCorootForm P i (toRatPLPath π).endpoint -
        (toRatPLPath π).minHeight (ratCorootForm P i) = φ := by
  have := P.flip_isReduced
  simpa only [toRatPLPath_def] using
    π.exists_neg_minHeight_eq_natCast_and_apply_endpoint_sub_minHeight_eq_natCast
      hlam (ratWeightMap P) i (ratCorootForm P i) (ratCorootForm_apply_ratWeightMap P i)

/-- The raising string length `εᵢ(π) = -mᵢ(π) ∈ ℕ` of a Lakshmibai–Seshadri path of dominant
shape `λ`. -/
noncomputable def crystalEps (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (π : LSPath P b lam) : ℕ :=
  (exists_neg_minHeight_toRatPLPath hlam i π).choose

/-- Unfolding equation for `PaperLib.LSPath.crystalEps`. -/
theorem crystalEps_def (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (π : LSPath P b lam) :
    crystalEps hlam i π = (exists_neg_minHeight_toRatPLPath hlam i π).choose :=
  (rfl)

/-- Over `ℚ`, `crystalEps hlam i π` equals `-(toRatPLPath π).minHeight (ratCorootForm P i)`. -/
@[simp]
theorem natCast_crystalEps (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (π : LSPath P b lam) :
    (crystalEps hlam i π : ℚ) = -(toRatPLPath π).minHeight (ratCorootForm P i) :=
  (exists_neg_minHeight_toRatPLPath hlam i π).choose_spec.choose_spec.1.symm

/-- The lowering string length `φᵢ(π) = ⟨wt(π), αᵢ^∨⟩ - mᵢ(π) ∈ ℕ` of a Lakshmibai–Seshadri path
of dominant shape `λ`. -/
noncomputable def crystalPhi (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (π : LSPath P b lam) : ℕ :=
  (exists_neg_minHeight_toRatPLPath hlam i π).choose_spec.choose

/-- Unfolding equation for `PaperLib.LSPath.crystalPhi`. -/
theorem crystalPhi_def (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (π : LSPath P b lam) :
    crystalPhi hlam i π = (exists_neg_minHeight_toRatPLPath hlam i π).choose_spec.choose :=
  (rfl)

/-- Over `ℚ`, `crystalPhi hlam i π` equals the difference between the final and minimal `i`-coroot
heights of `toRatPLPath π`. -/
@[simp]
theorem natCast_crystalPhi (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (π : LSPath P b lam) :
    (crystalPhi hlam i π : ℚ) =
      ratCorootForm P i (toRatPLPath π).endpoint -
        (toRatPLPath π).minHeight (ratCorootForm P i) :=
  (exists_neg_minHeight_toRatPLPath hlam i π).choose_spec.choose_spec.2.symm

/-- **The normal Kashiwara crystal of Lakshmibai–Seshadri paths** `B(λ)` for a dominant weight
`λ ∈ dominantChamber P b`, with no finite-rank or root-spanning assumption on `M`. -/
noncomputable def normalCrystal (hlam : lam ∈ P.dominantChamber b) :
    NormalCrystal P b (LSPath P b lam) where
  wt := wt hlam
  e := crystalRaise hlam
  f := crystalLower hlam
  ε := crystalEps hlam
  φ := crystalPhi hlam
  f_eq_some_iff {i x y} := by
    rw [crystalLower_eq_some_iff, crystalRaise_eq_some_iff,
      PLPath.lower_eq_some_iff (ratCorootForm_apply_root P i)]
  wt_of_e_eq_some {i x y} h := by
    apply ratWeightMap_injective P
    rw [map_add, ratWeightMap_wt, ratWeightMap_wt,
      PLPath.endpoint_of_raise_eq_some ((crystalRaise_eq_some_iff hlam).mp h)]
  ε_eq_zero_iff {i x} := by
    rw [crystalRaise_eq_none_iff, PLPath.raise_eq_none_iff, ← neg_lt_neg_iff, neg_neg,
      ← natCast_crystalEps hlam i x]
    exact ⟨fun h ↦ by rw [h]; norm_num, fun h ↦ by
      have h' : (crystalEps hlam i x : ℤ) < 1 := by exact_mod_cast h
      omega⟩
  ε_of_e_eq_some {i x y} h := by
    have hm := PLPath.minHeight_of_raise_eq_some (ratCorootForm_apply_root P i)
      ((crystalRaise_eq_some_iff hlam).mp h)
    have hq : ((crystalEps hlam i y + 1 : ℕ) : ℚ) = (crystalEps hlam i x : ℚ) := by
      push_cast
      rw [natCast_crystalEps, natCast_crystalEps, hm]
      ring
    exact_mod_cast hq
  φ_eq_zero_iff {i x} := by
    rw [crystalLower_eq_none_iff, PLPath.lower_eq_none_iff, ← natCast_crystalPhi hlam i x]
    exact ⟨fun h ↦ by rw [h]; norm_num, fun h ↦ by
      have h' : (crystalPhi hlam i x : ℤ) < 1 := by exact_mod_cast h
      omega⟩
  φ_sub_ε i x := by
    have hq : (((crystalPhi hlam i x : ℤ) - crystalEps hlam i x : ℤ) : ℚ) =
        (P.toLinearMap (wt hlam x) (P.coroot i) : ℚ) := by
      push_cast
      rw [natCast_crystalPhi, natCast_crystalEps, ← LinearMap.flip_apply, ← coroot'_wt hlam i x]
      ring
    exact_mod_cast hq

/-- Characterization of the data fields of `PaperLib.LSPath.normalCrystal`. -/
theorem normalCrystal_def (hlam : lam ∈ P.dominantChamber b) :
    (normalCrystal hlam).wt = wt hlam ∧
      (normalCrystal hlam).e = crystalRaise hlam ∧
      (normalCrystal hlam).f = crystalLower hlam ∧
      (normalCrystal hlam).ε = crystalEps hlam ∧
      (normalCrystal hlam).φ = crystalPhi hlam :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The weight map of `PaperLib.LSPath.normalCrystal hlam` is `PaperLib.LSPath.wt hlam`. -/
@[simp]
theorem normalCrystal_wt (hlam : lam ∈ P.dominantChamber b) :
    (normalCrystal hlam).wt = wt hlam :=
  (rfl)

/-- The raising operator of `PaperLib.LSPath.normalCrystal hlam` is
`PaperLib.LSPath.crystalRaise hlam`. -/
@[simp]
theorem normalCrystal_e (hlam : lam ∈ P.dominantChamber b) :
    (normalCrystal hlam).e = crystalRaise hlam :=
  (rfl)

/-- The lowering operator of `PaperLib.LSPath.normalCrystal hlam` is
`PaperLib.LSPath.crystalLower hlam`. -/
@[simp]
theorem normalCrystal_f (hlam : lam ∈ P.dominantChamber b) :
    (normalCrystal hlam).f = crystalLower hlam :=
  (rfl)

/-- The raising string length of `PaperLib.LSPath.normalCrystal hlam` is
`PaperLib.LSPath.crystalEps hlam`. -/
@[simp]
theorem normalCrystal_ε (hlam : lam ∈ P.dominantChamber b) :
    (normalCrystal hlam).ε = crystalEps hlam :=
  (rfl)

/-- The lowering string length of `PaperLib.LSPath.normalCrystal hlam` is
`PaperLib.LSPath.crystalPhi hlam`. -/
@[simp]
theorem normalCrystal_φ (hlam : lam ∈ P.dominantChamber b) :
    (normalCrystal hlam).φ = crystalPhi hlam :=
  (rfl)

/-- Iterated crystal raising on `LSPath P b lam` lifts `PLPath.raiseIter` along `toRatPLPath`. -/
@[simp]
theorem map_toRatPLPath_eIter (hlam : lam ∈ P.dominantChamber b) (i : b.support) (k : ℕ)
    (π : LSPath P b lam) :
    ((normalCrystal hlam).eIter i k π).map toRatPLPath =
      PLPath.raiseIter (ratCorootForm P i) (ratWeightMap P (P.root i)) k (toRatPLPath π) := by
  induction k generalizing π with
  | zero => simp
  | succ k ih =>
    rw [NormalCrystal.eIter_succ, PLPath.raiseIter_succ,
      ← map_toRatPLPath_crystalRaise hlam i π, ← normalCrystal_e]
    cases (normalCrystal hlam).e i π with
    | none => rfl
    | some ρ => exact ih ρ

/-- Iterated crystal lowering on `LSPath P b lam` lifts `PLPath.lowerIter` along `toRatPLPath`. -/
@[simp]
theorem map_toRatPLPath_fIter (hlam : lam ∈ P.dominantChamber b) (i : b.support) (k : ℕ)
    (π : LSPath P b lam) :
    ((normalCrystal hlam).fIter i k π).map toRatPLPath =
      PLPath.lowerIter (ratCorootForm P i) (ratWeightMap P (P.root i)) k (toRatPLPath π) := by
  induction k generalizing π with
  | zero => simp
  | succ k ih =>
    rw [NormalCrystal.fIter_succ, PLPath.lowerIter_succ,
      ← map_toRatPLPath_crystalLower hlam i π, ← normalCrystal_f]
    cases (normalCrystal hlam).f i π with
    | none => rfl
    | some ρ => exact ih ρ

/-- Words of crystal raising operators on `LSPath P b lam` lift `PLPath.raiseWord` along
`toRatPLPath`. -/
@[simp]
theorem map_toRatPLPath_eWord (hlam : lam ∈ P.dominantChamber b) (w : List b.support)
    (π : LSPath P b lam) :
    ((normalCrystal hlam).eWord w π).map toRatPLPath =
      PLPath.raiseWord (fun i : b.support ↦ ratCorootForm P i)
        (fun i : b.support ↦ ratWeightMap P (P.root i)) w (toRatPLPath π) := by
  induction w generalizing π with
  | nil => simp
  | cons i w ih =>
    rw [NormalCrystal.eWord_cons, PLPath.raiseWord_cons,
      ← map_toRatPLPath_crystalRaise hlam i π, ← normalCrystal_e]
    cases (normalCrystal hlam).e i π with
    | none => rfl
    | some ρ => exact ih ρ

/-- Words of crystal lowering operators on `LSPath P b lam` lift `PLPath.lowerWord` along
`toRatPLPath`. -/
@[simp]
theorem map_toRatPLPath_fWord (hlam : lam ∈ P.dominantChamber b) (w : List b.support)
    (π : LSPath P b lam) :
    ((normalCrystal hlam).fWord w π).map toRatPLPath =
      PLPath.lowerWord (fun i : b.support ↦ ratCorootForm P i)
        (fun i : b.support ↦ ratWeightMap P (P.root i)) w (toRatPLPath π) := by
  induction w generalizing π with
  | nil => simp
  | cons i w ih =>
    rw [NormalCrystal.fWord_cons, PLPath.lowerWord_cons,
      ← map_toRatPLPath_crystalLower hlam i π, ← normalCrystal_f]
    cases (normalCrystal hlam).f i π with
    | none => rfl
    | some ρ => exact ih ρ

end NormalCrystalDef

/-! ### 2. Highest-weight generation, connectedness, weight cone, and Weyl-invariant character -/

section ConnectednessAndCharacter

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Finite ι] [P.IsReduced] {lam : M}

/-- Every type of Lakshmibai–Seshadri paths is inhabited by the straight path `straight lam`. -/
local instance instNonemptyLSPath : Nonempty (LSPath P b lam) :=
  ⟨straight lam⟩

/-- **Unique highest-weight element of `B(λ)`**: a Lakshmibai–Seshadri path of dominant shape `λ`
is annihilated by every crystal raising operator `eᵢ` if and only if it is `straight lam`. -/
theorem forall_normalCrystal_e_eq_none_iff (hlam : lam ∈ P.dominantChamber b)
    {π : LSPath P b lam} :
    (∀ i, (normalCrystal hlam).e i π = none) ↔ π = straight lam := by
  have := P.flip_isReduced
  simp_rw [normalCrystal_e, crystalRaise_eq_none_iff, toRatPLPath_def]
  exact π.forall_raise_eq_none_iff hlam (ratWeightMap P) (fun i ↦ ratCorootForm P i)
    (fun i ↦ ratCorootForm_apply_ratWeightMap P i)

/-- **Lowering-word generation from the straight path**: every Lakshmibai–Seshadri path of
dominant shape `λ` is obtained from `straight lam` by applying a word of crystal lowering
operators. -/
theorem exists_fWord_straight_eq_some (hlam : lam ∈ P.dominantChamber b)
    (π : LSPath P b lam) :
    ∃ w : List b.support, (normalCrystal hlam).fWord w (straight lam) = some π := by
  have := P.flip_isReduced
  have := TauCeti.LSPath.finite hlam
  exact (normalCrystal hlam).exists_fWord_eq_some_of_unique_highest
    (fun _ h ↦ (forall_normalCrystal_e_eq_none_iff hlam).mp h) π

/-- **Raising-word termination to the straight path**: every Lakshmibai–Seshadri path of dominant
shape `λ` can be raised to `straight lam` by a word of crystal raising operators. -/
theorem exists_eWord_eq_some_straight (hlam : lam ∈ P.dominantChamber b)
    (π : LSPath P b lam) :
    ∃ w : List b.support, (normalCrystal hlam).eWord w π = some (straight lam) := by
  obtain ⟨w, hw⟩ := exists_fWord_straight_eq_some hlam π
  exact ⟨w.reverse, (normalCrystal hlam).fWord_eq_some_iff.mp hw⟩

/-- **Connectedness of the Lakshmibai–Seshadri crystal graph**: for every dominant shape `λ`, the
crystal graph of `normalCrystal hlam` is connected. -/
theorem connected_normalCrystal_graph (hlam : lam ∈ P.dominantChamber b) :
    (normalCrystal hlam).graph.Connected := by
  refine { preconnected := fun π₁ π₂ ↦ ?_ }
  suffices ∀ (w : List b.support) (ρ π : LSPath P b lam),
      (normalCrystal hlam).fWord w ρ = some π → (normalCrystal hlam).graph.Reachable ρ π by
    obtain ⟨w₁, hw₁⟩ := exists_fWord_straight_eq_some hlam π₁
    obtain ⟨w₂, hw₂⟩ := exists_fWord_straight_eq_some hlam π₂
    exact (this w₁ (straight lam) π₁ hw₁).symm.trans (this w₂ (straight lam) π₂ hw₂)
  intro w
  induction w with
  | nil =>
    intro ρ π h
    rw [NormalCrystal.fWord_nil, Option.some.injEq] at h
    exact h ▸ SimpleGraph.Reachable.refl _
  | cons i w ih =>
    intro ρ π h
    rw [NormalCrystal.fWord_cons, Option.bind_eq_some_iff] at h
    obtain ⟨σ, hσ, hw⟩ := h
    exact ((normalCrystal hlam).graph_adj_of_f_eq_some hσ).reachable.trans (ih σ π hw)

/-- **Weight cone of `B(λ)`**: for every `π : LSPath P b lam` of dominant shape `λ`, the weight
difference `λ - wt(π)` lies in the additive submonoid generated by the simple roots. -/
theorem sub_wt_mem_closure_simple_roots (hlam : lam ∈ P.dominantChamber b)
    (π : LSPath P b lam) :
    lam - wt hlam π ∈ AddSubmonoid.closure ((fun i : b.support ↦ P.root i) '' Set.univ) := by
  obtain ⟨w, hw⟩ := exists_fWord_straight_eq_some hlam π
  have hwt := (normalCrystal hlam).wt_of_fWord_eq_some hw
  simp only [normalCrystal_wt, wt_straight] at hwt
  rw [hwt, sub_sub_cancel]
  exact AddSubmonoid.list_sum_mem _ fun r hr ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hr
    exact AddSubmonoid.subset_closure ⟨i, Set.mem_univ i, rfl⟩

/-- **Multiplicity one of the highest weight `λ`**: a Lakshmibai–Seshadri path of dominant shape
`λ` has weight `λ` if and only if it is `straight lam`. -/
@[simp]
theorem wt_eq_self_iff (hlam : lam ∈ P.dominantChamber b) {π : LSPath P b lam} :
    wt hlam π = lam ↔ π = straight lam := by
  refine ⟨fun hwt ↦ ?_, fun h ↦ h ▸ wt_straight hlam⟩
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  have : Module.IsReflexive ℤ N := .of_isPerfPair P.flip.toLinearMap
  obtain ⟨w, hw⟩ := exists_fWord_straight_eq_some hlam π
  have hsum := (normalCrystal hlam).wt_of_fWord_eq_some hw
  simp only [normalCrystal_wt, wt_straight] at hsum
  have hzero : (w.map fun i : b.support ↦ P.root i).sum = 0 := by
    rw [hwt] at hsum
    exact sub_eq_self.mp hsum.symm
  let F : M →+ ℤ := (P.toLinearMap.flip (twoWeylVector P.flip b.flip)).toAddMonoidHom
  have hFi : ∀ i : b.support, F (P.root i) = 2 := fun i ↦ coroot'_twoWeylVector P.flip b.flip i.2
  have hF0 : F (w.map fun i : b.support ↦ P.root i).sum = 0 := by rw [hzero, map_zero]
  rw [map_list_sum, List.map_map] at hF0
  have hlen : (w.map (F ∘ fun i : b.support ↦ P.root i)).sum = 2 * (w.length : ℤ) := by
    have hconst : w.map (F ∘ fun i : b.support ↦ P.root i) = List.replicate w.length (2 : ℤ) := by
      rw [← List.map_const']
      exact List.map_congr_left fun i _ ↦ hFi i
    rw [hconst, List.sum_replicate, nsmul_eq_mul, mul_comm]
  rw [hlen] at hF0
  have hw_nil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [hw_nil, NormalCrystal.fWord_nil, Option.some.injEq] at hw
  exact hw.symm

/-- The formal character `ch B(λ) = ∑_{π ∈ B(λ)} e^{wt(π)} ∈ AddMonoidAlgebra ℤ M` of the finite
normal crystal of Lakshmibai–Seshadri paths of dominant shape `λ`. -/
noncomputable def formalCharacter (hlam : lam ∈ P.dominantChamber b) : AddMonoidAlgebra ℤ M :=
  let _ := @Fintype.ofFinite (LSPath P b lam) (by
    have := P.flip_isReduced
    exact TauCeti.LSPath.finite hlam)
  (normalCrystal hlam).formalCharacter

/-- Unfolding equation for `PaperLib.LSPath.formalCharacter`. -/
theorem formalCharacter_def (hlam : lam ∈ P.dominantChamber b) :
    formalCharacter hlam =
      let _ := @Fintype.ofFinite (LSPath P b lam) (by
        have := P.flip_isReduced
        exact TauCeti.LSPath.finite hlam)
      (normalCrystal hlam).formalCharacter :=
  (rfl)

/-- Agreement of `PaperLib.LSPath.formalCharacter` with `(normalCrystal hlam).formalCharacter` for
any ambient `Fintype (LSPath P b lam)` instance. -/
theorem formalCharacter_eq_normalCrystal_formalCharacter (hlam : lam ∈ P.dominantChamber b)
    [inst : Fintype (LSPath P b lam)] :
    formalCharacter hlam = (normalCrystal hlam).formalCharacter := by
  rw [formalCharacter_def]
  exact Subsingleton.elim
    (@Fintype.ofFinite (LSPath P b lam)
      (by have := P.flip_isReduced; exact TauCeti.LSPath.finite hlam))
    inst ▸ rfl

/-- The coefficient of `μ` in `PaperLib.LSPath.formalCharacter hlam` counts paths of weight `μ`. -/
@[grind =]
theorem coeff_formalCharacter (hlam : lam ∈ P.dominantChamber b) (μ : M) :
    (formalCharacter hlam).coeff μ =
      (Nat.card {π : LSPath P b lam // wt hlam π = μ} : ℤ) := by
  rw [formalCharacter_def, NormalCrystal.coeff_formalCharacter]
  rfl

/-- The highest weight `λ` occurs with multiplicity `1` in
`PaperLib.LSPath.formalCharacter hlam`. -/
@[simp]
theorem coeff_formalCharacter_self (hlam : lam ∈ P.dominantChamber b) :
    (formalCharacter hlam).coeff lam = 1 := by
  rw [coeff_formalCharacter]
  have : Unique {π : LSPath P b lam // wt hlam π = lam} :=
    { default := ⟨straight lam, wt_straight hlam⟩
      uniq := fun ⟨_, hπ⟩ ↦ Subtype.ext ((wt_eq_self_iff hlam).mp hπ) }
  simp

/-- Every weight occurring with nonzero coefficient in `PaperLib.LSPath.formalCharacter hlam` lies
in `λ - ℕ Δ`. -/
theorem coeff_formalCharacter_eq_zero_of_sub_notMem (hlam : lam ∈ P.dominantChamber b) {μ : M}
    (hμ : lam - μ ∉ AddSubmonoid.closure ((fun i : b.support ↦ P.root i) '' Set.univ)) :
    (formalCharacter hlam).coeff μ = 0 := by
  rw [coeff_formalCharacter]
  have : IsEmpty {π : LSPath P b lam // wt hlam π = μ} :=
    ⟨fun ⟨π, hπ⟩ ↦ hμ (hπ ▸ sub_wt_mem_closure_simple_roots hlam π)⟩
  simp

/-- **Weyl invariance of the formal character**: `PaperLib.LSPath.formalCharacter hlam` is
invariant under the Weyl group `P.weylGroup`. -/
theorem isWeylInvariant_formalCharacter (hlam : lam ∈ P.dominantChamber b) :
    IsWeylInvariant P (formalCharacter hlam) := by
  have := P.flip_isReduced
  have := TauCeti.LSPath.finite hlam
  let _ := Fintype.ofFinite (LSPath P b lam)
  rw [formalCharacter_eq_normalCrystal_formalCharacter hlam]
  exact (normalCrystal hlam).isWeylInvariant_formalCharacter

end ConnectednessAndCharacter

/-! ### 3. Central transport, dual crystal, and similarity crystal laws -/

section CentralTransportCrystal

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Finite ι] [P.IsReduced] {lam : M}

private theorem lower_toRatPLPath_centralTransport (hlam : lam ∈ P.dominantChamber b)
    {χ : M} (hχ : ∀ i ∈ b.support, P.coroot' i χ = 0) (i : b.support) (π : LSPath P b lam) :
    PLPath.lower (ratCorootForm P i) (ratWeightMap P (P.root i))
        (toRatPLPath (centralTransport χ hχ π)) =
      (PLPath.lower (ratCorootForm P i) (ratWeightMap P (P.root i)) (toRatPLPath π)).map
        (fun ρ ↦ PLPath.shiftDistinguished
          (Set.range fun w : P.weylGroup ↦ ratWeightMap P (w • lam))
          (ratWeightMap P χ) ρ) := by
  have := P.flip_isReduced
  let f := ratWeightMap P
  let F := ratCorootForm P i
  let x := f (P.root i)
  let S := Set.range fun w : P.weylGroup ↦ f (w • lam)
  let sndMap := LinearMap.snd ℚ ℚ (TensorProduct ℤ ℚ M)
  have h0 : F (f χ) = 0 := by rw [ratCorootForm_apply_ratWeightMap P, hχ i i.2, Int.cast_zero]
  have hp : PLPath.IsDistinguished S (π.timed ℚ f) :=
    π.isDistinguished_timed ℚ f hlam (ratWeightMap_injective P).injOn
  have hS_maps : Set.MapsTo (Module.preReflection x F) S S := by
    have hm := P.mapsTo_preReflection_image_orbit_weylGroup i
      (ratCorootForm_apply_ratWeightMap P i) lam
    rwa [MulAction.orbit, ← Set.range_comp] at hm
  have hS_ray := pairwise_not_sameRay_ratWeightMap_orbit P b lam
  rw [toRatPLPath_def, toPLPath_centralTransport_eq_ofSegments,
    PLPath.lower_ofSegments_shiftTimed _ h0, toRatPLPath_def, toPLPath_def,
    PLPath.lower_ofSegments_map_snd, Option.map_map]
  rcases hΓ : PLPath.lower (F.comp sndMap) (0, x) (PLPath.ofSegments ℚ (π.timed ℚ f)) with _ | Γ
  · rfl
  · simp only [Option.map_some, Function.comp_apply, Option.some.injEq]
    have hΓd : PLPath.IsDistinguished S Γ.segments :=
      PLPath.isDistinguished_segments_of_lower_eq_some hS_maps hp.isTimed hp.duration_eq_one
        hp.slope_mem hΓ
    have hmap : Γ.map sndMap = PLPath.ofSegments ℚ (Γ.segments.map Prod.snd) := by
      rw [PLPath.map_def]
      rfl
    have hshift : (Γ.shiftGraph (f χ)).map sndMap =
        PLPath.ofSegments ℚ ((PLPath.shiftTimed (f χ) Γ.segments).map Prod.snd) := by
      conv_lhs => rw [← PLPath.ofSegments_segments Γ]
      rw [PLPath.shiftGraph_ofSegments, PLPath.map_ofSegments]
      rfl
    rw [hmap, hshift, PLPath.shiftDistinguished_ofSegments hΓd hS_ray]

/-- Central transport shifts the lattice weight of a Lakshmibai–Seshadri path by `χ`. -/
@[simp]
theorem wt_centralTransport (hlam : lam ∈ P.dominantChamber b) {χ : M}
    (hχ' : ∀ i ∈ b.support, P.coroot' i χ = 0)
    (hlam_χ : lam + χ ∈ P.dominantChamber b) (π : LSPath P b lam) :
    wt hlam_χ (centralTransport χ hχ' π) = wt hlam π + χ := by
  apply ratWeightMap_injective P
  rw [map_add, ratWeightMap_wt, ratWeightMap_wt, toRatPLPath_def, toRatPLPath_def,
    endpoint_toPLPath_centralTransport]

/-- Central transport commutes with the crystal lowering operators `fᵢ`. -/
theorem crystalLower_centralTransport (hlam : lam ∈ P.dominantChamber b) {χ : M}
    (hχ' : ∀ i ∈ b.support, P.coroot' i χ = 0)
    (hlam_χ : lam + χ ∈ P.dominantChamber b) (i : b.support) (π : LSPath P b lam) :
    crystalLower hlam_χ i (centralTransport χ hχ' π) =
      (crystalLower hlam i π).map (centralTransport χ hχ') := by
  have := P.flip_isReduced
  apply Option.map_injective (toRatPLPath_injective hlam_χ)
  rw [map_toRatPLPath_crystalLower, lower_toRatPLPath_centralTransport hlam]
  cases h : crystalLower hlam i π with
  | none =>
    rw [(crystalLower_eq_none_iff hlam).mp h, Option.map_none, Option.map_none, Option.map_none]
  | some π' =>
    rw [(crystalLower_eq_some_iff hlam).mp h, Option.map_some, Option.map_some, Option.map_some,
      Option.some.injEq, toRatPLPath_def,
      ← toPLPath_centralTransport χ hχ' π' ℚ (ratWeightMap P) hlam
        (ratWeightMap_injective P).injOn (pairwise_not_sameRay_ratWeightMap_orbit P b lam),
      ← toRatPLPath_def]

/-- Central transport commutes with the crystal raising operators `eᵢ`. -/
theorem crystalRaise_centralTransport (hlam : lam ∈ P.dominantChamber b) {χ : M}
    (hχ' : ∀ i ∈ b.support, P.coroot' i χ = 0)
    (hlam_χ : lam + χ ∈ P.dominantChamber b) (i : b.support) (π : LSPath P b lam) :
    crystalRaise hlam_χ i (centralTransport χ hχ' π) =
      (crystalRaise hlam i π).map (centralTransport χ hχ') := by
  refine Option.ext fun ρ ↦ ?_
  obtain ⟨π', rfl⟩ := (centralTransport χ hχ').surjective ρ
  have h1 := (normalCrystal hlam_χ).e_eq_some_iff (i := i)
    (x := centralTransport χ hχ' π) (y := centralTransport χ hχ' π')
  have h2 := (normalCrystal hlam).f_eq_some_iff (i := i) (x := π') (y := π)
  simp only [normalCrystal_e, normalCrystal_f] at h1 h2
  rw [h1, crystalLower_centralTransport hlam hχ' hlam_χ, Option.map_eq_some_iff,
    Option.map_eq_some_iff]
  simp only [(centralTransport χ hχ').injective.eq_iff, exists_eq_right, h2]

/-- **Central transport crystal isomorphism**: for dominant `λ` and central `χ`
(`⟨χ, αᵢ^∨⟩ = 0` for all `i ∈ b.support`), `TauCeti.LSPath.centralTransport` is a strict isomorphism
of normal crystals from `(normalCrystal hlam).weightTwist χ hχ` onto `normalCrystal (λ + χ)`. -/
noncomputable def centralTransportCrystalIso (hlam : lam ∈ P.dominantChamber b) (χ : M)
    (hχ : ∀ i : b.support, P.toLinearMap χ (P.coroot i) = 0) :
    NormalCrystal.StrictIso ((normalCrystal hlam).weightTwist χ hχ)
      (normalCrystal (add_mem_dominantChamber_of_forall_coroot_eq_zero hlam hχ)) where
  toEquiv := centralTransport χ (fun i hi ↦ hχ ⟨i, hi⟩)
  wt_toFun π := by
    simp only [Equiv.toFun_as_coe, normalCrystal_wt, NormalCrystal.weightTwist_wt]
    exact wt_centralTransport hlam (fun i hi ↦ hχ ⟨i, hi⟩)
      (add_mem_dominantChamber_of_forall_coroot_eq_zero hlam hχ) π
  e_toFun i π := by
    simp only [Equiv.toFun_as_coe, NormalCrystal.weightTwist_e, normalCrystal_e]
    exact crystalRaise_centralTransport hlam (fun i hi ↦ hχ ⟨i, hi⟩)
      (add_mem_dominantChamber_of_forall_coroot_eq_zero hlam hχ) i π

/-- Underlying equivalence of `PaperLib.LSPath.centralTransportCrystalIso`. -/
theorem centralTransportCrystalIso_def (hlam : lam ∈ P.dominantChamber b) (χ : M)
    (hχ : ∀ i : b.support, P.toLinearMap χ (P.coroot i) = 0) :
    (centralTransportCrystalIso hlam χ hχ).toEquiv =
      centralTransport χ (fun i hi ↦ hχ ⟨i, hi⟩) :=
  (rfl)

/-- Evaluation of `PaperLib.LSPath.centralTransportCrystalIso` agrees with
`TauCeti.LSPath.centralTransport`. -/
@[simp]
theorem centralTransportCrystalIso_apply (hlam : lam ∈ P.dominantChamber b) (χ : M)
    (hχ : ∀ i : b.support, P.toLinearMap χ (P.coroot i) = 0) (π : LSPath P b lam) :
    centralTransportCrystalIso hlam χ hχ π =
      centralTransport χ (fun i hi ↦ hχ ⟨i, hi⟩) π := by
  rw [← NormalCrystal.StrictIso.coe_toEquiv, centralTransportCrystalIso_def]

/-- Evaluation of the inverse of `PaperLib.LSPath.centralTransportCrystalIso` agrees with the
inverse of `TauCeti.LSPath.centralTransport`. -/
@[simp]
theorem centralTransportCrystalIso_symm_apply (hlam : lam ∈ P.dominantChamber b) (χ : M)
    (hχ : ∀ i : b.support, P.toLinearMap χ (P.coroot i) = 0) (π : LSPath P b (lam + χ)) :
    (centralTransportCrystalIso hlam χ hχ).symm π =
      (centralTransport χ (fun i hi ↦ hχ ⟨i, hi⟩)).symm π := by
  rw [← NormalCrystal.StrictIso.coe_toEquiv_symm, centralTransportCrystalIso_def]

end CentralTransportCrystal

section DualCrystal

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Finite ι] [P.IsReduced] {lam : M}

/-- The lowest straight Lakshmibai–Seshadri path of dominant shape `λ` has lattice weight
`w₀ • λ`. -/
@[simp]
theorem wt_lowest (hlam : lam ∈ P.dominantChamber b) :
    wt hlam (lowest lam : LSPath P b lam) = longestElement P b • lam := by
  apply ratWeightMap_injective P
  rw [ratWeightMap_wt, toRatPLPath_def, toPLPath_lowest hlam, PLPath.endpoint_straight]

/-- Dualizing a Lakshmibai–Seshadri path negates its lattice weight. -/
@[simp]
theorem wt_dual (hlam : lam ∈ P.dominantChamber b)
    (hlam_dual : -(longestElement P b • lam) ∈ P.dominantChamber b) (π : LSPath P b lam) :
    wt hlam_dual (dual hlam π) = -wt hlam π := by
  apply ratWeightMap_injective P
  rw [map_neg, ratWeightMap_wt, ratWeightMap_wt, toRatPLPath_dual, PLPath.endpoint_reverse]

/-- **Dual Lakshmibai–Seshadri path crystal isomorphism**: for dominant `λ`,
`PaperLib.LSPath.dualEquiv` is a strict isomorphism of normal crystals from
`(normalCrystal hlam).dual` onto `normalCrystal (-(w₀ • λ))`. -/
noncomputable def dualCrystalIso (hlam : lam ∈ P.dominantChamber b) :
    NormalCrystal.StrictIso (normalCrystal hlam).dual
      (normalCrystal (neg_smul_longestElement_mem_dominantChamber hlam)) where
  toEquiv := dualEquiv hlam
  wt_toFun π := by simp
  e_toFun i π := by
    apply Option.map_injective
      (toRatPLPath_injective (neg_smul_longestElement_mem_dominantChamber hlam))
    simp only [Equiv.toFun_as_coe, normalCrystal_e, map_toRatPLPath_crystalRaise,
      dualEquiv_apply, toRatPLPath_dual, PLPath.raise_reverse, NormalCrystal.dual_e,
      normalCrystal_f, ← map_toRatPLPath_crystalLower hlam i π, Option.map_map]
    congr 1
    funext ρ
    simp

/-- Underlying equivalence of `PaperLib.LSPath.dualCrystalIso`. -/
theorem dualCrystalIso_def (hlam : lam ∈ P.dominantChamber b) :
    (dualCrystalIso hlam).toEquiv = dualEquiv hlam :=
  (rfl)

/-- Evaluation of `PaperLib.LSPath.dualCrystalIso` sends `π` to `dual hlam π`. -/
@[simp]
theorem dualCrystalIso_apply (hlam : lam ∈ P.dominantChamber b) (π : LSPath P b lam) :
    dualCrystalIso hlam π = dual hlam π := by
  rw [← NormalCrystal.StrictIso.coe_toEquiv, dualCrystalIso_def, dualEquiv_apply]

/-- Evaluation of the inverse of `PaperLib.LSPath.dualCrystalIso` agrees with
`(dualEquiv hlam).symm`. -/
@[simp]
theorem dualCrystalIso_symm_apply (hlam : lam ∈ P.dominantChamber b)
    (π' : LSPath P b (-(longestElement P b • lam))) :
    (dualCrystalIso hlam).symm π' = (dualEquiv hlam).symm π' := by
  rw [← NormalCrystal.StrictIso.coe_toEquiv_symm, dualCrystalIso_def]

end DualCrystal

section SimilarityCrystal

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Finite ι] [P.IsReduced] {lam : M}

/-- Stretching a Lakshmibai–Seshadri path by `n > 0` scales its lattice weight by `n`. -/
@[simp]
theorem wt_stretch (hlam : lam ∈ P.dominantChamber b) {n : ℕ} (hn : 0 < n)
    (hlam_n : n • lam ∈ P.dominantChamber b) (π : LSPath P b lam) :
    wt hlam_n (π.stretch n hn) = n • wt hlam π := by
  apply ratWeightMap_injective P
  rw [map_nsmul, ratWeightMap_wt, ratWeightMap_wt, toRatPLPath_def, toRatPLPath_def,
    endpoint_toPLPath_stretch, Nat.cast_smul_eq_nsmul]

/-- Stretching a Lakshmibai–Seshadri path by `n > 0` scales its raising string length `εᵢ` by
`n`. -/
@[simp]
theorem crystalEps_stretch (hlam : lam ∈ P.dominantChamber b) {n : ℕ} (hn : 0 < n)
    (hlam_n : n • lam ∈ P.dominantChamber b) (i : b.support) (π : LSPath P b lam) :
    crystalEps hlam_n i (π.stretch n hn) = n * crystalEps hlam i π := by
  have hq : ((crystalEps hlam_n i (π.stretch n hn) : ℕ) : ℚ) =
      ((n * crystalEps hlam i π : ℕ) : ℚ) := by
    push_cast
    rw [natCast_crystalEps, natCast_crystalEps, toRatPLPath_def, toRatPLPath_def,
      minHeight_toPLPath_stretch, mul_neg]
  exact_mod_cast hq

/-- Stretching a Lakshmibai–Seshadri path by `n > 0` scales its lowering string length `φᵢ` by
`n`. -/
@[simp]
theorem crystalPhi_stretch (hlam : lam ∈ P.dominantChamber b) {n : ℕ} (hn : 0 < n)
    (hlam_n : n • lam ∈ P.dominantChamber b) (i : b.support) (π : LSPath P b lam) :
    crystalPhi hlam_n i (π.stretch n hn) = n * crystalPhi hlam i π := by
  have hq : ((crystalPhi hlam_n i (π.stretch n hn) : ℕ) : ℚ) =
      ((n * crystalPhi hlam i π : ℕ) : ℚ) := by
    push_cast
    rw [natCast_crystalPhi, natCast_crystalPhi, toRatPLPath_def, toRatPLPath_def,
      endpoint_toPLPath_stretch, map_smul, smul_eq_mul, minHeight_toPLPath_stretch, mul_sub]
  exact_mod_cast hq

/-- **Littelmann's similarity crystal law (multi-step raising)**: applying `(k * n)` crystal
raising steps to `π.stretch n hn` in `normalCrystal hlam_n` agrees with stretching `k` crystal
raising steps on `π` in `normalCrystal hlam`. -/
theorem eIter_stretch (hlam : lam ∈ P.dominantChamber b) {n : ℕ} (hn : 0 < n)
    (hlam_n : n • lam ∈ P.dominantChamber b) (i : b.support) (k : ℕ) (π : LSPath P b lam) :
    (normalCrystal hlam_n).eIter i (k * n) (π.stretch n hn) =
      ((normalCrystal hlam).eIter i k π).map (fun ρ ↦ ρ.stretch n hn) := by
  apply Option.map_injective (toRatPLPath_injective hlam_n)
  rw [map_toRatPLPath_eIter, toRatPLPath_def,
    raiseIter_mul_toPLPath_stretch π k n hn (ratWeightMap P) i (ratCorootForm P i)
      (ratCorootForm_apply_ratWeightMap P i),
    ← toRatPLPath_def, ← map_toRatPLPath_eIter hlam i k π, Option.map_map, Option.map_map]
  congr 1
  funext ρ
  rw [Function.comp_apply, Function.comp_apply, toRatPLPath_def, toRatPLPath_def,
    toPLPath_stretch]

/-- **Littelmann's similarity crystal law (multi-step lowering)**: applying `(k * n)` crystal
lowering steps to `π.stretch n hn` in `normalCrystal hlam_n` agrees with stretching `k` crystal
lowering steps on `π` in `normalCrystal hlam`. -/
theorem fIter_stretch (hlam : lam ∈ P.dominantChamber b) {n : ℕ} (hn : 0 < n)
    (hlam_n : n • lam ∈ P.dominantChamber b) (i : b.support) (k : ℕ) (π : LSPath P b lam) :
    (normalCrystal hlam_n).fIter i (k * n) (π.stretch n hn) =
      ((normalCrystal hlam).fIter i k π).map (fun ρ ↦ ρ.stretch n hn) := by
  apply Option.map_injective (toRatPLPath_injective hlam_n)
  rw [map_toRatPLPath_fIter, toRatPLPath_def,
    lowerIter_mul_toPLPath_stretch π k n hn (ratWeightMap P) i (ratCorootForm P i)
      (ratCorootForm_apply_ratWeightMap P i),
    ← toRatPLPath_def, ← map_toRatPLPath_fIter hlam i k π, Option.map_map, Option.map_map]
  congr 1
  funext ρ
  rw [Function.comp_apply, Function.comp_apply, toRatPLPath_def, toRatPLPath_def,
    toPLPath_stretch]

/-- Single-step raising similarity law: `eᵢ^n (π.stretch n hn) = (eᵢ π).map (stretch n hn)`. -/
theorem eIter_stretch_one (hlam : lam ∈ P.dominantChamber b) {n : ℕ} (hn : 0 < n)
    (hlam_n : n • lam ∈ P.dominantChamber b) (i : b.support) (π : LSPath P b lam) :
    (normalCrystal hlam_n).eIter i n (π.stretch n hn) =
      ((normalCrystal hlam).e i π).map (fun ρ ↦ ρ.stretch n hn) := by
  simpa only [one_mul, NormalCrystal.eIter_one] using eIter_stretch hlam hn hlam_n i 1 π

/-- Single-step lowering similarity law: `fᵢ^n (π.stretch n hn) = (fᵢ π).map (stretch n hn)`. -/
theorem fIter_stretch_one (hlam : lam ∈ P.dominantChamber b) {n : ℕ} (hn : 0 < n)
    (hlam_n : n • lam ∈ P.dominantChamber b) (i : b.support) (π : LSPath P b lam) :
    (normalCrystal hlam_n).fIter i n (π.stretch n hn) =
      ((normalCrystal hlam).f i π).map (fun ρ ↦ ρ.stretch n hn) := by
  simpa only [one_mul, NormalCrystal.fIter_one] using fIter_stretch hlam hn hlam_n i 1 π

end SimilarityCrystal

/-! ### 4. Domain-authentic rank-one crystal witnesses -/

section WitnessA1

open TauCeti.DynkinType

/-- Positive non-vacuity witness on `A₁` at dominant weight `2 ω₁`: the crystal raising operator
actively transforms `typeAOneSimplePath` into `straight typeAOneTwoOmega`. -/
theorem normalCrystal_e_typeAOneSimplePath :
    (normalCrystal typeAOneTwoOmega_mem_dominantChamber).e
      typeAOneSimpleNode typeAOneSimplePath =
      some (straight typeAOneTwoOmega :
        LSPath (typeASimplyConnectedRootDatum 1) (typeASimplyConnectedBase 1)
          typeAOneTwoOmega) := by
  rw [normalCrystal_e, crystalRaise_eq_some_iff]
  exact raise_toRatPLPath_typeAOneSimplePath

/-- Negative non-vacuity witness on `A₁` at dominant weight `2 ω₁`: the crystal raising operator
annihilates the highest-weight path `straight typeAOneTwoOmega`. -/
theorem normalCrystal_e_straight_typeAOne :
    (normalCrystal typeAOneTwoOmega_mem_dominantChamber).e
      typeAOneSimpleNode
      (straight typeAOneTwoOmega :
        LSPath (typeASimplyConnectedRootDatum 1) (typeASimplyConnectedBase 1)
          typeAOneTwoOmega) = none := by
  rw [normalCrystal_e, crystalRaise_eq_none_iff]
  exact raise_toRatPLPath_straight_typeAOne

end WitnessA1

end PaperLib.LSPath

end

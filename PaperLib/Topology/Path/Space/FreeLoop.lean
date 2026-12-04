module

public import TauCeti.Topology.PathSpace.Moore.Comparison.FreeLoop

/-!
# Functoriality and Reversal on the Free Moore Loop Space

Functorial pushforward `PaperLib.MooreFreeLoopSpace.map` on free Moore loops and on the subspace
of contractible free Moore loops `TauCeti.MooreFreeLoopSpace.contractibleLoops`, intertwining with
based loop maps and circle normalization, together with involutive free-loop reversal
`PaperLib.MooreFreeLoopSpace.symmHomeomorph` and its restriction to contractible free loops. All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.MooreFreeLoopSpace.map`, `PaperLib.MooreFreeLoopSpace.mapContractible`: continuous
  functorial pushforward on free Moore loops and on contractible free Moore loops.
- `PaperLib.MooreFreeLoopSpace.symm`, `PaperLib.MooreFreeLoopSpace.symmHomeomorph`,
  `PaperLib.MooreFreeLoopSpace.symmContractibleHomeomorph`: orientation-reversal involution and
  homeomorphisms on free Moore loops and on contractible free Moore loops.

## Main results

- `PaperLib.MooreFreeLoopSpace.map_id`, `PaperLib.MooreFreeLoopSpace.map_comp`,
  `PaperLib.MooreFreeLoopSpace.toFreeLoop_map`, `PaperLib.MooreFreeLoopSpace.toCircleMap_map`:
  functoriality of `PaperLib.MooreFreeLoopSpace.map` and compatibility with based loops and circle
  normalization.
- `PaperLib.MooreFreeLoopSpace.map_mem_contractibleLoops`,
  `PaperLib.MooreFreeLoopSpace.mapContractible_id`,
  `PaperLib.MooreFreeLoopSpace.mapContractible_comp`: invariance and functoriality on
  contractible free Moore loops.
- `PaperLib.MooreFreeLoopSpace.symm_symm`, `PaperLib.MooreFreeLoopSpace.map_symm`,
  `PaperLib.MooreFreeLoopSpace.symm_mem_contractibleLoops_iff`,
  `PaperLib.MooreFreeLoopSpace.exists_symm_ne_self_real`: involutivity, naturality, contractible
  loop invariance, and nontriviality witness on `ℝ` for free-loop reversal.

## References

- Edwin H. Spanier, *Algebraic Topology*, Springer, 1981, doi:10.1007/978-1-4684-9322-1.
- George W. Whitehead, *Elements of Homotopy Theory*, Graduate Texts in Mathematics 61, Springer,
  1978, doi:10.1007/978-1-4612-6318-0.

## Tags

free Moore loop space, path space, functoriality, loop reversal, contractible loops
-/

public noncomputable section

open scoped NNReal

namespace PaperLib

namespace MooreFreeLoopSpace

open TauCeti.MooreFreeLoopSpace

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The continuous map `TauCeti.MooreFreeLoopSpace X → TauCeti.MooreFreeLoopSpace Y` induced by
`f : C(X, Y)`. -/
def map (f : C(X, Y)) : C(TauCeti.MooreFreeLoopSpace X, TauCeti.MooreFreeLoopSpace Y) where
  toFun γ := ⟨γ.toMoorePath.map f, by simp⟩
  continuous_toFun := isEmbedding_toMoorePath.continuous_iff.2 <|
    (TauCeti.MoorePath.continuous_map f).comp continuous_toMoorePath

/-- The underlying Moore path of `PaperLib.MooreFreeLoopSpace.map f γ` is
`γ.toMoorePath.map f`. -/
@[simp, grind =] theorem toMoorePath_map (f : C(X, Y)) (γ : TauCeti.MooreFreeLoopSpace X) :
    (map f γ).toMoorePath = γ.toMoorePath.map f := by rfl

/-- `PaperLib.MooreFreeLoopSpace.map f` commutes with basepoint evaluation. -/
@[simp, grind =] theorem basepoint_map (f : C(X, Y)) (γ : TauCeti.MooreFreeLoopSpace X) :
    (map f γ).basepoint = f γ.basepoint := by
  rw [← source_toMoorePath, toMoorePath_map, TauCeti.MoorePath.source_map, source_toMoorePath]

/-- `PaperLib.MooreFreeLoopSpace.map f` preserves duration. -/
@[simp, grind =] theorem length_map (f : C(X, Y)) (γ : TauCeti.MooreFreeLoopSpace X) :
    (map f γ).length = γ.length := by
  rw [← length_toMoorePath, toMoorePath_map, TauCeti.MoorePath.length_map, length_toMoorePath]

/-- `PaperLib.MooreFreeLoopSpace.map f` maps duration-zero constant loops to duration-zero
constant loops. -/
@[simp, grind =] theorem map_const (f : C(X, Y)) (x : X) : map f (const x) = const (f x) :=
  ext (by simp)

/-- Functorial identity law for `PaperLib.MooreFreeLoopSpace.map`. -/
@[simp, grind =] theorem map_id :
    map (ContinuousMap.id X) = ContinuousMap.id (TauCeti.MooreFreeLoopSpace X) :=
  ContinuousMap.ext fun _ ↦ ext (by simp)

/-- Functorial composition law for `PaperLib.MooreFreeLoopSpace.map`. -/
@[simp, grind =] theorem map_comp (g : C(Y, Z)) (f : C(X, Y)) :
    map (g.comp f) = (map g).comp (map f) :=
  ContinuousMap.ext fun _ ↦ ext (by simp)

/-- `TauCeti.MooreLoopSpace.toFreeLoop` intertwines `TauCeti.MooreLoopSpace.map` with
`PaperLib.MooreFreeLoopSpace.map`. -/
@[simp, grind =] theorem toFreeLoop_map {x : X} {y : Y} (f : C(X, Y)) (hf : f x = y)
    (ω : TauCeti.MooreLoopSpace X x) :
    (TauCeti.MooreLoopSpace.map f hf ω).toFreeLoop = map f ω.toFreeLoop :=
  ext (by simp)

/-- `TauCeti.MooreFreeLoopSpace.toCircleMap` intertwines `PaperLib.MooreFreeLoopSpace.map f` with
postcomposition by `f`. -/
@[simp, grind =] theorem toCircleMap_map (f : C(X, Y)) (γ : TauCeti.MooreFreeLoopSpace X) :
    toCircleMap (map f γ) = f.comp (toCircleMap γ) := by
  ext z; obtain ⟨t, rfl⟩ := TauCeti.unitToCircle_surjective z; simp [toCircleMap_unitToCircle]

/-- `PaperLib.MooreFreeLoopSpace.map f` maps contractible free Moore loops into
`TauCeti.MooreFreeLoopSpace.contractibleLoops Y`. -/
theorem map_mem_contractibleLoops (f : C(X, Y)) {γ : TauCeti.MooreFreeLoopSpace X}
    (hγ : γ ∈ contractibleLoops X) : map f γ ∈ contractibleLoops Y := by
  rw [mem_contractibleLoops] at hγ ⊢
  obtain ⟨x, hx⟩ := hγ
  exact ⟨f x, by simpa [map_const] using hx.map (map f).continuous⟩

/-- The induced continuous map `contractibleLoops X → contractibleLoops Y`. -/
def mapContractible (f : C(X, Y)) : C(contractibleLoops X, contractibleLoops Y) where
  toFun γ := ⟨map f γ.1, map_mem_contractibleLoops f γ.2⟩
  continuous_toFun := ((map f).continuous.comp continuous_subtype_val).subtype_mk
    fun γ ↦ map_mem_contractibleLoops f γ.2

/-- Coercing `PaperLib.MooreFreeLoopSpace.mapContractible f γ` back to
`TauCeti.MooreFreeLoopSpace Y` yields `PaperLib.MooreFreeLoopSpace.map f γ.1`. -/
@[simp, grind =] theorem coe_mapContractible (f : C(X, Y)) (γ : contractibleLoops X) :
    (mapContractible f γ : TauCeti.MooreFreeLoopSpace Y) = map f γ.1 := by rfl

/-- Functorial identity law for `PaperLib.MooreFreeLoopSpace.mapContractible`. -/
@[simp, grind =] theorem mapContractible_id :
    mapContractible (ContinuousMap.id X) = ContinuousMap.id (contractibleLoops X) :=
  ContinuousMap.ext fun _ ↦ Subtype.ext (by simp)

/-- Functorial composition law for `PaperLib.MooreFreeLoopSpace.mapContractible`. -/
@[simp, grind =] theorem mapContractible_comp (g : C(Y, Z)) (f : C(X, Y)) :
    mapContractible (g.comp f) = (mapContractible g).comp (mapContractible f) :=
  ContinuousMap.ext fun _ ↦ Subtype.ext (by simp)

/-- Reversal of a free Moore loop, preserving its basepoint and duration. -/
def symm (γ : TauCeti.MooreFreeLoopSpace X) : TauCeti.MooreFreeLoopSpace X where
  toMoorePath := γ.toMoorePath.symm
  target_eq_source := by simp

/-- Definitional characterization of `PaperLib.MooreFreeLoopSpace.symm` via
`TauCeti.MoorePath.symm`. -/
theorem symm_def (γ : TauCeti.MooreFreeLoopSpace X) :
    symm γ = ⟨γ.toMoorePath.symm, by simp⟩ := by rfl

/-- The underlying Moore path of `PaperLib.MooreFreeLoopSpace.symm γ` is `γ.toMoorePath.symm`. -/
@[simp, grind =] theorem toMoorePath_symm (γ : TauCeti.MooreFreeLoopSpace X) :
    (symm γ).toMoorePath = γ.toMoorePath.symm := by rfl

/-- Free Moore loop reversal preserves the basepoint. -/
@[simp, grind =] theorem basepoint_symm (γ : TauCeti.MooreFreeLoopSpace X) :
    (symm γ).basepoint = γ.basepoint := by
  rw [← source_toMoorePath, toMoorePath_symm, TauCeti.MoorePath.source_symm, target_toMoorePath]

/-- Free Moore loop reversal preserves duration. -/
@[simp, grind =] theorem length_symm (γ : TauCeti.MooreFreeLoopSpace X) :
    (symm γ).length = γ.length := by
  rw [← length_toMoorePath, toMoorePath_symm, TauCeti.MoorePath.length_symm, length_toMoorePath]

/-- Free Moore loop reversal fixes duration-zero constant loops. -/
@[simp, grind =] theorem symm_const (x : X) : symm (const x) = const x := ext (by simp)

/-- Free Moore loop reversal is an involution. -/
@[simp, grind =] theorem symm_symm (γ : TauCeti.MooreFreeLoopSpace X) : symm (symm γ) = γ :=
  ext (by simp)

/-- Free Moore loop reversal commutes strictly with `PaperLib.MooreFreeLoopSpace.map`. -/
@[simp, grind =] theorem map_symm (f : C(X, Y)) (γ : TauCeti.MooreFreeLoopSpace X) :
    map f (symm γ) = symm (map f γ) := ext (by simp)

/-- Free Moore loop reversal is continuous. -/
@[fun_prop] theorem continuous_symm :
    Continuous (symm : TauCeti.MooreFreeLoopSpace X → TauCeti.MooreFreeLoopSpace X) :=
  isEmbedding_toMoorePath.continuous_iff.2 continuous_toMoorePath.moorePath_symm

/-- Reversal as an involutive homeomorphism of `TauCeti.MooreFreeLoopSpace X`. -/
def symmHomeomorph : TauCeti.MooreFreeLoopSpace X ≃ₜ TauCeti.MooreFreeLoopSpace X where
  toFun := symm
  invFun := symm
  left_inv := symm_symm
  right_inv := symm_symm
  continuous_toFun := continuous_symm
  continuous_invFun := continuous_symm

/-- The underlying function of `PaperLib.MooreFreeLoopSpace.symmHomeomorph` is
`PaperLib.MooreFreeLoopSpace.symm`. -/
theorem symmHomeomorph_def :
    (symmHomeomorph : TauCeti.MooreFreeLoopSpace X → TauCeti.MooreFreeLoopSpace X) = symm := by
  rfl

/-- Applying `PaperLib.MooreFreeLoopSpace.symmHomeomorph` reverses `γ`. -/
@[simp, grind =] theorem symmHomeomorph_apply (γ : TauCeti.MooreFreeLoopSpace X) :
    symmHomeomorph γ = symm γ := by rfl

/-- Applying `PaperLib.MooreFreeLoopSpace.symmHomeomorph.symm` reverses `γ`. -/
@[grind =] theorem symmHomeomorph_symm_apply (γ : TauCeti.MooreFreeLoopSpace X) :
    symmHomeomorph.symm γ = symm γ := by rfl

/-- `PaperLib.MooreFreeLoopSpace.symmHomeomorph` is its own inverse homeomorphism. -/
@[simp] theorem symmHomeomorph_symm :
    (symmHomeomorph : TauCeti.MooreFreeLoopSpace X ≃ₜ TauCeti.MooreFreeLoopSpace X).symm =
      symmHomeomorph := by rfl

private theorem symm_mem_contractibleLoops {γ : TauCeti.MooreFreeLoopSpace X}
    (hγ : γ ∈ contractibleLoops X) : symm γ ∈ contractibleLoops X := by
  rw [mem_contractibleLoops] at hγ ⊢
  obtain ⟨x, hx⟩ := hγ
  exact ⟨x, by simpa [symm_const] using hx.map continuous_symm⟩

/-- Free-loop reversal preserves and reflects membership in
`TauCeti.MooreFreeLoopSpace.contractibleLoops X`. -/
@[simp, grind =] theorem symm_mem_contractibleLoops_iff {γ : TauCeti.MooreFreeLoopSpace X} :
    symm γ ∈ contractibleLoops X ↔ γ ∈ contractibleLoops X :=
  ⟨fun h ↦ symm_symm γ ▸ symm_mem_contractibleLoops h, symm_mem_contractibleLoops⟩

/-- Free-loop reversal restricts to an involutive homeomorphism of
`TauCeti.MooreFreeLoopSpace.contractibleLoops X`. -/
def symmContractibleHomeomorph : contractibleLoops X ≃ₜ contractibleLoops X where
  toFun γ := ⟨symm γ.1, symm_mem_contractibleLoops_iff.2 γ.2⟩
  invFun γ := ⟨symm γ.1, symm_mem_contractibleLoops_iff.2 γ.2⟩
  left_inv γ := Subtype.ext (symm_symm γ.1)
  right_inv γ := Subtype.ext (symm_symm γ.1)
  continuous_toFun := (continuous_symm.comp continuous_subtype_val).subtype_mk
    fun γ ↦ symm_mem_contractibleLoops_iff.2 γ.2
  continuous_invFun := (continuous_symm.comp continuous_subtype_val).subtype_mk
    fun γ ↦ symm_mem_contractibleLoops_iff.2 γ.2

/-- Coercing `PaperLib.MooreFreeLoopSpace.symmContractibleHomeomorph γ` back to
`TauCeti.MooreFreeLoopSpace X` yields `PaperLib.MooreFreeLoopSpace.symm γ.1`. -/
@[simp, grind =] theorem coe_symmContractibleHomeomorph (γ : contractibleLoops X) :
    (symmContractibleHomeomorph γ : TauCeti.MooreFreeLoopSpace X) = symm γ.1 := by rfl

/-- Applying `PaperLib.MooreFreeLoopSpace.symmContractibleHomeomorph.symm` reverses the underlying
free Moore loop. -/
@[grind =] theorem coe_symmContractibleHomeomorph_symm (γ : contractibleLoops X) :
    (symmContractibleHomeomorph.symm γ : TauCeti.MooreFreeLoopSpace X) = symm γ.1 := by rfl

/-- `PaperLib.MooreFreeLoopSpace.symmContractibleHomeomorph` is its own inverse homeomorphism. -/
@[simp] theorem symmContractibleHomeomorph_symm :
    (symmContractibleHomeomorph : contractibleLoops X ≃ₜ contractibleLoops X).symm =
      symmContractibleHomeomorph := by rfl

/-- Nontrivial witness on `ℝ`: there exists a free Moore loop `γ : TauCeti.MooreFreeLoopSpace ℝ`
that is not fixed by reversal (`symm γ ≠ γ`). -/
theorem exists_symm_ne_self_real : ∃ γ : TauCeti.MooreFreeLoopSpace ℝ, symm γ ≠ γ := by
  let γp : TauCeti.MoorePath ℝ :=
    { toFun t := (min (t : ℝ) 1) ^ 2 * (1 - min (t : ℝ) 1)
      continuous_toFun := by fun_prop
      length := 1
      apply_of_length_le' t ht := by
        have ht' : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        rw [min_eq_right ht', NNReal.coe_one, min_self] }
  let γ : TauCeti.MooreFreeLoopSpace ℝ :=
    { toMoorePath := γp
      target_eq_source := by
        rw [TauCeti.MoorePath.target_def, TauCeti.MoorePath.source_def]
        change (min ((1 : ℝ≥0) : ℝ) 1) ^ 2 * (1 - min ((1 : ℝ≥0) : ℝ) 1) =
          (min ((0 : ℝ≥0) : ℝ) 1) ^ 2 * (1 - min ((0 : ℝ≥0) : ℝ) 1)
        norm_num }
  refine ⟨γ, fun h ↦ ?_⟩
  have heval := congrArg (fun η : TauCeti.MooreFreeLoopSpace ℝ ↦ η.toMoorePath (1 / 3 : ℝ≥0)) h
  have hlen : γ.toMoorePath.length = 1 := rfl
  have hsub : ((1 : ℝ≥0) - (1 / 3 : ℝ≥0) : ℝ≥0) = (2 / 3 : ℝ≥0) := by
    ext
    rw [NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; push_cast; norm_num)]
    push_cast; norm_num
  rw [toMoorePath_symm, TauCeti.MoorePath.symm_apply, hlen, hsub] at heval
  change (min ((2 / 3 : ℝ≥0) : ℝ) 1) ^ 2 * (1 - min ((2 / 3 : ℝ≥0) : ℝ) 1) =
    (min ((1 / 3 : ℝ≥0) : ℝ) 1) ^ 2 * (1 - min ((1 / 3 : ℝ≥0) : ℝ) 1) at heval
  push_cast at heval; norm_num at heval

end MooreFreeLoopSpace

end PaperLib

end

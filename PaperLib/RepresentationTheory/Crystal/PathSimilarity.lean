module

public import PaperLib.RepresentationTheory.Crystal.DemazureStringPolytope

import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.OrderClosed
import TauCeti.RepresentationTheory.LSPath.CappedReflection
import TauCeti.RepresentationTheory.LSPath.LinearMap

/-!
# Crystal Similarity Embeddings for Lakshmibai--Seshadri Paths and String Cones

For any two finite reduced root data `P₁ : RootDatum ι₁ X₁ Y₁` (base `b₁`) and
`P₂ : RootDatum ι₂ X₂ Y₂` (base `b₂`) linked by a simple-root index map
`σ : b₁.support → b₂.support`, positive integer scaling factors `d : b₁.support → ℕ`, and a
`ℤ`-linear map `θ : X₁ →ₗ[ℤ] X₂` satisfying `θ (P₁.root i) = (d i : ℤ) • P₂.root (σ i)` and
`P₂.coroot' (σ i) (θ x) = (d i : ℤ) * P₁.coroot' i x`, this module constructs Kashiwara's crystal
similarity embedding on Lakshmibai--Seshadri path crystals and proves the induced diagonal
inclusion of real string cones:

1. **Linear-map covariance for iterated root operators (`PaperLib.PLPath.lowerIter_map`,
   `PaperLib.PLPath.raiseIter_map`)**: `PLPath.lowerIter` and `PLPath.raiseIter` commute with linear
   maps intertwining the coroot functional and root vector.
2. **Iterated crystal operator realizations (`PaperLib.LSPath.map_toPLPath_crystal_fIter`,
   `PaperLib.LSPath.map_toPLPath_crystal_eIter`)**: compatibility of `(crystal hlam).fIter` and
   `(crystal hlam).eIter` with `PLPath.lowerIter` and `PLPath.raiseIter`.
3. **LS-path crystal similarity embedding (`PaperLib.LSPath.similarityPath`,
   `toPLPath_similarityPath`, `similarityPath_straight`, `crystal_fIter_similarityPath`,
   `crystal_eIter_similarityPath`, `crystal_ε_similarityPath`, `crystal_φ_similarityPath`,
   `crystal_stringHead_similarityPath`, `crystal_stringHeadWord_similarityPath`,
   `crystal_stringCoord_similarityPath`)**: every LS path `π : LSPath P₁ b₁ η` maps canonically to
   a unique LS path of shape `θ η` whose piecewise-linear realization is the `θ ⊗ ℚ`-image of
   `π.toPLPath`, scaling `ε`, `φ`, iterated crystal operators, and string coordinates by `d`.
4. **String-cone transport (`PaperLib.DemazureString.scaled_mem_stringCoordinateSet_of_similarity`,
   `PaperLib.DemazureString.scaled_image_stringCone_subset_of_similarity`)** and a rank-one `A₁`
   non-vacuity witness (`PaperLib.DemazureString.similarityPath_witness_typeA1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.LSPath.similarityPath`: canonical crystal similarity map
  `LSPath P₁ b₁ η → LSPath P₂ b₂ (θ η)` induced by a root-datum similarity `(σ, d, θ)`.

## Main results

* `PaperLib.PLPath.lowerIter_map`, `PaperLib.PLPath.raiseIter_map`: linear-map covariance of
  iterated piecewise-linear root operators.
* `PaperLib.LSPath.map_toPLPath_crystal_fIter`, `PaperLib.LSPath.map_toPLPath_crystal_eIter`:
  realization of iterated crystal operators on LS paths.
* `PaperLib.LSPath.toPLPath_similarityPath`, `PaperLib.LSPath.crystal_fIter_similarityPath`,
  `PaperLib.LSPath.crystal_eIter_similarityPath`, `PaperLib.LSPath.crystal_ε_similarityPath`,
  `PaperLib.LSPath.crystal_φ_similarityPath`, `PaperLib.LSPath.crystal_stringHead_similarityPath`,
  `PaperLib.LSPath.crystal_stringHeadWord_similarityPath`,
  `PaperLib.LSPath.crystal_stringCoord_similarityPath`: crystal similarity and string-coordinate
  scaling for LS paths.
* `PaperLib.DemazureString.scaled_mem_stringCoordinateSet_of_similarity`,
  `PaperLib.DemazureString.scaled_image_stringCone_subset_of_similarity`: general string-cone
  inclusion under a root-datum similarity map.
* `PaperLib.DemazureString.similarityPath_witness_typeA1`: non-vacuity witness on simply connected
  type `A₁` with factor `2`.

## References

* M. Kashiwara, *Similarity of crystal bases*, Contemp. Math. 194 (1996), 177--186.
* P. Littelmann, *Paths and root operators in representation theory*, Ann. of Math. (2) 142
  (1995), 499--525.
-/

public section

open scoped TensorProduct
open RootPairing DemazureString

namespace PaperLib.PLPath

open TauCeti TauCeti.PLPath

section IterMap

variable {𝕜 V W : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]

/-- Iterated lowering commutes with any linear map `g : V →ₗ[𝕜] W` satisfying `f' ∘ g = f`. -/
theorem lowerIter_map (p : PLPath 𝕜 V) {g : V →ₗ[𝕜] W} {f : Module.Dual 𝕜 V}
    {f' : Module.Dual 𝕜 W} (hf : f'.comp g = f) (x : V) (n : ℕ) :
    lowerIter f' (g x) n (p.map g) = (lowerIter f x n p).map (fun q ↦ q.map g) := by
  induction n generalizing p with
  | zero => simp [lowerIter_zero]
  | succ n ih =>
    rw [lowerIter_succ, lowerIter_succ, lower_map p hf x]
    cases h : lower f x p with
    | none => rfl
    | some q =>
      simp only [Option.map_some, Option.bind_some]
      exact ih q

/-- Iterated raising commutes with any linear map `g : V →ₗ[𝕜] W` satisfying `f' ∘ g = f`. -/
theorem raiseIter_map (p : PLPath 𝕜 V) {g : V →ₗ[𝕜] W} {f : Module.Dual 𝕜 V}
    {f' : Module.Dual 𝕜 W} (hf : f'.comp g = f) (x : V) (n : ℕ) :
    raiseIter f' (g x) n (p.map g) = (raiseIter f x n p).map (fun q ↦ q.map g) := by
  induction n generalizing p with
  | zero => simp [raiseIter_zero]
  | succ n ih =>
    rw [raiseIter_succ, raiseIter_succ, raise_map p hf x]
    cases h : raise f x p with
    | none => rfl
    | some q =>
      simp only [Option.map_some, Option.bind_some]
      exact ih q

end IterMap

end PaperLib.PLPath

namespace PaperLib.LSPath

open TauCeti TauCeti.LSPath

section IterRealization

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y} [Finite ι] [P.IsReduced] {b : P.Base} {lam : X}

/-- Realizing `(crystal hlam).fIter i n π` yields `PLPath.lowerIter` on `π.toPLPath`. -/
theorem map_toPLPath_crystal_fIter (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (n : ℕ) (π : LSPath P b lam) :
    ((crystal hlam).fIter i n π).map (fun η ↦ η.toPLPath ℚ (ratWeightMap P)) =
      PLPath.lowerIter (ratCorootForm P i) (ratWeightMap P (P.root i)) n
        (π.toPLPath ℚ (ratWeightMap P)) := by
  induction n generalizing π with
  | zero => simp [NormalCrystal.fIter_zero, PLPath.lowerIter_zero]
  | succ n ih =>
    rw [NormalCrystal.fIter_succ, PLPath.lowerIter_succ]
    cases hf : (crystal hlam).f i π with
    | none => rw [(crystal_f_eq_none_iff hlam).mp hf]; rfl
    | some η =>
      rw [(crystal_f_eq_some_iff hlam).mp hf, Option.bind_some, Option.bind_some]
      exact ih η

/-- Realizing `(crystal hlam).eIter i n π` yields `PLPath.raiseIter` on `π.toPLPath`. -/
theorem map_toPLPath_crystal_eIter (hlam : lam ∈ P.dominantChamber b) (i : b.support)
    (n : ℕ) (π : LSPath P b lam) :
    ((crystal hlam).eIter i n π).map (fun η ↦ η.toPLPath ℚ (ratWeightMap P)) =
      PLPath.raiseIter (ratCorootForm P i) (ratWeightMap P (P.root i)) n
        (π.toPLPath ℚ (ratWeightMap P)) := by
  induction n generalizing π with
  | zero => simp [NormalCrystal.eIter_zero, PLPath.raiseIter_zero]
  | succ n ih =>
    rw [NormalCrystal.eIter_succ, PLPath.raiseIter_succ]
    cases he : (crystal hlam).e i π with
    | none => rw [(crystal_e_eq_none_iff hlam).mp he]; rfl
    | some η =>
      rw [(crystal_e_eq_some_iff hlam).mp he, Option.bind_some, Option.bind_some]
      exact ih η

end IterRealization

section SimilarityEmbedding

variable {ι₁ X₁ Y₁ ι₂ X₂ Y₂ : Type*}
  [AddCommGroup X₁] [AddCommGroup Y₁] [AddCommGroup X₂] [AddCommGroup Y₂]
  {P₁ : RootDatum ι₁ X₁ Y₁} {P₂ : RootDatum ι₂ X₂ Y₂}
  {b₁ : P₁.Base} {b₂ : P₂.Base}

private theorem baseChange_ratWeightMap (θ : X₁ →ₗ[ℤ] X₂) (x : X₁) :
    θ.baseChange ℚ (ratWeightMap P₁ x) = ratWeightMap P₂ (θ x) := by
  rw [ratWeightMap_apply, ratWeightMap_apply, LinearMap.baseChange_tmul]

private theorem ratCorootForm_comp_baseChange
    {σ : b₁.support → b₂.support} {d : b₁.support → ℕ} {θ : X₁ →ₗ[ℤ] X₂}
    (hcoroot : ∀ (i : b₁.support) (x : X₁), P₂.coroot' (σ i) (θ x) = (d i : ℤ) * P₁.coroot' i x)
    (i : b₁.support) :
    (ratCorootForm P₂ (σ i)).comp (θ.baseChange ℚ) = (d i : ℚ) • ratCorootForm P₁ i := by
  apply LinearMap.ext
  intro v
  induction v using TensorProduct.inductionOn with
  | tmul q x =>
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.smul_apply, smul_eq_mul]
    have h1 : (q ⊗ₜ[ℤ] x : ℚ ⊗[ℤ] X₁) = q • ratWeightMap P₁ x := by
      rw [ratWeightMap_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    have h2 : (q ⊗ₜ[ℤ] θ x : ℚ ⊗[ℤ] X₂) = q • ratWeightMap P₂ (θ x) := by
      rw [ratWeightMap_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, h2, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ratCorootForm_apply_ratWeightMap, ratCorootForm_apply_ratWeightMap, hcoroot]
    push_cast
    ring
  | add v w ihv ihw =>
    simp only [map_add, LinearMap.smul_apply, smul_eq_mul] at ihv ihw ⊢
    linarith

private theorem baseChange_ratWeightMap_root
    {σ : b₁.support → b₂.support} {d : b₁.support → ℕ} {θ : X₁ →ₗ[ℤ] X₂}
    (hroot : ∀ i : b₁.support, θ (P₁.root i) = (d i : ℤ) • P₂.root (σ i)) (i : b₁.support) :
    θ.baseChange ℚ (ratWeightMap P₁ (P₁.root i)) =
      (d i : ℚ) • ratWeightMap P₂ (P₂.root (σ i)) := by
  rw [baseChange_ratWeightMap (P₁ := P₁) (P₂ := P₂), hroot, map_zsmul, natCast_zsmul,
    ← Nat.cast_smul_eq_nsmul ℚ]

private noncomputable def scaledBaseChange (d : ℕ) (θ : X₁ →ₗ[ℤ] X₂) :
    (ℚ ⊗[ℤ] X₁) →ₗ[ℚ] (ℚ ⊗[ℤ] X₂) :=
  ((d : ℚ)⁻¹) • θ.baseChange ℚ

private theorem smul_comp_scaledBaseChange {d : ℕ} (hd : 0 < d) (θ : X₁ →ₗ[ℤ] X₂) :
    ((d : ℚ) • LinearMap.id).comp (scaledBaseChange d θ) = θ.baseChange ℚ := by
  have hpos : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  apply LinearMap.ext; intro v
  simp [scaledBaseChange, smul_smul, mul_inv_cancel₀ hpos.ne']

private theorem ratCorootForm_comp_scaledBaseChange
    {σ : b₁.support → b₂.support} {d : b₁.support → ℕ} {θ : X₁ →ₗ[ℤ] X₂}
    (hd : ∀ i, 0 < d i)
    (hcoroot : ∀ (i : b₁.support) (x : X₁), P₂.coroot' (σ i) (θ x) = (d i : ℤ) * P₁.coroot' i x)
    (i : b₁.support) :
    (ratCorootForm P₂ (σ i)).comp (scaledBaseChange (d i) θ) = ratCorootForm P₁ i := by
  have hpos : (0 : ℚ) < d i := Nat.cast_pos.mpr (hd i)
  apply LinearMap.ext; intro v
  have hc := LinearMap.congr_fun (ratCorootForm_comp_baseChange hcoroot i) v
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, scaledBaseChange] at hc ⊢
  rw [map_smul, smul_eq_mul, hc, inv_mul_cancel_left₀ hpos.ne']

private theorem scaledBaseChange_ratWeightMap_root
    {σ : b₁.support → b₂.support} {d : b₁.support → ℕ} {θ : X₁ →ₗ[ℤ] X₂}
    (hd : ∀ i, 0 < d i)
    (hroot : ∀ i : b₁.support, θ (P₁.root i) = (d i : ℤ) • P₂.root (σ i)) (i : b₁.support) :
    scaledBaseChange (d i) θ (ratWeightMap P₁ (P₁.root i)) =
      ratWeightMap P₂ (P₂.root (σ i)) := by
  have hpos : (0 : ℚ) < d i := Nat.cast_pos.mpr (hd i)
  simp only [scaledBaseChange, LinearMap.smul_apply, baseChange_ratWeightMap_root hroot i,
    smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

private theorem minHeight_map_baseChange
    {σ : b₁.support → b₂.support} {d : b₁.support → ℕ} {θ : X₁ →ₗ[ℤ] X₂}
    (hd : ∀ i, 0 < d i)
    (hcoroot : ∀ (i : b₁.support) (x : X₁), P₂.coroot' (σ i) (θ x) = (d i : ℤ) * P₁.coroot' i x)
    (i : b₁.support) (p : PLPath ℚ (ℚ ⊗[ℤ] X₁)) :
    (p.map (θ.baseChange ℚ)).minHeight (ratCorootForm P₂ (σ i)) =
      (d i : ℚ) * p.minHeight (ratCorootForm P₁ i) := by
  rw [← smul_comp_scaledBaseChange (hd i) θ, ← PLPath.map_map,
    PLPath.minHeight_map_smul (Nat.cast_nonneg _), PLPath.minHeight_map,
    ratCorootForm_comp_scaledBaseChange hd hcoroot i]

private theorem lowerIter_mul_map_natCast_smul_aux {𝕜 V : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {f : Module.Dual 𝕜 V} {x : V} (hx : f x = 2) (k : ℕ) {n : ℕ} (hn : 0 < n)
    (p : PLPath 𝕜 V) :
    PLPath.lowerIter f x (k * n) (p.map ((n : 𝕜) • LinearMap.id)) =
      (PLPath.lowerIter f x k p).map (fun q ↦ q.map ((n : 𝕜) • LinearMap.id)) := by
  have hn_pos : (0 : 𝕜) < n := Nat.cast_pos.mpr hn
  have hgap : f (p.map ((n : 𝕜) • LinearMap.id)).endpoint -
      (p.map ((n : 𝕜) • LinearMap.id)).minHeight f =
      (n : 𝕜) * (f p.endpoint - p.minHeight f) := by
    rw [PLPath.endpoint_map, LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_eq_mul,
      PLPath.minHeight_map_smul hn_pos.le, mul_sub]
  rcases le_or_gt (k : 𝕜) (f p.endpoint - p.minHeight f) with hk | hk
  · have hkn : ((k * n : ℕ) : 𝕜) ≤
        f (p.map ((n : 𝕜) • LinearMap.id)).endpoint -
          (p.map ((n : 𝕜) • LinearMap.id)).minHeight f := by
      rw [hgap, Nat.cast_mul, mul_comm (k : 𝕜)]
      exact mul_le_mul_of_nonneg_left hk hn_pos.le
    rw [PLPath.lowerIter_eq_some_cappedReflection hx _ hkn,
      PLPath.lowerIter_eq_some_cappedReflection hx p hk, Option.map_some, Option.some.injEq]
    have hcap : (p.map ((n : 𝕜) • LinearMap.id)).minHeight f + ((k * n : ℕ) : 𝕜) =
        (n : 𝕜) * (p.minHeight f + k) := by
      rw [PLPath.minHeight_map_smul hn_pos.le, Nat.cast_mul]
      ring
    rw [hcap, PLPath.cappedReflection_map_smul hn_pos]
  · have hkn : f (p.map ((n : 𝕜) • LinearMap.id)).endpoint -
        (p.map ((n : 𝕜) • LinearMap.id)).minHeight f < ((k * n : ℕ) : 𝕜) := by
      rw [hgap, Nat.cast_mul, mul_comm (k : 𝕜)]
      exact mul_lt_mul_of_pos_left hk hn_pos
    rw [(PLPath.lowerIter_eq_none_iff hx).mpr hkn, (PLPath.lowerIter_eq_none_iff hx).mpr hk,
      Option.map_none]

private theorem raiseIter_mul_map_natCast_smul_aux {𝕜 V : Type*}
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {f : Module.Dual 𝕜 V} {x : V} (hx : f x = 2) (k : ℕ) {n : ℕ} (hn : 0 < n)
    (p : PLPath 𝕜 V) :
    PLPath.raiseIter f x (k * n) (p.map ((n : 𝕜) • LinearMap.id)) =
      (PLPath.raiseIter f x k p).map (fun q ↦ q.map ((n : 𝕜) • LinearMap.id)) := by
  rw [PLPath.raiseIter_eq_map_lowerIter_reverse, ← PLPath.map_reverse,
    lowerIter_mul_map_natCast_smul_aux hx k hn p.reverse,
    PLPath.raiseIter_eq_map_lowerIter_reverse, Option.map_map, Option.map_map]
  congr 1
  funext q
  exact (PLPath.map_reverse q ((n : 𝕜) • LinearMap.id)).symm

private theorem lowerIter_mul_map_baseChange
    {σ : b₁.support → b₂.support} {d : b₁.support → ℕ} {θ : X₁ →ₗ[ℤ] X₂}
    (hd : ∀ i, 0 < d i)
    (hroot : ∀ i : b₁.support, θ (P₁.root i) = (d i : ℤ) • P₂.root (σ i))
    (hcoroot : ∀ (i : b₁.support) (x : X₁), P₂.coroot' (σ i) (θ x) = (d i : ℤ) * P₁.coroot' i x)
    (i : b₁.support) (k : ℕ) (p : PLPath ℚ (ℚ ⊗[ℤ] X₁)) :
    PLPath.lowerIter (ratCorootForm P₂ (σ i)) (ratWeightMap P₂ (P₂.root (σ i))) (k * d i)
        (p.map (θ.baseChange ℚ)) =
      (PLPath.lowerIter (ratCorootForm P₁ i) (ratWeightMap P₁ (P₁.root i)) k p).map
        (fun q ↦ q.map (θ.baseChange ℚ)) := by
  have hcomp := smul_comp_scaledBaseChange (hd i) θ
  rw [← hcomp, ← PLPath.map_map,
    lowerIter_mul_map_natCast_smul_aux (ratCorootForm_apply_root P₂ (σ i)) k (hd i),
    ← scaledBaseChange_ratWeightMap_root hd hroot i,
    PaperLib.PLPath.lowerIter_map p (ratCorootForm_comp_scaledBaseChange hd hcoroot i),
    Option.map_map]
  congr 1; funext q
  simp only [Function.comp_apply, PLPath.map_map, hcomp]

private theorem raiseIter_mul_map_baseChange
    {σ : b₁.support → b₂.support} {d : b₁.support → ℕ} {θ : X₁ →ₗ[ℤ] X₂}
    (hd : ∀ i, 0 < d i)
    (hroot : ∀ i : b₁.support, θ (P₁.root i) = (d i : ℤ) • P₂.root (σ i))
    (hcoroot : ∀ (i : b₁.support) (x : X₁), P₂.coroot' (σ i) (θ x) = (d i : ℤ) * P₁.coroot' i x)
    (i : b₁.support) (k : ℕ) (p : PLPath ℚ (ℚ ⊗[ℤ] X₁)) :
    PLPath.raiseIter (ratCorootForm P₂ (σ i)) (ratWeightMap P₂ (P₂.root (σ i))) (k * d i)
        (p.map (θ.baseChange ℚ)) =
      (PLPath.raiseIter (ratCorootForm P₁ i) (ratWeightMap P₁ (P₁.root i)) k p).map
        (fun q ↦ q.map (θ.baseChange ℚ)) := by
  have hcomp := smul_comp_scaledBaseChange (hd i) θ
  rw [← hcomp, ← PLPath.map_map,
    raiseIter_mul_map_natCast_smul_aux (ratCorootForm_apply_root P₂ (σ i)) k (hd i),
    ← scaledBaseChange_ratWeightMap_root hd hroot i,
    PaperLib.PLPath.raiseIter_map p (ratCorootForm_comp_scaledBaseChange hd hcoroot i),
    Option.map_map]
  congr 1; funext q
  simp only [Function.comp_apply, PLPath.map_map, hcomp]

variable [Finite ι₁] [P₁.IsReduced] [Finite ι₂] [P₂.IsReduced]

/-- **Existence and uniqueness of similarity-embedded LS paths**: for any root-datum similarity
`(σ, d, θ)` and dominant weight `η` whose image `θ η` is dominant, every LS path
`π : LSPath P₁ b₁ η` determines a unique LS path `π' : LSPath P₂ b₂ (θ η)` whose rational
piecewise-linear realization is `(π.toPLPath ℚ (ratWeightMap P₁)).map (θ.baseChange ℚ)`. -/
theorem existsUnique_similarityPath
    {σ : b₁.support → b₂.support} {d : b₁.support → ℕ} {θ : X₁ →ₗ[ℤ] X₂}
    (hd : ∀ i, 0 < d i)
    (hroot : ∀ i : b₁.support, θ (P₁.root i) = (d i : ℤ) • P₂.root (σ i))
    (hcoroot : ∀ (i : b₁.support) (x : X₁), P₂.coroot' (σ i) (θ x) = (d i : ℤ) * P₁.coroot' i x)
    {η : X₁} (hη : η ∈ P₁.dominantChamber b₁) (hθη : θ η ∈ P₂.dominantChamber b₂)
    (π : LSPath P₁ b₁ η) :
    ∃! π' : LSPath P₂ b₂ (θ η),
      π'.toPLPath ℚ (ratWeightMap P₂) =
        (π.toPLPath ℚ (ratWeightMap P₁)).map (θ.baseChange ℚ) := by
  have hex : ∃ π' : LSPath P₂ b₂ (θ η),
      π'.toPLPath ℚ (ratWeightMap P₂) =
        (π.toPLPath ℚ (ratWeightMap P₁)).map (θ.baseChange ℚ) := by
    obtain ⟨w, hw⟩ := exists_crystal_fWord_straight_eq_some hη π
    have hstep : ∀ (w : List b₁.support) (π₀ π₁ : LSPath P₁ b₁ η),
        (crystal hη).fWord w π₀ = some π₁ →
        (∃ π₀' : LSPath P₂ b₂ (θ η),
          π₀'.toPLPath ℚ (ratWeightMap P₂) =
            (π₀.toPLPath ℚ (ratWeightMap P₁)).map (θ.baseChange ℚ)) →
        ∃ π₁' : LSPath P₂ b₂ (θ η),
          π₁'.toPLPath ℚ (ratWeightMap P₂) =
            (π₁.toPLPath ℚ (ratWeightMap P₁)).map (θ.baseChange ℚ) := by
      intro w
      induction w with
      | nil =>
        intro π₀ π₁ h h0
        rw [NormalCrystal.fWord_nil, Option.some.injEq] at h
        subst h
        exact h0
      | cons i w ih =>
        intro π₀ π₁ h ⟨π₀', hπ₀'⟩
        rw [NormalCrystal.fWord_cons, Option.bind_eq_some_iff] at h
        obtain ⟨z, hf, hrest⟩ := h
        have hlow : PLPath.lower (ratCorootForm P₁ i) (ratWeightMap P₁ (P₁.root i))
            (π₀.toPLPath ℚ (ratWeightMap P₁)) = some (z.toPLPath ℚ (ratWeightMap P₁)) :=
          (crystal_f_eq_some_iff hη).mp hf
        have hiter :
            ((crystal hθη).fIter (σ i) (d i) π₀').map (fun r ↦ r.toPLPath ℚ (ratWeightMap P₂)) =
              some ((z.toPLPath ℚ (ratWeightMap P₁)).map (θ.baseChange ℚ)) := by
          rw [map_toPLPath_crystal_fIter, hπ₀']
          simpa only [one_mul, PLPath.lowerIter_one, hlow, Option.map_some] using
            lowerIter_mul_map_baseChange hd hroot hcoroot i 1 (π₀.toPLPath ℚ (ratWeightMap P₁))
        obtain ⟨z', -, hz'⟩ := Option.map_eq_some_iff.mp hiter
        exact ih z π₁ hrest ⟨z', hz'⟩
    refine hstep w (straight η) π hw ⟨straight (θ η), ?_⟩
    rw [toPLPath_straight, toPLPath_straight, PLPath.map_straight,
      baseChange_ratWeightMap (P₁ := P₁) (P₂ := P₂)]
  obtain ⟨π', hπ'⟩ := hex
  exact ⟨π', hπ', fun π'' hπ'' ↦ toPLPath_ratWeightMap_injective hθη (hπ''.trans hπ'.symm)⟩

/-- **LS-path crystal similarity map**: canonical map `LSPath P₁ b₁ η → LSPath P₂ b₂ (θ η)`
induced by a root-datum similarity `(σ, d, θ)`. -/
noncomputable def similarityPath
    {σ : b₁.support → b₂.support} {d : b₁.support → ℕ} {θ : X₁ →ₗ[ℤ] X₂}
    (hd : ∀ i, 0 < d i)
    (hroot : ∀ i : b₁.support, θ (P₁.root i) = (d i : ℤ) • P₂.root (σ i))
    (hcoroot : ∀ (i : b₁.support) (x : X₁), P₂.coroot' (σ i) (θ x) = (d i : ℤ) * P₁.coroot' i x)
    {η : X₁} (hη : η ∈ P₁.dominantChamber b₁) (hθη : θ η ∈ P₂.dominantChamber b₂)
    (π : LSPath P₁ b₁ η) : LSPath P₂ b₂ (θ η) :=
  (existsUnique_similarityPath hd hroot hcoroot hη hθη π).choose

/-- Definitional choice formula for `TauCeti.LSPath.similarityPath`. -/
theorem similarityPath_def
    {σ : b₁.support → b₂.support} {d : b₁.support → ℕ} {θ : X₁ →ₗ[ℤ] X₂}
    (hd : ∀ i, 0 < d i)
    (hroot : ∀ i : b₁.support, θ (P₁.root i) = (d i : ℤ) • P₂.root (σ i))
    (hcoroot : ∀ (i : b₁.support) (x : X₁), P₂.coroot' (σ i) (θ x) = (d i : ℤ) * P₁.coroot' i x)
    {η : X₁} (hη : η ∈ P₁.dominantChamber b₁) (hθη : θ η ∈ P₂.dominantChamber b₂)
    (π : LSPath P₁ b₁ η) :
    similarityPath hd hroot hcoroot hη hθη π =
      (existsUnique_similarityPath hd hroot hcoroot hη hθη π).choose := (rfl)

/-- Rational piecewise-linear realization of `TauCeti.LSPath.similarityPath`. -/
theorem toPLPath_similarityPath
    {σ : b₁.support → b₂.support} {d : b₁.support → ℕ} {θ : X₁ →ₗ[ℤ] X₂}
    (hd : ∀ i, 0 < d i)
    (hroot : ∀ i : b₁.support, θ (P₁.root i) = (d i : ℤ) • P₂.root (σ i))
    (hcoroot : ∀ (i : b₁.support) (x : X₁), P₂.coroot' (σ i) (θ x) = (d i : ℤ) * P₁.coroot' i x)
    {η : X₁} (hη : η ∈ P₁.dominantChamber b₁) (hθη : θ η ∈ P₂.dominantChamber b₂)
    (π : LSPath P₁ b₁ η) :
    (similarityPath hd hroot hcoroot hη hθη π).toPLPath ℚ (ratWeightMap P₂) =
      (π.toPLPath ℚ (ratWeightMap P₁)).map (θ.baseChange ℚ) :=
  (existsUnique_similarityPath hd hroot hcoroot hη hθη π).choose_spec.1

/-- `TauCeti.LSPath.similarityPath` maps `straight η` to `straight (θ η)`. -/
@[simp]
theorem similarityPath_straight
    {σ : b₁.support → b₂.support} {d : b₁.support → ℕ} {θ : X₁ →ₗ[ℤ] X₂}
    (hd : ∀ i, 0 < d i)
    (hroot : ∀ i : b₁.support, θ (P₁.root i) = (d i : ℤ) • P₂.root (σ i))
    (hcoroot : ∀ (i : b₁.support) (x : X₁), P₂.coroot' (σ i) (θ x) = (d i : ℤ) * P₁.coroot' i x)
    {η : X₁} (hη : η ∈ P₁.dominantChamber b₁) (hθη : θ η ∈ P₂.dominantChamber b₂) :
    similarityPath hd hroot hcoroot hη hθη (straight η) = straight (θ η) := by
  apply toPLPath_ratWeightMap_injective hθη
  dsimp only
  rw [toPLPath_similarityPath, toPLPath_straight, toPLPath_straight, PLPath.map_straight,
    baseChange_ratWeightMap (P₁ := P₁) (P₂ := P₂)]

/-- `TauCeti.LSPath.similarityPath` intertwines `k`-fold lowering at `i` with `(k * d i)`-fold
lowering at `σ i`. -/
theorem crystal_fIter_similarityPath
    {σ : b₁.support → b₂.support} {d : b₁.support → ℕ} {θ : X₁ →ₗ[ℤ] X₂}
    (hd : ∀ i, 0 < d i)
    (hroot : ∀ i : b₁.support, θ (P₁.root i) = (d i : ℤ) • P₂.root (σ i))
    (hcoroot : ∀ (i : b₁.support) (x : X₁), P₂.coroot' (σ i) (θ x) = (d i : ℤ) * P₁.coroot' i x)
    {η : X₁} (hη : η ∈ P₁.dominantChamber b₁) (hθη : θ η ∈ P₂.dominantChamber b₂)
    (i : b₁.support) (k : ℕ) (π : LSPath P₁ b₁ η) :
    (crystal hθη).fIter (σ i) (k * d i) (similarityPath hd hroot hcoroot hη hθη π) =
      ((crystal hη).fIter i k π).map (similarityPath hd hroot hcoroot hη hθη) := by
  apply Option.map_injective (toPLPath_ratWeightMap_injective hθη)
  rw [map_toPLPath_crystal_fIter hθη, toPLPath_similarityPath,
    lowerIter_mul_map_baseChange hd hroot hcoroot i k, ← map_toPLPath_crystal_fIter hη,
    Option.map_map, Option.map_map]
  congr 1
  funext q
  simp only [Function.comp_apply, toPLPath_similarityPath]

/-- `TauCeti.LSPath.similarityPath` intertwines `k`-fold raising at `i` with `(k * d i)`-fold
raising at `σ i`. -/
theorem crystal_eIter_similarityPath
    {σ : b₁.support → b₂.support} {d : b₁.support → ℕ} {θ : X₁ →ₗ[ℤ] X₂}
    (hd : ∀ i, 0 < d i)
    (hroot : ∀ i : b₁.support, θ (P₁.root i) = (d i : ℤ) • P₂.root (σ i))
    (hcoroot : ∀ (i : b₁.support) (x : X₁), P₂.coroot' (σ i) (θ x) = (d i : ℤ) * P₁.coroot' i x)
    {η : X₁} (hη : η ∈ P₁.dominantChamber b₁) (hθη : θ η ∈ P₂.dominantChamber b₂)
    (i : b₁.support) (k : ℕ) (π : LSPath P₁ b₁ η) :
    (crystal hθη).eIter (σ i) (k * d i) (similarityPath hd hroot hcoroot hη hθη π) =
      ((crystal hη).eIter i k π).map (similarityPath hd hroot hcoroot hη hθη) := by
  apply Option.map_injective (toPLPath_ratWeightMap_injective hθη)
  rw [map_toPLPath_crystal_eIter hθη, toPLPath_similarityPath,
    raiseIter_mul_map_baseChange hd hroot hcoroot i k, ← map_toPLPath_crystal_eIter hη,
    Option.map_map, Option.map_map]
  congr 1
  funext q
  simp only [Function.comp_apply, toPLPath_similarityPath]

/-- `TauCeti.LSPath.similarityPath` multiplies raising string lengths `ε` by `d i`. -/
theorem crystal_ε_similarityPath
    {σ : b₁.support → b₂.support} {d : b₁.support → ℕ} {θ : X₁ →ₗ[ℤ] X₂}
    (hd : ∀ i, 0 < d i)
    (hroot : ∀ i : b₁.support, θ (P₁.root i) = (d i : ℤ) • P₂.root (σ i))
    (hcoroot : ∀ (i : b₁.support) (x : X₁), P₂.coroot' (σ i) (θ x) = (d i : ℤ) * P₁.coroot' i x)
    {η : X₁} (hη : η ∈ P₁.dominantChamber b₁) (hθη : θ η ∈ P₂.dominantChamber b₂)
    (i : b₁.support) (π : LSPath P₁ b₁ η) :
    (crystal hθη).ε (σ i) (similarityPath hd hroot hcoroot hη hθη π) =
      d i * (crystal hη).ε i π := by
  have hq :
      (((crystal hθη).ε (σ i) (similarityPath hd hroot hcoroot hη hθη π) : ℕ) : ℚ) =
        ((d i * (crystal hη).ε i π : ℕ) : ℚ) := by
    rw [crystal_ε_cast, toPLPath_similarityPath, minHeight_map_baseChange hd hcoroot,
      Nat.cast_mul, crystal_ε_cast]
    ring
  exact Nat.cast_injective hq

/-- `TauCeti.LSPath.similarityPath` multiplies lowering string lengths `φ` by `d i`. -/
theorem crystal_φ_similarityPath
    {σ : b₁.support → b₂.support} {d : b₁.support → ℕ} {θ : X₁ →ₗ[ℤ] X₂}
    (hd : ∀ i, 0 < d i)
    (hroot : ∀ i : b₁.support, θ (P₁.root i) = (d i : ℤ) • P₂.root (σ i))
    (hcoroot : ∀ (i : b₁.support) (x : X₁), P₂.coroot' (σ i) (θ x) = (d i : ℤ) * P₁.coroot' i x)
    {η : X₁} (hη : η ∈ P₁.dominantChamber b₁) (hθη : θ η ∈ P₂.dominantChamber b₂)
    (i : b₁.support) (π : LSPath P₁ b₁ η) :
    (crystal hθη).φ (σ i) (similarityPath hd hroot hcoroot hη hθη π) =
      d i * (crystal hη).φ i π := by
  have hq :
      (((crystal hθη).φ (σ i) (similarityPath hd hroot hcoroot hη hθη π) : ℕ) : ℚ) =
        ((d i * (crystal hη).φ i π : ℕ) : ℚ) := by
    rw [crystal_φ_cast, toPLPath_similarityPath, PLPath.endpoint_map,
      minHeight_map_baseChange hd hcoroot, Nat.cast_mul, crystal_φ_cast]
    have hc := LinearMap.congr_fun (ratCorootForm_comp_baseChange hcoroot i)
      (π.toPLPath ℚ (ratWeightMap P₁)).endpoint
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] at hc
    rw [hc]
    ring
  exact Nat.cast_injective hq

/-- `TauCeti.LSPath.similarityPath` commutes with single-letter `stringHead`. -/
theorem crystal_stringHead_similarityPath
    {σ : b₁.support → b₂.support} {d : b₁.support → ℕ} {θ : X₁ →ₗ[ℤ] X₂}
    (hd : ∀ i, 0 < d i)
    (hroot : ∀ i : b₁.support, θ (P₁.root i) = (d i : ℤ) • P₂.root (σ i))
    (hcoroot : ∀ (i : b₁.support) (x : X₁), P₂.coroot' (σ i) (θ x) = (d i : ℤ) * P₁.coroot' i x)
    {η : X₁} (hη : η ∈ P₁.dominantChamber b₁) (hθη : θ η ∈ P₂.dominantChamber b₂)
    (i : b₁.support) (π : LSPath P₁ b₁ η) :
    (crystal hθη).stringHead (σ i) (similarityPath hd hroot hcoroot hη hθη π) =
      similarityPath hd hroot hcoroot hη hθη ((crystal hη).stringHead i π) := by
  let u := (crystal hη).stringHead i π
  have hfu : (crystal hη).fIter i ((crystal hη).ε i π) u = some π :=
    (crystal hη).fIter_ε_stringHead i π
  have hfsim : (crystal hθη).fIter (σ i) ((crystal hη).ε i π * d i)
      (similarityPath hd hroot hcoroot hη hθη u) =
      some (similarityPath hd hroot hcoroot hη hθη π) := by
    rw [crystal_fIter_similarityPath, hfu, Option.map_some]
  have hεu : (crystal hθη).ε (σ i) (similarityPath hd hroot hcoroot hη hθη u) = 0 := by
    rw [crystal_ε_similarityPath, (crystal hη).ε_stringHead i π, mul_zero]
  rw [(crystal hθη).stringHead_of_fIter_eq_some (σ i) hfsim,
    (crystal hθη).stringHead_eq_of_e_eq_none (σ i) ((crystal hθη).ε_eq_zero_iff.mp hεu)]

/-- `TauCeti.LSPath.similarityPath` commutes with iterated `stringHeadWord` along `ω.map σ`. -/
theorem crystal_stringHeadWord_similarityPath
    {σ : b₁.support → b₂.support} {d : b₁.support → ℕ} {θ : X₁ →ₗ[ℤ] X₂}
    (hd : ∀ i, 0 < d i)
    (hroot : ∀ i : b₁.support, θ (P₁.root i) = (d i : ℤ) • P₂.root (σ i))
    (hcoroot : ∀ (i : b₁.support) (x : X₁), P₂.coroot' (σ i) (θ x) = (d i : ℤ) * P₁.coroot' i x)
    {η : X₁} (hη : η ∈ P₁.dominantChamber b₁) (hθη : θ η ∈ P₂.dominantChamber b₂)
    (ω : List b₁.support) (π : LSPath P₁ b₁ η) :
    (crystal hθη).stringHeadWord (ω.map σ) (similarityPath hd hroot hcoroot hη hθη π) =
      similarityPath hd hroot hcoroot hη hθη ((crystal hη).stringHeadWord ω π) := by
  induction ω generalizing π with
  | nil => simp
  | cons i ω ih =>
    simp only [List.map_cons, NormalCrystal.stringHeadWord_cons,
      crystal_stringHead_similarityPath, ih]

/-- `TauCeti.LSPath.similarityPath` scales each string coordinate along `ω.map σ` by `d ω[k]`. -/
theorem crystal_stringCoord_similarityPath
    {σ : b₁.support → b₂.support} {d : b₁.support → ℕ} {θ : X₁ →ₗ[ℤ] X₂}
    (hd : ∀ i, 0 < d i)
    (hroot : ∀ i : b₁.support, θ (P₁.root i) = (d i : ℤ) • P₂.root (σ i))
    (hcoroot : ∀ (i : b₁.support) (x : X₁), P₂.coroot' (σ i) (θ x) = (d i : ℤ) * P₁.coroot' i x)
    {η : X₁} (hη : η ∈ P₁.dominantChamber b₁) (hθη : θ η ∈ P₂.dominantChamber b₂)
    (ω : List b₁.support) (π : LSPath P₁ b₁ η) (k : Fin (ω.map σ).length) :
    (crystal hθη).stringCoord (ω.map σ) (similarityPath hd hroot hcoroot hη hθη π) k =
      d (ω[k.1]'(by simpa using k.2)) *
        (crystal hη).stringCoord ω π (k.cast (List.length_map σ)) := by
  induction ω generalizing π with
  | nil =>
    simp only [List.map_nil, List.length_nil] at k
    exact Fin.elim0 k
  | cons i ω ih =>
    refine Fin.cases ?_ ?_ k
    · change (crystal hθη).stringCoord (σ i :: ω.map σ)
          (similarityPath hd hroot hcoroot hη hθη π) 0 =
        d i * (crystal hη).stringCoord (i :: ω) π 0
      rw [NormalCrystal.stringCoord_cons_zero, NormalCrystal.stringCoord_cons_zero,
        crystal_ε_similarityPath]
    · intro k'
      change (crystal hθη).stringCoord (σ i :: ω.map σ)
          (similarityPath hd hroot hcoroot hη hθη π) k'.succ =
        d (ω[k'.1]'(by simpa using k'.2)) *
          (crystal hη).stringCoord (i :: ω) π (k'.cast (List.length_map σ)).succ
      rw [NormalCrystal.stringCoord_cons_succ, NormalCrystal.stringCoord_cons_succ,
        crystal_stringHead_similarityPath]
      exact ih ((crystal hη).stringHead i π) k'

end SimilarityEmbedding

end PaperLib.LSPath

namespace PaperLib.DemazureString

section ConeTransport

variable {ι₁ X₁ Y₁ ι₂ X₂ Y₂ : Type*}
  [AddCommGroup X₁] [AddCommGroup Y₁] [AddCommGroup X₂] [AddCommGroup Y₂]
  {P₁ : RootDatum ι₁ X₁ Y₁} {P₂ : RootDatum ι₂ X₂ Y₂}
  [Finite ι₁] [P₁.IsReduced] [Finite ι₂] [P₂.IsReduced]
  {b₁ : P₁.Base} {b₂ : P₂.Base}

/-- Under a root-datum similarity `(σ, d, θ)` preserving the dominant chamber, diagonal scaling
`x_k ↦ d_{ω[k]} x_k` sends `stringCoordinateSet P₁ b₁ ω` into
`stringCoordinateSet P₂ b₂ (ω.map σ)`. -/
theorem scaled_mem_stringCoordinateSet_of_similarity
    {σ : b₁.support → b₂.support} {d : b₁.support → ℕ} {θ : X₁ →ₗ[ℤ] X₂}
    (hd : ∀ i, 0 < d i)
    (hroot : ∀ i : b₁.support, θ (P₁.root i) = (d i : ℤ) • P₂.root (σ i))
    (hcoroot : ∀ (i : b₁.support) (x : X₁), P₂.coroot' (σ i) (θ x) = (d i : ℤ) * P₁.coroot' i x)
    (hdom : ∀ η ∈ P₁.dominantChamber b₁, θ η ∈ P₂.dominantChamber b₂)
    (ω : List b₁.support) {v : Fin ω.length → ℝ} (hv : v ∈ stringCoordinateSet P₁ b₁ ω) :
    (fun k : Fin (ω.map σ).length ↦
      (d (ω[k.1]'(by simpa using k.2)) : ℝ) * v (k.cast (List.length_map σ))) ∈
        stringCoordinateSet P₂ b₂ (ω.map σ) := by
  rw [mem_stringCoordinateSet_iff] at hv ⊢
  rcases hv with ⟨η, hη, π, hhead, hcoord⟩
  refine ⟨θ η, hdom η hη, PaperLib.LSPath.similarityPath hd hroot hcoroot hη (hdom η hη) π, ?_, ?_⟩
  · rw [PaperLib.LSPath.crystal_stringHeadWord_similarityPath, hhead,
      PaperLib.LSPath.similarityPath_straight]
  · intro k
    rw [PaperLib.LSPath.crystal_stringCoord_similarityPath, Nat.cast_mul, hcoord]

/-- **General string-cone similarity inclusion**: for any root-datum similarity `(σ, d, θ)`
preserving the dominant chamber and any word `ω : List b₁.support`, diagonal scaling
`x_k ↦ d_{ω[k]} x_k` maps `stringCone P₁ b₁ ω` into `stringCone P₂ b₂ (ω.map σ)`. -/
theorem scaled_image_stringCone_subset_of_similarity
    {σ : b₁.support → b₂.support} {d : b₁.support → ℕ} {θ : X₁ →ₗ[ℤ] X₂}
    (hd : ∀ i, 0 < d i)
    (hroot : ∀ i : b₁.support, θ (P₁.root i) = (d i : ℤ) • P₂.root (σ i))
    (hcoroot : ∀ (i : b₁.support) (x : X₁), P₂.coroot' (σ i) (θ x) = (d i : ℤ) * P₁.coroot' i x)
    (hdom : ∀ η ∈ P₁.dominantChamber b₁, θ η ∈ P₂.dominantChamber b₂)
    (ω : List b₁.support) :
    (fun (x : Fin ω.length → ℝ) (k : Fin (ω.map σ).length) ↦
        (d (ω[k.1]'(by simpa using k.2)) : ℝ) * x (k.cast (List.length_map σ))) ''
        stringCone P₁ b₁ ω ⊆
      stringCone P₂ b₂ (ω.map σ) := by
  let D : (Fin ω.length → ℝ) →ₗ[ℝ] (Fin (ω.map σ).length → ℝ) :=
    { toFun := fun x k ↦ (d (ω[k.1]'(by simpa using k.2)) : ℝ) * x (k.cast (List.length_map σ))
      map_add' := fun x y ↦ by ext k; simp only [Pi.add_apply]; ring
      map_smul' := fun r x ↦ by
        ext k
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hD_cont : Continuous D :=
    continuous_pi fun _k ↦ continuous_const.mul (continuous_apply _)
  let C : ConvexCone ℝ (Fin ω.length → ℝ) :=
    { carrier := D ⁻¹' stringCone P₂ b₂ (ω.map σ)
      smul_mem' := fun r hr x hx ↦ by
        change D (r • x) ∈ stringCone P₂ b₂ (ω.map σ)
        rw [map_smul]
        exact smul_mem_stringCone P₂ b₂ hr.le hx
      add_mem' := fun x hx y hy ↦ by
        change D (x + y) ∈ stringCone P₂ b₂ (ω.map σ)
        rw [map_add]
        exact add_mem_stringCone P₂ b₂ hx hy }
  have hsub : (ConvexCone.hull ℝ (stringCoordinateSet P₁ b₁ ω) : Set (Fin ω.length → ℝ)) ⊆ C :=
    ConvexCone.hull_min fun v hv ↦ by
      change D v ∈ stringCone P₂ b₂ (ω.map σ)
      rw [stringCone_def]
      exact subset_closure (ConvexCone.subset_hull
        (scaled_mem_stringCoordinateSet_of_similarity hd hroot hcoroot hdom ω hv))
  have hclosed : IsClosed (C : Set (Fin ω.length → ℝ)) :=
    (isClosed_stringCone P₂ b₂ (ω.map σ)).preimage hD_cont
  rintro _ ⟨x, hx, rfl⟩
  rw [stringCone_def] at hx
  exact (hclosed.closure_subset_iff.mpr hsub) hx

end ConeTransport

section Witness

open TauCeti TauCeti.DynkinType TauCeti.LSPath PaperLib.LSPath

/-- Non-vacuity witness on simply connected type `A₁`: the doubling similarity `θ = 2 • id`
sends the unique lowered LS path of shape `ω₁` (with `ε = 1`) to an LS path of shape `2 ω₁`
with `ε = 2` and string coordinate `2` along `[typeA1SimpleRoot]`. -/
theorem similarityPath_witness_typeA1 :
    let P := typeASimplyConnectedRootDatum 1
    let b := typeASimplyConnectedBase 1
    let θ : (Fin 1 → ℤ) →ₗ[ℤ] (Fin 1 → ℤ) := (2 : ℤ) • LinearMap.id
    let s : b.support := NormalCrystal.typeA1SimpleRoot
    have hd : ∀ _ : b.support, 0 < (2 : ℕ) := fun _ ↦ by decide
    have hroot : ∀ i : b.support, θ (P.root i) = ((2 : ℕ) : ℤ) • P.root i := fun _ ↦ rfl
    have hcoroot : ∀ (i : b.support) (x : Fin 1 → ℤ),
        P.coroot' i (θ x) = ((2 : ℕ) : ℤ) * P.coroot' i x := fun i x ↦ by
      change P.coroot' i ((2 : ℤ) • x) = ((2 : ℕ) : ℤ) * P.coroot' i x
      rw [map_zsmul, smul_eq_mul]
      rfl
    have hη : (Pi.single 0 1 : Fin 1 → ℤ) ∈ P.dominantChamber b := by
      rw [mem_dominantChamber]
      intro r hr
      have hr0 : r = typeASimpleIndex 1 0 := Fin.ext (by
        have := mem_typeASimplyConnectedBase_support.mp hr
        rw [typeASimpleIndex_val]; omega)
      rw [hr0, LinearMap.flip_apply, toLinearMap_typeASimplyConnectedRootDatum,
        coroot_typeASimpleIndex, dotProduct_single, mul_one, Pi.single_eq_same]
      decide
    have hθη : θ (Pi.single 0 1 : Fin 1 → ℤ) ∈ P.dominantChamber b := by
      rw [mem_dominantChamber] at hη ⊢
      intro r hr
      have h1 := hη r hr
      change 0 ≤ P.coroot' r ((2 : ℤ) • (Pi.single 0 1 : Fin 1 → ℤ))
      rw [map_zsmul, smul_eq_mul]
      exact mul_nonneg (by decide) h1
    ∃ π : LSPath P b (Pi.single 0 1),
      (crystal hη).stringCoord [s] π 0 = 1 ∧
      (crystal hθη).stringCoord [s] (similarityPath hd hroot hcoroot hη hθη π) 0 = 2 := by
  intro P b θ s hd hroot hcoroot hη hθη
  have hcor1 : P.coroot' s (Pi.single 0 1 : Fin 1 → ℤ) = 1 := by
    have hs : (s : Fin (1 * (1 + 1))) = typeASimpleIndex 1 0 := by
      simp [s, NormalCrystal.typeA1SimpleRoot_def]
    rw [hs, LinearMap.flip_apply, toLinearMap_typeASimplyConnectedRootDatum,
      coroot_typeASimpleIndex, dotProduct_single, mul_one, Pi.single_eq_same]
  have hε0 : (crystal hη).ε s (straight (Pi.single 0 1)) = 0 :=
    (crystal hη).ε_eq_zero_iff.mpr ((forall_crystal_e_eq_none_iff hη _).mpr rfl s)
  have hφ1 : (crystal hη).φ s (straight (Pi.single 0 1)) = 1 := by
    have hsub := (crystal hη).φ_sub_ε s (straight (Pi.single 0 1))
    rw [crystal_wt_straight, hε0, Nat.cast_zero, sub_zero, ← LinearMap.flip_apply] at hsub
    change ((crystal hη).φ s (straight (Pi.single 0 1)) : ℤ) = P.coroot' s (Pi.single 0 1) at hsub
    rw [hcor1] at hsub
    exact_mod_cast hsub
  obtain ⟨π, hπ⟩ := Option.ne_none_iff_exists'.mp
    (((crystal hη).f_ne_none_iff (i := s) (x := straight (Pi.single 0 1))).mpr (by omega))
  have hεπ : (crystal hη).ε s π = 1 := by
    have h := (crystal hη).ε_of_f_eq_some hπ
    omega
  refine ⟨π, by simp [NormalCrystal.stringCoord_cons_zero, hεπ], ?_⟩
  rw [NormalCrystal.stringCoord_cons_zero,
    crystal_ε_similarityPath (σ := fun i ↦ i) hd hroot hcoroot hη hθη s π, hεπ]

end Witness

end PaperLib.DemazureString

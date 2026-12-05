module

public import TauCeti.LowDimTopology.Plumbing.ChainComplex
public import TauCeti.LowDimTopology.Plumbing.SpinC
public import TauCeti.LowDimTopology.Plumbing.Tower

import PaperLib.LowDimTopology.Plumbing.Basic
import TauCeti.LowDimTopology.Plumbing.DiagonalDominance

/-!
# Translation and Conjugation Symmetries of Lattice Homology

This module develops the lattice-translation and antipodal-reflection symmetries of Némethi's
characteristic-two plumbing-lattice chain complex and its homology over `𝔽₂[U]`:

1. **Cube equivalences (`TauCeti.PlumbingCube`)**: `translate` (`(x, S) ↦ (x + m, S)`) and
   involutive `reflect` (`(x, S) ↦ (-x - ∑_{v ∈ S} E_v, S)` with vertex set `-C.vertices`),
   their interaction with cubical dimension, vertices, lower/upper faces, cube weights under
   `k + 2 A m` and `P.conjugate k`, and lower/upper face `U`-exponents.
2. **Chain equivalences (`TauCeti.PlumbingChain`, `TauCeti.PlumbingGraph`)**: `𝔽₂[U]`-linear
   automorphisms `translateChainEquiv`, `translateDegreeEquiv`, `reflectChainEquiv`, and
   `reflectDegreeEquiv`, intertwining `P.latticeDifferential`, `P.latticeDifferentialDegree`,
   and `P.latticeAugmentation`.
3. **Categorical chain-complex and homology isomorphisms (`TauCeti.PlumbingGraph`)**: `Spin^c`-orbit
   invariance (`IsSpinCEquivalent.latticeChainComplexIso`, `latticeChainHomologyIso`,
   `latticeShortComplexIso`, `latticeHomologyIso`) and `Spin^c` conjugation symmetry
   (`latticeChainComplexConjugateIso`, `latticeChainHomologyConjugateIso`,
   `latticeShortComplexConjugateIso`, `latticeHomologyConjugateIso`), with concrete `[Nontrivial]`
   witnesses on `TauCeti.a2Plumbing`.

## Main declarations

- `TauCeti.PlumbingCube.translate`, `TauCeti.PlumbingCube.reflect`,
  `TauCeti.PlumbingCube.characteristicWeight_add_two_mulVec_eq_sub`,
  `TauCeti.PlumbingCube.characteristicWeight_conjugate_reflect`
- `TauCeti.PlumbingChain.translateChainEquiv`, `TauCeti.PlumbingChain.translateDegreeEquiv`,
  `TauCeti.PlumbingChain.reflectChainEquiv`, `TauCeti.PlumbingChain.reflectDegreeEquiv`
- `TauCeti.PlumbingGraph.IsSpinCEquivalent.translationVector`,
  `TauCeti.PlumbingGraph.IsSpinCEquivalent.latticeChainComplexIso`,
  `TauCeti.PlumbingGraph.IsSpinCEquivalent.latticeChainHomologyIso`,
  `TauCeti.PlumbingGraph.IsSpinCEquivalent.latticeHomologyIso`
- `TauCeti.PlumbingGraph.latticeChainComplexConjugateIso`,
  `TauCeti.PlumbingGraph.latticeChainHomologyConjugateIso`,
  `TauCeti.PlumbingGraph.latticeHomologyConjugateIso`,
  `TauCeti.PlumbingGraph.nontrivial_latticeHomology`,
  `TauCeti.a2ShiftedCanonicalCharacteristic`, `TauCeti.a2NonSelfConjugateCharacteristic`
-/

public section

namespace TauCeti
open CategoryTheory

/-! ### Cube translation and antipodal reflection -/

namespace PlumbingCube
section TranslateBasic
variable {V : Type*}
/-- Lattice translation of plumbing cubes by `m : V → ℤ`, sending `(x, S)` to `(x + m, S)`. -/
def translate (m : V → ℤ) : PlumbingCube V ≃ PlumbingCube V where
  toFun C := { base := C.base + m, directions := C.directions }
  invFun C := { base := C.base + -m, directions := C.directions }
  left_inv C := by ext v <;> simp
  right_inv C := by ext v <;> simp

/-- Defining formula for `PlumbingCube.translate`. -/
theorem translate_def (m : V → ℤ) (C : PlumbingCube V) :
    translate m C = { base := C.base + m, directions := C.directions } := by rfl

/-- Translating a cube constructed as `⟨x, S⟩` by `m` yields `⟨x + m, S⟩`. -/
@[simp, grind =] theorem translate_mk (m x : V → ℤ) (S : Finset V) :
    translate m (⟨x, S⟩ : PlumbingCube V) = ⟨x + m, S⟩ := by rfl

/-- The base vertex of `translate m C` is `C.base + m`. -/
@[simp, grind =] theorem translate_base (m : V → ℤ) (C : PlumbingCube V) :
    (translate m C).base = C.base + m := by rfl

/-- Translating a plumbing cube preserves its direction set. -/
@[simp, grind =] theorem translate_directions (m : V → ℤ) (C : PlumbingCube V) :
    (translate m C).directions = C.directions := by rfl

/-- Translating by the zero vector is the identity equivalence on plumbing cubes. -/
@[simp] theorem translate_zero : translate (0 : V → ℤ) = Equiv.refl (PlumbingCube V) := by
  ext C v <;> simp

/-- Translating by a sum of lattice vectors composes the individual cube translations. -/
theorem translate_add (m n : V → ℤ) :
    translate (m + n) = (translate m).trans (translate n) := by ext C v <;> simp [add_assoc]

/-- Successive cube translations by `m` then `n` agree with translating by `m + n`. -/
@[simp] theorem translate_translate (m n : V → ℤ) (C : PlumbingCube V) :
    translate n (translate m C) = translate (m + n) C := by rw [translate_add, Equiv.trans_apply]

/-- The inverse of translating by `m` is translating by `-m`. -/
@[simp] theorem translate_symm (m : V → ℤ) : (translate m).symm = translate (-m) := by
  ext C v <;> simp [translate]

/-- Cube translation preserves the cubical dimension. -/
theorem dimension_translate (m : V → ℤ) (C : PlumbingCube V) :
    (translate m C).dimension = C.dimension := congrArg Finset.card (translate_directions m C)
end TranslateBasic

section TranslateFaces
variable {V : Type*} [DecidableEq V]
/-- Erasing a direction from a translated cube equals translating the direction-erased cube. -/
@[simp] theorem eraseDirection_translate (m : V → ℤ) (C : PlumbingCube V) (v : V) :
    (translate m C).eraseDirection v = translate m (C.eraseDirection v) := by ext w <;> simp

/-- Cube translation commutes with taking the lower codimension-one face in a present direction. -/
theorem lowerFace_translate (m : V → ℤ) (C : PlumbingCube V) (v : V) (hv : v ∈ C.directions) :
    (translate m C).lowerFace v (by rwa [translate_directions]) =
      translate m (C.lowerFace v hv) := by ext w <;> simp

/-- Cube translation commutes with taking the upper codimension-one face in a present direction. -/
theorem upperFace_translate (m : V → ℤ) (C : PlumbingCube V) (v : V) (hv : v ∈ C.directions) :
    (translate m C).upperFace v (by rwa [translate_directions]) =
      translate m (C.upperFace v hv) := by ext w <;> simp [add_right_comm]
end TranslateFaces

section TranslateVertices
variable {V : Type*} [DecidableEq V] [DecidableEq (V → ℤ)]
/-- A lattice point belongs to `(translate m C).vertices` iff `y - m ∈ C.vertices`. -/
@[simp] theorem mem_vertices_translate_iff (m : V → ℤ) (C : PlumbingCube V) (y : V → ℤ) :
    y ∈ (translate m C).vertices ↔ y - m ∈ C.vertices := by
  rw [mem_vertices, mem_vertices, translate_base, translate_directions]
  refine ⟨fun ⟨T, hTS, hTy⟩ ↦ ⟨T, hTS, ?_⟩, fun ⟨T, hTS, hTy⟩ ↦ ⟨T, hTS, ?_⟩⟩ <;>
    (ext v; have hv := congr_fun hTy v;
     simp only [PlumbingGraph.cubeVertex_apply, Pi.add_apply, Pi.sub_apply] at hv ⊢; omega)

/-- A shifted point `y + m` belongs to `(translate m C).vertices` iff `y ∈ C.vertices`. -/
theorem add_mem_vertices_translate_iff (m : V → ℤ) (C : PlumbingCube V) (y : V → ℤ) :
    y + m ∈ (translate m C).vertices ↔ y ∈ C.vertices := by
  rw [mem_vertices_translate_iff, add_sub_cancel_right]

/-- Translating a cube shifts its finite vertex set by `m`. -/
theorem vertices_translate (m : V → ℤ) (C : PlumbingCube V) :
    (translate m C).vertices = C.vertices.image (· + m) := by
  ext y; rw [mem_vertices_translate_iff, Finset.mem_image]
  refine ⟨fun hy ↦ ⟨y - m, hy, sub_add_cancel y m⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
  subst hxy; rwa [add_sub_cancel_right]
end TranslateVertices

section TranslateWeight
variable {V : Type*} [DecidableEq V] [Fintype V]
/-- Shifting a characteristic covector `k` by `2 A m` translates the characteristic cube weight by
`m` up to the constant `-χ_k(m)`. -/
theorem characteristicWeight_add_two_mulVec_eq_sub (P : PlumbingGraph V)
    (k : P.characteristicVectors) (m : V → ℤ) (C : PlumbingCube V) :
    characteristicWeight P
        ⟨fun v ↦ k.val v + 2 * (P.intersectionMatrix.mulVec m) v, k.property.add_two_mul⟩ C =
      characteristicWeight P k (translate m C) - P.characteristicWeight k m := by
  classical
  rw [characteristicWeight_def, characteristicWeight_def, translate_base, translate_directions]
  apply le_antisymm
  · apply P.characteristicCubeWeight_le
    intro y hy; rw [P.characteristicWeight_add_two_mulVec_eq_sub k m y]
    have hym : y + m ∈ PlumbingGraph.cubeVertices (C.base + m) C.directions := by
      have hyC : y ∈ C.vertices := by rwa [vertices_def]
      have hymC := (add_mem_vertices_translate_iff m C y).mpr hyC
      rwa [vertices_def, translate_base, translate_directions] at hymC
    exact sub_le_sub_right (P.characteristicWeight_le_characteristicCubeWeight k hym) _
  · have hle : P.characteristicCubeWeight k (C.base + m) C.directions ≤
        P.characteristicCubeWeight
            ⟨fun v ↦ k.val v + 2 * (P.intersectionMatrix.mulVec m) v, k.property.add_two_mul⟩
            C.base C.directions + P.characteristicWeight k m := by
      apply P.characteristicCubeWeight_le k
      intro z hz
      have hzm : z - m ∈ PlumbingGraph.cubeVertices C.base C.directions := by
        have hzT : z ∈ (translate m C).vertices := by
          rwa [vertices_def, translate_base, translate_directions]
        have hzmC := (mem_vertices_translate_iff m C z).mp hzT
        rwa [vertices_def] at hzmC
      have hwt := P.characteristicWeight_add_two_mulVec_eq_sub k m (z - m)
      rw [sub_add_cancel] at hwt
      have hbound := P.characteristicWeight_le_characteristicCubeWeight
        ⟨fun v ↦ k.val v + 2 * (P.intersectionMatrix.mulVec m) v, k.property.add_two_mul⟩ hzm
      omega
    omega

/-- Shifting `k` by `2 A m` and translating the cube by `m` preserves the lower-face exponent. -/
@[simp] theorem characteristicLowerFaceExponent_add_two_mulVec (P : PlumbingGraph V)
    (k : P.characteristicVectors) (m : V → ℤ) (C : PlumbingCube V) (v : V) :
    characteristicLowerFaceExponent P
        ⟨fun w ↦ k.val w + 2 * (P.intersectionMatrix.mulVec m) w, k.property.add_two_mul⟩ C v =
      characteristicLowerFaceExponent P k (translate m C) v := by
  apply Nat.cast_injective (R := ℤ)
  rw [characteristicLowerFaceExponent_natCast, characteristicLowerFaceExponent_natCast,
    characteristicWeight_add_two_mulVec_eq_sub, characteristicWeight_add_two_mulVec_eq_sub,
    eraseDirection_translate]; omega

/-- Shifting `k` by `2 A m` and translating the cube by `m` preserves the upper-face exponent. -/
theorem characteristicUpperFaceExponent_add_two_mulVec (P : PlumbingGraph V)
    (k : P.characteristicVectors) (m : V → ℤ) (C : PlumbingCube V) {v : V}
    (hv : v ∈ C.directions) :
    characteristicUpperFaceExponent P
        ⟨fun w ↦ k.val w + 2 * (P.intersectionMatrix.mulVec m) w, k.property.add_two_mul⟩ C hv =
      characteristicUpperFaceExponent P k (translate m C) (v := v)
        (by rwa [translate_directions]) := by
  apply Nat.cast_injective (R := ℤ)
  rw [characteristicUpperFaceExponent_natCast, characteristicUpperFaceExponent_natCast,
    characteristicWeight_add_two_mulVec_eq_sub, characteristicWeight_add_two_mulVec_eq_sub,
    upperFace_translate m C v hv]; omega
end TranslateWeight

section ReflectBasic
variable {V : Type*} [DecidableEq V]
/-- Antipodal reflection of plumbing cubes across the origin, sending `(x, S)` to
`(-x - ∑ v ∈ S, E_v, S)` so that `(reflect C).vertices` is `-C.vertices`. -/
def reflect : PlumbingCube V ≃ PlumbingCube V where
  toFun C := { base := -C.base - ∑ v ∈ C.directions, Pi.single v 1, directions := C.directions }
  invFun C := { base := -C.base - ∑ v ∈ C.directions, Pi.single v 1, directions := C.directions }
  left_inv C := by ext v <;> simp
  right_inv C := by ext v <;> simp

/-- Defining formula for `PlumbingCube.reflect`. -/
theorem reflect_def (C : PlumbingCube V) :
    reflect C =
      { base := -C.base - ∑ v ∈ C.directions, Pi.single v 1, directions := C.directions } := by rfl

/-- Antipodal reflection of a cube `⟨x, S⟩` has base `-x - ∑ v ∈ S, Pi.single v 1` and direction
set `S`. -/
@[simp, grind =] theorem reflect_mk (x : V → ℤ) (S : Finset V) :
    reflect (⟨x, S⟩ : PlumbingCube V) = ⟨-x - ∑ v ∈ S, Pi.single v 1, S⟩ := by rfl

/-- The base vertex of `reflect C` is `-C.base - ∑ v ∈ C.directions, Pi.single v 1`. -/
@[simp, grind =] theorem reflect_base (C : PlumbingCube V) :
    (reflect C).base = -C.base - ∑ v ∈ C.directions, Pi.single v 1 := by rfl

/-- Antipodal reflection preserves the direction set of a plumbing cube. -/
@[simp, grind =] theorem reflect_directions (C : PlumbingCube V) :
    (reflect C).directions = C.directions := by rfl

/-- Antipodal cube reflection is an involution. -/
@[simp] theorem reflect_reflect (C : PlumbingCube V) : reflect (reflect C) = C := reflect.left_inv C

/-- `PlumbingCube.reflect` is involutive as a self-map. -/
theorem reflect_involutive : Function.Involutive (reflect (V := V)) := reflect_reflect

/-- Antipodal cube reflection is its own inverse equivalence. -/
@[simp] theorem reflect_symm : (reflect (V := V)).symm = reflect := by rfl

/-- Antipodal cube reflection preserves cubical dimension. -/
theorem dimension_reflect (C : PlumbingCube V) :
    (reflect C).dimension = C.dimension := congrArg Finset.card (reflect_directions C)

/-- Dihedral relation between cube reflection and lattice translation. -/
theorem reflect_translate (m : V → ℤ) (C : PlumbingCube V) :
    reflect (translate m C) = translate (-m) (reflect C) := by
  ext v <;> simp [sub_eq_add_neg, add_left_comm, add_comm]

/-- Antipodal reflection sends the lower face in direction `v` to the reflected upper face. -/
theorem lowerFace_reflect (C : PlumbingCube V) (v : V) (hv : v ∈ C.directions) :
    (reflect C).lowerFace v (by rwa [reflect_directions]) = reflect (C.upperFace v hv) := by
  apply PlumbingCube.ext
  · simp only [lowerFace_base, reflect_base, upperFace_base, upperFace_directions]
    rw [← Finset.add_sum_erase C.directions (fun w ↦ Pi.single w (1 : ℤ)) hv]; abel
  · simp

/-- Antipodal reflection sends the upper face in direction `v` to the reflected lower face. -/
theorem upperFace_reflect (C : PlumbingCube V) (v : V) (hv : v ∈ C.directions) :
    (reflect C).upperFace v (by rwa [reflect_directions]) = reflect (C.lowerFace v hv) := by
  apply PlumbingCube.ext
  · simp only [upperFace_base, reflect_base, lowerFace_base, lowerFace_directions]
    rw [← Finset.add_sum_erase C.directions (fun w ↦ Pi.single w (1 : ℤ)) hv]; abel
  · simp
end ReflectBasic

section ReflectVertices
variable {V : Type*} [DecidableEq V] [DecidableEq (V → ℤ)]

private theorem neg_mem_vertices_of_mem_reflect {C : PlumbingCube V} {y : V → ℤ}
    (hy : y ∈ (reflect C).vertices) : -y ∈ C.vertices := by
  rw [mem_vertices, reflect_base, reflect_directions] at hy; rw [mem_vertices]
  obtain ⟨U, hUS, hUy⟩ := hy
  refine ⟨C.directions \ U, Finset.sdiff_subset, ?_⟩
  ext v; have hv := congr_fun hUy v
  simp only [PlumbingGraph.cubeVertex_apply, Pi.sub_apply, Pi.neg_apply,
    Finset.sum_apply, Finset.sum_pi_single, Finset.mem_sdiff] at hv ⊢
  by_cases hvU : v ∈ U
  · have hvS : v ∈ C.directions := hUS hvU
    simp only [hvU, hvS, not_true_eq_false, and_false, ↓reduceIte] at hv ⊢; omega
  · by_cases hvS : v ∈ C.directions <;>
      simp only [hvU, hvS, not_false_eq_true, and_self, false_and, ↓reduceIte] at hv ⊢ <;> omega

/-- A lattice point belongs to `(reflect C).vertices` iff `-y ∈ C.vertices`. -/
@[simp] theorem mem_vertices_reflect_iff (C : PlumbingCube V) (y : V → ℤ) :
    y ∈ (reflect C).vertices ↔ -y ∈ C.vertices := by
  refine ⟨neg_mem_vertices_of_mem_reflect, fun hny ↦ ?_⟩
  rw [← reflect_reflect C] at hny
  simpa only [neg_neg] using neg_mem_vertices_of_mem_reflect hny

/-- A negated lattice point `-y` belongs to `(reflect C).vertices` iff `y ∈ C.vertices`. -/
theorem neg_mem_vertices_reflect_iff (C : PlumbingCube V) (y : V → ℤ) :
    -y ∈ (reflect C).vertices ↔ y ∈ C.vertices := by rw [mem_vertices_reflect_iff, neg_neg]

/-- Antipodal reflection negates the finite vertex set of a plumbing cube. -/
theorem vertices_reflect (C : PlumbingCube V) :
    (reflect C).vertices = C.vertices.image Neg.neg := by
  ext y; rw [mem_vertices_reflect_iff, Finset.mem_image]
  refine ⟨fun hy ↦ ⟨-y, hy, neg_neg y⟩, fun ⟨x, hx, hxy⟩ ↦ ?_⟩
  subst hxy; rwa [neg_neg]
end ReflectVertices

section ReflectWeight
variable {V : Type*} [DecidableEq V] [Fintype V]

private theorem characteristicWeight_conjugate_reflect_le (P : PlumbingGraph V)
    (k : P.characteristicVectors) (C : PlumbingCube V) :
    characteristicWeight P (P.conjugate k) (reflect C) ≤ characteristicWeight P k C := by
  classical
  rw [characteristicWeight_def, characteristicWeight_def]
  apply P.characteristicCubeWeight_le (P.conjugate k)
  intro y hy
  have hny : -y ∈ PlumbingGraph.cubeVertices C.base C.directions := by
    have hyR : y ∈ (reflect C).vertices := by rwa [vertices_def]
    have hnyC := (mem_vertices_reflect_iff C y).mp hyR
    rwa [vertices_def] at hnyC
  have hconj := P.characteristicWeight_conjugate_neg k (-y)
  rw [neg_neg] at hconj; rw [hconj]
  exact P.characteristicWeight_le_characteristicCubeWeight k hny

/-- Conjugating a characteristic covector while antipodally reflecting the plumbing cube leaves the
characteristic cube weight unchanged. -/
@[simp] theorem characteristicWeight_conjugate_reflect (P : PlumbingGraph V)
    (k : P.characteristicVectors) (C : PlumbingCube V) :
    characteristicWeight P (P.conjugate k) (reflect C) = characteristicWeight P k C := by
  apply le_antisymm (characteristicWeight_conjugate_reflect_le P k C)
  have h := characteristicWeight_conjugate_reflect_le P (P.conjugate k) (reflect C)
  rwa [P.conjugate_conjugate, reflect_reflect] at h

/-- Under `Spin^c` conjugation and antipodal cube reflection, the lower-face `U`-exponent becomes
the original cube's upper-face `U`-exponent. -/
theorem characteristicLowerFaceExponent_conjugate_reflect (P : PlumbingGraph V)
    (k : P.characteristicVectors) (C : PlumbingCube V) {v : V} (hv : v ∈ C.directions) :
    characteristicLowerFaceExponent P (P.conjugate k) (reflect C) v =
      characteristicUpperFaceExponent P k C hv := by
  apply Nat.cast_injective (R := ℤ)
  rw [characteristicLowerFaceExponent_natCast_lowerFace P (P.conjugate k) (reflect C)
      (by rwa [reflect_directions]),
    lowerFace_reflect C v hv, characteristicWeight_conjugate_reflect,
    characteristicWeight_conjugate_reflect, characteristicUpperFaceExponent_natCast]

/-- Under `Spin^c` conjugation and antipodal cube reflection, the upper-face `U`-exponent becomes
the original cube's lower-face `U`-exponent. -/
theorem characteristicUpperFaceExponent_conjugate_reflect (P : PlumbingGraph V)
    (k : P.characteristicVectors) (C : PlumbingCube V) {v : V} (hv : v ∈ C.directions) :
    characteristicUpperFaceExponent P (P.conjugate k) (reflect C) (v := v)
        (by rwa [reflect_directions]) =
      characteristicLowerFaceExponent P k C v := by
  have h := characteristicLowerFaceExponent_conjugate_reflect P (P.conjugate k) (reflect C)
    (v := v) (by rwa [reflect_directions])
  rw [P.conjugate_conjugate, reflect_reflect] at h; exact h.symm
end ReflectWeight
end PlumbingCube

/-! ### Chain-level `𝔽₂[U]`-linear equivalences -/

namespace PlumbingChain
section TranslateChain
variable {V : Type*}

private theorem domLCongr_mem_degreePart_of_dimension_eq (e : PlumbingCube V ≃ PlumbingCube V)
    (hdim : ∀ C : PlumbingCube V, (e C).dimension = C.dimension) {q : ℕ} {c : PlumbingChain V}
    (hc : c ∈ degreePart V q) :
    (Finsupp.domLCongr e : PlumbingChain V ≃ₗ[PlumbingCoefficient] PlumbingChain V) c ∈
      degreePart V q := by
  rw [mem_degreePart] at hc ⊢; intro D hD
  rw [Finsupp.mem_support_iff, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply, ← Finsupp.mem_support_iff] at hD
  have hsymm := hdim (e.symm D); rw [e.apply_symm_apply] at hsymm
  exact hsymm.trans (hc (e.symm D) hD)

/-- `𝔽₂[U]`-linear chain automorphism induced by translating plumbing cubes by `m : V → ℤ`. -/
noncomputable def translateChainEquiv (m : V → ℤ) :
    PlumbingChain V ≃ₗ[PlumbingCoefficient] PlumbingChain V :=
  Finsupp.domLCongr (PlumbingCube.translate m)

/-- Defining formula for `PlumbingChain.translateChainEquiv`. -/
theorem translateChainEquiv_def (m : V → ℤ) :
    translateChainEquiv m =
      (Finsupp.domLCongr (PlumbingCube.translate m) :
        PlumbingChain V ≃ₗ[PlumbingCoefficient] PlumbingChain V) := by rfl

/-- Translating a single cube generator `Finsupp.single C a` translates the cube `C` by `m`. -/
@[simp] theorem translateChainEquiv_single (m : V → ℤ) (C : PlumbingCube V)
    (a : PlumbingCoefficient) :
    translateChainEquiv m (Finsupp.single C a) =
      Finsupp.single (PlumbingCube.translate m C) a := by simp [translateChainEquiv]

/-- Coefficient of a translated chain `translateChainEquiv m c` at a cube `D`. -/
theorem translateChainEquiv_apply (m : V → ℤ) (c : PlumbingChain V) (D : PlumbingCube V) :
    translateChainEquiv m c D = c (PlumbingCube.translate (-m) D) := by
  rw [translateChainEquiv, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply, PlumbingCube.translate_symm]

/-- Translating chains by the zero vector is the identity linear equivalence. -/
@[simp] theorem translateChainEquiv_zero :
    translateChainEquiv (0 : V → ℤ) = LinearEquiv.refl PlumbingCoefficient (PlumbingChain V) :=
  LinearEquiv.ext fun c ↦ Finsupp.ext fun D ↦ by simp [translateChainEquiv_apply]

/-- Chain translations compose additively in the translation vector. -/
theorem translateChainEquiv_add (m n : V → ℤ) :
    translateChainEquiv (m + n) = (translateChainEquiv m).trans (translateChainEquiv n) :=
  LinearEquiv.ext fun c ↦ Finsupp.ext fun D ↦ by
    simp [translateChainEquiv_apply, neg_add_rev, add_comm]

/-- Successive chain translations by `m` then `n` agree with translating by `m + n`. -/
@[simp] theorem translateChainEquiv_translateChainEquiv (m n : V → ℤ) (c : PlumbingChain V) :
    translateChainEquiv n (translateChainEquiv m c) = translateChainEquiv (m + n) c := by
  rw [translateChainEquiv_add, LinearEquiv.trans_apply]

/-- The inverse of `translateChainEquiv m` is `translateChainEquiv (-m)`. -/
@[simp] theorem translateChainEquiv_symm (m : V → ℤ) :
    (translateChainEquiv m).symm = translateChainEquiv (-m) := by
  rw [translateChainEquiv, translateChainEquiv, Finsupp.domLCongr_symm,
    PlumbingCube.translate_symm]

/-- Translating a chain preserves cubical degree `q`. -/
theorem translateChainEquiv_mem_degreePart (m : V → ℤ) {q : ℕ} {c : PlumbingChain V}
    (hc : c ∈ degreePart V q) : translateChainEquiv m c ∈ degreePart V q :=
  domLCongr_mem_degreePart_of_dimension_eq (PlumbingCube.translate m)
    (PlumbingCube.dimension_translate m) hc

/-- A translated chain lies in `degreePart V q` iff the original chain does. -/
theorem translateChainEquiv_mem_degreePart_iff (m : V → ℤ) (q : ℕ) (c : PlumbingChain V) :
    translateChainEquiv m c ∈ degreePart V q ↔ c ∈ degreePart V q :=
  ⟨fun h ↦ by simpa using translateChainEquiv_mem_degreePart (-m) h,
    translateChainEquiv_mem_degreePart m⟩

/-- Degreewise `𝔽₂[U]`-linear chain equivalence in cubical degree `q` induced by translating
plumbing cubes by `m`. -/
noncomputable def translateDegreeEquiv (m : V → ℤ) (q : ℕ) :
    degreePart V q ≃ₗ[PlumbingCoefficient] degreePart V q where
  toFun c := ⟨translateChainEquiv m c.1, translateChainEquiv_mem_degreePart m c.2⟩
  map_add' c d := Subtype.ext (map_add (translateChainEquiv m) c.1 d.1)
  map_smul' a c := Subtype.ext (map_smul (translateChainEquiv m) a c.1)
  invFun c := ⟨translateChainEquiv (-m) c.1, translateChainEquiv_mem_degreePart (-m) c.2⟩
  left_inv c := Subtype.ext (by simp)
  right_inv c := Subtype.ext (by simp)

/-- Underlying chain of `translateDegreeEquiv m q c`. -/
@[simp] theorem translateDegreeEquiv_apply (m : V → ℤ) (q : ℕ) (c : degreePart V q) :
    (translateDegreeEquiv m q c : PlumbingChain V) = translateChainEquiv m c := by rfl

/-- Degreewise chain translation by the zero vector is the identity equivalence. -/
@[simp] theorem translateDegreeEquiv_zero (q : ℕ) :
    translateDegreeEquiv (0 : V → ℤ) q = LinearEquiv.refl PlumbingCoefficient (degreePart V q) := by
  ext c; simp

/-- Degreewise chain translations compose additively in the translation vector. -/
theorem translateDegreeEquiv_add (m n : V → ℤ) (q : ℕ) :
    translateDegreeEquiv (m + n) q =
      (translateDegreeEquiv m q).trans (translateDegreeEquiv n q) := by ext c; simp

/-- The inverse of `translateDegreeEquiv m q` is `translateDegreeEquiv (-m) q`. -/
@[simp] theorem translateDegreeEquiv_symm (m : V → ℤ) (q : ℕ) :
    (translateDegreeEquiv m q).symm = translateDegreeEquiv (-m) q := by
  ext c; simp [translateDegreeEquiv]
end TranslateChain

section ReflectChain
variable {V : Type*} [DecidableEq V]
/-- Involutive `𝔽₂[U]`-linear chain automorphism induced by antipodal cube reflection. -/
noncomputable def reflectChainEquiv :
    PlumbingChain V ≃ₗ[PlumbingCoefficient] PlumbingChain V :=
  Finsupp.domLCongr PlumbingCube.reflect

/-- Defining formula for `PlumbingChain.reflectChainEquiv`. -/
theorem reflectChainEquiv_def :
    (reflectChainEquiv (V := V)) = Finsupp.domLCongr PlumbingCube.reflect := by rfl

/-- Reflecting a single cube generator `Finsupp.single C a` reflects the cube `C`. -/
@[simp] theorem reflectChainEquiv_single (C : PlumbingCube V) (a : PlumbingCoefficient) :
    reflectChainEquiv (Finsupp.single C a) = Finsupp.single (PlumbingCube.reflect C) a := by
  simp [reflectChainEquiv]

/-- Coefficient of a reflected chain `reflectChainEquiv c` at a cube `D`. -/
theorem reflectChainEquiv_apply (c : PlumbingChain V) (D : PlumbingCube V) :
    reflectChainEquiv c D = c (PlumbingCube.reflect D) := by
  rw [reflectChainEquiv, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply, PlumbingCube.reflect_symm]

/-- Antipodal chain reflection is its own inverse equivalence. -/
@[simp] theorem reflectChainEquiv_symm : (reflectChainEquiv (V := V)).symm = reflectChainEquiv := by
  rw [reflectChainEquiv, Finsupp.domLCongr_symm, PlumbingCube.reflect_symm]

/-- Antipodal chain reflection is an involution. -/
@[simp] theorem reflectChainEquiv_reflectChainEquiv (c : PlumbingChain V) :
    reflectChainEquiv (reflectChainEquiv c) = c := by
  simpa using (reflectChainEquiv (V := V)).symm_apply_apply c

/-- Antipodal reflection of chains preserves cubical degree `q`. -/
theorem reflectChainEquiv_mem_degreePart {q : ℕ} {c : PlumbingChain V}
    (hc : c ∈ degreePart V q) : reflectChainEquiv c ∈ degreePart V q :=
  domLCongr_mem_degreePart_of_dimension_eq PlumbingCube.reflect
    PlumbingCube.dimension_reflect hc

/-- A reflected chain lies in `degreePart V q` iff the original chain does. -/
theorem reflectChainEquiv_mem_degreePart_iff (q : ℕ) (c : PlumbingChain V) :
    reflectChainEquiv c ∈ degreePart V q ↔ c ∈ degreePart V q :=
  ⟨fun h ↦ by simpa using reflectChainEquiv_mem_degreePart h, reflectChainEquiv_mem_degreePart⟩

/-- Degreewise involutive `𝔽₂[U]`-linear chain equivalence in cubical degree `q` induced by
antipodal cube reflection. -/
noncomputable def reflectDegreeEquiv (q : ℕ) :
    degreePart V q ≃ₗ[PlumbingCoefficient] degreePart V q where
  toFun c := ⟨reflectChainEquiv c.1, reflectChainEquiv_mem_degreePart c.2⟩
  map_add' c d := Subtype.ext (map_add reflectChainEquiv c.1 d.1)
  map_smul' a c := Subtype.ext (map_smul reflectChainEquiv a c.1)
  invFun c := ⟨reflectChainEquiv c.1, reflectChainEquiv_mem_degreePart c.2⟩
  left_inv c := Subtype.ext (by simp)
  right_inv c := Subtype.ext (by simp)

/-- Underlying chain of `reflectDegreeEquiv q c`. -/
@[simp] theorem reflectDegreeEquiv_apply (q : ℕ) (c : degreePart V q) :
    (reflectDegreeEquiv q c : PlumbingChain V) = reflectChainEquiv c := by rfl

/-- Degreewise antipodal chain reflection is its own inverse equivalence. -/
@[simp] theorem reflectDegreeEquiv_symm (q : ℕ) :
    (reflectDegreeEquiv (V := V) q).symm = reflectDegreeEquiv q := by rfl

/-- Degreewise antipodal chain reflection is an involution. -/
@[simp] theorem reflectDegreeEquiv_reflectDegreeEquiv (q : ℕ) (c : degreePart V q) :
    reflectDegreeEquiv q (reflectDegreeEquiv q c) = c := Subtype.ext (by simp)
end ReflectChain
end PlumbingChain

/-! ### `Spin^c` equivalence, differential commutation, and augmentation invariance -/

namespace PlumbingGraph
section SpinCAndIntertwining
variable {V : Type*} [DecidableEq V] [Fintype V]
/-- Shifting a characteristic covector by `2 A m` produces a `Spin^c`-equivalent representative. -/
theorem isSpinCEquivalent_add_two_mulVec (P : PlumbingGraph V) (k : P.characteristicVectors)
    (m : V → ℤ) :
    P.IsSpinCEquivalent k
      ⟨fun v ↦ k.val v + 2 * (P.intersectionMatrix.mulVec m) v, k.property.add_two_mul⟩ :=
  (P.isSpinCEquivalent_iff _ _).mpr ⟨m, rfl⟩

/-- Chosen integral lattice vector witnessing `P.IsSpinCEquivalent k l` via `l = k + 2 A m`. -/
noncomputable def IsSpinCEquivalent.translationVector {P : PlumbingGraph V}
    {k l : P.characteristicVectors} (h : P.IsSpinCEquivalent k l) : V → ℤ :=
  ((P.isSpinCEquivalent_iff k l).mp h).choose

/-- Coordinate specification of `IsSpinCEquivalent.translationVector`. -/
theorem IsSpinCEquivalent.translationVector_spec {P : PlumbingGraph V}
    {k l : P.characteristicVectors} (h : P.IsSpinCEquivalent k l) :
    l.val = fun v ↦ k.val v + 2 * (P.intersectionMatrix.mulVec h.translationVector) v :=
  ((P.isSpinCEquivalent_iff k l).mp h).choose_spec

/-- Subtype equality expressing `l` as `k + 2 A h.translationVector`. -/
theorem IsSpinCEquivalent.eq_add_two_mulVec {P : PlumbingGraph V}
    {k l : P.characteristicVectors} (h : P.IsSpinCEquivalent k l) :
    l = ⟨fun v ↦ k.val v + 2 * (P.intersectionMatrix.mulVec h.translationVector) v,
      k.property.add_two_mul⟩ := Subtype.ext h.translationVector_spec

/-- Translating a generator differential for `k + 2 A m` by `m` yields the generator differential
for `k` on the translated cube. -/
theorem translateChainEquiv_latticeDifferentialOnGenerator_add_two_mulVec (P : PlumbingGraph V)
    (k : P.characteristicVectors) (m : V → ℤ) (C : PlumbingCube V) :
    PlumbingChain.translateChainEquiv m
        (P.latticeDifferentialOnGenerator
          ⟨fun v ↦ k.val v + 2 * (P.intersectionMatrix.mulVec m) v, k.property.add_two_mul⟩ C) =
      P.latticeDifferentialOnGenerator k (PlumbingCube.translate m C) := by
  rw [P.latticeDifferentialOnGenerator_def, P.latticeDifferentialOnGenerator_def, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_add, PlumbingChain.translateChainEquiv_single, PlumbingChain.translateChainEquiv_single,
    ← PlumbingCube.lowerFace_translate m C v.1 v.2, ← PlumbingCube.upperFace_translate m C v.1 v.2,
    PlumbingCube.characteristicLowerFaceExponent_add_two_mulVec,
    PlumbingCube.characteristicUpperFaceExponent_add_two_mulVec]

/-- Chain translation by `m` intertwines the total lattice differential for `k + 2 A m` with the
total lattice differential for `k`. -/
theorem translateChainEquiv_comp_latticeDifferential_add_two_mulVec (P : PlumbingGraph V)
    (k : P.characteristicVectors) (m : V → ℤ) :
    (PlumbingChain.translateChainEquiv m).toLinearMap.comp
        (P.latticeDifferential
          ⟨fun v ↦ k.val v + 2 * (P.intersectionMatrix.mulVec m) v, k.property.add_two_mul⟩) =
      (P.latticeDifferential k).comp (PlumbingChain.translateChainEquiv m).toLinearMap := by
  refine Finsupp.lhom_ext' fun C ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
    latticeDifferential_single, one_smul, PlumbingChain.translateChainEquiv_single]
  exact P.translateChainEquiv_latticeDifferentialOnGenerator_add_two_mulVec k m C

/-- Pointwise form of `translateChainEquiv_comp_latticeDifferential_add_two_mulVec` on a chain
`c`. -/
theorem translateChainEquiv_latticeDifferential_add_two_mulVec (P : PlumbingGraph V)
    (k : P.characteristicVectors) (m : V → ℤ) (c : PlumbingChain V) :
    PlumbingChain.translateChainEquiv m
        (P.latticeDifferential
          ⟨fun v ↦ k.val v + 2 * (P.intersectionMatrix.mulVec m) v, k.property.add_two_mul⟩ c) =
      P.latticeDifferential k (PlumbingChain.translateChainEquiv m c) :=
  DFunLike.congr_fun (P.translateChainEquiv_comp_latticeDifferential_add_two_mulVec k m) c

/-- Degreewise chain translation by `m` intertwines the graded lattice differential for `k + 2 A m`
with the graded lattice differential for `k`. -/
theorem translateDegreeEquiv_comp_latticeDifferentialDegree_add_two_mulVec (P : PlumbingGraph V)
    (k : P.characteristicVectors) (m : V → ℤ) (q : ℕ) :
    (PlumbingChain.translateDegreeEquiv m q).toLinearMap.comp
        (P.latticeDifferentialDegree
          ⟨fun v ↦ k.val v + 2 * (P.intersectionMatrix.mulVec m) v, k.property.add_two_mul⟩ q) =
      (P.latticeDifferentialDegree k q).comp
        (PlumbingChain.translateDegreeEquiv m (q + 1)).toLinearMap := by
  apply LinearMap.ext; intro c; apply Subtype.ext
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, PlumbingChain.translateDegreeEquiv_apply,
    latticeDifferentialDegree_apply]
  exact P.translateChainEquiv_latticeDifferential_add_two_mulVec k m c.1

/-- On a negative-definite plumbing, cube translation by `m` preserves the lattice augmentation
coefficient between `k + 2 A m` and `k`. -/
theorem latticeAugmentationCoefficient_translate_eq_add_two_mulVec (P : PlumbingGraph V)
    (hP : P.IsNegativeDefinite) (k : P.characteristicVectors) (m : V → ℤ) (C : PlumbingCube V) :
    P.latticeAugmentationCoefficient k (PlumbingCube.translate m C) =
      P.latticeAugmentationCoefficient
        ⟨fun v ↦ k.val v + 2 * (P.intersectionMatrix.mulVec m) v, k.property.add_two_mul⟩ C := by
  by_cases hC : C.directions = ∅
  · have hT : (PlumbingCube.translate m C).directions = ∅ := by simpa using hC
    rw [P.latticeAugmentationCoefficient_of_directions_eq_empty k hT,
      P.latticeAugmentationCoefficient_of_directions_eq_empty _ hC,
      P.characteristicWeight_add_two_mulVec_eq_sub k m C.base,
      P.sInfCharacteristicWeight_add_two_mulVec hP k m, PlumbingCube.translate_base]
    congr 2; omega
  · have hT : (PlumbingCube.translate m C).directions ≠ ∅ := by simpa using hC
    rw [P.latticeAugmentationCoefficient_of_directions_ne_empty k hT,
      P.latticeAugmentationCoefficient_of_directions_ne_empty _ hC]

/-- On a negative-definite plumbing, chain translation by `m` intertwines the lattice
augmentations of `k + 2 A m` and `k`. -/
theorem latticeAugmentation_comp_translateChainEquiv_eq_add_two_mulVec (P : PlumbingGraph V)
    (hP : P.IsNegativeDefinite) (k : P.characteristicVectors) (m : V → ℤ) :
    (P.latticeAugmentation k).comp (PlumbingChain.translateChainEquiv m).toLinearMap =
      P.latticeAugmentation
        ⟨fun v ↦ k.val v + 2 * (P.intersectionMatrix.mulVec m) v, k.property.add_two_mul⟩ := by
  refine Finsupp.lhom_ext' fun C ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
    PlumbingChain.translateChainEquiv_single, latticeAugmentation_single, one_mul]
  exact P.latticeAugmentationCoefficient_translate_eq_add_two_mulVec hP k m C

/-- Pointwise form of `latticeAugmentation_comp_translateChainEquiv_eq_add_two_mulVec` on a
negative-definite plumbing. -/
theorem latticeAugmentation_translateChainEquiv_eq_add_two_mulVec (P : PlumbingGraph V)
    (hP : P.IsNegativeDefinite) (k : P.characteristicVectors) (m : V → ℤ) (c : PlumbingChain V) :
    P.latticeAugmentation k (PlumbingChain.translateChainEquiv m c) =
      P.latticeAugmentation
        ⟨fun v ↦ k.val v + 2 * (P.intersectionMatrix.mulVec m) v, k.property.add_two_mul⟩ c :=
  DFunLike.congr_fun (P.latticeAugmentation_comp_translateChainEquiv_eq_add_two_mulVec hP k m) c

/-- For `h : P.IsSpinCEquivalent k l`, inverse chain translation by `-h.translationVector`
intertwines `P.latticeDifferential k` with `P.latticeDifferential l`. -/
theorem IsSpinCEquivalent.translateChainEquiv_comp_latticeDifferential {P : PlumbingGraph V}
    {k l : P.characteristicVectors} (h : P.IsSpinCEquivalent k l) :
    (PlumbingChain.translateChainEquiv (-h.translationVector)).toLinearMap.comp
        (P.latticeDifferential k) =
      (P.latticeDifferential l).comp
        (PlumbingChain.translateChainEquiv (-h.translationVector)).toLinearMap := by
  refine Finsupp.lhom_ext' fun C ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe]
  have hl := h.eq_add_two_mulVec
  have hcomm := P.translateChainEquiv_latticeDifferential_add_two_mulVec k h.translationVector
    (PlumbingChain.translateChainEquiv (-h.translationVector) (Finsupp.single C 1))
  rw [← hl, PlumbingChain.translateChainEquiv_translateChainEquiv, neg_add_cancel,
    PlumbingChain.translateChainEquiv_zero, LinearEquiv.refl_apply] at hcomm
  have hinv := congrArg (PlumbingChain.translateChainEquiv (-h.translationVector)) hcomm
  rwa [PlumbingChain.translateChainEquiv_translateChainEquiv, add_neg_cancel,
    PlumbingChain.translateChainEquiv_zero, LinearEquiv.refl_apply, eq_comm] at hinv

/-- Pointwise form of `IsSpinCEquivalent.translateChainEquiv_comp_latticeDifferential` on a chain
`c`. -/
theorem IsSpinCEquivalent.translateChainEquiv_latticeDifferential {P : PlumbingGraph V}
    {k l : P.characteristicVectors} (h : P.IsSpinCEquivalent k l) (c : PlumbingChain V) :
    PlumbingChain.translateChainEquiv (-h.translationVector) (P.latticeDifferential k c) =
      P.latticeDifferential l (PlumbingChain.translateChainEquiv (-h.translationVector) c) :=
  DFunLike.congr_fun h.translateChainEquiv_comp_latticeDifferential c

/-- For `h : P.IsSpinCEquivalent k l`, degreewise translation by `-h.translationVector` intertwines
`P.latticeDifferentialDegree k q` with `P.latticeDifferentialDegree l q`. -/
theorem IsSpinCEquivalent.translateDegreeEquiv_comp_latticeDifferentialDegree {P : PlumbingGraph V}
    {k l : P.characteristicVectors} (h : P.IsSpinCEquivalent k l) (q : ℕ) :
    (PlumbingChain.translateDegreeEquiv (-h.translationVector) q).toLinearMap.comp
        (P.latticeDifferentialDegree k q) =
      (P.latticeDifferentialDegree l q).comp
        (PlumbingChain.translateDegreeEquiv (-h.translationVector) (q + 1)).toLinearMap := by
  apply LinearMap.ext; intro c; apply Subtype.ext
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, PlumbingChain.translateDegreeEquiv_apply,
    latticeDifferentialDegree_apply]
  exact h.translateChainEquiv_latticeDifferential c.1

/-- On a negative-definite plumbing, `h : P.IsSpinCEquivalent k l` intertwines the lattice
augmentations of `k` and `l` along `translateChainEquiv (-h.translationVector)`. -/
theorem IsSpinCEquivalent.latticeAugmentation_comp_translateChainEquiv {P : PlumbingGraph V}
    (hP : P.IsNegativeDefinite) {k l : P.characteristicVectors} (h : P.IsSpinCEquivalent k l) :
    (P.latticeAugmentation l).comp
        (PlumbingChain.translateChainEquiv (-h.translationVector)).toLinearMap =
      P.latticeAugmentation k := by
  refine Finsupp.lhom_ext' fun C ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe]
  have hl := h.eq_add_two_mulVec
  have haug := P.latticeAugmentation_translateChainEquiv_eq_add_two_mulVec hP k
    h.translationVector
    (PlumbingChain.translateChainEquiv (-h.translationVector) (Finsupp.single C 1))
  rw [← hl, PlumbingChain.translateChainEquiv_translateChainEquiv, neg_add_cancel,
    PlumbingChain.translateChainEquiv_zero, LinearEquiv.refl_apply] at haug
  exact haug.symm

/-- Pointwise form of `IsSpinCEquivalent.latticeAugmentation_comp_translateChainEquiv` on a
negative-definite plumbing. -/
theorem IsSpinCEquivalent.latticeAugmentation_translateChainEquiv {P : PlumbingGraph V}
    (hP : P.IsNegativeDefinite) {k l : P.characteristicVectors} (h : P.IsSpinCEquivalent k l)
    (c : PlumbingChain V) :
    P.latticeAugmentation l (PlumbingChain.translateChainEquiv (-h.translationVector) c) =
      P.latticeAugmentation k c :=
  DFunLike.congr_fun (h.latticeAugmentation_comp_translateChainEquiv hP) c

/-- Antipodal chain reflection sends the generator differential of `C` for `k` to the generator
differential of `reflect C` for `P.conjugate k`. -/
theorem reflectChainEquiv_latticeDifferentialOnGenerator (P : PlumbingGraph V)
    (k : P.characteristicVectors) (C : PlumbingCube V) :
    PlumbingChain.reflectChainEquiv (P.latticeDifferentialOnGenerator k C) =
      P.latticeDifferentialOnGenerator (P.conjugate k) (PlumbingCube.reflect C) := by
  rw [P.latticeDifferentialOnGenerator_def, P.latticeDifferentialOnGenerator_def, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_add, PlumbingChain.reflectChainEquiv_single, PlumbingChain.reflectChainEquiv_single,
    ← PlumbingCube.upperFace_reflect C v.1 v.2, ← PlumbingCube.lowerFace_reflect C v.1 v.2,
    ← PlumbingCube.characteristicUpperFaceExponent_conjugate_reflect P k C v.2,
    ← PlumbingCube.characteristicLowerFaceExponent_conjugate_reflect P k C v.2, add_comm]

/-- Antipodal chain reflection intertwines the total lattice differential for `k` with the total
lattice differential for `P.conjugate k`. -/
theorem reflectChainEquiv_comp_latticeDifferential (P : PlumbingGraph V)
    (k : P.characteristicVectors) :
    PlumbingChain.reflectChainEquiv.toLinearMap.comp (P.latticeDifferential k) =
      (P.latticeDifferential (P.conjugate k)).comp PlumbingChain.reflectChainEquiv.toLinearMap := by
  refine Finsupp.lhom_ext' fun C ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
    latticeDifferential_single, one_smul, PlumbingChain.reflectChainEquiv_single]
  exact P.reflectChainEquiv_latticeDifferentialOnGenerator k C

/-- Pointwise form of `reflectChainEquiv_comp_latticeDifferential` on a chain `c`. -/
theorem reflectChainEquiv_latticeDifferential (P : PlumbingGraph V)
    (k : P.characteristicVectors) (c : PlumbingChain V) :
    PlumbingChain.reflectChainEquiv (P.latticeDifferential k c) =
      P.latticeDifferential (P.conjugate k) (PlumbingChain.reflectChainEquiv c) :=
  DFunLike.congr_fun (P.reflectChainEquiv_comp_latticeDifferential k) c

/-- Degreewise antipodal reflection intertwines the graded lattice differential for `k` with the
graded lattice differential for `P.conjugate k`. -/
theorem reflectDegreeEquiv_comp_latticeDifferentialDegree (P : PlumbingGraph V)
    (k : P.characteristicVectors) (q : ℕ) :
    (PlumbingChain.reflectDegreeEquiv q).toLinearMap.comp (P.latticeDifferentialDegree k q) =
      (P.latticeDifferentialDegree (P.conjugate k) q).comp
        (PlumbingChain.reflectDegreeEquiv (q + 1)).toLinearMap := by
  apply LinearMap.ext; intro c; apply Subtype.ext
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, PlumbingChain.reflectDegreeEquiv_apply,
    latticeDifferentialDegree_apply]
  exact P.reflectChainEquiv_latticeDifferential k c.1

/-- Antipodal cube reflection preserves the lattice augmentation coefficient under `Spin^c`
conjugation, without any negative-definiteness assumption. -/
@[simp] theorem latticeAugmentationCoefficient_conjugate_reflect (P : PlumbingGraph V)
    (k : P.characteristicVectors) (C : PlumbingCube V) :
    P.latticeAugmentationCoefficient (P.conjugate k) (PlumbingCube.reflect C) =
      P.latticeAugmentationCoefficient k C := by
  by_cases hC : C.directions = ∅
  · have hR : (PlumbingCube.reflect C).directions = ∅ := by simpa using hC
    rw [P.latticeAugmentationCoefficient_of_directions_eq_empty _ hR,
      P.latticeAugmentationCoefficient_of_directions_eq_empty _ hC]
    simp [PlumbingCube.reflect_base, hC]
  · have hR : (PlumbingCube.reflect C).directions ≠ ∅ := by simpa using hC
    rw [P.latticeAugmentationCoefficient_of_directions_ne_empty _ hR,
      P.latticeAugmentationCoefficient_of_directions_ne_empty _ hC]

/-- Antipodal chain reflection intertwines the lattice augmentations of `k` and `P.conjugate k`. -/
theorem latticeAugmentation_conjugate_comp_reflectChainEquiv (P : PlumbingGraph V)
    (k : P.characteristicVectors) :
    (P.latticeAugmentation (P.conjugate k)).comp PlumbingChain.reflectChainEquiv.toLinearMap =
      P.latticeAugmentation k := by
  refine Finsupp.lhom_ext' fun C ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
    PlumbingChain.reflectChainEquiv_single, latticeAugmentation_single, one_mul,
    latticeAugmentationCoefficient_conjugate_reflect]

/-- Pointwise form of `latticeAugmentation_conjugate_comp_reflectChainEquiv` on a chain `c`. -/
@[simp] theorem latticeAugmentation_conjugate_reflectChainEquiv (P : PlumbingGraph V)
    (k : P.characteristicVectors) (c : PlumbingChain V) :
    P.latticeAugmentation (P.conjugate k) (PlumbingChain.reflectChainEquiv c) =
      P.latticeAugmentation k c :=
  DFunLike.congr_fun (P.latticeAugmentation_conjugate_comp_reflectChainEquiv k) c
end SpinCAndIntertwining

/-! ### Categorical chain-complex and homology isomorphisms -/

section CategoricalIsomorphisms
variable {V : Type*} [DecidableEq V] [Fintype V]

private noncomputable def latticeChainComplexIsoOfDegreeEquiv (P : PlumbingGraph V)
    {k l : P.characteristicVectors}
    (e : ∀ q, PlumbingChain.degreePart V q ≃ₗ[PlumbingCoefficient] PlumbingChain.degreePart V q)
    (he : ∀ q, (e q).toLinearMap.comp (P.latticeDifferentialDegree k q) =
      (P.latticeDifferentialDegree l q).comp (e (q + 1)).toLinearMap) :
    P.latticeChainComplex k ≅ P.latticeChainComplex l :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q ↦ eqToIso (P.latticeChainComplex_X k q) ≪≫ (e q).toModuleIso ≪≫
      eqToIso (P.latticeChainComplex_X l q).symm)
    (fun i j hij ↦ by
      simp only [ComplexShape.down_Rel] at hij; subst hij
      simp only [P.latticeChainComplex_d, Iso.trans_hom, eqToIso.hom,
        LinearEquiv.toModuleIso_hom, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
      rw [← Category.assoc (ModuleCat.ofHom _), ← ModuleCat.ofHom_comp,
        ← Category.assoc (ModuleCat.ofHom _), ← ModuleCat.ofHom_comp, (he j).symm])

private theorem moduleIso_comm_of_heq (P : PlumbingGraph V) {k l : P.characteristicVectors}
    {X₁ X₂ Y₁ Y₂ : ModuleCat PlumbingCoefficient} {d₁ : X₁ ⟶ X₂} {d₂ : Y₁ ⟶ Y₂}
    (hX₁ : X₁ = ModuleCat.of PlumbingCoefficient (PlumbingChain V))
    (hX₂ : X₂ = ModuleCat.of PlumbingCoefficient (PlumbingChain V))
    (hY₁ : Y₁ = ModuleCat.of PlumbingCoefficient (PlumbingChain V))
    (hY₂ : Y₂ = ModuleCat.of PlumbingCoefficient (PlumbingChain V))
    (hd₁ : HEq d₁ (ModuleCat.ofHom (P.latticeDifferential k)))
    (hd₂ : HEq d₂ (ModuleCat.ofHom (P.latticeDifferential l)))
    (e : PlumbingChain V ≃ₗ[PlumbingCoefficient] PlumbingChain V)
    (he : e.toLinearMap.comp (P.latticeDifferential k) =
      (P.latticeDifferential l).comp e.toLinearMap) :
    (eqToIso hX₁ ≪≫ e.toModuleIso ≪≫ eqToIso hY₁.symm).hom ≫ d₂ =
      d₁ ≫ (eqToIso hX₂ ≪≫ e.toModuleIso ≪≫ eqToIso hY₂.symm).hom := by
  rw [(conj_eqToHom_iff_heq _ _ hX₁ hX₂).mpr hd₁,
    (conj_eqToHom_iff_heq _ _ hY₁ hY₂).mpr hd₂]
  simp only [Iso.trans_hom, eqToIso.hom, LinearEquiv.toModuleIso_hom,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (ModuleCat.ofHom _), ← ModuleCat.ofHom_comp,
    ← Category.assoc (ModuleCat.ofHom _), ← ModuleCat.ofHom_comp, he.symm]

private noncomputable def latticeShortComplexIsoOfChainEquiv (P : PlumbingGraph V)
    {k l : P.characteristicVectors} (e : PlumbingChain V ≃ₗ[PlumbingCoefficient] PlumbingChain V)
    (he : e.toLinearMap.comp (P.latticeDifferential k) =
      (P.latticeDifferential l).comp e.toLinearMap) :
    P.latticeShortComplex k ≅ P.latticeShortComplex l :=
  ShortComplex.isoMk
    (eqToIso (P.latticeShortComplex_X₁ k) ≪≫ e.toModuleIso ≪≫
      eqToIso (P.latticeShortComplex_X₁ l).symm)
    (eqToIso (P.latticeShortComplex_X₂ k) ≪≫ e.toModuleIso ≪≫
      eqToIso (P.latticeShortComplex_X₂ l).symm)
    (eqToIso (P.latticeShortComplex_X₃ k) ≪≫ e.toModuleIso ≪≫
      eqToIso (P.latticeShortComplex_X₃ l).symm)
    (P.moduleIso_comm_of_heq _ _ (P.latticeShortComplex_X₁ l) (P.latticeShortComplex_X₂ l)
      (P.latticeShortComplex_f k) (P.latticeShortComplex_f l) e he)
    (P.moduleIso_comm_of_heq _ _ (P.latticeShortComplex_X₂ l) (P.latticeShortComplex_X₃ l)
      (P.latticeShortComplex_g k) (P.latticeShortComplex_g l) e he)

/-- `Spin^c`-orbit invariance of the cubically graded lattice chain complex over `𝔽₂[U]`. -/
noncomputable def IsSpinCEquivalent.latticeChainComplexIso {P : PlumbingGraph V}
    {k l : P.characteristicVectors} (h : P.IsSpinCEquivalent k l) :
    P.latticeChainComplex k ≅ P.latticeChainComplex l := P.latticeChainComplexIsoOfDegreeEquiv
    (fun q ↦ PlumbingChain.translateDegreeEquiv (-h.translationVector) q)
    h.translateDegreeEquiv_comp_latticeDifferentialDegree

/-- Degree-`q` component of `h.latticeChainComplexIso.hom`. -/
@[simp] theorem IsSpinCEquivalent.latticeChainComplexIso_hom_f {P : PlumbingGraph V}
    {k l : P.characteristicVectors} (h : P.IsSpinCEquivalent k l) (q : ℕ) :
    h.latticeChainComplexIso.hom.f q =
      eqToHom (P.latticeChainComplex_X k q) ≫
        ModuleCat.ofHom (PlumbingChain.translateDegreeEquiv (-h.translationVector) q).toLinearMap ≫
          eqToHom (P.latticeChainComplex_X l q).symm := by rfl

/-- `Spin^c`-orbit invariance of degree-`q` lattice homology over `𝔽₂[U]`. -/
noncomputable def IsSpinCEquivalent.latticeChainHomologyIso {P : PlumbingGraph V}
    {k l : P.characteristicVectors} (h : P.IsSpinCEquivalent k l) (q : ℕ) :
    P.latticeChainHomology k q ≅ P.latticeChainHomology l q :=
  eqToIso (P.latticeChainHomology_def k q) ≪≫
    HomologicalComplex.homologyMapIso h.latticeChainComplexIso q ≪≫
    eqToIso (P.latticeChainHomology_def l q).symm

/-- `Spin^c`-orbit invariance of the total ungraded lattice short complex over `𝔽₂[U]`. -/
noncomputable def IsSpinCEquivalent.latticeShortComplexIso {P : PlumbingGraph V}
    {k l : P.characteristicVectors} (h : P.IsSpinCEquivalent k l) :
    P.latticeShortComplex k ≅ P.latticeShortComplex l := P.latticeShortComplexIsoOfChainEquiv
    (PlumbingChain.translateChainEquiv (-h.translationVector))
    h.translateChainEquiv_comp_latticeDifferential

/-- `Spin^c`-orbit invariance of total ungraded lattice homology over `𝔽₂[U]`. -/
noncomputable def IsSpinCEquivalent.latticeHomologyIso {P : PlumbingGraph V}
    {k l : P.characteristicVectors} (h : P.IsSpinCEquivalent k l) :
    P.latticeHomology k ≅ P.latticeHomology l :=
  eqToIso (P.latticeHomology_def k) ≪≫
    ShortComplex.homologyMapIso h.latticeShortComplexIso ≪≫
    eqToIso (P.latticeHomology_def l).symm

/-- `Spin^c` conjugation isomorphism on the cubically graded lattice chain complex over `𝔽₂[U]`. -/
noncomputable def latticeChainComplexConjugateIso (P : PlumbingGraph V)
    (k : P.characteristicVectors) :
    P.latticeChainComplex k ≅ P.latticeChainComplex (P.conjugate k) :=
  P.latticeChainComplexIsoOfDegreeEquiv
    (fun q ↦ PlumbingChain.reflectDegreeEquiv q)
    (P.reflectDegreeEquiv_comp_latticeDifferentialDegree k)

/-- Degree-`q` component of `(P.latticeChainComplexConjugateIso k).hom`. -/
@[simp] theorem latticeChainComplexConjugateIso_hom_f (P : PlumbingGraph V)
    (k : P.characteristicVectors) (q : ℕ) :
    (P.latticeChainComplexConjugateIso k).hom.f q =
      eqToHom (P.latticeChainComplex_X k q) ≫
        ModuleCat.ofHom (PlumbingChain.reflectDegreeEquiv q).toLinearMap ≫
          eqToHom (P.latticeChainComplex_X (P.conjugate k) q).symm := by rfl

/-- `Spin^c` conjugation isomorphism on cubical-degree-`q` lattice homology over `𝔽₂[U]`. -/
noncomputable def latticeChainHomologyConjugateIso (P : PlumbingGraph V)
    (k : P.characteristicVectors) (q : ℕ) :
    P.latticeChainHomology k q ≅ P.latticeChainHomology (P.conjugate k) q :=
  eqToIso (P.latticeChainHomology_def k q) ≪≫
    HomologicalComplex.homologyMapIso (P.latticeChainComplexConjugateIso k) q ≪≫
    eqToIso (P.latticeChainHomology_def (P.conjugate k) q).symm

/-- `Spin^c` conjugation isomorphism on the total ungraded lattice short complex over `𝔽₂[U]`. -/
noncomputable def latticeShortComplexConjugateIso (P : PlumbingGraph V)
    (k : P.characteristicVectors) :
    P.latticeShortComplex k ≅ P.latticeShortComplex (P.conjugate k) :=
  P.latticeShortComplexIsoOfChainEquiv
    PlumbingChain.reflectChainEquiv
    (P.reflectChainEquiv_comp_latticeDifferential k)

/-- `Spin^c` conjugation isomorphism on total ungraded lattice homology over `𝔽₂[U]`. -/
noncomputable def latticeHomologyConjugateIso (P : PlumbingGraph V)
    (k : P.characteristicVectors) :
    P.latticeHomology k ≅ P.latticeHomology (P.conjugate k) :=
  eqToIso (P.latticeHomology_def k) ≪≫
    ShortComplex.homologyMapIso (P.latticeShortComplexConjugateIso k) ≪≫
    eqToIso (P.latticeHomology_def (P.conjugate k)).symm

/-- Composing the `Spin^c` conjugation chain-complex isomorphism at `k` with that at
`P.conjugate k` recovers the canonical `eqToHom` identification from `conjugate_conjugate`. -/
theorem latticeChainComplexConjugateIso_trans_conjugate (P : PlumbingGraph V)
    (k : P.characteristicVectors) :
    (P.latticeChainComplexConjugateIso k).hom ≫
        (P.latticeChainComplexConjugateIso (P.conjugate k)).hom =
      eqToHom (congrArg P.latticeChainComplex (P.conjugate_conjugate k)).symm := by
  apply HomologicalComplex.hom_ext; intro q; rw [HomologicalComplex.eqToHom_f]
  simp only [HomologicalComplex.comp_f, latticeChainComplexConjugateIso_hom_f,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (ModuleCat.ofHom _), ← ModuleCat.ofHom_comp]
  have hid : (PlumbingChain.reflectDegreeEquiv (V := V) q).toLinearMap.comp
      (PlumbingChain.reflectDegreeEquiv q).toLinearMap = LinearMap.id := by ext c; simp
  rw [hid, ModuleCat.ofHom_id, Category.id_comp, eqToHom_trans]

/-- The lattice homology of any negative-definite plumbing graph is a `Nontrivial` `𝔽₂[U]`-module,
as the `U`-tower embeds `𝔽₂[U]` injectively into `P.latticeHomology k`. -/
theorem nontrivial_latticeHomology (P : PlumbingGraph V) (hP : P.IsNegativeDefinite)
    (k : P.characteristicVectors) : Nontrivial (P.latticeHomology k) := by
  obtain ⟨c, hc, _, hinj⟩ := P.exists_injective_latticeHomologyCycleMap hP k
  exact hinj.nontrivial
end CategoricalIsomorphisms
end PlumbingGraph

/-! ### Concrete non-vacuity witnesses on the negative-definite `A₂` plumbing -/

section A2Witnesses

/-- Shifted canonical characteristic covector `k_can + 2 A E₀ = (-4, 2)` on `a2Plumbing`. -/
def a2ShiftedCanonicalCharacteristic : a2Plumbing.characteristicVectors :=
  ⟨fun v ↦ a2Plumbing.canonicalCharacteristic v +
      2 * (a2Plumbing.intersectionMatrix.mulVec (Pi.single (0 : Fin 2) 1)) v,
    a2Plumbing.isCharacteristicVector_canonicalCharacteristic.add_two_mul⟩

/-- `a2ShiftedCanonicalCharacteristic` is distinct from the canonical characteristic covector,
witnessing a non-identity covector shift inside one `Spin^c` orbit on `a2Plumbing`. -/
theorem a2ShiftedCanonicalCharacteristic_ne_canonical :
    a2ShiftedCanonicalCharacteristic ≠
      ⟨a2Plumbing.canonicalCharacteristic,
        a2Plumbing.isCharacteristicVector_canonicalCharacteristic⟩ := by
  intro h; have h0 := congr_fun (congrArg Subtype.val h) 0
  simp only [a2ShiftedCanonicalCharacteristic, PlumbingGraph.canonicalCharacteristic_apply,
    a2Plumbing_weight, a2Plumbing_intersectionMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two] at h0
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0

/-- `a2ShiftedCanonicalCharacteristic` lies in the same `Spin^c` orbit as the canonical
characteristic covector of `a2Plumbing`. -/
theorem isSpinCEquivalent_a2ShiftedCanonicalCharacteristic :
    a2Plumbing.IsSpinCEquivalent
      ⟨a2Plumbing.canonicalCharacteristic,
        a2Plumbing.isCharacteristicVector_canonicalCharacteristic⟩
      a2ShiftedCanonicalCharacteristic :=
  a2Plumbing.isSpinCEquivalent_add_two_mulVec _ (Pi.single 0 1)

/-- Non-self-conjugate characteristic covector `k₁ = (2, 0)` on `a2Plumbing`. -/
def a2NonSelfConjugateCharacteristic : a2Plumbing.characteristicVectors :=
  ⟨Pi.single (0 : Fin 2) (2 : ℤ), (a2Plumbing.isCharacteristicVector_iff _).mpr fun v ↦ by
    rw [a2Plumbing_weight v]
    fin_cases v <;> refine Int.modEq_iff_dvd.mpr ?_
    · exact ⟨-2, by simp⟩
    · exact ⟨-1, by simp⟩⟩

/-- `Spin^c` conjugation moves `a2NonSelfConjugateCharacteristic` to `(-2, 0) ≠ (2, 0)`. -/
theorem conjugate_a2NonSelfConjugateCharacteristic_ne :
    a2Plumbing.conjugate a2NonSelfConjugateCharacteristic ≠ a2NonSelfConjugateCharacteristic := by
  intro h; have h0 := congr_fun (congrArg Subtype.val h) 0
  simp [a2NonSelfConjugateCharacteristic] at h0

/-- `a2NonSelfConjugateCharacteristic` and its `Spin^c` conjugate lie in distinct `Spin^c` orbits on
`a2Plumbing` (`det A = 3`), witnessing non-triviality of `IsSpinCEquivalent` and a cross-orbit
`Spin^c` conjugation isomorphism on lattice homology. -/
theorem not_isSpinCEquivalent_conjugate_a2NonSelfConjugateCharacteristic :
    ¬ a2Plumbing.IsSpinCEquivalent a2NonSelfConjugateCharacteristic
        (a2Plumbing.conjugate a2NonSelfConjugateCharacteristic) := by
  rw [a2Plumbing.isSpinCEquivalent_iff]; rintro ⟨m, hm⟩
  have hm0 := congr_fun hm 0; have hm1 := congr_fun hm 1
  simp only [PlumbingGraph.conjugate_val, a2NonSelfConjugateCharacteristic, Pi.neg_apply,
    a2Plumbing_intersectionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hm0 hm1
  norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hm0 hm1
  omega

/-- Concrete `[Nontrivial]` instance on the lattice homology of `a2Plumbing` in its
non-self-conjugate `Spin^c` structure `a2NonSelfConjugateCharacteristic`. -/
instance instNontrivialA2NonSelfConjugateLatticeHomology :
    Nontrivial (a2Plumbing.latticeHomology a2NonSelfConjugateCharacteristic) :=
  a2Plumbing.nontrivial_latticeHomology a2Plumbing_isNegativeDefinite
    a2NonSelfConjugateCharacteristic

/-- Concrete `[Nontrivial]` instance on the cubical-degree-`1` chain group of `a2Plumbing`. -/
instance instNontrivialA2DegreePartOne :
    Nontrivial (PlumbingChain.degreePart (Fin 2) 1) := by
  refine ⟨0, ⟨Finsupp.single ⟨0, {0}⟩ 1,
    PlumbingChain.single_mem_degreePart (Fin 2) ⟨0, {0}⟩ 1 (by simp)⟩, ?_⟩
  intro h; exact one_ne_zero (Finsupp.single_eq_zero.mp (congrArg Subtype.val h).symm)
end A2Witnesses
end TauCeti
end
